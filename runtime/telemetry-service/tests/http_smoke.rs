// SPDX-License-Identifier: Apache-2.0
//! Exercise the real locked telemetry binary, including Prometheus encoding.
use std::{
    net::TcpListener,
    process::{Child, Command, Stdio},
    time::Duration,
};

use reqwest::{Client, StatusCode};
use serde_json::{json, Value};

struct Service(Child);

impl Drop for Service {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

#[tokio::test]
async fn locked_binary_serves_metrics_and_validates_collection() {
    // The existing binary uses a fixed port. Fail on an occupied port instead
    // of accidentally qualifying another process; CI runs on a disposable runner.
    drop(TcpListener::bind("0.0.0.0:8084").expect("telemetry test port is already occupied"));
    let mut service = Service(
        Command::new(env!("CARGO_BIN_EXE_telemetry-service"))
            .env("TELEMETRY_OPT_IN_ENABLED", "true")
            .env("AGGREGATION_INTERVAL_HOURS", "1")
            .env("DATA_RETENTION_HOURS", "168")
            .stdin(Stdio::null())
            .spawn()
            .expect("start telemetry binary"),
    );
    let client = Client::builder()
        .no_proxy()
        .timeout(Duration::from_secs(2))
        .build()
        .expect("build local HTTP client");
    let base = "http://127.0.0.1:8084";
    let mut ready = false;
    for _ in 0..40 {
        assert!(
            service.0.try_wait().expect("check child").is_none(),
            "telemetry process exited before readiness"
        );
        if let Ok(response) = client.get(format!("{base}/metrics")).send().await {
            if response.status() == StatusCode::OK {
                ready = true;
                break;
            }
        }
        tokio::time::sleep(Duration::from_millis(100)).await;
    }
    assert!(ready, "telemetry process did not become ready");

    let metrics = client.get(format!("{base}/metrics")).send().await.unwrap();
    assert_eq!(metrics.status(), StatusCode::OK);
    assert_eq!(
        metrics.headers()["content-type"],
        "text/plain; version=0.0.4; charset=utf-8"
    );
    // The service currently has an empty registry. Its encoder must still
    // emit a valid terminating OpenMetrics marker; do not invent metric names.
    assert_eq!(metrics.text().await.unwrap(), "# EOF\n");

    let aggregate = client
        .get(format!("{base}/telemetry/metrics"))
        .send()
        .await
        .unwrap();
    assert_eq!(aggregate.status(), StatusCode::OK);
    assert_eq!(aggregate.headers()["cache-control"], "public, max-age=60");
    let initial: Value = aggregate.json().await.unwrap();
    assert_eq!(initial["sample_count"], 0);
    assert_eq!(initial["avg_time_to_first_cert"].as_f64(), Some(0.0));

    let invalid = client
        .post(format!("{base}/telemetry/collect"))
        .header("content-type", "application/json")
        .body("{}")
        .send()
        .await
        .unwrap();
    assert_eq!(invalid.status(), StatusCode::BAD_REQUEST);
    assert_eq!(invalid.json::<Value>().await.unwrap()["success"], false);

    let valid = client
        .post(format!("{base}/telemetry/collect"))
        .json(&json!({
            "time_to_first_cert_samples": [0.5],
            "replay_total_tests": 1,
            "replay_passed_tests": 1,
            "latency_samples": [0.25],
            "cert_issuance_total": 1,
            "cert_issuance_failures": 0,
            "tenant_id_hash": "0123456789abcdef0123456789abcdef",
            "timestamp": chrono::Utc::now().timestamp(),
            "version": "1.0"
        }))
        .send()
        .await
        .unwrap();
    assert_eq!(valid.status(), StatusCode::OK);
    assert_eq!(valid.json::<Value>().await.unwrap()["success"], true);

    let missing = client
        .get(format!("{base}/unknown"))
        .send()
        .await
        .unwrap();
    assert_eq!(missing.status(), StatusCode::NOT_FOUND);
    assert!(service.0.try_wait().expect("check child").is_none());
}
