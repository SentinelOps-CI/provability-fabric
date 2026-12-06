use axum::{
    extract::{DefaultBodyLimit, Path},
    http::StatusCode,
    response::Json,
    routing::{get, post},
    Router,
};
use crate::utc_timestamp::UtcTimestamp;
use redis::AsyncCommands;
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, sync::Arc};
use tracing::{info, warn};

mod attest;
mod nitro;
mod sev;
mod utc_timestamp;
#[path = "../../shared/heartbeat.rs"]
mod heartbeat;
use heartbeat::{decode_key, valid_capsule, Kind, Signal};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CapsuleKey { capsule_hash: String, key: String }

fn parse_keys(raw: &str) -> anyhow::Result<HashMap<String,[u8;32]>> {
    anyhow::ensure!(raw.len() <= 262_144, "oversized liveness key registry");
    let rows: Vec<CapsuleKey> = serde_json::from_str(raw).map_err(|_| anyhow::anyhow!("invalid liveness key registry"))?;
    anyhow::ensure!(rows.len() <= 1024, "too many liveness keys");
    let mut keys = HashMap::new();
    for row in rows {
        let key = decode_key(&row.key).ok_or_else(|| anyhow::anyhow!("invalid liveness key"))?;
        anyhow::ensure!(valid_capsule(&row.capsule_hash) && !keys.contains_key(&row.capsule_hash)
                        && !keys.values().any(|existing| existing == &key), "duplicate or invalid liveness identity");
        keys.insert(row.capsule_hash,key);
    }
    Ok(keys)
}

#[derive(Debug, Serialize)]
pub struct LivenessResponse {
    pub alive: bool,
    pub last_heartbeat: Option<UtcTimestamp>,
    pub age_seconds: Option<i64>,
}

const HEARTBEAT_FRESHNESS_SECONDS: i64 = 15;

impl LivenessResponse {
    fn unavailable() -> Self {
        Self {
            alive: false,
            last_heartbeat: None,
            age_seconds: None,
        }
    }
}

/// Evaluate a claimed Unix-second timestamp against one sampled UTC clock.
/// A future or unrepresentable claim is never evidence of liveness.
fn heartbeat_liveness(timestamp: i64, now: UtcTimestamp) -> LivenessResponse {
    let Some(heartbeat_time) = UtcTimestamp::from_timestamp(timestamp, 0) else {
        return LivenessResponse::unavailable();
    };
    let age_seconds = now.signed_age_seconds(heartbeat_time);
    LivenessResponse {
        alive: heartbeat_time <= now && (0..HEARTBEAT_FRESHNESS_SECONDS).contains(&age_seconds),
        last_heartbeat: Some(heartbeat_time),
        age_seconds: Some(age_seconds),
    }
}

struct AppState {
    redis_client: redis::Client,
    keys: HashMap<String,[u8;32]>,
}

#[tokio::main]
async fn main() -> anyhow::Result<()> {
    // Initialize tracing
    tracing_subscriber::fmt::init();

    // Connect to Redis
    let redis_url = std::env::var("REDIS_URL").unwrap_or_else(|_| "redis://localhost:6379".to_string());
    let redis_client = redis::Client::open(redis_url)?;
    
    // Test Redis connection
    let mut conn = redis_client.get_multiplexed_async_connection().await?;
    redis::cmd("PING").query_async::<String>(&mut conn).await?;
    info!("Connected to Redis");

    let keys = match std::env::var("PF_ATTESTOR_CAPSULE_KEYS") {
        Ok(raw) => parse_keys(&raw)?,
        Err(std::env::VarError::NotPresent) => HashMap::new(),
        Err(_) => anyhow::bail!("invalid liveness key configuration"),
    };
    let state = Arc::new(AppState { redis_client, keys });

    // Build application with routes
    let app = Router::new()
        .route("/health", get(health))
        .route("/heartbeat", post(handle_heartbeat))
        .route("/terminate", post(handle_terminate))
        .route("/liveness/:hash", get(handle_liveness))
        .layer(DefaultBodyLimit::max(4096))
        .with_state(state);

    let addr = std::net::SocketAddr::from(([0, 0, 0, 0], 8080));
    info!("Attestor service listening on {}", addr);

    let listener = tokio::net::TcpListener::bind(addr).await?;
    axum::serve(listener, app).await?;

    Ok(())
}

async fn health() -> StatusCode {
    StatusCode::OK
}

// Monotonic atomic write. Exact replay does not refresh the TTL.
// Redis administration and server clock remain trusted.
const COMMIT_SIGNAL: &str = r#"
local old = redis.call('GET', KEYS[1])
if old then
  local ok, prior = pcall(cjson.decode, old)
  if not ok or type(prior) ~= 'table' or type(prior.timestamp) ~= 'number' then return -1 end
  local current = tonumber(ARGV[1])
  if prior.timestamp > current then return -2 end
  if prior.timestamp == current then
    if old == ARGV[2] then return 0 else return -2 end
  end
end
redis.call('SET', KEYS[1], ARGV[2], 'EX', ARGV[3])
return 1
"#;

fn authenticated(state: &AppState, signal: &Signal, expected: Kind) -> bool {
    signal.kind == expected && state.keys.get(&signal.capsule_hash)
        .is_some_and(|key| signal.verify(key))
}

async fn commit_signal(state: Arc<AppState>, signal: Signal, kind: Kind) -> StatusCode {
    if !authenticated(&state,&signal,kind) { return StatusCode::UNAUTHORIZED; }
    if !heartbeat_liveness(signal.timestamp,UtcTimestamp::now()).alive { return StatusCode::BAD_REQUEST; }
    let mut conn = match state.redis_client.get_multiplexed_async_connection().await {
        Ok(conn) => conn,
        Err(_) => return StatusCode::SERVICE_UNAVAILABLE,
    };
    let prefix = match kind { Kind::Heartbeat => "heartbeat:v1:", Kind::Terminate => "terminate:v1:" };
    let key = format!("{prefix}{}",signal.capsule_hash);
    let Ok(value) = serde_json::to_string(&signal) else { return StatusCode::INTERNAL_SERVER_ERROR; };
    let ttl = if kind == Kind::Heartbeat { 30 } else { 3600 };
    let result: redis::RedisResult<i32> = redis::cmd("EVAL").arg(COMMIT_SIGNAL).arg(1)
        .arg(key).arg(signal.timestamp).arg(value).arg(ttl).query_async(&mut conn).await;
    match result {
        Ok(0 | 1) => StatusCode::OK,
        Ok(-2) => StatusCode::CONFLICT,
        _ => StatusCode::SERVICE_UNAVAILABLE,
    }
}

async fn handle_heartbeat(
    axum::extract::State(state): axum::extract::State<Arc<AppState>>,
    Json(signal): Json<Signal>,
) -> StatusCode { commit_signal(state,signal,Kind::Heartbeat).await }

async fn handle_terminate(
    axum::extract::State(state): axum::extract::State<Arc<AppState>>,
    Json(signal): Json<Signal>,
) -> StatusCode {
    // Authenticated termination metadata, not a kill operation.
    commit_signal(state,signal,Kind::Terminate).await
}

async fn handle_liveness(
    axum::extract::State(state): axum::extract::State<Arc<AppState>>,
    Path(hash): Path<String>,
) -> Json<LivenessResponse> {
    let mut conn = match state.redis_client.get_multiplexed_async_connection().await {
        Ok(conn) => conn,
        Err(e) => {
            warn!("Failed to get Redis connection: {}", e);
            return Json(LivenessResponse {
                alive: false,
                last_heartbeat: None,
                age_seconds: None,
            });
        }
    };

    if !valid_capsule(&hash) || !state.keys.contains_key(&hash) {
        return Json(LivenessResponse::unavailable());
    }
    let key = format!("heartbeat:v1:{}", hash);
    let heartbeat_data: Option<String> = conn.get(&key).await.unwrap_or(None);

    let result = heartbeat_data
        .as_deref()
        .and_then(|data| serde_json::from_str::<Signal>(data).ok())
        .filter(|heartbeat| heartbeat.capsule_hash == hash && authenticated(&state,heartbeat,Kind::Heartbeat))
        .map(|heartbeat| heartbeat_liveness(heartbeat.timestamp, UtcTimestamp::now()))
        .unwrap_or_else(LivenessResponse::unavailable);
    Json(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use axum::http::StatusCode;
    use axum_test::TestServer;

    #[test]
    fn heartbeat_freshness_boundaries() {
        let now = UtcTimestamp::from_timestamp(1_700_000_000, 0).unwrap();
        for (offset, expected) in [(0, true), (-14, true), (-15, false), (-30, false), (1, false)] {
            let result = heartbeat_liveness(now.timestamp() + offset, now);
            assert_eq!(result.alive, expected, "offset {offset}");
            assert_eq!(result.age_seconds, Some(-offset));
        }
    }

    #[test]
    fn future_subsecond_age_truncation_does_not_grant_liveness() {
        let now = UtcTimestamp::from_timestamp(1_700_000_000, 900_000_000).unwrap();
        let result = heartbeat_liveness(now.timestamp() + 1, now);
        assert_eq!(result.age_seconds, Some(0));
        assert!(!result.alive);
    }

    #[test]
    fn unrepresentable_timestamps_are_unavailable() {
        let now = UtcTimestamp::from_timestamp(1_700_000_000, 0).unwrap();
        for timestamp in [i64::MIN, i64::MAX] {
            let result = heartbeat_liveness(timestamp, now);
            assert!(!result.alive);
            assert!(result.last_heartbeat.is_none());
            assert!(result.age_seconds.is_none());
        }
    }

    #[test]
    fn valid_heartbeat_preserves_wire_representation() {
        let now = UtcTimestamp::from_timestamp(1_700_000_000, 0).unwrap();
        let result = heartbeat_liveness(now.timestamp(), now);
        assert_eq!(
            serde_json::to_value(result).unwrap(),
            serde_json::json!({
                "alive": true,
                "last_heartbeat": "2023-11-14T22:13:20Z",
                "age_seconds": 0
            })
        );
    }

    #[test]
    fn key_registry_rejects_ambiguity_and_missing_key() {
        let a = serde_json::json!({"capsule_hash":"a","key":"17".repeat(32)});
        let b = serde_json::json!({"capsule_hash":"b","key":"17".repeat(32)});
        assert!(parse_keys(&serde_json::json!([a.clone()]).to_string()).is_ok());
        assert!(parse_keys(&serde_json::json!([a.clone(),a.clone()]).to_string()).is_err());
        assert!(parse_keys(&serde_json::json!([a,b]).to_string()).is_err());
        assert!(parse_keys(r#"[{"capsule_hash":"a"}]"#).is_err());
    }

    #[tokio::test]
    async fn test_health_endpoint() {
        let state = Arc::new(AppState {
            redis_client: redis::Client::open("redis://localhost:6379").unwrap(),
            keys: HashMap::new(),
        });

        let app = Router::new()
            .route("/health", get(health))
            .with_state(state);

        let server = TestServer::new(app).unwrap();
        let response = server.get("/health").await;
        assert_eq!(response.status_code(), StatusCode::OK);
    }
}
