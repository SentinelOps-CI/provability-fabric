/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright 2025 Provability-Fabric Contributors
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::error::Error;
use std::time::{Duration, Instant};
use reqwest::Client;
use reqwest::header::CONTENT_LENGTH;
use url::Url;

/// Resource mapping for HTTP-GET operations
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HttpGetResource {
    pub doc_id: String,           // Document ID (URI)
    pub field_path: Vec<String>,  // Field path for JSON response
    pub merkle_root: String,      // Merkle root for witness validation
    pub field_commit: String,     // Field commit hash
    pub label: String,            // Information flow control label
}

/// Witness for HTTP-GET operations
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HttpGetWitness {
    pub merkle_path: Vec<String>, // Merkle path from root to field
    pub sibling_hashes: Vec<String>, // Sibling hashes for path verification
    pub field_commit: String,     // Field commit hash
    pub timestamp: u64,           // Witness timestamp
    pub signature: String,        // Cryptographic signature
}

/// Effect signature for HTTP-GET operations
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HttpGetEffect {
    pub url: String,
    pub method: String,
    pub max_redirects: u32,
    pub timeout_ms: u32,
    pub max_content_length: usize,
    pub allowed_domains: Vec<String>,
    pub user_agent: String,
    pub resource_mapping: Option<HttpGetResource>, // Optional resource mapping
    pub witness_required: bool,                    // Whether witness is required
    pub high_assurance_mode: bool,                 // High-assurance mode for IFC
}

impl Default for HttpGetEffect {
    fn default() -> Self {
        Self {
            url: String::new(),
            method: "GET".to_string(),
            max_redirects: 0, // No redirects allowed by default
            timeout_ms: 30000, // 30 second timeout
            max_content_length: 10 * 1024 * 1024, // 10MB max
            allowed_domains: vec![],
            user_agent: "ProvabilityFabric-HttpGet/1.0".to_string(),
            resource_mapping: None,
            witness_required: false,
            high_assurance_mode: false,
        }
    }
}

/// HTTP response with security metadata and witness validation
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HttpGetResponse {
    pub status_code: u16,
    pub content_length: Option<u64>,
    pub content_type: Option<String>,
    pub headers: HashMap<String, String>,
    pub body: Vec<u8>,
    pub final_url: String,
    pub redirect_count: u32,
    pub response_time_ms: u64,
    pub security_metadata: SecurityMetadata,
    pub witness_validation: WitnessValidationResult,
    pub resource_access: ResourceAccessResult,
}

/// Security metadata for audit and compliance
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecurityMetadata {
    pub dns_resolved: String,
    pub tls_version: Option<String>,
    pub certificate_fingerprint: Option<String>,
    pub ip_address: String,
    pub geolocation: Option<String>,
    pub request_timestamp: u64,
    pub response_timestamp: u64,
}

/// Witness validation result
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WitnessValidationResult {
    pub valid: bool,
    pub merkle_path_verified: bool,
    pub field_commit_verified: bool,
    pub timestamp_valid: bool,
    pub signature_valid: bool,
    pub error_message: Option<String>,
}

/// Resource access result for IFC
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ResourceAccessResult {
    pub access_granted: bool,
    pub label_derivation_ok: bool,
    pub declass_rule_applied: Option<String>,
    pub flow_violation: Option<String>,
    pub permitted_fields: Vec<String>,
}

/// HTTP-GET adapter with security enforcement and witness validation
pub struct HttpGetAdapter {
    client: Client,
    effect_signature: HttpGetEffect,
    request_count: u64,
    last_request_time: Option<Instant>,
}

impl HttpGetAdapter {
    /// Create new HTTP-GET adapter with effect signature
    pub fn new(effect_signature: HttpGetEffect) -> Result<Self, Box<dyn Error>> {
        // Validate effect signature
        Self::validate_effect_signature(&effect_signature)?;
        
        // Create HTTP client with security constraints
        let client = Client::builder()
            .timeout(Duration::from_millis(effect_signature.timeout_ms as u64))
            .no_proxy()
            .redirect(reqwest::redirect::Policy::none())
            .resolve("localhost", "127.0.0.1:0".parse()?)
            .user_agent(&effect_signature.user_agent)
            .build()?;
        
        Ok(Self {
            client,
            effect_signature,
            request_count: 0,
            last_request_time: None,
        })
    }
    
    /// Validate effect signature for security compliance
    fn validate_effect_signature(effect: &HttpGetEffect) -> Result<(), Box<dyn Error>> {
        // Validate URL format
        let url = Url::parse(&effect.url)?;
        
        if !matches!(url.scheme(), "https" | "http") || !url.username().is_empty()
            || url.password().is_some() || url.fragment().is_some() {
            return Err("Unsupported URL identity".into());
        }
        if url.scheme() == "http" && !url.host_str().is_some_and(|host| {
            host == "localhost" || host.parse::<std::net::IpAddr>().is_ok_and(|ip| ip.is_loopback())
                || host == "[::1]"
        }) {
            return Err("Plaintext HTTP limited to loopback fixtures".into());
        }
        if effect.max_redirects != 0 {
            return Err("Redirect following unavailable".into());
        }
        // Check if domain is allowed
        if !effect.allowed_domains.is_empty() {
            let domain = url.host_str().ok_or("Invalid host")?;
            if !effect.allowed_domains.contains(&domain.to_string()) {
                return Err("Domain not in allowed list".into());
            }
        }
        
        // Validate method
        if effect.method != "GET" {
            return Err("Only GET method allowed".into());
        }
        
        // Validate timeout
        if effect.timeout_ms == 0 || effect.timeout_ms > 300000 { // Max 5 minutes
            return Err("Invalid timeout value".into());
        }
        
        // Validate content length limit
        if effect.max_content_length == 0 || effect.max_content_length > 100 * 1024 * 1024 { // Max 100MB
            return Err("Invalid content length limit".into());
        }

        // Validate resource mapping if provided
        if let Some(ref resource) = effect.resource_mapping {
            if resource.doc_id.is_empty() || resource.merkle_root.is_empty() {
                return Err("Invalid resource mapping: missing doc_id or merkle_root".into());
            }
        }
        
        Ok(())
    }
    
    /// Execute HTTP-GET request with security enforcement and witness validation
    pub async fn execute(&mut self, url: &str, witness: Option<&HttpGetWitness>) -> Result<HttpGetResponse, Box<dyn Error>> {
        if self.effect_signature.witness_required || self.effect_signature.high_assurance_mode
            || self.effect_signature.resource_mapping.is_some() || witness.is_some() {
            return Err("Verified witness and IFC adapter unavailable".into());
        }
        self.check_rate_limit()?;
        
        // Validate URL against effect signature
        let parsed_url = Url::parse(url)?;
        if parsed_url != Url::parse(&self.effect_signature.url)? {
            return Err("Request differs from configured URL".into());
        }
        if !self.effect_signature.allowed_domains.is_empty() {
            let domain = parsed_url.host_str().ok_or("Invalid host")?;
            if !self.effect_signature.allowed_domains.contains(&domain.to_string()) {
                return Err("Domain not in allowed list".into());
            }
        }
        
        let request_timestamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_secs();
        let start_time = Instant::now();
        
        // Execute request
        let mut response = self.client
            .get(url)
            .send()
            .await?;
        
        if response.status().is_redirection() {
            return Err("Redirect response refused".into());
        }
        let response_time = start_time.elapsed();
        
        // Extract response data
        let status_code = response.status().as_u16();
        let headers = response.headers().clone();
        let final_url = response.url().to_string();
        
        // Check content length
        let content_length = headers.get(CONTENT_LENGTH)
            .and_then(|v| v.to_str().ok())
            .and_then(|s| s.parse::<u64>().ok());
        
        if let Some(length) = content_length {
            if length > self.effect_signature.max_content_length as u64 {
                return Err("Content length exceeds limit".into());
            }
        }
        
        // Enforce the limit incrementally, including chunked responses without
        // Content-Length. Never append a chunk that exceeds the remaining budget.
        let limit = self.effect_signature.max_content_length;
        let mut body = Vec::new();
        while let Some(chunk) = response.chunk().await? {
            if chunk.len() > limit - body.len() {
                return Err("Response body exceeds size limit".into());
            }

            // Grow geometrically, bounded by the configured limit, rather than
            // reserving the full allowance for every request. The HTTP stack
            // still owns its transport buffers independently of this vector.
            let needed = body.len() + chunk.len();
            if needed > body.capacity() {
                let capacity = body.capacity().saturating_mul(2).max(needed).min(limit);
                body.try_reserve_exact(capacity - body.len())?;
            }
            body.extend_from_slice(&chunk);
        }
        
        // Extract security metadata
        let security_metadata = SecurityMetadata {
            dns_resolved: parsed_url.host_str().unwrap_or("unknown").to_string(),
            tls_version: None, // Would be extracted from TLS connection
            certificate_fingerprint: None, // Would be extracted from TLS connection
            ip_address: "0.0.0.0".to_string(), // Would be resolved from DNS
            geolocation: None, // Would be looked up from IP
            request_timestamp: request_timestamp,
            response_timestamp: std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_secs(),
        };

        let witness_validation = WitnessValidationResult {
            valid: false, merkle_path_verified: false, field_commit_verified: false,
            timestamp_valid: false, signature_valid: false,
            error_message: Some("Witness verification not performed".to_string()),
        };
        let resource_access = ResourceAccessResult {
            access_granted: true, label_derivation_ok: false, declass_rule_applied: None,
            flow_violation: None, permitted_fields: vec![],
        };

        // Update adapter state
        self.request_count += 1;
        self.last_request_time = Some(Instant::now());
        
        Ok(HttpGetResponse {
            status_code,
            content_length,
            content_type: headers.get("content-type")
                .and_then(|v| v.to_str().ok())
                .map(|s| s.to_string()),
            headers: headers.iter()
                .map(|(k, v)| (k.to_string(), v.to_str().unwrap_or("").to_string()))
                .collect(),
            body,
            final_url,
            redirect_count: 0, // Would be tracked during redirects
            response_time_ms: response_time.as_millis() as u64,
            security_metadata,
            witness_validation,
            resource_access,
        })
    }

    /// Check rate limiting constraints
    fn check_rate_limit(&self) -> Result<(), Box<dyn Error>> {
        // Simple rate limiting: max 100 requests per minute
        const MAX_REQUESTS_PER_MINUTE: u64 = 100;
        
        if let Some(last_time) = self.last_request_time {
            let elapsed = last_time.elapsed();
            if elapsed < Duration::from_secs(60) && self.request_count >= MAX_REQUESTS_PER_MINUTE {
                return Err("Rate limit exceeded".into());
            }
        }
        
        Ok(())
    }
    
    /// Get adapter statistics
    pub fn get_stats(&self) -> HashMap<String, String> {
        let mut stats = HashMap::new();
        stats.insert("request_count".to_string(), self.request_count.to_string());
        stats.insert("last_request_time".to_string(), 
            self.last_request_time.map(|t| t.elapsed().as_secs().to_string())
                .unwrap_or_else(|| "never".to_string()));
        stats.insert("effect_signature".to_string(), format!("{:?}", self.effect_signature));
        stats.insert("witness_required".to_string(), self.effect_signature.witness_required.to_string());
        stats.insert("high_assurance_mode".to_string(), self.effect_signature.high_assurance_mode.to_string());
        stats
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    use tokio::net::TcpListener;
    use tokio::task::JoinHandle;

    // A real loopback HTTP peer, with an explicit incomplete-body mode.
    // No external network, credentials, proxy settings or timing sleeps.
    async fn response_fixture(
        wire: &'static [u8],
        keep_open: bool,
    ) -> (String, JoinHandle<()>) {
        let listener = TcpListener::bind(("127.0.0.1", 0)).await.unwrap();
        let addr = listener.local_addr().unwrap();
        let task = tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await.unwrap();
            let mut request = Vec::new();
            let mut buffer = [0_u8; 1024];
            loop {
                let count = stream.read(&mut buffer).await.unwrap();
                assert!(count > 0, "client closed before sending request headers");
                request.extend_from_slice(&buffer[..count]);
                assert!(request.len() <= 8192, "fixture request exceeds header budget");
                if request.windows(4).any(|window| window == b"\r\n\r\n") {
                    break;
                }
            }
            stream.write_all(wire).await.unwrap();
            if keep_open {
                // The response intentionally never completes. The test must
                // observe the size rejection before the request timeout.
                std::future::pending::<()>().await;
            } else {
                stream.shutdown().await.unwrap();
            }
        });
        (format!("http://{addr}/"), task)
    }

    async fn execute_fixture(
        wire: &'static [u8],
        limit: usize,
        keep_open: bool,
    ) -> (Result<HttpGetResponse, Box<dyn Error>>, u64) {
        let (url, server) = response_fixture(wire, keep_open).await;
        let mut adapter = HttpGetAdapter::new(HttpGetEffect {
            url: url.clone(),
            max_content_length: limit,
            timeout_ms: 30_000,
            ..HttpGetEffect::default()
        })
        .unwrap();

        // Isolate the loopback fixture from ambient HTTP_PROXY settings.
        adapter.client = Client::builder()
            .no_proxy()
            .timeout(Duration::from_secs(30))
            .redirect(reqwest::redirect::Policy::limited(0))
            .build()
            .unwrap();

        let result = tokio::time::timeout(Duration::from_secs(5), adapter.execute(&url, None)).await;
        if keep_open {
            server.abort();
        }
        let joined = server.await;
        if !keep_open {
            joined.unwrap();
        }
        (result.expect("response did not finish within the test deadline"), adapter.request_count)
    }

    #[tokio::test]
    async fn exact_url_and_unverified_modes_refused_before_network() {
        let listener = TcpListener::bind(("127.0.0.1",0)).await.unwrap();
        let url = format!("http://{}/",listener.local_addr().unwrap());
        let mut adapter = HttpGetAdapter::new(HttpGetEffect {url:url.clone(),..HttpGetEffect::default()}).unwrap();
        assert!(adapter.execute(&(url.clone()+"other"),None).await.is_err());
        let mut adapter = HttpGetAdapter::new(HttpGetEffect {url:url.clone(),witness_required:true,..HttpGetEffect::default()}).unwrap();
        assert!(adapter.execute(&url,None).await.is_err());
        assert!(tokio::time::timeout(Duration::from_millis(100),listener.accept()).await.is_err());
    }

    #[tokio::test]
    async fn redirect_response_is_not_followed() {
        let (result,count)=execute_fixture(b"HTTP/1.1 302 Found\r\nLocation: http://127.0.0.1:1/\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",4,false).await;
        assert!(result.is_err());
        assert_eq!(count,0);
    }

    #[tokio::test]
    async fn bounded_body_accepts_exact_limit_across_chunks() {
        let (result, count) = execute_fixture(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n2\r\nab\r\n2\r\ncd\r\n0\r\n\r\n",
            4,
            false,
        )
        .await;
        let response = result.unwrap();
        assert_eq!(response.body, b"abcd");
        assert!(!response.witness_validation.valid);
        assert!(!response.resource_access.label_derivation_ok);
        assert_eq!(response.content_length, None);
        assert_eq!(count, 1);
    }

    #[tokio::test]
    async fn bounded_body_rejects_oversized_incomplete_chunked_response() {
        let (result, count) = execute_fixture(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nab\r\n3\r\ncde\r\n",
            4,
            true,
        )
        .await;
        assert_eq!(result.unwrap_err().to_string(), "Response body exceeds size limit");
        assert_eq!(count, 0);
    }

    #[tokio::test]
    async fn bounded_body_rejects_declared_oversize_without_reading_body() {
        let (result, count) = execute_fixture(
            b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n",
            4,
            true,
        )
        .await;
        assert_eq!(result.unwrap_err().to_string(), "Content length exceeds limit");
        assert_eq!(count, 0);
    }

    #[tokio::test]
    async fn bounded_body_rejects_truncated_response() {
        let (result, count) = execute_fixture(
            b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\nConnection: close\r\n\r\nab",
            4,
            false,
        )
        .await;
        assert!(result.is_err());
        assert_eq!(count, 0);
    }

    #[tokio::test]
    async fn bounded_body_accepts_empty_response() {
        let (result, count) = execute_fixture(
            b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
            4,
            false,
        )
        .await;
        let response = result.unwrap();
        assert!(response.body.is_empty());
        assert_eq!(response.content_length, Some(0));
        assert_eq!(count, 1);
    }
    
    #[test]
    fn test_effect_signature_validation() {
        let valid_effect = HttpGetEffect {
            url: "https://example.com".to_string(),
            method: "GET".to_string(),
            max_redirects: 0,
            timeout_ms: 30000,
            max_content_length: 1024 * 1024,
            allowed_domains: vec!["example.com".to_string()],
            user_agent: "Test/1.0".to_string(),
            resource_mapping: None,
            witness_required: false,
            high_assurance_mode: false,
        };
        
        assert!(HttpGetAdapter::validate_effect_signature(&valid_effect).is_ok());
    }
    
    #[test]
    fn test_invalid_method_rejected() {
        let invalid_effect = HttpGetEffect {
            url: "https://example.com".to_string(),
            method: "POST".to_string(), // Invalid method
            max_redirects: 0,
            timeout_ms: 30000,
            max_content_length: 1024 * 1024,
            allowed_domains: vec![],
            user_agent: "Test/1.0".to_string(),
            resource_mapping: None,
            witness_required: false,
            high_assurance_mode: false,
        };
        
        assert!(HttpGetAdapter::validate_effect_signature(&invalid_effect).is_err());
    }
    
    #[test]
    fn test_domain_restriction_enforced() {
        let restricted_effect = HttpGetEffect {
            url: "https://example.com".to_string(),
            method: "GET".to_string(),
            max_redirects: 0,
            timeout_ms: 30000,
            max_content_length: 1024 * 1024,
            allowed_domains: vec!["allowed.com".to_string()],
            user_agent: "Test/1.0".to_string(),
            resource_mapping: None,
            witness_required: false,
            high_assurance_mode: false,
        };
        
        assert!(HttpGetAdapter::validate_effect_signature(&restricted_effect).is_err());
    }

    #[test]
    fn test_resource_mapping_validation() {
        let valid_resource = HttpGetResource {
            doc_id: "https://api.example.com/data".to_string(),
            field_path: vec!["users".to_string()],
            merkle_root: "abc123".to_string(),
            field_commit: "def456".to_string(),
            label: "internal".to_string(),
        };

        let effect_with_resource = HttpGetEffect {
            url: "https://api.example.com/data".to_string(),
            method: "GET".to_string(),
            max_redirects: 0,
            timeout_ms: 30000,
            max_content_length: 1024 * 1024,
            allowed_domains: vec![],
            user_agent: "Test/1.0".to_string(),
            resource_mapping: Some(valid_resource),
            witness_required: true,
            high_assurance_mode: true,
        };

        assert!(HttpGetAdapter::validate_effect_signature(&effect_with_resource).is_ok());
    }

    #[test]
    fn test_invalid_resource_mapping_rejected() {
        let invalid_resource = HttpGetResource {
            doc_id: "".to_string(), // Empty doc_id
            field_path: vec!["users".to_string()],
            merkle_root: "".to_string(), // Empty merkle_root
            field_commit: "def456".to_string(),
            label: "internal".to_string(),
        };

        let effect_with_invalid_resource = HttpGetEffect {
            url: "https://api.example.com/data".to_string(),
            method: "GET".to_string(),
            max_redirects: 0,
            timeout_ms: 30000,
            max_content_length: 1024 * 1024,
            allowed_domains: vec![],
            user_agent: "Test/1.0".to_string(),
            resource_mapping: Some(invalid_resource),
            witness_required: true,
            high_assurance_mode: true,
        };

        assert!(HttpGetAdapter::validate_effect_signature(&effect_with_invalid_resource).is_err());
    }
}
