// SPDX-License-Identifier: Apache-2.0
// Disposable API fixture, not production gateway authorization.
import http from 'node:http';
let enabled = false, writes = 0, rejected = 0, unexpected = 0;
let sloReads = 0;
const policyCalls = [];
const policyId = 'fraud-detection-v1';
const policyHash = 'fixture-policy-hash-distinct-from-id';
function send(res,status,body) {
  res.writeHead(status, {'Content-Type':'application/json'});
  res.end(JSON.stringify(body));
}
http.createServer(async (req,res) => {
  const path = new URL(req.url,'http://fixture').pathname;
  if (req.method === 'GET' && path === '/__fixture/state')
    return send(res,200,{enabled,writes,rejected,unexpected});
  if (req.method === 'GET' && path === '/__fixture/query-state')
    return send(res, 200, {sloReads, policyCalls});
  if (req.method === 'GET' && path === '/api/v1/runtime/slo') {
    sloReads++;
    return send(res, 200, {latency:{p50:1,p95:2,p99:3},tps:sloReads,
      error_rate:0,cert_validation_failures:0,sidecar_decision_latency:1,
      egress_write_latency:1,timestamp:'2026-12-05T00:00:00Z'});
  }
  if (req.method === 'POST' && ['/api/v1/policy/compile','/api/v1/proofs/run','/api/v1/policy/build','/api/v1/runtime/deploy'].includes(path)) {
    let size=0;
    const chunks=[];
    for await (const chunk of req) {
      size+=chunk.length;
      if (size>16384) return send(res,413,{error:'oversized'});
      chunks.push(chunk);
    }
    let body;
    try {body=JSON.parse(Buffer.concat(chunks).toString('utf8'));}
    catch {return send(res,400,{error:'invalid'});}
    policyCalls.push({path,body});
    if (path.endsWith('/compile') && body.policy_id===policyId && typeof body.english==='string' && body.version==='1.0.0')
      return send(res,200,{policy_hash:policyHash,actionDsl:{fixture:true}});
    if (path.endsWith('/run') && body.policy_hash===policyHash && body.action_dsl?.fixture===true)
      return send(res,200,{proof_hash:'fixture-proof-hash'});
    if (path.endsWith('/build') && body.policy_hash===policyHash && body.action_dsl?.fixture===true && body.proof_hash==='fixture-proof-hash')
      return send(res,200,{dfa_hash:'fixture-dfa',automata_hash:'fixture-automata',labeler_hash:'fixture-labeler'});
    return send(res,400,{error:'unexpected policy operation'});
  }
  if (path === '/api/v1/telemetry/opt') {
    if (req.method === 'GET') return send(res,200,{enabled});
    if (req.method === 'POST') {
      let size=0;
      const chunks=[];
      for await (const chunk of req) {
        size+=chunk.length;
        if (size>4096) return send(res,413,{error:'oversized'});
        chunks.push(chunk);
      }
      let body;
      try {body=JSON.parse(Buffer.concat(chunks).toString('utf8'));}
      catch {return send(res,400,{error:'invalid'});}
      if (typeof body?.enabled !== 'boolean') return send(res,400,{error:'invalid'});
      if (!body.enabled) {rejected++;return send(res,403,{error:'fixture denial'});}
      enabled=true;writes++;
      return send(res,200,{ok:true,enabled});
    }
  }
  if(req.method!=='GET')unexpected++;
  return send(res,404,{error:'fixture route unavailable'});
}).listen(8000,'0.0.0.0');
