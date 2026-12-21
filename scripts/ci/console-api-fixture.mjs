// SPDX-License-Identifier: Apache-2.0
// Disposable API fixture, not production gateway authorization.
import http from 'node:http';
let enabled = false, writes = 0, rejected = 0, unexpected = 0;
function send(res,status,body) {
  res.writeHead(status, {'Content-Type':'application/json'});
  res.end(JSON.stringify(body));
}
http.createServer(async (req,res) => {
  const path = new URL(req.url,'http://fixture').pathname;
  if (req.method === 'GET' && path === '/__fixture/state')
    return send(res,200,{enabled,writes,rejected,unexpected});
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
