// SPDX-License-Identifier: Apache-2.0
// Real Chrome/CDP browser test; no additional npm dependencies.
import assert from 'node:assert/strict';
import {spawn} from 'node:child_process';
import {mkdtemp,readFile,rm} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {setTimeout as sleep} from 'node:timers/promises';
const origin='http://127.0.0.1:13000';
const profile=await mkdtemp(join(tmpdir(),'pf-console-chrome-'));
const chrome=spawn('google-chrome',[
  '--headless=new','--no-sandbox','--disable-gpu','--disable-dev-shm-usage',
  '--disable-background-networking','--no-first-run','--no-default-browser-check',
  '--remote-debugging-address=127.0.0.1','--remote-debugging-port=0',
  '--user-data-dir='+profile,'--window-size=1440,1000','about:blank',
],{stdio:['ignore','ignore','ignore']});
let ws, nextId=0;
const pending=new Map(), exceptions=[];
async function until(action,label) {
  const end=Date.now()+20000;
  while(Date.now()<end) {
    try {const value=await action();if(value)return value;}catch{}
    await sleep(150);
  }
  throw Error('Timeout: '+label);
}
async function command(method,params={}) {
  const id=++nextId;
  return new Promise((resolve,reject)=>{
    const timeout=setTimeout(()=>{pending.delete(id);reject(Error('CDP timeout: '+method));},10000);
    pending.set(id,{resolve,reject,timeout});
    ws.send(JSON.stringify({id,method,params}));
  });
}
async function evaluate(expression) {
  const result=await command('Runtime.evaluate',{expression,returnByValue:true,awaitPromise:true});
  if(result.exceptionDetails)throw Error('Browser evaluation failed');
  return result.result.value;
}
const waitFor=(expression,label)=>until(()=>evaluate(expression),label);
async function navigate(path) {
  // A document identity marker prevents old DOM from satisfying reload checks.
  await evaluate('window.__pfOldDocument = true');
  await command('Page.navigate',{url:origin+path});
  await waitFor('location.pathname === '+JSON.stringify(path)+' && !window.__pfOldDocument && !!document.querySelector("main h2")',path);
}
async function click(selector) {
  assert.equal(await evaluate('(() => { const node=document.querySelector('+JSON.stringify(selector)+'); if(!node||node.disabled)return false; node.click();return true;})()'),true);
}
const status=(value)=>'document.querySelector("[data-testid=telemetry-status]")?.textContent.includes('+JSON.stringify(value)+')';
const buttonExists=(name)=>'[...document.querySelectorAll("button")].some(b=>b.textContent.trim()==='+JSON.stringify(name)+')';
try {
  const port=await until(async()=>(await readFile(join(profile,'DevToolsActivePort'),'utf8')).split('\n')[0],'Chrome port');
  const target=await until(async()=>(await(await fetch('http://127.0.0.1:'+port+'/json/list')).json()).find(t=>t.type==='page'),'page target');
  ws=new WebSocket(target.webSocketDebuggerUrl);
  await new Promise((resolve,reject)=>{ws.addEventListener('open',resolve,{once:true});ws.addEventListener('error',reject,{once:true});});
  ws.addEventListener('message',event=>{
    const msg=JSON.parse(event.data);
    if(msg.id&&pending.has(msg.id)){
      const entry=pending.get(msg.id);pending.delete(msg.id);clearTimeout(entry.timeout);
      if(msg.error)entry.reject(Error(msg.error.message));else entry.resolve(msg.result);
    }
    if(msg.method==='Runtime.exceptionThrown')exceptions.push(msg.params.exceptionDetails.text);
  });
  await command('Page.enable');await command('Runtime.enable');await command('Network.enable');
  await command('Network.setBlockedURLs',{urls:['https://fonts.googleapis.com/*','https://fonts.gstatic.com/*']});
  await navigate('/');
  for(const path of ['/policies','/runtime','/evidence','/replay','/compliance','/perf','/heatmap','/dev','/settings']){
    assert.equal(await evaluate('(() => {const a=[...document.querySelectorAll("nav a")].find(a=>a.getAttribute("href")==='+JSON.stringify(path)+'&&a.getClientRects().length);if(!a)return false;a.click();return true;})()'),true);
    await waitFor('location.pathname === '+JSON.stringify(path)+' && !!document.querySelector("main h2")','route '+path);
    await navigate(path);
    console.log('PASS: browser route and direct navigation',path);
  }
  await waitFor(status('API reports telemetry disabled'),'initial telemetry');
  assert.match(await evaluate('document.querySelector("[data-testid=local-preview-notice]").textContent'),/not saved, deployed, or enforced/);
  assert.equal(await evaluate(buttonExists('Save Changes')),false);
  await click('main input[type=radio]');
  await waitFor(buttonExists('Reset preview'),'preview edit');
  assert.equal(await evaluate(buttonExists('Save Changes')),false);
  await navigate('/settings');
  await waitFor(status('API reports telemetry disabled'),'reload telemetry');
  assert.equal(await evaluate('document.querySelector("main input[type=radio]").checked'),false);
  await click('[data-testid=telemetry-preference]');
  await waitFor(status('API reports telemetry enabled'),'verified API readback');
  await click('[data-testid=telemetry-preference]');
  await waitFor(status('Telemetry state unconfirmed'),'403 response');
  assert.equal(await evaluate('document.querySelector("[data-testid=telemetry-preference]").disabled'),true);
  await evaluate('[...document.querySelectorAll("button")].find(b=>b.textContent.trim()==="Refresh telemetry preference").click()');
  await waitFor(status('API reports telemetry enabled'),'reconciled API readback');
  await navigate('/perf');
  const tps='Number([...document.querySelectorAll("main dt")].find(n=>n.textContent==="TPS")?.nextElementSibling?.textContent)';
  const initial=await waitFor(tps,'initial SLO query');
  assert.equal(await evaluate('(() => {const b=[...document.querySelectorAll("button")].find(b=>b.textContent.trim()==="Refresh"); if(!b||b.disabled)return false; b.click();return true;})()'),true);
  await waitFor(tps+' > '+initial,'SLO refetch observed');
  console.log('PASS: actual SLO query and explicit refetch');
  await navigate('/policies');
  const enabledButton=name=>'[...document.querySelectorAll("main button")].some(b=>b.textContent.trim()==='+JSON.stringify(name)+'&&!b.disabled)';
  const clickButton=async name=>{
    await waitFor(enabledButton(name),'enabled '+name);
    assert.equal(await evaluate('(() => {const b=[...document.querySelectorAll("main button")].find(b=>b.textContent.trim()==='+JSON.stringify(name)+'); if(!b||b.disabled)return false; b.click();return true;})()'),true);
  };
  await clickButton('Compile');
  await waitFor('document.querySelector("main li")?.textContent.includes("compiled")','compile state');
  await clickButton('Run Proofs');
  await waitFor('document.querySelector("main li")?.textContent.includes("proven")','proof state');
  await clickButton('Build');
  await waitFor('document.body.textContent.includes("Policy built successfully")','build callback');
  // The historical build callback compares policy_id to policy_hash. Preserve
  // the observed behavior in this dependency-only experiment, using distinct
  // fixture identities. Deployment is not qualified by this test.
  assert.equal(await evaluate(enabledButton('Deploy')),false);
  console.log('PASS: compile/proof/build callbacks; known deployment state remains blocked');
  assert.deepEqual(exceptions,[]);
  console.log('PASS: local preview nonpersistence, successful readback, denied update and reconciliation');
}finally{
  if(ws)ws.close();
  chrome.kill('SIGTERM');
  await Promise.race([new Promise(resolve=>chrome.once('exit',resolve)),sleep(3000)]);
  await rm(profile,{recursive:true,force:true,maxRetries:3});
}
