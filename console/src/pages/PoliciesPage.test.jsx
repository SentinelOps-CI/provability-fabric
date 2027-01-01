// SPDX-License-Identifier: Apache-2.0
import { afterEach, beforeEach, expect, test, vi } from "vitest";
import React, { act } from 'react';
import { createRoot } from 'react-dom/client';
import { QueryClient, QueryClientProvider } from '@tanstack/react-query';
import { toast } from 'react-hot-toast';
import { compilePolicy, runProofs, buildPolicy, deployPolicy } from '../services/api';
import PoliciesPage, { preparePolicy } from './PoliciesPage';

vi.mock('../services/api', () => ({
  compilePolicy: vi.fn(),
  runProofs: vi.fn(),
  buildPolicy: vi.fn(),
  deployPolicy: vi.fn(),
}));
vi.mock('react-hot-toast', () => ({ toast: { success: vi.fn(), error: vi.fn() } }));

const actionDsl = { rules: [] };
const previous = globalThis.IS_REACT_ACT_ENVIRONMENT;
let client;
let container;
let root;

const row = index => container.querySelectorAll('li')[index];
const button = (label, index = 0) => Array.from(row(index).querySelectorAll('button'))
  .find(element => element.textContent.trim() === label);
const click = (label, index) => act(async () => button(label, index).click());

beforeEach(async () => {
  globalThis.IS_REACT_ACT_ENVIRONMENT = true;
  compilePolicy.mockResolvedValue({ actionDsl, policy_hash: 'compiled-hash' });
  runProofs.mockResolvedValue({ status: 'success', proof_hash: 'proof-hash' });
  buildPolicy.mockResolvedValue({ status: 'success', automata_hash: 'automata-hash' });
  deployPolicy.mockResolvedValue({ status: 'deployed', epoch: 1 });
  client = new QueryClient();
  container = document.createElement('div');
  root = createRoot(container);
  await act(async () => {
    root.render(<QueryClientProvider client={client}><PoliciesPage /></QueryClientProvider>);
  });
});

afterEach(async () => {
  await act(async () => root.unmount());
  client.clear();
  globalThis.IS_REACT_ACT_ENVIRONMENT = previous;
});

test('Build links the returned automata to the compiled policy hash before Deploy', async () => {
  await click('Compile');
  expect(compilePolicy.mock.calls[0][0].policy_id).not.toBe('compiled-hash');
  await click('Run Proofs');
  expect(button('Deploy').disabled).toBe(true);
  await click('Build');
  expect(buildPolicy).toHaveBeenCalledWith({
    policy_hash: 'compiled-hash', action_dsl: actionDsl, proof_hash: 'proof-hash',
  });
  expect(button('Deploy').disabled).toBe(false);
  await click('Deploy');
  expect(deployPolicy).toHaveBeenCalledWith({
    policy_hash: 'compiled-hash', automata_hash: 'automata-hash', epoch: 1,
  });
});

test('recompilation retains only source fields and the deployment counter', () => {
  const source = { policy_id: 'p', version: '1', english: 'allow', epoch: 3 };
  const deployed = {
    ...source, actionDsl, policy_hash: 'compiled-hash', proof_hash: 'proof-hash',
    dfa_hash: 'dfa', automata_hash: 'automata', labeler_hash: 'labeler', status: 'deployed',
  };
  expect(preparePolicy(deployed, 'compile')).toStrictEqual({ ...source, status: 'draft' });
  expect(preparePolicy(deployed, 'prove')).toStrictEqual({
    ...source, actionDsl, policy_hash: 'compiled-hash', status: 'compiled',
  });
});

test('starting a proof rerun immediately invalidates the build even if the proof hash repeats', async () => {
  await click('Compile');
  await click('Run Proofs');
  await click('Build');
  await click('Deploy');
  let finish;
  runProofs.mockReturnValueOnce(new Promise(resolve => { finish = resolve; }));
  await click('Run Proofs');
  expect(button('Build').disabled).toBe(true);
  expect(button('Deploy').disabled).toBe(true);
  await act(async () => finish({ status: 'success', proof_hash: 'proof-hash' }));
  expect(button('Build').disabled).toBe(false);
  expect(button('Deploy').disabled).toBe(true);
  await click('Build');
  await click('Deploy');
  expect(deployPolicy).toHaveBeenLastCalledWith({
    policy_hash: 'compiled-hash', automata_hash: 'automata-hash', epoch: 2,
  });
});

test.each([
  ['Build', buildPolicy, { status: 'success', automata_hash: 'stale' }],
  ['Deploy', deployPolicy, { status: 'deployed', epoch: 4 }],
])('a late %s result cannot overwrite a newer proof', async (step, request, response) => {
  await click('Compile');
  await click('Run Proofs');
  if (step === 'Deploy') await click('Build');
  let finish;
  request.mockReturnValueOnce(new Promise(resolve => { finish = resolve; }));
  await click(step);
  expect(request).toHaveBeenCalledTimes(1);
  await click('Run Proofs');
  expect(runProofs).toHaveBeenCalledTimes(2);
  toast.success.mockClear();
  await act(async () => finish(response));
  expect(row(0).querySelector('span').textContent).toBe('proven');
  expect(row(0).textContent).not.toContain('Epoch:');
  expect(button('Deploy').disabled).toBe(true);
  expect(toast.success).not.toHaveBeenCalled();
});

test('rows sharing a compiled hash do not share proof, build or deployment state', async () => {
  const input = container.querySelector('textarea');
  await act(async () => {
    Object.getOwnPropertyDescriptor(HTMLTextAreaElement.prototype, 'value').set.call(input, 'second');
    input.dispatchEvent(new Event('input', { bubbles: true }));
  });
  await act(async () => container.querySelector('button').click());
  await click('Compile', 0);
  await click('Compile', 1);
  await click('Run Proofs', 0);
  expect(button('Build', 1).disabled).toBe(true);
  await click('Run Proofs', 1);
  await click('Build', 0);
  expect(button('Deploy', 1).disabled).toBe(true);
  await click('Deploy', 0);
  expect(row(0).querySelector('span').textContent).toBe('deployed');
  expect(row(1).querySelector('span').textContent).toBe('proven');
});
