// SPDX-License-Identifier: Apache-2.0
import React, { act } from 'react';
import { createRoot } from 'react-dom/client';
import { QueryClient, QueryClientProvider } from 'react-query';
import { compilePolicy, runProofs, buildPolicy, deployPolicy } from '../services/api';
import PoliciesPage from './PoliciesPage';

jest.mock('../services/api', () => ({
  compilePolicy: jest.fn(),
  runProofs: jest.fn(),
  buildPolicy: jest.fn(),
  deployPolicy: jest.fn(),
}));
jest.mock('react-hot-toast', () => ({ toast: { success: jest.fn(), error: jest.fn() } }));

test('Build links the returned automata to the compiled policy hash before Deploy', async () => {
  const actionDsl = { rules: [] };
  compilePolicy.mockResolvedValue({ actionDsl, policy_hash: 'compiled-hash' });
  runProofs.mockResolvedValue({ status: 'success', proof_hash: 'proof-hash' });
  buildPolicy.mockResolvedValue({ status: 'success', automata_hash: 'automata-hash' });
  deployPolicy.mockResolvedValue({ status: 'deployed', epoch: 1 });

  const client = new QueryClient();
  const container = document.createElement('div');
  const root = createRoot(container);
  const button = label => Array.from(container.querySelectorAll('li button'))
    .find(element => element.textContent.trim() === label);
  const previous = globalThis.IS_REACT_ACT_ENVIRONMENT;
  globalThis.IS_REACT_ACT_ENVIRONMENT = true;
  try {
    await act(async () => {
      root.render(<QueryClientProvider client={client}><PoliciesPage /></QueryClientProvider>);
    });
    await act(async () => button('Compile').click());
    expect(compilePolicy.mock.calls[0][0].policy_id).not.toBe('compiled-hash');
    await act(async () => button('Run Proofs').click());
    expect(button('Deploy').disabled).toBe(true);
    await act(async () => button('Build').click());
    expect(buildPolicy).toHaveBeenCalledWith({
      policy_hash: 'compiled-hash', action_dsl: actionDsl, proof_hash: 'proof-hash',
    });
    expect(button('Deploy').disabled).toBe(false);
    await act(async () => button('Deploy').click());
    expect(deployPolicy).toHaveBeenCalledWith({
      policy_hash: 'compiled-hash', automata_hash: 'automata-hash', epoch: 1,
    });
  } finally {
    await act(async () => root.unmount());
    client.clear();
    globalThis.IS_REACT_ACT_ENVIRONMENT = previous;
  }
});
