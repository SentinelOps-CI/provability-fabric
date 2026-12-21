// SPDX-License-Identifier: Apache-2.0
import { defineConfig, loadEnv } from 'vite';

// Only the explicit public API origin is exposed to the browser. Preserve
// the legacy CRA variable for existing build configurations.
export default defineConfig(({ mode }) => {
  const env = loadEnv(mode, process.cwd(), '');
  const apiBase = env.VITE_API_BASE_URL ?? env.REACT_APP_API_BASE_URL ?? '';
  return {
    define: {
      'import.meta.env.PF_API_BASE_URL': JSON.stringify(apiBase),
    },
    build: { outDir: 'build' },
    server: {
      proxy: { '/api': { target: 'http://127.0.0.1:8000' } },
    },
  };
});
