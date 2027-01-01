// SPDX-License-Identifier: Apache-2.0
import { defineConfig, loadEnv } from 'vite';

export default defineConfig(({ mode }) => {
  const { REACT_APP_API_BASE_URL } = loadEnv(mode, process.cwd(), 'REACT_APP_API_BASE_URL');
  return {
    // Preserve the existing public setting without exposing other REACT_APP_* values.
    define: {
      'import.meta.env.REACT_APP_API_BASE_URL': JSON.stringify(REACT_APP_API_BASE_URL ?? ''),
    },
    build: { outDir: 'build', target: 'es2020' },
    server: {
      port: 3000,
      strictPort: true,
      proxy: { '/api/': 'http://localhost:8000' },
    },
    test: { environment: 'jsdom', mockReset: true },
  };
});
