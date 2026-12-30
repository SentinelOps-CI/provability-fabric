#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import Ajv, { type AnySchema } from 'ajv';

function loadJSON(path: string): unknown {
  try {
    return JSON.parse(readFileSync(resolve(path), 'utf8'));
  } catch (error) {
    throw new Error(`Cannot read JSON from ${path}: ${error instanceof Error ? error.message : error}`);
  }
}

// Reserve exit code 1 for invalid documents and 2 for invocation or input errors.
function main(args: string[]): number {
  const files: string[] = [];
  let schemaPath: string | undefined;
  for (let i = 0; i < args.length; i++) {
    const arg = args[i];
    if (arg === '--schema' && schemaPath === undefined && args[i + 1] && !args[i + 1].startsWith('--')) {
      schemaPath = args[++i];
    } else if (arg.startsWith('--')) {
      throw new Error('Usage: cert-validate [--schema <path>] <files...>');
    } else {
      files.push(arg);
    }
  }
  if (!files.length) throw new Error('Usage: cert-validate [--schema <path>] <files...>');

  const schema = loadJSON(schemaPath ?? 'external/CERT-V1/schema/cert-v1.schema.json');
  const ajv = new Ajv({ allErrors: true, strict: false });
  // Ajv checks the supplied schema before compiling the document validator.
  const validate = ajv.compile(schema as AnySchema);
  let invalid = 0;
  for (const file of files) {
    if (!validate(loadJSON(file))) {
      invalid++;
      console.error(`Invalid: ${file}`);
      console.error(ajv.errorsText(validate.errors, { separator: '\\n' }));
    }
  }
  if (invalid) return 1;
  console.log(JSON.stringify({ ok: true, total: files.length, invalid }));
  return 0;
}

try {
  process.exitCode = main(process.argv.slice(2));
} catch (error) {
  console.error(error instanceof Error ? error.message : String(error));
  process.exitCode = 2;
}
