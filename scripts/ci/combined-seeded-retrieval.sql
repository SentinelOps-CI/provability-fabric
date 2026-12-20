-- SPDX-License-Identifier: Apache-2.0
-- Dedicated fresh CI Compose database; no destructive fallback.
\set ON_ERROR_STOP on
\getenv runtime_password PF_RETRIEVAL_RUNTIME_PASSWORD
BEGIN;
SET LOCAL search_path = pg_catalog, public;
CREATE EXTENSION vector WITH SCHEMA public;
CREATE TABLE public.documents (
    id TEXT PRIMARY KEY, tenant TEXT NOT NULL, content TEXT NOT NULL,
    labels TEXT[] NOT NULL, metadata JSONB NOT NULL, embedding public.vector(128),
    created_at BIGINT NOT NULL, updated_at BIGINT NOT NULL
);
ALTER TABLE public.documents ENABLE ROW LEVEL SECURITY;
ALTER TABLE public.documents FORCE ROW LEVEL SECURITY;
CREATE POLICY pf_tenant_allow ON public.documents AS PERMISSIVE FOR ALL TO PUBLIC
    USING (tenant = current_setting('app.current_tenant', true))
    WITH CHECK (tenant = current_setting('app.current_tenant', true));
CREATE POLICY pf_tenant_guard ON public.documents AS RESTRICTIVE FOR ALL TO PUBLIC
    USING (tenant = current_setting('app.current_tenant', true))
    WITH CHECK (tenant = current_setting('app.current_tenant', true));
CREATE ROLE pf_retrieval_runtime LOGIN NOSUPERUSER NOBYPASSRLS NOCREATEDB NOCREATEROLE
    NOREPLICATION NOINHERIT PASSWORD :'runtime_password';
GRANT USAGE ON SCHEMA public TO pf_retrieval_runtime;
GRANT SELECT ON public.documents TO pf_retrieval_runtime;
INSERT INTO public.documents
    (id, tenant, content, labels, metadata, embedding, created_at, updated_at)
SELECT id, tenant, content, labels, '{"origin":"combined-fixture"}'::jsonb,
       array_prepend(1::real,array_fill(0::real,ARRAY[127]))::public.vector, 1000,1001
FROM (VALUES
    ('a-public', 'tenant-a','a public fixture',ARRAY['public']),
    ('a-change','tenant-a','a reclassified fixture',ARRAY['public']),
    ('a-private','tenant-a','a private fixture',ARRAY['private']),
    ('a-mixed','tenant-a','a mixed fixture',ARRAY['public','secret']),
    ('a-unlabeled','tenant-a','a unlabeled fixture',ARRAY[]::text[]),
    ('b-public','tenant-b','b public fixture',ARRAY['public'])
) AS fixtures(id,tenant,content,labels);
COMMIT;
