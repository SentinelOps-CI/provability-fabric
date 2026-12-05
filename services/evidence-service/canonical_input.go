// SPDX-License-Identifier: Apache-2.0

package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"strconv"
	"strings"
	"unicode/utf8"
)

const maxEvidenceJSONBytes = 4 << 20
const maxEvidenceJSONDepth = 64

// Preserve the existing Go float64 canonical wire representation only for
// decimal values that round-trip numerically unchanged. This rejects numeric
// aliases without silently changing existing representable signature bytes.
func canonicalEvidenceNumber(n json.Number) ([]byte, error) {
	raw := n.String()
	if len(raw) > 128 {
		return nil, fmt.Errorf("certificate number exceeds supported length")
	}
	if index := strings.IndexAny(raw, "eE"); index >= 0 {
		exponent, err := strconv.Atoi(raw[index+1:])
		if err != nil || exponent < -400 || exponent > 400 {
			return nil, fmt.Errorf("certificate number exponent outside supported range")
		}
	}
	value, err := n.Float64()
	if err != nil {
		return nil, fmt.Errorf("certificate number outside supported range")
	}
	encoded, err := json.Marshal(value)
	if err != nil {
		return nil, err
	}
	original, ok := new(big.Rat).SetString(raw)
	roundTrip, valid := new(big.Rat).SetString(string(encoded))
	if !ok || !valid || original.Cmp(roundTrip) != 0 {
		return nil, fmt.Errorf("certificate number would lose precision")
	}
	return encoded, nil
}

// Token-level parsing rejects duplicates at every depth before a map could
// collapse them. Replacement characters are refused to exclude lossy decoding
// of unpaired UTF-16 escapes. This intentionally restricts the legacy format.
func decodeEvidenceValue(raw []byte) (interface{}, error) {
	if len(raw) > maxEvidenceJSONBytes || !utf8.Valid(raw) {
		return nil, fmt.Errorf("unsupported certificate JSON encoding or size")
	}
	decoder := json.NewDecoder(bytes.NewReader(raw))
	decoder.UseNumber()
	value, err := readEvidenceToken(decoder, 0)
	if err != nil {
		return nil, err
	}
	if _, err := decoder.Token(); err != io.EOF {
		return nil, fmt.Errorf("trailing certificate JSON")
	}
	return value, nil
}

func decodeEvidenceObject(raw []byte) (map[string]interface{}, error) {
	value, err := decodeEvidenceValue(raw)
	if err != nil {
		return nil, err
	}
	obj, ok := value.(map[string]interface{})
	if !ok {
		return nil, fmt.Errorf("certificate payload must be an object")
	}
	return obj, nil
}

func readEvidenceToken(d *json.Decoder, depth int) (interface{}, error) {
	if depth > maxEvidenceJSONDepth {
		return nil, fmt.Errorf("certificate JSON nesting exceeds limit")
	}
	token, err := d.Token()
	if err != nil {
		return nil, err
	}
	switch v := token.(type) {
	case json.Delim:
		switch v {
		case '{':
			obj := make(map[string]interface{})
			for d.More() {
				keyToken, err := d.Token()
				if err != nil {
					return nil, err
				}
				key, ok := keyToken.(string)
				if !ok || strings.ContainsRune(key, utf8.RuneError) {
					return nil, fmt.Errorf("unsupported certificate key")
				}
				if _, exists := obj[key]; exists {
					return nil, fmt.Errorf("duplicate certificate key")
				}
				child, err := readEvidenceToken(d, depth+1)
				if err != nil {
					return nil, err
				}
				obj[key] = child
			}
			if end, err := d.Token(); err != nil || end != json.Delim('}') {
				return nil, fmt.Errorf("unterminated certificate object")
			}
			return obj, nil
		case '[':
			items := make([]interface{}, 0)
			for d.More() {
				child, err := readEvidenceToken(d, depth+1)
				if err != nil {
					return nil, err
				}
				items = append(items, child)
			}
			if end, err := d.Token(); err != nil || end != json.Delim(']') {
				return nil, fmt.Errorf("unterminated certificate array")
			}
			return items, nil
		default:
			return nil, fmt.Errorf("unexpected JSON delimiter")
		}
	case json.Number:
		if _, err := canonicalEvidenceNumber(v); err != nil {
			return nil, err
		}
		return v, nil
	case string:
		if strings.ContainsRune(v, utf8.RuneError) {
			return nil, fmt.Errorf("unsupported certificate string encoding")
		}
	}
	return token, nil
}

// decodeStorageCertificate checks the original input before converting to the
// typed storage representation. Exact field spelling prevents encoding/json
// from silently accepting case aliases; extension keys remain application data.
func decodeStorageCertificate(raw []byte) (CertV1, error) {
	var cert CertV1
	obj, err := decodeEvidenceObject(raw)
	if err != nil {
		return cert, err
	}
	for key, value := range obj {
		if value == nil {
			return cert, fmt.Errorf("null certificate field")
		}
		switch key {
		case "bundle_id", "policy_hash", "proof_hash", "automata_hash",
			"labeler_hash", "ni_claim", "ni_monitor", "sidecar_build",
			"attestation_ref", "timestamp", "tenant_id", "session_id",
			"permit_decision", "path_witness_ok", "label_derivation_ok",
			"epoch", "egress_profile", "sig":
			// Types are checked by decoding into CertV1 below.
		case "extensions":
			if _, ok := value.(map[string]interface{}); !ok {
				return cert, fmt.Errorf("extensions must be an object")
			}
		case "morph":
			fields, ok := value.(map[string]interface{})
			if !ok {
				return cert, fmt.Errorf("morph must be an object")
			}
			for field, child := range fields {
				switch field {
				case "env_snapshot_digest", "branch_id", "base_image", "morphvm_id":
					if _, ok := child.(string); !ok {
						return cert, fmt.Errorf("invalid morph field type")
					}
				default:
					return cert, fmt.Errorf("unknown morph field")
				}
			}
		default:
			return cert, fmt.Errorf("unknown certificate field")
		}
	}
	if err := json.Unmarshal(raw, &cert); err != nil {
		return CertV1{}, fmt.Errorf("invalid certificate field type")
	}
	return cert, nil
}

// Search and packet creation share one exact input contract. In particular,
// an omitted tenant is distinct from a malformed or null tenant filter.
const maxEvidenceSearchBytes = 64 << 10

func decodeEvidenceSearch(raw []byte) (CertSearchRequest, error) {
	var req CertSearchRequest
	if len(raw) > maxEvidenceSearchBytes {
		return req, fmt.Errorf("search request exceeds size limit")
	}
	obj, err := decodeEvidenceObject(raw)
	if err != nil {
		return req, err
	}
	for key, value := range obj {
		if value == nil {
			return req, fmt.Errorf("null search field")
		}
		switch key {
		case "tenant_id", "policy_hash", "session_id", "start_time", "end_time", "ni_monitor", "limit", "offset":
		default:
			return req, fmt.Errorf("unknown search field")
		}
	}
	if err := json.Unmarshal(raw, &req); err != nil {
		return CertSearchRequest{}, fmt.Errorf("invalid search field type")
	}
	if err := validateSearchPagination(req); err != nil {
		return CertSearchRequest{}, err
	}
	if !req.StartTime.IsZero() && !req.EndTime.IsZero() && req.StartTime.After(req.EndTime) {
		return CertSearchRequest{}, fmt.Errorf("invalid search time interval")
	}
	switch req.NIMonitor {
	case "", "inapplicable", "accept", "reject", "error":
	default:
		return CertSearchRequest{}, fmt.Errorf("invalid monitor filter")
	}
	return req, nil
}
