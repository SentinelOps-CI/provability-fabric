// SPDX-License-Identifier: Apache-2.0

package storage

import "testing"

func TestPartitionReceiptRoundTrip(t *testing.T) {
	store := NewPartitionedStorage()
	partition, err := store.CreatePartition("tenant-a", []string{"internal"})
	if err != nil {
		t.Fatal(err)
	}
	receipt := AccessReceipt{
		ReceiptID: "receipt-1", Tenant: partition.TenantID,
		SubjectID: "reader", IndexShard: partition.ShardID,
		QueryHash: "query-1", ResultHash: "result-1", Timestamp: 1700000000,
	}
	if err := store.SignReceipt(&receipt); err != nil {
		t.Fatal(err)
	}
	if receipt.SignAlg != "ed25519" || receipt.Sig == "" {
		t.Fatal("expected a signed Ed25519 receipt")
	}
	if err := store.VerifyReceipt(&receipt); err != nil {
		t.Fatalf("fresh receipt: %v", err)
	}
	changed := receipt
	changed.ResultHash = "result-2"
	if store.VerifyReceipt(&changed) == nil {
		t.Fatal("changed result verified")
	}
	other := receipt
	other.Tenant = "tenant-b"
	if store.SignReceipt(&other) == nil {
		t.Fatal("signed a receipt for the wrong tenant")
	}
}
