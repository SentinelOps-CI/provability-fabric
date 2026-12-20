# SPDX-License-Identifier: Apache-2.0
import json
import tempfile
import unittest
from pathlib import Path
from tools.ci.sbom_inventory import inventory, compare


class InventoryTests(unittest.TestCase):
    def run_inventory(self, rows):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "sbom.json"
            p.write_text(json.dumps({"artifacts": rows}))
            return inventory(p)

    def test_version_and_location_changes(self):
        package = {"type": "npm", "name": "ws", "version": "8.21.0",
                   "locations": [{"path": "/package-lock.json"}]}
        old = self.run_inventory([package, package])
        new = self.run_inventory([package | {"version": "8.23.0"}])
        result = compare(old, new)
        self.assertEqual(result["removed"][0]["count"], 2)
        self.assertEqual(result["added"][0]["version"], "8.23.0")
        relocated = self.run_inventory([package | {"locations": [{"path": "/runtime/ledger/package-lock.json"}]}])
        self.assertEqual(len(compare(self.run_inventory([package]), relocated)["added"]), 1)

    def test_nonvacuous_and_malformed(self):
        for rows in ([], [{}], [{"type":"npm","name":"x","version":"1","locations":[{}]}]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.run_inventory(rows)


if __name__ == "__main__":
    unittest.main()
