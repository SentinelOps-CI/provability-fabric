# SPDX-License-Identifier: Apache-2.0
import importlib.util
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("check_wiring", ROOT / "scripts/check_wiring.py")
assert spec is not None and spec.loader is not None
wiring = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wiring)


class BrokerWiringTests(unittest.TestCase):
    def setUp(self):
        self.compose = (ROOT / "docker-compose.yml").read_text()
        self.main = (ROOT / "runtime/tool-broker/src/main.rs").read_text()
        self.image = (ROOT / "runtime/tool-broker/Dockerfile").read_text()

    def test_tracked_contract(self):
        self.assertEqual(wiring.broker_wiring_errors(self.compose, self.main, self.image), [])

    def test_refuses_unprovisioned_compose_service(self):
        for service in ("tool-broker", "'tool-broker'", '"tool-broker"'):
            with self.subTest(service=service):
                self.assertTrue(wiring.broker_wiring_errors(
                    self.compose + f"\n  {service}:\n    profiles: [full]\n",
                    self.main, self.image,
                ))

    def test_refuses_obsolete_http_authority(self):
        for compose, main, image in (
            (self.compose + "\n    - KERNEL_URL=http://runtime-sidecar:8006\n", self.main, self.image),
            (self.compose, self.main + '\nlet _ = client.post("http://localhost");', self.image),
            (self.compose, self.main, self.image + "\nENV KERNEL_URL=http://localhost:8006"),
        ):
            self.assertTrue(wiring.broker_wiring_errors(compose, main, image))

    def test_requires_explicit_plan_and_store(self):
        for name in ("PF_BROKER_PLAN_FILE", "PF_BROKER_RESERVATION_DIR", "PF_BROKER_RESERVATION_ID"):
            with self.subTest(name=name):
                self.assertTrue(wiring.broker_wiring_errors(
                    self.compose, self.main.replace(name, "REMOVED"), self.image,
                ))


class LivenessWiringTests(unittest.TestCase):
    def setUp(self):
        self.compose = (ROOT / "docker-compose.yml").read_text()
        self.watcher = (ROOT / "runtime/sidecar-watcher/src/main.rs").read_text()

    def test_tracked_contract(self):
        self.assertEqual(wiring.liveness_wiring_errors(self.compose, self.watcher), [])

    def test_rejects_retired_sidecar_ledger_wiring(self):
        changed = self.compose.replace("\n  runtime-sidecar:\n",
                                       "\n  runtime-sidecar:\n    environment: [LEDGER_URL=http://ledger:4000]\n", 1)
        self.assertNotEqual(changed, self.compose)
        self.assertTrue(wiring.liveness_wiring_errors(changed, self.watcher))

    def test_rejects_retired_usage_publisher_symbols(self):
        for name in ("LEDGER_URL", "UsageEvent", "cpu_usage_ms", "network_bytes"):
            with self.subTest(name=name):
                self.assertTrue(wiring.liveness_wiring_errors(self.compose, self.watcher + "\n" + name))

    def test_rejects_missing_sidecar_service(self):
        changed = self.compose.replace("\n  runtime-sidecar:\n", "\n  retired-sidecar:\n", 1)
        self.assertNotEqual(changed, self.compose)
        self.assertTrue(wiring.liveness_wiring_errors(changed, self.watcher))


if __name__ == "__main__":
    unittest.main()
