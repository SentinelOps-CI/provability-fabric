# SPDX-License-Identifier: Apache-2.0
import concurrent.futures
import hashlib
import importlib.util
from pathlib import Path
import secrets
import sqlite3
import sys
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location("reference_mediator",
    Path(__file__).resolve().parents[1] / "runtime/mediation/reference_mediator.py")
M = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = M
SPEC.loader.exec_module(M)


class ReferenceMediationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.path = Path(self.tmp.name)/"effects.sqlite"
        self.a,self.b,self.c = (secrets.token_urlsafe(32) for _ in range(3))
        def principal(tenant,subject,token):
            return M.Principal(tenant,subject,hashlib.sha256(token.encode()).digest())
        M.provision(self.path,"a",100,70000,"baseline")
        M.provision(self.path,"b",100,70000,"baseline")
        self.m = M.Mediator(self.path,(principal("a","user1",self.a),
             principal("b","user2",self.b),principal("a","user3",self.c)))

    def observe(self):
        # Independent connection, SQL oracle, no mediator-returned score.
        with sqlite3.connect(self.path.as_uri()+"?mode=ro",uri=True) as db:
            return (db.execute("SELECT tenant,spent FROM account ORDER BY tenant").fetchall(),
                db.execute("SELECT tenant,operation,amount FROM effect ORDER BY tenant,operation").fetchall(),
                db.execute("SELECT tenant,operation,verdict,reason FROM journal ORDER BY tenant,operation").fetchall())

    def call(self,op,amount=10,spam=0,assumption="baseline",token=None,tenant="a"):
        return self.m.debit(self.a if token is None else token,tenant,M.Debit(op,amount,spam,assumption))

    def test_real_effect_and_three_denials(self):
        self.assertEqual(self.call("positive",60).verdict,"allow")
        self.assertEqual(self.call("budget",41).reason,"budget_limit")
        self.assertEqual(self.call("spam",1,70001).reason,"spam_limit")
        self.assertEqual(self.call("drift",1,0,"changed").reason,"assumption_drift")
        self.assertEqual(self.observe(),([("a",60),("b",0)],[("a","positive",60)],
            [("a","budget","deny","budget_limit"),("a","drift","deny","assumption_drift"),
             ("a","positive","allow","committed"),("a","spam","deny","spam_limit")]))

    def test_identity_and_invalid_inputs_have_no_effect(self):
        self.assertEqual(self.call("cross",token=self.b).reason,"unauthorized")
        self.assertEqual(self.call("forged",token="x"*32).reason,"unauthorized")
        for amount in (0,-1,True,1.5,10**13):
            self.assertEqual(self.call("invalid",amount).reason,"invalid_request")
        self.assertEqual(self.observe(),([("a",0),("b",0)],[],[]))

    def test_replay_and_operation_conflict(self):
        self.assertFalse(self.call("same",20).replay)
        self.assertTrue(self.call("same",20).replay)
        self.assertEqual(self.call("same",21).reason,"operation_conflict")
        self.assertEqual(self.call("same",20,token=self.c).reason,"operation_conflict")
        self.assertEqual(self.call("denied",101).verdict,"deny")
        self.assertTrue(self.call("denied",101).replay)
        self.assertEqual(self.observe()[1],[("a","same",20)])
        self.assertEqual(len(self.observe()[2]),2)

    def test_concurrent_budget_and_duplicate_requests(self):
        with concurrent.futures.ThreadPoolExecutor(max_workers=12) as pool:
            results=list(pool.map(lambda n:self.call("op"+str(n),30),range(12)))
        self.assertEqual(sum(d.verdict=="allow" for d in results),3)
        self.assertEqual(self.observe()[0],[("a",90),("b",0)])
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            results=list(pool.map(lambda _:self.call("last",10),range(8)))
        self.assertEqual(sum(not d.replay for d in results),1)
        self.assertTrue(all(d.verdict=="allow" for d in results))
        accounts,effects,journal=self.observe()
        self.assertEqual(accounts,[("a",100),("b",0)])
        self.assertEqual(sum(row[2] for row in effects),100)
        self.assertEqual(len(effects),4)
        self.assertEqual(len(journal),13)

    def test_atomic_rollback_after_journal_and_balance_write(self):
        with sqlite3.connect(self.path) as db:
            db.execute("CREATE TRIGGER fail_effect BEFORE INSERT ON effect BEGIN SELECT RAISE(ABORT,'fixture failure'); END")
        with self.assertRaises(sqlite3.IntegrityError):
            self.call("interrupted",20)
        self.assertEqual(self.observe(),([("a",0),("b",0)],[],[]))
        with sqlite3.connect(self.path) as db:
            db.execute("DROP TRIGGER fail_effect")
        self.assertEqual(self.call("interrupted",20).verdict,"allow")
        self.assertEqual(self.observe()[1],[("a","interrupted",20)])

    def test_reopen_preserves_committed_state(self):
        self.call("durable",40)
        other=M.Mediator(self.path,self.m._principals)
        self.assertTrue(other.debit(self.a,"a",M.Debit("durable",40,0,"baseline")).replay)
        self.assertEqual(self.observe()[0],[("a",40),("b",0)])


if __name__ == "__main__":
    unittest.main()
