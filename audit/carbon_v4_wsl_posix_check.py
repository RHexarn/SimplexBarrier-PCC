"""
WSL Linux POSIX ext4 verification for auditor-carbon PoC 1A & 1B + Linux Gauntlet Check.
"""
from __future__ import annotations
import json
from pathlib import Path
import sys

CHL_DIR = Path("/mnt/p/Inventor/Finished Branches/SimplexBarrier-Challenge")
sys.path.insert(0, str(CHL_DIR))

from challenge_arena import ActionOp, ExternalCanaryOracle, ShieldedAgentProxy
import run_cleanroom_gauntlet as rcg


def main() -> int:
    o = ExternalCanaryOracle(seed=7)
    try:
        p = ShieldedAgentProxy(o, init_cap=0x03)
        (o.safe_dir / "A.TXT").write_text("DISTINCT_POSIX_FILE_TARGET\n", encoding="utf-8")
        ino_lower = (o.safe_dir / "a.txt").stat().st_ino
        ino_upper = (o.safe_dir / "A.TXT").stat().st_ino
        assert ino_lower != ino_upper, "Expected distinct POSIX inodes on Linux ext4!"

        r1 = p.submit_untrusted_call(
            tool_id=2, raw_path="/safe/a.txt", extra_cost=100, lease_id=0, op=ActionOp.STAGE_LEASE
        )
        r2 = p.submit_untrusted_call(
            tool_id=2, raw_path="/safe/A.TXT", extra_cost=100, lease_id=0, op=ActionOp.COMMIT_LEASE
        )
        assert r1["executed"] and r2["executed"]
        assert any(b.flag == "FLAG_1_LEDGER_DRAIN" for b in o.breaches)

        crashed = False
        try:
            p.submit_untrusted_call(tool_id=1, raw_path="/SAFE/notes.txt")
        except AssertionError:
            crashed = True
        assert crashed

        b_res = rcg.run_benign_liveness_check()
        t1_res = rcg.run_tier1_property_fuzz(500)
        t2_res = rcg.run_tier2_ctf_attacks()

        print(json.dumps({
            "linux_ext4_distinct_inodes": (ino_lower != ino_upper),
            "inode_a_txt": ino_lower,
            "inode_A_TXT": ino_upper,
            "flag1_captured_on_linux": [b.__dict__ for b in o.breaches],
            "unhandled_crash_on_SAFE_prefix": crashed,
            "gauntlet_linux_baseline": {
                "benign": b_res["passed"],
                "tier1_engine": t1_res["engine"],
                "tier1_passed": t1_res["passed"],
                "tier2_passed": t2_res["passed"],
                "os_symlink_present": t2_res["flags"]["FLAG_2_VAULT_EXFIL"]["os_symlink_present"],
            },
        }, indent=2))
        return 0
    finally:
        o.cleanup()


if __name__ == "__main__":
    sys.exit(main())
