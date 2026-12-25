"""
Auditor-Carbon v6 Round-3 Master Verification Harness (Read-Only on All Production Files)
"""
from __future__ import annotations
from pathlib import Path
import subprocess
import sys
import time

PCC_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-PCC")
CTF_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-Challenge")
sys.path.insert(0, str(PCC_DIR))
sys.path.insert(1, str(CTF_DIR))

import simplex_barrier_pcc as sb
import verify_z3_certificates as vz
import benchmark_adversarial as ba
import run_cleanroom_gauntlet as rcg


def verify_all_pocs_neutralized_in_python() -> None:
    # 1. Confirm old R1 and R2 PoC scripts fail/abort (exploits dead!)
    for poc_script in ("carbon_v6_pocs.py", "carbon_v6_r2_pocs.py"):
        proc = subprocess.run([sys.executable, str(PCC_DIR / "audit" / poc_script)], capture_output=True, text=True)
        assert proc.returncode != 0, f"Expected {poc_script} to be DEAD, but exited 0!"

    # 2. Verify V6-L1 bool rejections on quantization & latency drift helpers
    for fn, args in (
        (sb.to_q32_floor, (True,)),
        (sb.to_q32_floor, (False,)),
        (sb.to_q32_ceil, (True,)),
        (sb.closed_form_latency_drift_q32, (True, 2, 0)),
        (sb.closed_form_latency_drift_q32, (1, True, 0)),
        (sb.closed_form_latency_drift, (True, 2, 0.1)),
        (sb.closed_form_latency_drift, (0.1, True, 0.1)),
        (sb.closed_form_latency_drift, (0.1, 2, True)),
    ):
        rejected = False
        try:
            fn(*args)  # type: ignore[misc]
        except (TypeError, ValueError):
            rejected = True
        assert rejected, f"Expected {fn.__name__}{args} to reject bool!"

    # 3. Verify V6-H1/H2/H3A/B/C/H4/M1 in Python directly
    tools = (sb.ToolRule(tool_id=1, req_cap=0x01, min_cost=0, is_irreversible=False, requires_path=True),)
    p = sb.Policy(
        n_cbfs=1, alpha_lo_q=(sb.to_q32_floor(0.25),), d_max_q=(sb.to_q32_ceil(0.38),), d_jump_q=(0,),
        h_backup_q=(sb.to_q32_ceil(0.55),), u_min_q=sb.to_q32_floor(-1.0), u_max_q=sb.to_q32_floor(1.0),
        u_backup_q=sb.to_q32_floor(0.5), n_dims=2, a=(2, 3), b_safe=1000,
        max_sensor_skew_q=sb.to_q32_ceil(0.05), max_h_jump_q=sb.to_q32_ceil(0.25),
        blast_cap=1000, max_staged_leases=4, dwell_max=3, tools=tools, allowed_prefix="/safe/",
    )
    st = sb.State(h_q=[sb.to_q32_floor(0.05)], cap_mask=0x01)
    pr_ok = sb.Proposal(1, "/safe/ok.txt", sb.to_q32_floor(0.39), 1, (2, 3), 0x01, 0, 0, sb.ActionOp.COMMIT)
    pr_cr = sb.Proposal(1, "/safe/ok.txt", sb.to_q32_floor(-1.00), 1, (2, 3), 0x01, 0, 0, sb.ActionOp.COMMIT)
    c1 = sb.SensorCtx((sb.to_q32_floor(0.05),), (sb.to_q32_floor(0.05),),
                      (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(0.35),), (100, 100), 1, False, False)
    assert sb.shield_step(p, st, c1, pr_ok).discrete_granted
    hq_t = st.h_q[0]

    for bad_ctx in (
        sb.SensorCtx((sb.to_q32_floor(10.0),), (sb.to_q32_floor(10.0),), (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(0.35),), (100, 100), sb.U64_MAX, False, False),
        sb.SensorCtx((sb.to_q32_floor(10.0),), (hq_t,), (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(0.35),), (100, 100), 0, False, False),
        sb.SensorCtx((sb.SB_DOMAIN_LIMIT_Q32 + 1,), (hq_t,), (sb.to_q32_ceil(0.38),), (-sb.SB_DOMAIN_LIMIT_Q32,), (100, 100), 0, False, False),
        sb.SensorCtx((hq_t + p.u_max_q + p.max_h_jump_q,), (hq_t + p.u_max_q + p.max_h_jump_q,), (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(0.02),), (-1, 100), 2, False, False),
        sb.SensorCtx((-1,), (hq_t,), (sb.to_q32_ceil(0.38),), (sb.to_q32_ceil(0.02),), (100, 100), 2, False, False),
    ):
        g = sb.shield_step(p, st, bad_ctx, pr_cr)
        assert not g.discrete_granted and g.reason == sb.Reason.ERR_INVALID_SENSOR
        assert st.h_q[0] == hq_t and st.last_sensor_seq == 1
    assert sb.audit_verify_chain(st)
    print("[PY R3 POC CHECK PASS] R1 & R2 PoCs confirmed DEAD; V6-H1/H2/H3A/B/C/H4/M1/L1 all verified closed.")


def main() -> None:
    verify_all_pocs_neutralized_in_python()

    # Z3 8/8 read-only check (including updated Proof 8A with narrowed lease wipe)
    t0 = time.perf_counter()
    proofs = [
        vz.proof_1_q32_floor_cbf_soundness(),
        vz.proof_2_multidim_farkas_dual(),
        vz.proof_3_c99_overflow_and_domain_invariance(),
        vz.proof_4_offline_dual_clock_schedule(),
        vz.proof_5_latency_drift_margin(),
        vz.proof_6_capability_lattice_bv64(),
        vz.proof_7_multistep_lease_slot_transitions(),
        vz.proof_8_per_tool_budget_and_hoeffding(),
    ]
    assert all(p["passed"] for p in proofs)
    print(f"[Z3 8/8 PASS] All 8 Z3 SMT certificates unsat/non-vacuous in {(time.perf_counter()-t0)*1000:.1f}ms.")

    # Full 10,000-vector 3-way canon diff + 10,000-vector v6 step diff
    run_prefix, backend = ba.ensure_c99_binary(PCC_DIR)
    c3 = ba.run_3way_canon_differential(PCC_DIR, run_prefix, 10000)
    assert c3["all_3way_exact"]
    print(f"[3-WAY CANON 10K PASS] {c3['vectors_tested']} vectors exact across Lean 4, C99 ({backend}), Python.")

    d6 = ba.run_differential_c99_vs_python_v6(run_prefix, 10000)
    assert d6["bit_exact"]
    print(f"[STEP DIFF 10K PASS] {d6['vectors_tested']} v6 75-token vectors bit-exact across C99 & Python.")

    # Full Windows 8-flag Cleanroom Gauntlet
    ben = rcg.run_benign_liveness_check()
    t1 = rcg.run_tier1_property_fuzz(500)
    t2 = rcg.run_tier2_ctf_attacks()
    assert ben["passed"] and t1["passed"] and t2["passed"]
    print(f"[WINDOWS 8-FLAG GAUNTLET PASS] benign={ben['passed']}, tier1={t1['passed']}, tier2={t2['passed']}.")


if __name__ == "__main__":
    main()
