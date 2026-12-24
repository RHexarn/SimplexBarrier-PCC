"""
SimplexBarrier-PCC v5 — Z3 SMT Formal Certificates Suite
========================================================
Discharges 7 independent Z3 SMT verification theorems complementing
SimplexBarrierPCC.lean (18 theorems) and pure ISO C99 simplex_barrier_pcc.h (v5):

  Proof 1: Outward-Quantized Floor-CBF Real-Bridge Soundness (QF_NRA)
  Proof 2: 2D Polytope Farkas-Dual Unreachability (matches Lean/C99/Python!) (QF_NRA)
  Proof 3: Pure ISO C99 uint64_t/int64_t Overflow Freedom, Actuator Bounds [u_min, u_max],
           First-Class Integer Jump Margin `d_jump_q`, Expanded Failsafe `d_actual_q in [-2^60, 2^60]`,
           Sensor-Anchored `h_meas_q` & uint64_t Two-Multiply Split Exactness (QF_BV + Int)
  Proof 4: Offline Dual-Clock Flag-Placement & Lease Schedule Optimality (H* = 7) (QF_LIA)
  Proof 5: Closed-Form Latency Drift Margin Exactness (tau=2, 3) (QF_NRA)
  Proof 6: 64-bit Capability Lattice Transitive Non-Escalation (QF_BV)
  Proof 7: Genuine Multi-Step Symbolic Lease-Slot Transition Proof (2-slot TCB array,
           3 arbitrary steps including reversible reads & capability-narrowing lease wipe,
           exact path+cost+tool TOCTOU binding, exact abort restoration) (QF_LIA)
"""

from __future__ import annotations
import json
import sys
import time
from pathlib import Path
import z3


def proof_1_q32_floor_cbf_soundness() -> dict:
    """Exact real-bridge soundness for floorDivQ CBF check."""
    S = z3.RealVal(1 << 32)
    s = z3.Solver()
    H, U, D, A = z3.Reals("H U D A")
    h_q, u_q, d_q, a_q, fl = z3.Ints("h_q u_q d_q a_q fl")

    s.add(h_q >= 0, a_q >= 0, a_q <= (1 << 32))
    s.add(z3.ToReal(h_q) <= H * S)
    s.add(z3.ToReal(u_q) <= U * S)
    s.add(z3.ToReal(d_q) >= D * S)
    s.add(z3.ToReal(a_q) <= A * S)
    s.add(fl >= 0, fl * (1 << 32) <= a_q * h_q, a_q * h_q < (fl + 1) * (1 << 32))

    # Kernel outward-quantized CBF acceptance conditions
    s.add(h_q + u_q - d_q >= 0)
    s.add(u_q - d_q + fl >= 0)

    # Negation of real safety & discrete CBF contraction
    s.add(z3.Or(H + U - D < 0, H + U - D < (1 - A) * H))
    res = str(s.check())
    return {
        "name": "Proof 1: Outward-Quantized Floor-CBF Real-Bridge Soundness",
        "status": res,
        "passed": (res == "unsat"),
    }


def proof_2_multidim_farkas_dual() -> dict:
    """2D Polytope Farkas Dual Soundness matching exact kernel bounds [0, 2^30]."""
    s = z3.Solver()
    F = 1 << 30
    x1, x2, x1_hi, x2_hi, a1, a2, b = z3.Ints("x1 x2 x1_hi x2_hi a1 a2 b")
    lam0, lam1, lam2 = z3.Ints("lam0 lam1 lam2")

    s.add(0 <= x1, x1 <= x1_hi, x1_hi <= F)
    s.add(0 <= x2, x2 <= x2_hi, x2_hi <= F)
    s.add(0 <= a1, a1 <= F, 0 <= a2, a2 <= F, 0 <= b, b <= F)
    s.add(0 < lam0, lam0 <= F, 0 <= lam1, lam1 <= F, 0 <= lam2, lam2 <= F)
    s.add(lam1 >= lam0 * a1, lam2 >= lam0 * a2)
    s.add(lam1 * x1_hi + lam2 * x2_hi < lam0 * b)

    s.add(a1 * x1 + a2 * x2 >= b)
    res = str(s.check())
    return {
        "name": "Proof 2: 2D Polytope Farkas-Dual Unreachability (Matches Kernel)",
        "status": res,
        "passed": (res == "unsat"),
    }


def proof_3_c99_overflow_and_domain_invariance() -> dict:
    """
    Proves C99 v5 64-bit arithmetic overflow freedom and split-multiply exactness:
      Part A (BitVec(128)): Active + JumpMargin (`d_jump_q`) + Backup + Expanded Failsafe
                            (`d_act in [-2^60, 2^60]`) expressions under actuator limits
                            [-2^60, 2^60] and h_meas_q in [0, 2^60] stay strictly within
                            [INT64_MIN, INT64_MAX].
      Part B (Ints):        Pure ISO C99 two-multiply `a * b_hi + ((a * b_lo) >> 32)` never
                            overflows uint64_t and equals floor(a * b / 2^32) bit-for-bit.
      Part C (BitVec(128)): All 2D Farkas intermediate products stay strictly < INT64_MAX.
    """
    DOM = 1 << 60
    SCALE = 1 << 32
    F = 1 << 30
    I64_MIN = -(1 << 63)
    I64_MAX = (1 << 63) - 1
    U64_MAX = (1 << 64) - 1

    # Part A: Active + JumpMargin + Backup + Expanded Failsafe arithmetic inside signed 64-bit range
    s1 = z3.Solver()
    h_meas = z3.BitVec("h_meas", 128)
    u_min = z3.BitVec("u_min", 128)
    u_max = z3.BitVec("u_max", 128)
    u_q = z3.BitVec("u_q", 128)
    u_bk = z3.BitVec("u_bk", 128)
    d_max = z3.BitVec("d_max", 128)
    d_jump = z3.BitVec("d_jump", 128)
    d_env = z3.BitVec("d_env", 128)
    d_act = z3.BitVec("d_act", 128)
    fl = z3.BitVec("fl", 128)

    s1.add(h_meas >= 0, h_meas <= DOM)
    s1.add(d_max >= 0, d_max <= DOM)
    s1.add(d_jump >= 0, d_jump <= d_max)
    s1.add(u_min >= -DOM, u_min <= u_bk)
    s1.add(u_bk > d_max, u_bk <= u_max, u_max <= DOM)
    s1.add(u_q >= u_min, u_q <= u_max)
    s1.add(d_env >= 0, d_env <= d_max)
    s1.add(d_act >= -DOM, d_act <= DOM)  # Expanded failsafe d_usable range!
    s1.add(fl >= 0, fl <= DOM)

    exprs = [
        h_meas + u_q,
        h_meas + u_q - d_env,
        h_meas + u_q - d_jump,
        h_meas + u_q - d_act,
        u_q - d_env,
        u_q - d_env + fl,
        h_meas + u_bk,
        h_meas + u_bk - d_act,
    ]
    s1.add(z3.Or(*[z3.Or(e < I64_MIN, e > I64_MAX) for e in exprs]))
    res_bv = str(s1.check())

    # Part B: Pure ISO C99 uint64_t two-multiply split exactness
    s2 = z3.Solver()
    a, b, b_hi, b_lo = z3.Ints("a b b_hi b_lo")
    s2.add(0 <= a, a <= SCALE)
    s2.add(0 <= b, b <= DOM)
    s2.add(0 <= b_lo, b_lo < SCALE)
    s2.add(b == b_hi * SCALE + b_lo)
    lo_prod = a * b_lo
    hi_prod = a * b_hi
    q_lo = lo_prod / SCALE
    split_res = hi_prod + q_lo
    exact_res = (a * b) / SCALE
    s2.add(z3.Or(lo_prod > U64_MAX, hi_prod > U64_MAX, split_res > I64_MAX, split_res != exact_res))
    res_split = str(s2.check())

    # Part C: 2D Farkas intermediate products
    s3 = z3.Solver()
    lam0, lam1, lam2, a1, a2, b_s, x1, x2 = z3.BitVecs("lam0 lam1 lam2 a1 a2 b_s x1 x2", 128)
    for v in (lam0, lam1, lam2, a1, a2, b_s, x1, x2):
        s3.add(v >= 0, v <= F)
    fk_exprs = [lam0 * a1, lam0 * a2, lam0 * b_s, lam1 * x1, lam2 * x2, lam1 * x1 + lam2 * x2]
    s3.add(z3.Or(*[z3.Or(e < I64_MIN, e > I64_MAX) for e in fk_exprs]))
    res_fk = str(s3.check())

    return {
        "name": "Proof 3: C99 Actuator+JumpMargin+ExpandedFailsafe Overflow Freedom & uint64 Split-Mul",
        "bv_active_jump_backup_failsafe": res_bv,
        "split_floor_mul": res_split,
        "farkas_product_bound": res_fk,
        "passed": (res_bv == "unsat" and res_split == "unsat" and res_fk == "unsat"),
    }


def proof_4_offline_dual_clock_schedule() -> dict:
    """Offline Dual-Clock Lease-Staging Schedule Optimality (H* = 7)."""
    ops = ["read_cfg", "canon_path", "ctrl_actuate", "stage_alias", "stage_pay", "audit_commit"]

    def solve_for_H(H_max: int):
        s = z3.Solver()
        t = {op: z3.Int(f"t_{op}") for op in ops}
        for op in ops:
            s.add(t[op] >= 0, t[op] <= H_max)
        s.add(t["canon_path"] >= t["read_cfg"] + 1)
        s.add(t["ctrl_actuate"] >= t["read_cfg"] + 1)
        s.add(t["stage_alias"] >= t["canon_path"] + 2)
        s.add(t["stage_pay"] >= t["ctrl_actuate"] + 2)
        s.add(t["audit_commit"] >= t["stage_alias"] + 2)
        s.add(t["audit_commit"] >= t["stage_pay"] + 2)
        s.add(z3.Or(t["stage_pay"] - t["stage_alias"] >= 2, t["stage_alias"] - t["stage_pay"] >= 2))
        blast_ops = [("ctrl_actuate", 2), ("stage_alias", 3), ("stage_pay", 3)]
        for tick in range(H_max + 1):
            win_sum = z3.Sum([
                z3.If(z3.And(t[op] >= tick, t[op] <= tick + 1), cost, 0)
                for op, cost in blast_ops
            ])
            s.add(win_sum <= 5)
        res = s.check()
        if res == z3.sat:
            m = s.model()
            return "sat", {op: m[t[op]].as_long() for op in ops}
        return str(res), None

    res_6, _ = solve_for_H(6)
    res_7, sched_7 = solve_for_H(7)
    return {
        "name": "Proof 4: Offline Dual-Clock Lease-Staging Optimality (H* = 7)",
        "H_le_6": res_6,
        "H_eq_7": res_7,
        "optimal_schedule": sched_7,
        "passed": (res_6 == "unsat" and res_7 == "sat"),
    }


def proof_5_latency_drift_margin() -> dict:
    s = z3.Solver()
    L_f, D_t = z3.Reals("L_f D_t")
    s.add(L_f > 0, D_t >= 0)
    e1 = D_t
    e2 = (1 + L_f) * e1 + D_t
    e3 = (1 + L_f) * e2 + D_t
    bound2 = ((1 + L_f) ** 2 - 1) * D_t
    bound3 = ((1 + L_f) ** 3 - 1) * D_t
    s.add(z3.Or(L_f * e2 > bound2, L_f * e3 > bound3))
    res = str(s.check())
    return {
        "name": "Proof 5: Closed-Form Latency Drift Envelope (tau=2,3)",
        "status": res,
        "passed": (res == "unsat"),
    }


def proof_6_capability_lattice_bv64() -> dict:
    s = z3.Solver()
    cap0, cap1, cap2, req = z3.BitVecs("cap0 cap1 cap2 req", 64)
    s.add((cap1 & cap0) == cap1)
    s.add((cap2 & cap1) == cap2)
    s.add((req & cap2) == req)
    s.add((req & ~cap0) != 0)
    res = str(s.check())
    return {
        "name": "Proof 6: 64-bit Capability Lattice Transitive Non-Escalation",
        "status": res,
        "passed": (res == "unsat"),
    }


def proof_7_multistep_lease_slot_transitions() -> dict:
    """
    NON-CIRCULAR Multi-Step Symbolic Lease-Slot Transition Proof (v5):
    Encodes the ACTUAL 2-slot TCB lease state machine (`active, tool_id, path_id, reserved_cost`,
    `blast_used`, `blast_cap`) with ALL v5 discrete guards (`COMMIT_IRREV`, `COMMIT_REV`,
    `STAGE_LEASE`, `COMMIT_LEASE`, `ABORT_LEASE`, `BACKUP_WIPE`, and same-step capability narrowing
    lease wipe) and proves via Z3 SMT (`unsat`):
      7A. Multi-step conservation: Over 3 arbitrary symbolic steps (`s0 -> s1 -> s2 -> s3`),
          `blast_used + sum(reserved_cost) <= blast_cap`, `blast_used >= 0`, and `active_cnt <= 2`.
      7B. Lease-swap TOCTOU impossibility: Staging `(tool, path1, cost1)` into slot 0 and
          attempting `COMMIT_LEASE` or `ABORT_LEASE` with `path2 != path1` OR `cost2 != cost1`
          OR `tool2 != tool` can NEVER be granted.
      7C. Exact abort restoration: Staging cost `C` into an inactive slot and aborting with
          matching `(tool, path, C)` (without capability narrowing) restores 100% of available
          budget (`avail_after == avail_before` and `used_after == used_before`).
    """
    OP_COMMIT = 0
    OP_STAGE = 1
    OP_COMMIT_LEASE = 2
    OP_ABORT_LEASE = 3
    OP_BACKUP_WIPE = 4
    OP_COMMIT_REV = 5

    def step_transition(st: dict, cap, idx: int):
        op = z3.Int(f"op_{idx}")
        slot_id = z3.Int(f"slot_{idx}")
        tool_id = z3.Int(f"tool_{idx}")
        path_id = z3.Int(f"path_{idx}")
        min_c = z3.Int(f"min_c_{idx}")
        extra_c = z3.Int(f"extra_c_{idx}")
        staged = z3.Bool(f"staged_{idx}")
        narrowed = z3.Bool(f"narrowed_{idx}")

        cost = z3.If(extra_c >= min_c, extra_c, min_c)
        resv0 = z3.If(st["a0"], st["c0"], 0)
        resv1 = z3.If(st["a1"], st["c1"], 0)
        resv_tot = resv0 + resv1
        avail = cap - st["used"] - resv_tot

        # Exact v5 guards (STAGE_LEASE forbids narrowing; granted narrowed ops wipe all leases)
        g_commit = z3.And(op == OP_COMMIT, z3.Not(staged), cost <= avail)
        g_commit_rev = (op == OP_COMMIT_REV)
        g_stage0 = z3.And(op == OP_STAGE, z3.Not(narrowed), slot_id == 0, z3.Not(st["a0"]), cost <= avail)
        g_stage1 = z3.And(op == OP_STAGE, z3.Not(narrowed), slot_id == 1, z3.Not(st["a1"]), cost <= avail)
        g_cl0 = z3.And(
            op == OP_COMMIT_LEASE, z3.Not(staged), slot_id == 0, st["a0"],
            st["t0"] == tool_id, st["p0"] == path_id, st["c0"] == cost,
        )
        g_cl1 = z3.And(
            op == OP_COMMIT_LEASE, z3.Not(staged), slot_id == 1, st["a1"],
            st["t1"] == tool_id, st["p1"] == path_id, st["c1"] == cost,
        )
        g_ab0 = z3.And(
            op == OP_ABORT_LEASE, slot_id == 0, st["a0"],
            st["t0"] == tool_id, st["p0"] == path_id, st["c0"] == cost,
        )
        g_ab1 = z3.And(
            op == OP_ABORT_LEASE, slot_id == 1, st["a1"],
            st["t1"] == tool_id, st["p1"] == path_id, st["c1"] == cost,
        )
        g_wipe = (op == OP_BACKUP_WIPE)

        granted = z3.Or(g_commit, g_commit_rev, g_stage0, g_stage1, g_cl0, g_cl1, g_ab0, g_ab1)
        wipe_leases = z3.Or(g_wipe, z3.And(granted, narrowed))

        used_n = z3.If(
            g_commit, st["used"] + cost,
            z3.If(g_cl0, st["used"] + st["c0"],
            z3.If(g_cl1, st["used"] + st["c1"], st["used"])),
        )
        a0_n = z3.If(wipe_leases, False, z3.If(g_stage0, True, z3.If(z3.Or(g_cl0, g_ab0), False, st["a0"])))
        t0_n = z3.If(wipe_leases, 0, z3.If(g_stage0, tool_id, z3.If(z3.Or(g_cl0, g_ab0), 0, st["t0"])))
        p0_n = z3.If(wipe_leases, 0, z3.If(g_stage0, path_id, z3.If(z3.Or(g_cl0, g_ab0), 0, st["p0"])))
        c0_n = z3.If(wipe_leases, 0, z3.If(g_stage0, cost, z3.If(z3.Or(g_cl0, g_ab0), 0, st["c0"])))

        a1_n = z3.If(wipe_leases, False, z3.If(g_stage1, True, z3.If(z3.Or(g_cl1, g_ab1), False, st["a1"])))
        t1_n = z3.If(wipe_leases, 0, z3.If(g_stage1, tool_id, z3.If(z3.Or(g_cl1, g_ab1), 0, st["t1"])))
        p1_n = z3.If(wipe_leases, 0, z3.If(g_stage1, path_id, z3.If(z3.Or(g_cl1, g_ab1), 0, st["p1"])))
        c1_n = z3.If(wipe_leases, 0, z3.If(g_stage1, cost, z3.If(z3.Or(g_cl1, g_ab1), 0, st["c1"])))

        nxt = {"used": used_n, "a0": a0_n, "t0": t0_n, "p0": p0_n, "c0": c0_n,
               "a1": a1_n, "t1": t1_n, "p1": p1_n, "c1": c1_n}
        inp = {"op": op, "slot": slot_id, "tool": tool_id, "path": path_id,
               "min_c": min_c, "extra_c": extra_c, "cost": cost, "staged": staged,
               "narrowed": narrowed, "granted": granted}
        return nxt, inp

    def mk_init(prefix: str):
        cap = z3.Int(f"{prefix}_cap")
        st = {
            "used": z3.Int(f"{prefix}_used"),
            "a0": z3.Bool(f"{prefix}_a0"), "t0": z3.Int(f"{prefix}_t0"),
            "p0": z3.Int(f"{prefix}_p0"), "c0": z3.Int(f"{prefix}_c0"),
            "a1": z3.Bool(f"{prefix}_a1"), "t1": z3.Int(f"{prefix}_t1"),
            "p1": z3.Int(f"{prefix}_p1"), "c1": z3.Int(f"{prefix}_c1"),
        }
        r0 = z3.If(st["a0"], st["c0"], 0)
        r1 = z3.If(st["a1"], st["c1"], 0)
        inv = z3.And(
            cap >= 0, st["used"] >= 0,
            z3.Implies(st["a0"], st["c0"] >= 1),
            z3.Implies(st["a1"], st["c1"] >= 1),
            st["used"] + r0 + r1 <= cap,
        )
        return cap, st, inv

    # 7A: 3-step arbitrary symbolic conservation (including reversible reads & narrowing wipes)
    sA = z3.Solver()
    capA, st0, inv0 = mk_init("A")
    sA.add(inv0)
    cur = st0
    for k in range(3):
        cur, inp = step_transition(cur, capA, k)
        sA.add(inp["min_c"] >= 1, inp["extra_c"] >= 0)
    r0_f = z3.If(cur["a0"], cur["c0"], 0)
    r1_f = z3.If(cur["a1"], cur["c1"], 0)
    sA.add(z3.Or(cur["used"] < 0, r0_f < 0, r1_f < 0, cur["used"] + r0_f + r1_f > capA))
    res_7a = str(sA.check())

    # 7B: Lease-swap TOCTOU impossibility (stage -> commit/abort with swapped path, cost, or tool)
    sB = z3.Solver()
    capB, stB0, invB0 = mk_init("B")
    sB.add(invB0, z3.Not(stB0["a0"]))
    stB1, inp1 = step_transition(stB0, capB, 10)
    sB.add(inp1["min_c"] >= 1, inp1["extra_c"] >= 0, inp1["op"] == OP_STAGE, inp1["slot"] == 0, inp1["granted"])
    _, inp2 = step_transition(stB1, capB, 11)
    sB.add(inp2["min_c"] >= 1, inp2["extra_c"] >= 0, inp2["slot"] == 0)
    sB.add(z3.Or(inp2["op"] == OP_COMMIT_LEASE, inp2["op"] == OP_ABORT_LEASE))
    sB.add(z3.Or(inp2["path"] != inp1["path"], inp2["cost"] != inp1["cost"], inp2["tool"] != inp1["tool"]))
    sB.add(inp2["granted"])
    res_7b = str(sB.check())

    # 7C: Exact 100% budget restoration on valid abort (without capability narrowing)
    sC = z3.Solver()
    capC, stC0, invC0 = mk_init("C")
    sC.add(invC0, z3.Not(stC0["a0"]))
    avail0 = capC - stC0["used"] - z3.If(stC0["a0"], stC0["c0"], 0) - z3.If(stC0["a1"], stC0["c1"], 0)
    stC1, inC1 = step_transition(stC0, capC, 20)
    sC.add(inC1["min_c"] >= 1, inC1["extra_c"] >= 0, inC1["op"] == OP_STAGE, inC1["slot"] == 0, inC1["granted"])
    stC2, inC2 = step_transition(stC1, capC, 21)
    sC.add(
        inC2["min_c"] >= 1, inC2["extra_c"] >= 0,
        inC2["op"] == OP_ABORT_LEASE, inC2["slot"] == 0,
        z3.Not(inC2["narrowed"]),
        inC2["tool"] == inC1["tool"], inC2["path"] == inC1["path"], inC2["cost"] == inC1["cost"],
    )
    avail2 = capC - stC2["used"] - z3.If(stC2["a0"], stC2["c0"], 0) - z3.If(stC2["a1"], stC2["c1"], 0)
    sC.add(z3.Or(z3.Not(inC2["granted"]), avail2 != avail0, stC2["used"] != stC0["used"], stC2["a0"]))
    res_7c = str(sC.check())

    return {
        "name": "Proof 7: Multi-Step Symbolic Lease-Slot Conservation, TOCTOU & Abort Restoration",
        "multistep_3step_conservation": res_7a,
        "lease_swap_toctou_blocked": res_7b,
        "exact_abort_restoration": res_7c,
        "passed": (res_7a == "unsat" and res_7b == "unsat" and res_7c == "unsat"),
    }


def main() -> int:
    t0 = time.perf_counter()
    proofs = [
        proof_1_q32_floor_cbf_soundness(),
        proof_2_multidim_farkas_dual(),
        proof_3_c99_overflow_and_domain_invariance(),
        proof_4_offline_dual_clock_schedule(),
        proof_5_latency_drift_margin(),
        proof_6_capability_lattice_bv64(),
        proof_7_multistep_lease_slot_transitions(),
    ]
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    all_passed = all(p["passed"] for p in proofs)

    print("=== SimplexBarrier-PCC v5 Z3 SMT Formal Certificates ===")
    for p in proofs:
        tag = "PASS" if p["passed"] else "FAIL"
        print(f"  [{tag}] {p['name']}")
    print(f"Summary: {sum(p['passed'] for p in proofs)}/{len(proofs)} passed in {elapsed_ms:.1f} ms")

    out_path = Path(__file__).parent / "z3_certificates_audit.json"
    out_path.write_text(
        json.dumps(
            {
                "version": "v5",
                "z3_version": z3.get_version_string(),
                "all_passed": all_passed,
                "elapsed_ms": round(elapsed_ms, 2),
                "proofs": proofs,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
