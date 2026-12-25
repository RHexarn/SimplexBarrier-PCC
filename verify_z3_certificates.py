"""
SimplexBarrier-PCC v6 — Z3 SMT Formal Certificates Suite
========================================================
Discharges 8 independent Z3 SMT verification theorems complementing SimplexBarrierPCC.lean and the
pure ISO C99 simplex_barrier_pcc.h (v6):

  Proof 1: Outward-Quantized Floor-CBF Real-Bridge Soundness (QF_NRA)
  Proof 2: General N-Dim (N <= 8) Polytope Farkas-Dual Unreachability at the 2^27 kernel bound
           (direct 2-D/4-D NIA + per-coordinate lemma + 8-D composition) (QF_NIA)
  Proof 3: Pure ISO C99 uint64_t/int64_t Overflow Freedom for 4 CBFs (actuator bounds, jump margins,
           expanded failsafe), v6 sensor upward-jump bound `h_q + u_max + max_h_jump` and dual-estimator
           skew, 8-D Farkas products + every dot-product prefix (< 2^57), and uint64 split-mul exactness
  Proof 4: Offline Dual-Clock Flag-Placement & Lease Schedule Optimality (H* = 7) (QF_LIA)
  Proof 5: Closed-Form Latency Drift Margin Exactness (tau=2, 3) (QF_NRA)
  Proof 6: 64-bit Capability Lattice Transitive Non-Escalation (QF_BV)
  Proof 7: Genuine Multi-Step Symbolic Lease-Slot Transition Proof (QF_LIA)
  Proof 8: Per-Tool + Global Budget Conservation (3 symbolic steps), Tumbling-Window Rate-Limit Bound,
           Hoeffding Bounded-Residual Certificate (lam in {0.5,1,2,4}) and exact uint64 budget-check
           equivalence (QF_NIA + QF_NRA + QF_BV)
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
    """
    General N-dim (N <= 8) Polytope Farkas-Dual Unreachability at the exact kernel bounds [0, 2^27]:
      2A (Int, direct):  N = 2 and N = 4 full certificates  =>  a.x < b for every x in [0, x_hi].
      2B (Int, lemma):   per-coordinate  lam_j >= lam0 a_j, 0 <= x_j <= xhi_j, a_j >= 0
                         =>  lam0 * (a_j x_j) <= lam_j xhi_j.
      2C (Int, compose): N = 8 with p_j := a_j x_j, q_j := lam_j xhi_j constrained ONLY by 2B's
                         conclusion lam0 p_j <= q_j, plus sum q_j < lam0 b and sum p_j >= b  ->  unsat.
    (2B + 2C together discharge N = 8, where the monolithic NIA query times out.)
    """
    F = 1 << 27

    def direct(N: int) -> str:
        s = z3.Solver()
        s.set("timeout", 120000)
        lam0, b = z3.Ints("lam0 b")
        a = [z3.Int(f"a{j}") for j in range(N)]
        x = [z3.Int(f"x{j}") for j in range(N)]
        xh = [z3.Int(f"xh{j}") for j in range(N)]
        lam = [z3.Int(f"l{j}") for j in range(N)]
        s.add(0 < lam0, lam0 <= F, 0 <= b, b <= F)
        for j in range(N):
            s.add(0 <= a[j], a[j] <= F, 0 <= x[j], x[j] <= xh[j], xh[j] <= F,
                  0 <= lam[j], lam[j] <= F, lam[j] >= lam0 * a[j])
        s.add(z3.Sum([lam[j] * xh[j] for j in range(N)]) < lam0 * b)
        s.add(z3.Sum([a[j] * x[j] for j in range(N)]) >= b)
        return str(s.check())

    res_2d = direct(2)
    res_4d = direct(4)

    s_l = z3.Solver()
    lam0, a, x, xh, lam = z3.Ints("lam0 a x xh lam")
    s_l.add(0 < lam0, lam0 <= F, 0 <= a, a <= F, 0 <= x, x <= xh, xh <= F, 0 <= lam, lam <= F, lam >= lam0 * a)
    s_l.add(lam0 * (a * x) > lam * xh)
    res_lemma = str(s_l.check())

    s_c = z3.Solver()
    N = 8
    lam0, b = z3.Ints("lam0 b")
    p = [z3.Int(f"p{j}") for j in range(N)]
    q = [z3.Int(f"q{j}") for j in range(N)]
    s_c.add(0 < lam0, 0 <= b)
    for j in range(N):
        s_c.add(lam0 * p[j] <= q[j])
    s_c.add(z3.Sum(q) < lam0 * b, z3.Sum(p) >= b)
    res_comp = str(s_c.check())

    return {
        "name": "Proof 2: General N-Dim (N<=8) Polytope Farkas-Dual Unreachability at 2^27 Bounds",
        "direct_2d": res_2d,
        "direct_4d": res_4d,
        "per_coordinate_lemma": res_lemma,
        "compose_8d": res_comp,
        "passed": all(r == "unsat" for r in (res_2d, res_4d, res_lemma, res_comp)),
    }


def proof_3_c99_overflow_and_domain_invariance() -> dict:
    """
    Proves C99 v6 64-bit arithmetic overflow freedom and split-multiply exactness:
      Part A (BitVec(128)): For ALL 4 barriers: Active + JumpMargin (`d_jump_q[k]`) + Backup +
                            Expanded Failsafe (`d_act in [-2^60, 2^60]`) expressions, the v6 sensor
                            upward-jump bound `h_q[k] + u_max + max_h_jump` and dual-estimator skew
                            `h_meas[k] - h_alt[k]` stay strictly within [INT64_MIN, INT64_MAX].
      Part B (Ints):        Pure ISO C99 two-multiply `a * b_hi + ((a * b_lo) >> 32)` never
                            overflows uint64_t and equals floor(a * b / 2^32) bit-for-bit.
      Part C (BitVec(128)): All 8-D Farkas products `lam0*a_j`, `lam_j*x_j`, `lam0*b` and EVERY prefix
                            of the incremental 8-way dot-product accumulator stay < INT64_MAX (2^57 max).
    """
    DOM = 1 << 60
    SCALE = 1 << 32
    F = 1 << 27
    I64_MIN = -(1 << 63)
    I64_MAX = (1 << 63) - 1
    U64_MAX = (1 << 64) - 1

    s1 = z3.Solver()
    u_min, u_max, u_q, u_bk, max_jump, max_skew = z3.BitVecs("u_min u_max u_q u_bk max_jump max_skew", 128)
    s1.add(u_min >= -DOM, u_min <= u_bk, u_bk <= u_max, u_max <= DOM)
    s1.add(u_q >= u_min, u_q <= u_max)
    s1.add(max_jump >= 0, max_jump <= DOM, max_skew >= 0, max_skew <= DOM)
    exprs = []
    for k in range(4):
        h_meas, h_alt, h_q, d_max, d_jump, d_env, d_act, fl = z3.BitVecs(
            f"h_meas{k} h_alt{k} h_q{k} d_max{k} d_jump{k} d_env{k} d_act{k} fl{k}", 128)
        s1.add(h_meas >= 0, h_meas <= DOM, h_alt >= 0, h_alt <= DOM, h_q >= 0, h_q <= DOM)
        s1.add(d_max >= 0, d_max <= DOM, u_bk > d_max, d_jump >= 0, d_jump <= d_max)
        s1.add(d_env >= 0, d_env <= d_max, d_act >= -DOM, d_act <= DOM, fl >= 0, fl <= DOM)
        exprs += [
            h_meas + u_q, h_meas + u_q - d_env, h_meas + u_q - d_jump, h_meas + u_q - d_act,
            u_q - d_env, u_q - d_env + fl, h_meas + u_bk, h_meas + u_bk - d_act,
            h_q + u_bk, h_q + u_bk - d_act,                     # failsafe stale-anchor branch
            h_meas - h_alt, h_alt - h_meas,                     # dual-estimator skew
            h_q + u_max, h_q + u_max + max_jump,                # upward perception-jump bound
        ]
    s1.add(z3.Or(*[z3.Or(e < I64_MIN, e > I64_MAX) for e in exprs]))
    res_bv = str(s1.check())

    s2 = z3.Solver()
    a, b, b_hi, b_lo = z3.Ints("a b b_hi b_lo")
    s2.add(0 <= a, a <= SCALE)
    s2.add(0 <= b, b <= DOM)
    s2.add(0 <= b_lo, b_lo < SCALE)
    s2.add(b == b_hi * SCALE + b_lo)
    lo_prod = a * b_lo
    hi_prod = a * b_hi
    split_res = hi_prod + lo_prod / SCALE
    exact_res = (a * b) / SCALE
    s2.add(z3.Or(lo_prod > U64_MAX, hi_prod > U64_MAX, split_res > I64_MAX, split_res != exact_res))
    res_split = str(s2.check())

    s3 = z3.Solver()
    lam0, b_s = z3.BitVecs("lam0 b_s", 128)
    lam = [z3.BitVec(f"lam{j}", 128) for j in range(8)]
    av = [z3.BitVec(f"a{j}", 128) for j in range(8)]
    xv = [z3.BitVec(f"x{j}", 128) for j in range(8)]
    for v in [lam0, b_s] + lam + av + xv:
        s3.add(v >= 0, v <= F)
    fk_exprs = [lam0 * b_s]
    acc = z3.BitVecVal(0, 128)
    for j in range(8):
        fk_exprs += [lam0 * av[j], lam[j] * xv[j]]
        acc = acc + lam[j] * xv[j]
        fk_exprs.append(acc)
    s3.add(z3.Or(*[z3.Or(e < I64_MIN, e > I64_MAX) for e in fk_exprs]))
    res_fk = str(s3.check())

    return {
        "name": "Proof 3: C99 v6 4-CBF + Sensor-Jump/Skew + 8-D Farkas Overflow Freedom & uint64 Split-Mul",
        "bv_4cbf_jump_skew_failsafe": res_bv,
        "split_floor_mul": res_split,
        "farkas_8d_product_and_prefix_bound": res_fk,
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


def proof_8_per_tool_budget_and_hoeffding() -> dict:
    """
    v6 Item #6 + #5 certificates:
      8A (QF_NIA/LIA): Per-tool + global budget conservation over 3 arbitrary symbolic steps of the v6
          discrete machine (2 tools with independent per-tool caps (0 = none), 2 lease slots, ops
          COMMIT_IRREV / COMMIT_REV / STAGE_LEASE / COMMIT_LEASE / ABORT_LEASE / WIPE (backup, expiry,
          revocation, narrowing)), from ANY state satisfying the invariant:
              blast_used + resv <= blast_cap,   tool_used[0] + tool_used[1] <= blast_used,
              tool_cap[t] > 0  =>  tool_used[t] + resv[t] <= tool_cap[t].
      8B (LIA): Tumbling-window rate limit: starting inside a window with count c0 <= M, 4 consecutive
          strictly-increasing frames that stay inside the same window can never be granted more than
          M - c0 times (counter only advances on grant, exactly as in C99/Python).
      8C (QF_NRA): Hoeffding bounded-residual certificate for every lam in (0.5, 1, 2, 4):
              for all mu in [0, 1]:  1 - mu + mu * E_up(lam)  <=  C_lo(lam) * T5(lam * mu)
          with E_up >= e^lam, C_lo <= e^(lam^2/8) rational bounds and T5 the degree-5 Taylor partial
          sum (T5(y) <= e^y for y >= 0). Combined with the textbook convexity chord
          e^(lam z) <= 1 - z + z e^lam on z in [0, 1] (NOT SMT-checked: transcendental) this yields
          E[exp(lam (Z - mu0) - lam^2/8)] <= exp(lam (mu - mu0)) <= 1 whenever E[Z] = mu <= mu0.
      8D (LIA, exact mod-2^64 subtraction semantics): C99 `sb_budget_fits(cap, used, resv, cost)`
          (guarded uint64 subtractions) is EXACTLY equivalent to the mathematical
          used + resv + cost <= cap over all 2^256 uint64 inputs (so wrap can never grant).
    """
    from fractions import Fraction
    import math as _m

    # ---------------- 8A ----------------
    OP_COMMIT, OP_REV, OP_STAGE, OP_CL, OP_AB, OP_WIPE = range(6)

    def resv_t(st, t):
        return z3.If(z3.And(st["a0"], st["t0"] == t), st["c0"], 0) + z3.If(z3.And(st["a1"], st["t1"] == t), st["c1"], 0)

    def resv(st):
        return z3.If(st["a0"], st["c0"], 0) + z3.If(st["a1"], st["c1"], 0)

    def fits(tcap, tu, rt, cost):
        return z3.Or(tcap == 0, tu + rt + cost <= tcap)

    def inv(st, cap, tcap):
        return z3.And(
            st["used"] >= 0, st["tu0"] >= 0, st["tu1"] >= 0,
            z3.Implies(st["a0"], z3.And(st["c0"] >= 1, z3.Or(st["t0"] == 0, st["t0"] == 1))),
            z3.Implies(st["a1"], z3.And(st["c1"] >= 1, z3.Or(st["t1"] == 0, st["t1"] == 1))),
            st["used"] + resv(st) <= cap,
            st["tu0"] + st["tu1"] <= st["used"],
            z3.Implies(tcap[0] > 0, st["tu0"] + resv_t(st, 0) <= tcap[0]),
            z3.Implies(tcap[1] > 0, st["tu1"] + resv_t(st, 1) <= tcap[1]),
        )

    def step(st, cap, tcap, k, s):
        op, slot, tool, min_c, extra = z3.Ints(f"op{k} slot{k} tool{k} minc{k} extra{k}")
        narrowed = z3.Bool(f"narrowed{k}")
        s.add(min_c >= 1, extra >= 0, z3.Or(tool == 0, tool == 1))
        cost = z3.If(extra >= min_c, extra, min_c)
        avail = cap - st["used"] - resv(st)
        tu_t = z3.If(tool == 0, st["tu0"], st["tu1"])
        tcap_t = z3.If(tool == 0, tcap[0], tcap[1])
        ok_tool = fits(tcap_t, tu_t, resv_t(st, tool), cost)
        g_commit = z3.And(op == OP_COMMIT, cost <= avail, ok_tool)
        g_rev = (op == OP_REV)
        g_stage = [z3.And(op == OP_STAGE, z3.Not(narrowed), slot == i, z3.Not(st[f"a{i}"]), cost <= avail, ok_tool) for i in (0, 1)]
        g_cl = [z3.And(op == OP_CL, slot == i, st[f"a{i}"]) for i in (0, 1)]
        g_ab = [z3.And(op == OP_AB, slot == i, st[f"a{i}"]) for i in (0, 1)]
        granted = z3.Or(g_commit, g_rev, g_stage[0], g_stage[1], g_cl[0], g_cl[1], g_ab[0], g_ab[1])
        wipe = z3.Or(op == OP_WIPE, z3.And(granted, narrowed))
        nxt = {}
        add_used = z3.If(g_commit, cost, 0) + z3.If(g_cl[0], st["c0"], 0) + z3.If(g_cl[1], st["c1"], 0)
        nxt["used"] = st["used"] + add_used
        for t in (0, 1):
            add_t = (z3.If(z3.And(g_commit, tool == t), cost, 0)
                     + z3.If(z3.And(g_cl[0], st["t0"] == t), st["c0"], 0)
                     + z3.If(z3.And(g_cl[1], st["t1"] == t), st["c1"], 0))
            nxt[f"tu{t}"] = st[f"tu{t}"] + add_t
        for i in (0, 1):
            clear = z3.Or(wipe, g_cl[i], g_ab[i])
            nxt[f"a{i}"] = z3.If(clear, False, z3.If(g_stage[i], True, st[f"a{i}"]))
            nxt[f"t{i}"] = z3.If(clear, 0, z3.If(g_stage[i], tool, st[f"t{i}"]))
            nxt[f"c{i}"] = z3.If(clear, 0, z3.If(g_stage[i], cost, st[f"c{i}"]))
        return nxt

    sA = z3.Solver()
    cap = z3.Int("cap")
    tcap = [z3.Int("tcap0"), z3.Int("tcap1")]
    sA.add(cap >= 0, tcap[0] >= 0, tcap[0] <= cap, tcap[1] >= 0, tcap[1] <= cap)
    st = {"used": z3.Int("used"), "tu0": z3.Int("tu0"), "tu1": z3.Int("tu1"),
          "a0": z3.Bool("a0"), "t0": z3.Int("t0"), "c0": z3.Int("c0"),
          "a1": z3.Bool("a1"), "t1": z3.Int("t1"), "c1": z3.Int("c1")}
    sA.add(inv(st, cap, tcap))
    cur = st
    for k in range(3):
        cur = step(cur, cap, tcap, k, sA)
    sA.push()
    sA.add(z3.Not(inv(cur, cap, tcap)))
    res_8a = str(sA.check())
    sA.pop()
    vac_8a = str(sA.check())  # non-vacuity: invariant + 3 transitions are jointly satisfiable

    # Mutation check: dropping the per-tool guard from STAGE_LEASE/COMMIT MUST break conservation (sat)
    sM = z3.Solver()
    sM.add(cap >= 0, tcap[0] >= 0, tcap[0] <= cap, tcap[1] >= 0, tcap[1] <= cap, inv(st, cap, tcap))
    _fits_real = fits
    fits = lambda tc, tu, rt, cost: True  # noqa: E731
    curm = st
    for k in range(3):
        curm = step(curm, cap, tcap, 10 + k, sM)
    fits = _fits_real
    sM.add(z3.Not(inv(curm, cap, tcap)))
    mut_8a = str(sM.check())

    # ---------------- 8B ----------------
    sB = z3.Solver()
    M, W, start, c0 = z3.Ints("M W start c0")
    sB.add(M >= 1, W >= 1, W <= 1024, c0 >= 0, c0 <= M, start >= 0)
    cnt, st_w = c0, start
    prev_seq = z3.Int("seq_prev")
    sB.add(prev_seq >= start, prev_seq - start < W)
    grants = []
    for k in range(4):
        seq = z3.Int(f"seq{k}")
        other_ok = z3.Bool(f"other_ok{k}")
        sB.add(seq > prev_seq, seq - start < W)
        reset = z3.Or(seq < st_w, seq - st_w >= W)
        st0 = z3.If(reset, seq, st_w)
        cnt0 = z3.If(reset, 0, cnt)
        g = z3.And(cnt0 < M, other_ok)
        grants.append(z3.If(g, 1, 0))
        cnt = z3.If(g, cnt0 + 1, cnt)
        st_w = z3.If(g, st0, st_w)
        prev_seq = seq
    sB.add(z3.Sum(grants) > M - c0)
    res_8b = str(sB.check())

    # ---------------- 8C ----------------
    hoeff = {}
    scale = 10 ** 12
    for lam in (0.5, 1.0, 2.0, 4.0):
        e_up = Fraction(_m.ceil(_m.exp(lam) * scale) + 1, scale)
        c_lo = Fraction(_m.floor(_m.exp(lam * lam / 8.0) * scale) - 1, scale)
        mu = z3.Real("mu")
        y = z3.RealVal(Fraction(lam).limit_denominator()) * mu
        t5 = 1 + y + y * y / 2 + y ** 3 / 6 + y ** 4 / 24 + y ** 5 / 120
        sC = z3.Solver()
        sC.add(mu >= 0, mu <= 1)
        sC.add(1 - mu + mu * z3.RealVal(e_up) > z3.RealVal(c_lo) * t5)
        hoeff[str(lam)] = str(sC.check())
    res_8c = all(v == "unsat" for v in hoeff.values())

    # ---------------- 8D ----------------
    # Exact uint64 wrap semantics encoded in LIA: (x - y) mod 2^64 (bit-blasting 4x64-bit inputs is slow).
    sD = z3.Solver()
    U = 1 << 64
    capb, usedb, resvb, costb = z3.Ints("capb usedb resvb costb")
    for v in (capb, usedb, resvb, costb):
        sD.add(v >= 0, v < U)
    wsub = lambda x, y: z3.If(x >= y, x - y, x - y + U)  # noqa: E731
    rem1 = wsub(capb, usedb)
    rem2 = wsub(rem1, resvb)
    c_fits = z3.And(usedb <= capb, resvb <= rem1, costb <= rem2)
    math_fits = usedb + resvb + costb <= capb
    sD.add(c_fits != math_fits)
    res_8d = str(sD.check())

    return {
        "name": "Proof 8: Per-Tool + Global Budget Conservation, Rate-Limit Window Bound, Hoeffding Certificate & u64 Budget-Check Exactness",
        "per_tool_global_conservation_3step": res_8a,
        "conservation_non_vacuous": vac_8a,
        "mutation_no_tool_guard_detected": mut_8a,
        "rate_limit_window_bound": res_8b,
        "hoeffding_lambda_grid": hoeff,
        "u64_budget_fits_exact": res_8d,
        "passed": (res_8a == "unsat" and vac_8a == "sat" and mut_8a == "sat" and res_8b == "unsat"
                   and res_8c and res_8d == "unsat"),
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
        proof_8_per_tool_budget_and_hoeffding(),
    ]
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    all_passed = all(p["passed"] for p in proofs)

    print("=== SimplexBarrier-PCC v6 Z3 SMT Formal Certificates ===")
    for p in proofs:
        tag = "PASS" if p["passed"] else "FAIL"
        print(f"  [{tag}] {p['name']}")
    print(f"Summary: {sum(p['passed'] for p in proofs)}/{len(proofs)} passed in {elapsed_ms:.1f} ms")

    out_path = Path(__file__).parent / "z3_certificates_audit.json"
    out_path.write_text(
        json.dumps(
            {
                "version": "v6",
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
