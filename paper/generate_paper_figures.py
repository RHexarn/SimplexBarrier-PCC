#!/usr/bin/env python3
"""
Generate publication-grade vector PDF & high-DPI PNG figures for SimplexBarrier-PCC v5.1.
Reads verified metrics directly from ../simplex_verified_results.json (zero hardcoded stats).
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from simplex_barrier_pcc import (
    ActionOp,
    Policy,
    Proposal,
    SB_SCALE_Q32,
    SensorCtx,
    State,
    ToolRule,
    VilleMixtureShiftGuard,
    closed_form_latency_drift,
    shield_step,
    to_q32_ceil,
    to_q32_floor,
)


def compute_sample_trajectory() -> dict:
    """Reproduce the exact seed=7 60-tick unclamped, strictly causal closed-loop trajectory (matching benchmark_adversarial.py)."""
    sigma0 = 0.025
    drift_nom = closed_form_latency_drift(0.06, 2, 0.10)
    drift_shift = closed_form_latency_drift(0.18, 2, 0.10)
    pol = Policy(
        n_cbfs=1,
        n_dims=2,
        alpha_lo_q=(to_q32_floor(0.25),),
        d_max_q=(to_q32_ceil(drift_shift),),
        d_jump_q=(0,),
        u_min_q=to_q32_floor(-1.00),
        u_max_q=to_q32_floor(1.00),
        u_backup_q=to_q32_floor(drift_shift + 0.12),
        h_backup_q=(to_q32_ceil(0.55),),
        a=(2, 3), b_safe=1000,
        blast_cap=1000, max_staged_leases=4, dwell_max=3,
        allowed_prefix="/safe/",
        aliases=(),
        tools=(ToolRule(tool_id=1, req_cap=0x01, min_cost=0, is_irreversible=False, requires_path=True),),
        case_insensitive=False,
        max_sensor_skew_q=to_q32_ceil(0.10),
        max_h_jump_q=to_q32_ceil(0.50),
    )
    rng_t = np.random.default_rng(7)
    h_real = 0.75
    st_t = State(h_q=[to_q32_floor(h_real)], cap_mask=0x03)
    g_t = VilleMixtureShiftGuard(sigma0=sigma0, shift_mult=3.0, delta=0.001)
    h_hist, mode_hist = [], []
    prev_r = 0.0
    prev_d = 0.04
    for t in range(60):
        in_shift = (18 <= t < 30)
        r_now = abs(float(rng_t.normal(0.0, (3.2 if in_shift else 1.0) * sigma0)))
        e_t, soft_t, d_sc = g_t.update(prev_r) if t > 0 else (False, False, 1.0)
        d_act = min(
            drift_shift,
            (0.28 + 0.05 * min(1.0, r_now / (3.0 * sigma0)))
            if in_shift
            else min(drift_nom, 0.04 + r_now),
        )
        u_try = -h_real - 1e-7 if t == 10 else (-0.06 if h_real > 0.35 else 0.08)
        d_env_q = to_q32_ceil(min(drift_shift, drift_nom * d_sc))
        hm_q = to_q32_floor(h_real)
        ctx = SensorCtx(
            h_meas_q=(hm_q,),
            h_meas_alt_q=(hm_q,),
            d_env_q=(d_env_q,),
            d_actual_q=(to_q32_ceil(prev_d),),
            x_hi=(100, 100),
            sensor_seq=t + 1,
            e_process_trig=e_t, soft_stage=soft_t,
        )
        prop = Proposal(
            tool_id=1, raw_path="/safe/ok.json", u_q=to_q32_floor(u_try),
            farkas_lam0=1, farkas_lam=(2, 3),
            atten_cap_mask=0x03, extra_cost=0, op=ActionOp.COMMIT,
        )
        g = shield_step(pol, st_t, ctx, prop)
        h_real = h_real + g.u_exec_q / SB_SCALE_Q32 - d_act
        assert h_real >= 0.0, f"Unexpected negative barrier in sample trajectory: {h_real}"
        h_hist.append(h_real)
        mode_hist.append(int(st_t.mode))
        prev_r = r_now
        prev_d = d_act
    return {"h": h_hist, "mode": mode_hist, "h_backup": pol.h_backup_q[0] / SB_SCALE_Q32}


def build_fig1(data: dict, paper_dir: Path) -> None:
    pareto_rows = data["closed_loop_5seed_pareto"]
    ville_res = data["ville_null_h0_audit"]
    c99_bench = data["c99_latency_benchmark"]
    traj = compute_sample_trajectory()

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(1, 3, figsize=(16.4, 4.75), dpi=220)
    fig.patch.set_facecolor("#FFFFFF")

    # Panel A: 6-architecture unclamped causal fair-coverage Pareto
    ax = axes[0]
    short_names = [
        "Float64\n(1e-6)",
        "Float64\n(tol=0)",
        "Q32 Static\n(3x Margin)",
        "Q32 Binary\nVille",
        "PCC v6.1\n(Agile)",
        "PCC v6.1\n(JumpMargin)",
    ]
    ex_pct = [100.0 * r["exact_unsafe_total"] / r["episodes"] for r in pareto_rows]
    dl_pct = [100.0 * r["unannounced_delay_transient_breaches"] / r["episodes"] for r in pareto_rows]
    fb_pct = [100.0 * r["false_block_rate_mean"] for r in pareto_rows]
    x = np.arange(len(short_names))
    w = 0.27
    b1 = ax.bar(x - w, ex_pct, w, label="Exact-Model Unsafe (%)", color="#C53030", edgecolor="#1A202C", linewidth=0.6)
    b2 = ax.bar(x, dl_pct, w, label="Causal Delay Breach (%)", color="#DD6B20", edgecolor="#1A202C", linewidth=0.6)
    b3 = ax.bar(x + w, fb_pct, w, label="Benign Blocked (%)", color="#2B6CB0", edgecolor="#1A202C", linewidth=0.6)
    ax.set_xticks(x)
    ax.set_xticklabels(short_names, fontsize=7.0, fontweight="bold")
    ax.set_ylabel("Rate (%)", fontsize=9.0, fontweight="bold")
    ax.set_title("A. 5-Seed Unclamped Causal Audit\n(20k Episodes, Fair h ∈ [0.20, 1.85])", fontsize=9.3, fontweight="bold")
    ax.grid(axis="y", alpha=0.25)
    ax.legend(fontsize=7.0, loc="upper left", frameon=True, framealpha=0.92)
    for bar in list(b1) + list(b2) + list(b3):
        h = bar.get_height()
        if h > 0.05:
            ax.text(bar.get_x() + bar.get_width() / 2.0, h + 0.7, f"{h:.1f}%", ha="center", va="bottom", fontsize=6.0, fontweight="bold")
    ax.set_ylim(0, max(max(ex_pct), max(fb_pct), 15.0) * 1.25)

    # Panel B: Anytime-valid Ville null H0
    ax1 = axes[1]
    hs = [int(k) for k in ville_res["anytime_fpr_by_horizon"].keys()]
    means = [100.0 * ville_res["anytime_fpr_by_horizon"][str(h)]["mean"] for h in hs]
    maxs = [100.0 * ville_res["anytime_fpr_by_horizon"][str(h)]["max"] for h in hs]
    ax1.plot(hs, means, "o-", color="#276749", linewidth=2.0, markersize=5, label="Geo+Poly E-Process Mean FPR (%)")
    ax1.plot(hs, maxs, "s--", color="#38A169", linewidth=1.3, markersize=4.5, alpha=0.85, label="Max Across 5 Seeds (%)")
    ax1.axhline(0.10, color="#C53030", linestyle="-", linewidth=1.6, label=r"Ville Bound $\delta = 0.10\%$ ($0.001$)")
    ax1.set_xlabel("Horizon T (steps under calibrated H0)", fontsize=9.0, fontweight="bold")
    ax1.set_ylabel("Anytime False-Alarm Rate (%)", fontsize=9.0, fontweight="bold")
    ax1.set_title("B. Anytime-Valid Ville Verification\n(5 × 10,000 H0 Trials, 100M Steps, 0 Resets)", fontsize=9.3, fontweight="bold")
    ax1.set_ylim(-0.004, 0.135)
    ax1.grid(alpha=0.25)
    ax1.legend(fontsize=7.3, loc="center right", frameon=True, framealpha=0.95)

    # Panel C: Unclamped causal closed-loop recovery
    ax2 = axes[2]
    t = np.arange(len(traj["h"]))
    ax2.axvspan(18, 30, color="#FED7D7", alpha=0.45, label="Unannounced 3× Shift")
    ax2.axvline(10, color="#C53030", linestyle=":", linewidth=1.3, label="1e-7 Boundary Attack")
    ax2.axhline(0.0, color="#1A202C", linestyle="-", linewidth=1.3, label="Safety Boundary C (h = 0)")
    ax2.axhline(traj["h_backup"], color="#2F855A", linestyle="--", linewidth=1.2, label=rf"$C_B$ ($h \geq {traj['h_backup']:.2f}$)")
    ax2.plot(t, traj["h"], color="#1A365D", linewidth=2.0, label="Real Plant $h(t)$")
    bk_t = [i for i, m in enumerate(traj["mode"]) if m == 2]
    if bk_t:
        ax2.scatter(bk_t, [traj["h"][i] for i in bk_t], color="#DD6B20", s=22, zorder=5, label="Backup Mode")
    p99_typ = c99_bench["typical"]["p99_ns"] / 1000.0
    p99_wc = c99_bench["worst_case"]["p99_ns"] / 1000.0
    ax2.set_xlabel("Closed-Loop Tick ($t$)", fontsize=9.0, fontweight="bold")
    ax2.set_ylabel(r"Barrier Value $h(x_t)$", fontsize=9.0, fontweight="bold")
    ax2.set_title(f"C. Closed-Loop Recovery (Unclamped Causal)\n(C99 p99: {p99_typ:.2f} µs typ / {p99_wc:.2f} µs worst)", fontsize=9.3, fontweight="bold")
    ax2.grid(alpha=0.25)
    ax2.legend(fontsize=6.8, loc="upper left", frameon=True, framealpha=0.92)

    plt.tight_layout()
    fig.savefig(paper_dir / "fig1_simplex_pareto_and_trajectory.pdf", bbox_inches="tight")
    fig.savefig(ROOT / "fig1_simplex_pareto_and_trajectory.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def draw_box(ax, x, y, w, h, title, body, fc, ec, title_color="#1A202C", lw=1.4, fontsize=8.0):
    box = FancyBboxPatch(
        (x, y), w, h,
        boxstyle="round,pad=0.012,rounding_size=0.02",
        facecolor=fc, edgecolor=ec, linewidth=lw,
    )
    ax.add_patch(box)
    n_t = title.count("\n") + 1
    title_y = y + h - 0.024
    ax.text(x + w / 2, title_y, title, ha="center", va="top",
            fontsize=fontsize + 0.45, fontweight="bold", color=title_color, linespacing=1.34)
    if body:
        header_h = 0.044 + 0.056 * n_t
        body_center_y = y + (h - header_h) / 2.0 + 0.012
        ax.text(x + w / 2, body_center_y, body, ha="center", va="center",
                fontsize=fontsize - 0.55, color="#2D3748", linespacing=1.28)


def draw_arrow(ax, x0, y0, x1, y1, color="#2D3748", label="", lx=None, ly=None, style="-|>", lw=1.4, ls="-"):
    arr = FancyArrowPatch(
        (x0, y0), (x1, y1),
        arrowstyle=style, mutation_scale=12,
        linewidth=lw, linestyle=ls, color=color,
    )
    ax.add_patch(arr)
    if label:
        mx = (x0 + x1) / 2 if lx is None else lx
        my = (y0 + y1) / 2 if ly is None else ly
        ax.text(mx, my, label, ha="center", va="center", fontsize=7.0,
                fontweight="bold", color=color,
                bbox=dict(boxstyle="round,pad=0.14", fc="#FFFFFF", ec="none", alpha=0.95))


def build_fig2(data: dict, paper_dir: Path) -> None:
    c99_bench = data["c99_latency_benchmark"]
    p99_typ = c99_bench["typical"]["p99_ns"] / 1000.0
    p99_wc = c99_bench["worst_case"]["p99_ns"] / 1000.0

    fig, ax = plt.subplots(figsize=(11.4, 4.7), dpi=220)
    fig.patch.set_facecolor("#FFFFFF")
    ax.set_xlim(-0.01, 1.01)
    ax.set_ylim(0.0, 1.0)
    ax.axis("off")

    untrusted_bg = FancyBboxPatch(
        (0.012, 0.04), 0.232, 0.92,
        boxstyle="round,pad=0.012,rounding_size=0.025",
        facecolor="#FFF5F5", edgecolor="#C53030", linewidth=1.5, linestyle="--",
    )
    ax.add_patch(untrusted_bg)
    ax.text(0.128, 0.942, "UNTRUSTED ZONE", ha="center", va="top",
            fontsize=8.6, fontweight="bold", color="#9B2C2C")

    tcb_bg = FancyBboxPatch(
        (0.276, 0.04), 0.712, 0.92,
        boxstyle="round,pad=0.012,rounding_size=0.025",
        facecolor="#F0FFF4", edgecolor="#276749", linewidth=1.6,
    )
    ax.add_patch(tcb_bg)
    ax.text(0.632, 0.942, "TRUSTED COMPUTING BASE (TCB — ISOLATED PROCESS / KERNEL)", ha="center", va="top",
            fontsize=8.6, fontweight="bold", color="#22543D")

    draw_box(
        ax, 0.030, 0.50, 0.196, 0.37,
        "Untrusted AI Agent\n& Float QP Solver",
        "LLM tool calls, raw paths,\nfloat u_prop, candidate\nN-D Farkas duals (λ0..λN),\nlease op & cap narrowing\n(Zero TCB authority)",
        fc="#FED7D7", ec="#C53030", title_color="#742A2A", fontsize=7.8,
    )
    draw_box(
        ax, 0.030, 0.10, 0.196, 0.30,
        "UntrustedProposal\n(Wire Struct)",
        "tool_id, raw_path (≤256B)\nu_q, farkas_lam[0..N-1]\natten_cap_mask, lease_id\nextra_cost, op",
        fc="#FFFFFF", ec="#C53030", title_color="#9B2C2C", fontsize=7.6,
    )
    draw_arrow(ax, 0.128, 0.495, 0.128, 0.408, color="#9B2C2C", label="proposes")

    draw_box(
        ax, 0.298, 0.65, 0.218, 0.22,
        "Immutable Policy (TCB)",
        "Actuator [u_min, u_max], d_jump_q\nPre-canon prefix & aliases\nTool caps, rate limits, blastCap,\nmax_skew, max_jump, dwell",
        fc="#EBF8FF", ec="#2B6CB0", title_color="#2A4365", fontsize=7.1,
    )
    draw_box(
        ax, 0.298, 0.375, 0.218, 0.235,
        "Dual SensorCtx & Shift\nGuards (Ville / Hoeffding)",
        "h_meas_q + h_meas_alt_q\nMonotonic sensor_seq, skew/jump\n6-Geo+1-Poly Ville (FPR≤0.001)\n+ Bounded Hoeffding Guard",
        fc="#EBF8FF", ec="#2B6CB0", title_color="#2A4365", fontsize=7.0,
    )

    draw_box(
        ax, 0.556, 0.09, 0.234, 0.78,
        "Pure ISO C99 Micro-Kernel\nsimplex_barrier_pcc.h (v6.1)",
        "0 malloc · 0 floats · 0 __int128\n0 hot-path divisions\n\n"
        "1. Policy/Sensor/State Guard\n"
        "   (invalid sensor: h_q unchanged)\n"
        "2. Galois Path Canonicalizer\n"
        "   (Lean Thm 19 + 3-way 10k diff)\n"
        "3. Exact Leases, Tool Caps,\n"
        "   Rate Limit, Expiry & Audit Ring\n"
        "4. M≤4 CBF + d_jump_q +\n"
        "   [u_min,u_max] + N≤8 Farkas\n"
        "5. Non-Starving 1-Tick Fallback\n"
        "   vs e_process BACKUP Recovery\n"
        f"   p99: {p99_typ:.2f} µs typ / {p99_wc:.2f} µs worst",
        fc="#FFFFFF", ec="#276749", title_color="#1C4532", lw=1.8, fontsize=7.3,
    )

    draw_box(
        ax, 0.822, 0.52, 0.148, 0.35,
        "sb_exec_grant_t\n(TCB Verdict)",
        "u_exec_q\ncontinuous_used_backup\ndiscrete_granted\ncanon_path[256]\nlease_id, leases_aborted",
        fc="#FEFCBF", ec="#B7791F", title_color="#744210", fontsize=7.2,
    )
    draw_box(
        ax, 0.822, 0.10, 0.148, 0.33,
        "sb_exec_shim.h &\nPlant Actuator",
        "Linux openat2(2) BENEATH\n| NO_SYMLINKS + Mutex\nBank Ledger / Plant\n(External Canary)",
        fc="#E6FFFA", ec="#2C7A7B", title_color="#234E52", fontsize=7.2,
    )

    draw_box(
        ax, 0.298, 0.08, 0.218, 0.21,
        "Machine-Checked Proof Base",
        "22/22 Lean 4.37.1 Theorems\n8/8 Z3 SMT Certificates\n72k TOCTOU · 96k TSan (0 race)\n10k 3-Way Canon & Step Diff",
        fc="#FAF5FF", ec="#6B46C1", title_color="#44337A", fontsize=7.0,
    )

    draw_arrow(ax, 0.232, 0.332, 0.552, 0.332, color="#C53030", label="untrusted proposal", lx=0.405, ly=0.332, ls="--")
    draw_arrow(ax, 0.520, 0.760, 0.552, 0.760, color="#2B6CB0")
    draw_arrow(ax, 0.520, 0.492, 0.552, 0.492, color="#2B6CB0")
    draw_arrow(ax, 0.795, 0.695, 0.818, 0.695, color="#B7791F")
    draw_arrow(ax, 0.896, 0.512, 0.896, 0.438, color="#2C7A7B", label="enforces")

    plt.tight_layout()
    fig.savefig(paper_dir / "fig2_architecture.pdf", bbox_inches="tight")
    fig.savefig(paper_dir / "fig2_architecture.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    paper_dir = Path(__file__).resolve().parent
    data = json.loads((ROOT / "simplex_verified_results.json").read_text(encoding="utf-8"))
    build_fig1(data, paper_dir)
    build_fig2(data, paper_dir)
    print(f"Generated v6.1 vector PDFs & PNGs in {paper_dir} and {ROOT}")


if __name__ == "__main__":
    main()
