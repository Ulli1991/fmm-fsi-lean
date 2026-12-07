#!/usr/bin/env python3
"""Figures for the primer from the fsi_fmm result tables in ../results."""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import figstyle

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "..", "results")
OUT = os.path.join(HERE, "..", "..", "docs", "figures")

STYLE = {
    "direct": dict(color="0.15", marker="x", ls="-", label="Direct summation"),
    "grad": dict(color="#1f77b4", marker="s", ls="-", label=r"FMM, analytic ($p_{\mathrm{grad}} = p$)"),
    "grad_half": dict(color="#e67e22", marker="+", ls="-", label=r"FMM, mixed ($p_{\mathrm{grad}} = p/2$)"),
    "com": dict(color="#c0392b", marker="o", ls="--", label="FMM, centres of mass"),
    "shift": dict(color="#2ca02c", marker="d", ls=":", label="FMM, shifted kick"),
    "nograd": dict(color="0.55", marker="^", ls="-.", label="FMM, no gradient term"),
}


def order_figure():
    figstyle.apply_style()
    fig, axes = plt.subplots(1, 2, figsize=(2 * figstyle.FIGSIZE[0], figstyle.FIGSIZE[1]), sharey=True)
    # Columns in order_p*.txt: h(0), direct(1), grad(2), com(3), shift(4), nograd(5), grad_half(6), bh(7)
    col_of = {"direct": 1, "grad": 2, "grad_half": 6, "com": 3, "shift": 4, "nograd": 5}
    for ax, p in zip(axes, (6, 12)):
        figstyle.decorate(ax)
        d = np.loadtxt(os.path.join(RES, f"order_p{p}.txt"))
        for name in ("direct", "grad", "grad_half", "com", "shift", "nograd"):
            st = STYLE[name]
            ms = 7.0 if name == "grad_half" else 5.2
            ax.loglog(d[:, 0], d[:, col_of[name]], marker=st["marker"], ls=st["ls"], color=st["color"],
                      ms=ms, lw=1.4, label=st["label"])
        h = np.array([2.5e-3, 2.5e-2])
        ax.loglog(h, 3e-11 * (h / 2.5e-3) ** 4, color="0.4", lw=1.0)
        ax.text(8.5e-3, 1.0e-9, r"$\propto h^4$", color="0.3", fontsize=12)
        ax.set_xlabel(r"Step size $h$")
        ax.set_ylim(1e-11, 1e-1)
        pg = p // 2
        ax.text(0.05, 0.93, rf"$p = {p}\ \ (p_{{\mathrm{{grad}}}} = {pg})$", transform=ax.transAxes,
                fontsize=12.5, va="top")
    axes[0].set_ylabel(r"Relative velocity error at $T = 0.25$")
    figstyle.legend(axes[1], loc="lower right", fontsize=10.0)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig_fmm_order.pdf"))
    fig.savefig("/tmp/fig_fmm_order.png")
    plt.close(fig)


def energy_figure():
    figstyle.apply_style()
    fig, axes = plt.subplots(1, 2, figsize=(2 * figstyle.FIGSIZE[0], figstyle.FIGSIZE[1]), sharey=True)
    for ax, p in zip(axes, (4, 8)):
        figstyle.decorate(ax)
        d = np.loadtxt(os.path.join(RES, f"energy_p{p}.txt"))
        for k, name in enumerate(("direct", "grad", "com", "shift")):
            lbl = "FMM, analytic gradient" if name == "grad" else STYLE[name]["label"]
            st = STYLE[name]
            ax.semilogy(d[:, 0], np.abs(d[:, 1 + k]), ls=st["ls"], color=st["color"], lw=1.6, label=lbl)
        ax.set_xlabel(r"Time $t$")
        ax.set_ylim(1e-11, 1e-2)
        ax.text(0.05, 0.93, rf"$p = {p}$", transform=ax.transAxes, fontsize=13, va="top")
    axes[0].set_ylabel(r"$|E(t) - E_0| / |E_0|$")
    figstyle.legend(axes[1], loc="lower right", fontsize=10.5)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig_fmm_energy.pdf"))
    fig.savefig("/tmp/fig_fmm_energy.png")
    plt.close(fig)


def bh_mukherjee_figure():
    figstyle.apply_style()
    fig, axes = plt.subplots(1, 2, figsize=(2 * figstyle.FIGSIZE[0], figstyle.FIGSIZE[1]))

    # Left panel: Dynamic N=512 comparison — true-trajectory error (solid) & Cauchy self-convergence (dashed)
    ax = axes[0]
    figstyle.decorate(ax)
    d_ord_p12 = np.loadtxt(os.path.join(RES, "order_p12.txt"))
    d_cau_p12 = np.loadtxt(os.path.join(RES, "cauchy_p12.txt"))
    d_ord_muk = np.loadtxt(os.path.join(RES, "order_mukh_p12_th065.txt"))
    d_cau_muk = np.loadtxt(os.path.join(RES, "cauchy_mukh_p12_th065.txt"))

    # order cols: h(0), direct(1), grad(2), com(3), shift(4), nograd(5), grad_half(6), bh(7)
    # cauchy cols: h(0), direct(1), grad(2), grad_half(3), shift(4), bh(5)
    ax.loglog(d_ord_p12[:, 0], d_ord_p12[:, 1], color="0.15", ls="-", marker="x", ms=5.2, lw=1.4,
              label="Direct summation")
    ax.loglog(d_ord_p12[:, 0], d_ord_p12[:, 7], color="#c0392b", ls="-", marker="o", ms=5.0, lw=1.5,
              label=r"Classic BH ($\theta = 0.5$)")
    ax.loglog(d_cau_p12[:, 0], d_cau_p12[:, 5], color="#c0392b", ls="--", marker="o", mfc="none", ms=5.0, lw=1.3)

    ax.loglog(d_ord_muk[:, 0], d_ord_muk[:, 4], color="#2ca02c", ls="-", marker="d", ms=5.0, lw=1.5,
              label=r"Shifted FMM ($\varepsilon \approx 2\!\times\!10^{-5}$)")
    ax.loglog(d_cau_muk[:, 0], d_cau_muk[:, 4], color="#2ca02c", ls="--", marker="d", mfc="none", ms=5.0, lw=1.3)

    ax.loglog(d_ord_p12[:, 0], d_ord_p12[:, 6], color="#1f77b4", ls="-", marker="s", ms=5.0, lw=1.5,
              label=r"Mixed FMM ($p = 12,\,p_{\mathrm{grad}} = 6$)")
    ax.loglog(d_cau_p12[:, 0], d_cau_p12[:, 3], color="#1f77b4", ls="--", marker="s", mfc="none", ms=5.0, lw=1.3)

    # Guide slopes h^1 and h^4 in clean empty regions
    hg1 = np.array([2.2e-3, 1.5e-2])
    ax.loglog(hg1, 1.8e-5 * (hg1 / 2.2e-3) ** 1, color="0.45", lw=1.0, ls=":")
    ax.text(3.6e-3, 6.2e-5, r"$\propto h$", color="0.35", fontsize=11.5)

    hg4 = np.array([2.2e-3, 1.8e-2])
    ax.loglog(hg4, 2.0e-10 * (hg4 / 2.2e-3) ** 4, color="0.45", lw=1.0)
    ax.text(5.2e-3, 3.0e-10, r"$\propto h^4$", color="0.35", fontsize=11.5)

    ax.set_xlabel(r"Step size $h$")
    ax.set_ylabel("Velocity error (solid) / Cauchy diff. (dashed)")
    ax.set_ylim(8e-11, 5e-2)
    figstyle.legend(ax, loc="lower right", fontsize=9.5)

    # Right panel: Frozen particle-cell BH list against its own exact RK4 flow
    ax2 = axes[1]
    figstyle.decorate(ax2)
    df = np.loadtxt(os.path.join(RES, "frozen_bh.txt"))
    # cols: h(0), bh_walk(1), chin_gradW(2), dir_deriv(3)
    ax2.loglog(df[:, 0], df[:, 2], color="#8e44ad", ls="--", marker="^", ms=5.2, lw=1.5,
               label=r"Exact Chin gradient $+\nabla W / m$")
    ax2.loglog(df[:, 0], df[:, 1], color="#c0392b", ls="-", marker="o", ms=5.0, lw=1.5,
               label="BH dipole gradient walk")
    ax2.loglog(df[:, 0], df[:, 3], color="0.15", ls="-", marker="x", ms=5.5, lw=1.5,
               label=r"Directional deriv. $(\mathbf{a}\cdot\nabla)\mathbf{a}$")

    hf2 = np.array([5.0e-4, 4.0e-3])
    ax2.loglog(hf2, 6.0e-11 * (hf2 / 5.0e-4) ** 2, color="0.45", lw=1.0, ls=":")
    ax2.text(1.1e-3, 5.5e-10, r"$\propto h^2$", color="0.35", fontsize=11.5)

    hf4 = np.array([6.0e-4, 6.0e-3])
    ax2.loglog(hf4, 1.2e-13 * (hf4 / 6.0e-4) ** 4, color="0.45", lw=1.0)
    ax2.text(1.8e-3, 1.5e-12, r"$\propto h^4$", color="0.35", fontsize=11.5)

    ax2.set_xlabel(r"Step size $h$")
    ax2.set_ylabel(r"Frozen-BH flow error at $T = 0.25$")
    ax2.set_ylim(5e-14, 5e-2)
    figstyle.legend(ax2, loc="lower right", fontsize=10.0)

    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig_bh_mukherjee.pdf"))
    fig.savefig("/tmp/fig_bh_mukherjee.png")
    plt.close(fig)


if __name__ == "__main__":
    order_figure()
    energy_figure()
    bh_mukherjee_figure()
