#!/usr/bin/env python3
"""Figures for the primer from the fsi_fmm result tables in ../results (order_p*.txt, energy_p*.txt)."""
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
    "grad": dict(color="#1f77b4", marker="s", ls="-", label="FMM, analytic gradient"),
    "com": dict(color="#c0392b", marker="o", ls="--", label="FMM, centres of mass"),
    "shift": dict(color="#2ca02c", marker="d", ls=":", label="FMM, shifted kick"),
    "nograd": dict(color="0.55", marker="^", ls="-.", label="FMM, no gradient term"),
}


def order_figure():
    figstyle.apply_style()
    fig, axes = plt.subplots(1, 2, figsize=(2 * figstyle.FIGSIZE[0], figstyle.FIGSIZE[1]), sharey=True)
    for ax, p in zip(axes, (6, 12)):
        figstyle.decorate(ax)
        d = np.loadtxt(os.path.join(RES, f"order_p{p}.txt"))
        for k, name in enumerate(("direct", "grad", "com", "shift", "nograd")):
            st = STYLE[name]
            ax.loglog(d[:, 0], d[:, 1 + k], marker=st["marker"], ls=st["ls"], color=st["color"], ms=5.5, lw=1.4,
                      label=st["label"])
        h = np.array([2.5e-3, 2.5e-2])
        ax.loglog(h, 3e-11 * (h / 2.5e-3) ** 4, color="0.4", lw=1.0)
        ax.text(9e-3, 1.2e-9, r"$\propto h^4$", color="0.3", fontsize=12)
        ax.set_xlabel(r"Step size $h$")
        ax.set_ylim(1e-11, 1e-1)
        ax.text(0.05, 0.93, rf"$p = {p}$", transform=ax.transAxes, fontsize=13, va="top")
    axes[0].set_ylabel(r"Relative velocity error at $T = 0.25$")
    figstyle.legend(axes[1], loc="lower right", fontsize=10.5)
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
            st = STYLE[name]
            ax.semilogy(d[:, 0], np.abs(d[:, 1 + k]), ls=st["ls"], color=st["color"], lw=1.6, label=st["label"])
        ax.set_xlabel(r"Time $t$")
        ax.set_ylim(1e-11, 1e-2)
        ax.text(0.05, 0.93, rf"$p = {p}$", transform=ax.transAxes, fontsize=13, va="top")
    axes[0].set_ylabel(r"$|E(t) - E_0| / |E_0|$")
    figstyle.legend(axes[1], loc="lower right", fontsize=10.5)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "fig_fmm_energy.pdf"))
    fig.savefig("/tmp/fig_fmm_energy.png")
    plt.close(fig)


if __name__ == "__main__":
    order_figure()
    energy_figure()
