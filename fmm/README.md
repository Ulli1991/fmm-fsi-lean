# Standalone FMM with the analytic force-gradient pass

The single-rank solid-harmonic FMM of `rumi-cpp`, copied out so the statements proved in
`../FmmFsiTheorems.lean` and `../docs/fmm_fsi_primer.tex` can be tested on the production code
instead of a toy model. It needs only Kokkos (C++20).

## Contents

| Path | What it is |
| --- | --- |
| `src/fmm.h`, `src/fmm.cpp` | Tree build, upward pass, M2L, downward pass, near field, and the second (dipole) pass for the force gradient. |
| `src/fmm_harmonics.h`, `src/fmm_p2p.h` | Solid-harmonic kernels and the near-field pair kernels. |
| `src/constants.h` | Softening kernel and constants the FMM uses. |
| `tests/fmm_test.cpp` | The `rumi-cpp` unit test `fmm_unit` (67 checks against direct summation, including mixed-order `p_grad < p`), unchanged. |
| `tests/support/` | `rumi-cpp` headers that only the test needs (direct-summation kernels, time-step tree). |
| `examples/fsi_fmm.cpp` | Fourth-order forward symplectic integrator on this FMM and classic Barnes-Hut: convergence, Cauchy self-convergence, frozen-list BH curl test, long-run energy, and mixed-order cost. |
| `examples/plot_fsi_fmm.py`, `results/` | Result tables behind Section 8 of the primer and the script that plots them. |

`FmmParams::geometric_centers` switches between fixed box centres (default) and cell centres of mass;
`FmmParams::p_grad` sets the Pass-2 dipole gradient multipole order (`-1` for full `p`, or `2 <= p_grad < p`).

## Build and test

```bash
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DKokkos_ROOT=<kokkos install>
cmake --build build -j
ctest --test-dir build            # fmm_unit
./build/fsi_fmm order  N=512 p=12 T=0.25
./build/fsi_fmm energy N=512 p=8 h=0.01 steps=3000
```

## Provenance

Copied from `rumi-cpp` at commit `5ae7fae` (2026-12-07). The files under `src/` and `tests/` are
byte-identical to that commit; `rumi-cpp` still carries its own copy. Not included: the distributed
(MPI, locally essential tree) driver `fmm_let.cpp`, which depends on the `rumi-cpp` domain decomposition.
