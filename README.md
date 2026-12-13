<div align="center">

# FormalChem-PDE

**Continuous 3D many-body Coulomb quantum PDEs and density functional theory, machine-checked in Lean 4.**

<p>
  <a href="https://github.com/FormalChem/FormalChem-PDE/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem-PDE/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="TauCeti v4.36.0" src="https://img.shields.io/badge/TauCeti-v4.36.0-0969da?style=flat-square">
  <img alt="38 library modules · 56,365 LOC" src="https://img.shields.io/badge/Lean%20modules-38%20(56%2C365%20LOC)-success?style=flat-square">
  <img alt="163/163 BinderInfo Contracts" src="https://img.shields.io/badge/contracts-163%2F163%20verified-success?style=flat-square">
  <img alt="Standard Axioms Only · Zero Sorry" src="https://img.shields.io/badge/axioms-standard%20only%20(0%20sorry)-2da44e?style=flat-square">
  <img alt="License: Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

[Overview](#overview) &nbsp;·&nbsp; [Milestones 1–4 Verified Results](#milestones-14-verified-results) &nbsp;·&nbsp; [Pillar Architecture](#layered-pillar-architecture) &nbsp;·&nbsp; [Quick Start & Audit](#toolchain--quickstart) &nbsp;·&nbsp; [Documentation](#documentation) &nbsp;·&nbsp; [Ecosystem](#related-projects) &nbsp;·&nbsp; [Citation](#citation)

</div>

---

## Overview

`FormalChem-PDE` (Lean 4 library **`FormalChemPDE`**) is an open-source, self-contained continuum partial differential equation (PDE) foundation in Lean 4 for nonrelativistic three-dimensional many-body Coulomb quantum mechanics on $\mathbb{R}^{3N}$ and the three-dimensional torus $\mathbb{T}^{3N} = ((\mathbb{R}/2\pi\mathbb{Z})^3)^N$.

Every compiled declaration in `FormalChemPDE`—including all public theorems, definitions, typeclass instances, private helper lemmas, selectively ported vendor modules, and transitively imported `TauCeti` modules—is audited to depend exclusively on the three standard Lean 4 / Mathlib foundations **`[propext, Classical.choice, Quot.sound]`**, with:

- **0 `sorry`** and **0 `admit`**
- **0 custom `axiom`** declarations
- **0 `@[megatheorem]`** (`*.megatheoremAx`) dependencies
- **0 `native_decide`**, **`unsafe`**, or **`implemented_by`** escape hatches
- **0 compiler warnings** (`warningAsError = true`, `warn.sorry = true`)

The library provides the unconditional continuum PDE and spectral-analysis kernel supporting:

- **Companion 3D Coulomb Hohenberg–Kohn and $v$-representability manuscript**: quantitative Hohenberg–Kohn (HK) stability on $\mathbb{R}^3$ and global interacting ensemble $v$-representability on $\mathbb{T}^3$ over the strictly positive Sobolev cone $\mathcal{W}_+ := \{\rho \in W^{2,p}(\mathbb{T}^3) : \rho > 0,\ \int_{\mathbb{T}^3}\rho = N\}$ ($p \in (2, 3)$) for potentials $v \in L^p_0(\mathbb{T}^3)$ (Theorems 4E, 4F, 8A, 8B, 8C, and follow-up open-$\mathbb{R}^3$ / spectral-degeneracy theorems).
- **Downstream quantum-chemical formalizations**: companion quantum-chemistry PDE and spectral-analysis suites in the [FormalChem](https://github.com/FormalChem/FormalChem) ecosystem, including the Perdew–Sun, Atomic Ionization, and Lennard-Jones suites.

### Scope of $v$-Representability Results

The unconditional $v$-representability theorems formalized here apply specifically to the **strictly positive Sobolev cone** $\mathcal{W}_+ := \{\rho \in W^{2,p}(\mathbb{T}^3) : \rho > 0,\ \int_{\mathbb{T}^3}\rho = N\}$ ($p \in (2, 3)$) on the periodic three-torus $\mathbb{T}^3$ for potentials $v \in L^p_0(\mathbb{T}^3)$: namely, global **ensemble** $v$-representability ($\mathcal{V}_{\mathrm{ens}}^+(\lambda) = \mathcal{W}_+$) for all $N \ge 1$, $q \in \{1, 2\}$, $\lambda \ge 0$ (Theorem 8B(2)), together with the global **pure-state** real-analytic diffeomorphism $L^p_0(\mathbb{T}^3) \xrightarrow{\sim} \mathcal{W}_+$ for the interacting $N = 2$ spin-singlet system (Theorem 8B(3c)). They do **not** claim $v$-representability for general $N$-representable densities with only $\sqrt{\rho} \in H^1$ regularity or zeros—where classical non-$v$-representable counterexamples exist (e.g., Englisch–Englisch 1983, Lammert 2007, Penz–Tellgren–Csirik–Ruggenthaler–Laestadius 2023)—nor pure-state representability for arbitrary $N \ge 3$, where degenerate ground states produce densities that are strictly ensemble-representable only (as explicitly constructed and classified in the companion manuscript).

## Milestones 1–4 Verified Results

Release **`v0.1.0-m4`** delivers Milestones 1 through 4 (Pillars A–D) with complete kernel verification and dual-gate automated auditing:

| Metric | Verified Measurement (`v0.1.0-m4`) |
|---|---|
| **Library `.lean` files** | **38** (`FormalChemPDE.lean` + 37 modules under `FormalChemPDE/`, **56,365 LOC**) |
| **Total `.lean` LOC (incl. `scripts/AxiomAudit.lean`)** | **58,010 LOC** (38 library files + 1,645 LOC audit verifier) |
| **Full Π-type & `BinderInfo` contracts (Gate a1)** | **163 / 163** passed via `Meta.isDefEq` + outer-Π `BinderInfo` check |
| **Compiled declarations audited via `import all` (Gate a2)** | **467 modules / 17,486 declarations** (6,549 private): 36 core modules (7,763 decls), 2 vendor modules (167 decls), 429 transitive `TauCeti` modules (9,556 decls) |
| **Transitive axiom union** | Strictly **`[propext, Classical.choice, Quot.sound]`** (`unsafe = 0`, `implemented_by = 0`) |
| **Syntax-aware source scan (Gate b)** | **0 forbidden tokens** across all **467** Lean source files |
| **Build status** | `19,189 jobs`, **0 warnings** (`warningAsError = true`, `warn.sorry = true`) |

### Milestone Breakdown

| Phase | Modules & LOC | Verified Mathematical Scope | Contracts | Status |
|---|---|---|---:|---|
| **Milestone 1 — Pillar A + Eq. (8A.9)** | `ManyBody/` (4, 1,965 LOC), `Coulomb/` (3, 2,041 LOC), `DFT/` (2, 1,032 LOC), `Periodic/FiberOperatorSquare8A9.lean` | $\mathbb{R}^{3N}$ antisymmetric $H^1_{\mathrm{as}}$, coordinatewise 3D Sobolev $L^6_{x_j}L^2_{X'_j}$ & full $L^{3/2}+L^\infty$ potential space, continuous 3D nuclear & pair Hardy inequalities, complex Friedrichs–KLMN self-adjoint multi-center Coulomb & fixed-relative-bound ($a < 1/2$) Hamiltonians, continuous Theorem 4E(1), physical-space all-mode $\mathbb{T}^3$ Eq. (8A.9) | 55 | **Completed & Verified** |
| **Milestone 2 — Pillar B** | `Periodic/` (15 additional modules incl. 2 zero-`@[megatheorem]` vendor ports; `Periodic/` total 16 files, 41,298 LOC) | Periodic $\mathbb{T}^3$ Sobolev spaces & Mihlin–Calderón–Zygmund isomorphism (`negHalfLaplacianCLE`, explicit `periodicCoulombGreen`, periodic Hardy), Kato–Rellich periodic many-body Hamiltonian on `H2AsTorus` ($2 \le p < 3$) & infinite-multiplicity `fiberOp_of_nonneg`, Gibbs/Lieb functionals, compact-resolvent spectral decomposition & all-$N$ density identity Eq. (1.1), unconditional Theorem 8A(1)–(2), real-analytic thermal semigroup/diffeomorphism & Theorems 8B(1)–(4) | 71 | **Completed & Verified** |
| **Milestone 3 — Pillar C** | `UCP/` (6 modules, 6,735 LOC, 945 decls) | Pure-Cartesian $d$-dim singular Carleman Rellich commutator ($\varphi_\varepsilon(r) = -\ln r + \varepsilon^{-1} r^\varepsilon$), 3D Agmon–Hölder coordinatewise & pair $L^p$ ($p > 2$) absorption, de Figueiredo–Gossez positive-measure vanishing, global $3N$-dim Garrigue strong UCP (`garrigue_ucp_euclidean`), local scalar $H^2_{\mathrm{loc}}$ UCP (`HasLocalScalarUCP`), Euclidean $H^2_{\mathrm{as}}$ Kato–Rellich identification & multi-center Coulomb equivalence, unconditionally discharging `HasUniqueContinuation` & `HasPeriodicUniqueContinuation` | 23 | **Completed & Verified** |
| **Milestone 4 — Pillar D** | `FeynmanKac/` (4 modules, 3,034 LOC, 543 decls) | Poisson-summation 1D/3D/6D periodic heat kernels with exact pair-coordinate marginal $p_{2t}$, discrete-time Trotter–Jensen bridge on $\mathbb{T}^6$ with kernel lower bound $c_* e^{-M/m}$ ($c_* > 0$ independent of $(m, M)$, yielding an $M$-independent lower bound $c_*$ as $m \to \infty$ at fixed $M$), sequential eigenbasis Trotter ($m \to \infty$) & truncation ($M \to \infty$) positivity-improving semigroup $e^{-H_v^\lambda}$ for singular $w = G_{\mathbb{T}^3}$ and even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$, Reed–Simon Perron–Frobenius simplicity & strictly positive continuous $W^{2,p}$ singlet density, unconditionally discharging `HasStrictPositivitySingletGroundState` | 7 | **Completed & Verified** |
| **Joint Unconditional Closure** | `UnconditionalDFT.lean` (188 LOC, 13 decls) + `FormalChemPDE.lean` + `Basic.lean` | Unconditional Theorem 4E(1) on Garrigue $L^p + L^\infty$ ($p > 2$) & multi-center 3D Coulomb (retaining Milestone 1's conditional theorem on full $L^{3/2} + L^\infty$), and **100% unconditional** Theorems 8A(1)–(2) and 8B(1)–(4) (including global $N = 2$ interacting spin-singlet diffeomorphism 8B(3c)) | 7 | **Completed & Verified** |
| **Milestones 5–7 — Pillars E–G** | *(In development / Planned)* | **Pillar E** (Milestone 5): fermionic Agmon exponential decay, Simon C.1.2, Goto radial virial, Theorems 4E(2)–(3), 4F & 8C; **Pillar F** (Milestone 6): Theorem 8D & open-$\mathbb{R}^3$ Theorems 9A–9C; **Pillar G** (Milestone 7): Theorems 10A–11B reusing `HasLocalScalarUCP` | — | **Planned** |

## Layered Pillar Architecture

`FormalChemPDE` is organized into layered mathematical pillars (detailed in [ARCHITECTURE.md](ARCHITECTURE.md), [docs/MILESTONE2_ARCHITECTURE.md](docs/MILESTONE2_ARCHITECTURE.md), [docs/MILESTONE3_AND_4_ARCHITECTURE.md](docs/MILESTONE3_AND_4_ARCHITECTURE.md), and [ROADMAP.md](ROADMAP.md)):

- **Pillar A (Milestone 1 — Continuum Many-Body Coulomb Forms & HK Stability)**: Antisymmetric Sobolev space $H^1_{\mathrm{as}}(\mathbb{R}^{3N}; \mathbb{C}^{q^N})$, one-body marginal density $\rho_\Psi \in L^1(\mathbb{R}^3)$, continuous 3D nuclear and inter-electron Hardy form bounds, closed semibounded quadratic forms and Friedrichs–KLMN self-adjoint multi-center Coulomb Hamiltonians, continuous Theorem 4E(1) two-state quotient Hilbert HK stability over full $L^{3/2} + L^\infty$, and the physical-space all-mode $\mathbb{T}^3$ fiber-operator square identity (8A.9).
- **Pillar B (Milestone 2 — Periodic $\mathbb{T}^3$ Elliptic Regularity & Global Ensemble $v$-Representability on $\mathcal{W}_+$)**: Periodic Sobolev spaces, compact Fourier embeddings, periodic $L^p$ Mihlin–Calderón–Zygmund isomorphism (`negHalfLaplacianCLE : PeriodicW2p0 p ≃L[ℝ] Lp0Torus3 p`, $1 < p < \infty$), periodic Coulomb Green's function and Hardy bound, periodic Kato–Rellich many-body Hamiltonians ($2 \le p < 3$), Gibbs/Lieb functionals, compact-resolvent spectral decomposition, all-$N$ density identity Eq. (1.1), unconditional Theorem 8A(1)–(2), and all 8 Theorem 8B(1)–(4) theorems on the strictly positive Sobolev cone $\mathcal{W}_+ := \{\rho \in W^{2,p}(\mathbb{T}^3) : \rho > 0,\ \int_{\mathbb{T}^3}\rho = N\}$ ($p \in (2, 3)$) for potentials $v \in L^p_0(\mathbb{T}^3)$.
- **Pillar C (Milestone 3 — Many-Body Unique Continuation)**: Pure-Cartesian $d$-dimensional singular Carleman Rellich commutator, 3D Agmon–Hölder coordinatewise & pair $L^p$ ($p > 2$) absorption, de Figueiredo–Gossez positive-measure vanishing, global $3N$-dimensional Garrigue strong UCP (`garrigue_ucp_euclidean`), local scalar $H^2_{\mathrm{loc}}$ UCP (`HasLocalScalarUCP`), and Euclidean $H^2_{\mathrm{as}}$ Kato–Rellich domain identification — unconditionally discharging `HasUniqueContinuation` (Pillar A) and `HasPeriodicUniqueContinuation` (Pillar B).
- **Pillar D (Milestone 4 — Singular Coulomb Torus Feynman–Kac Positivity)**: Poisson-summation 1D/3D/6D periodic heat kernels, discrete-time Trotter–Jensen bridge on $\mathbb{T}^6$ with kernel lower bound $c_* e^{-M/m}$ ($c_* > 0$ independent of $(m, M)$, yielding an $M$-independent uniform positive lower bound $c_*$ upon taking $m \to \infty$ at fixed $M$), sequential eigenbasis Trotter ($m \to \infty$) and truncation ($M \to \infty$) semigroup limits proving positivity-improving $e^{-H_v^\lambda}$ for singular 3D periodic Coulomb $w = G_{\mathbb{T}^3}$ and even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$, and Reed–Simon Perron–Frobenius strict positivity & simplicity — unconditionally discharging `HasStrictPositivitySingletGroundState` and closing Theorem 8B(3c).
- **Pillars E–G (Milestones 5–7 — Planned)**: Fermionic Agmon decay, Simon C.1.2 subsolution bounds, Goto radial virial log-convexity, Theorems 4E(2)–(3), 4F, 8C, 8D, open-$\mathbb{R}^3$ Theorems 9A–9C, and Theorems 10A–11B.

### Repository Layout

```text
FormalChem-PDE/
├── FormalChemPDE.lean                  # Root library re-exports
├── FormalChemPDE/
│   ├── Basic.lean                      # Shared kernel utilities
│   ├── ManyBody/                       # Config, SobolevH1, Antisymmetric, SobolevL6
│   ├── Coulomb/                        # Hardy3D, ClosedFormSelfAdjoint, ManyBodyHamiltonian
│   ├── DFT/                            # AbstractTwoStateHK, Theorem4E1
│   ├── Periodic/                       # T^3 Sobolev, CZ, PeriodicManyBody, Gibbs, Spectrum, Thm 8A & 8B
│   │   └── Vendor/                     # Selectively ported zero-@[megatheorem] Apache-2.0 Fourier modules
│   ├── UCP/                            # EuclideanSobolev, CarlemanWeight, CoordAbsorption, GarrigueUCP, EuclideanH2, DischargeUCP
│   ├── FeynmanKac/                     # TorusHeatKernel, DiscreteTrotterBridge, TrotterSemigroupLimit, SingletPositivity
│   └── UnconditionalDFT.lean           # Unified unconditional re-exports for Thm 4E(1) & Thm 8B(1)–(4)
├── scripts/
│   ├── AxiomAudit.lean                 # Dual-gate Π-type/BinderInfo, import-all axiom, & source-scan verifier
│   └── lake-cache.toml                 # TauCeti R2 on-demand artifact cache configuration
├── docs/                               # Milestone 2 and Milestones 3 & 4 architecture specifications
├── .github/workflows/ci.yml            # Automated build and dual-gate audit CI
├── ARCHITECTURE.md                     # Five-pillar architecture & Milestone 1 specification
├── ROADMAP.md                          # Milestone schedule, acceptance gates & theorem unlock map
├── DECISIONS.md                        # Settled engineering, toolchain, cache & audit decisions
├── THIRD_PARTY.md                      # Upstream Apache-2.0 provenance audit & adaptation ledger
├── CITATION.cff                        # Software citation metadata
├── NOTICE                              # Apache-2.0 attribution notices
└── LICENSE                             # Apache License, Version 2.0
```

## Toolchain & Quickstart

Verified build configuration (pinned in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), and [scripts/lake-cache.toml](scripts/lake-cache.toml)):

- **Lean 4**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `leanprover-community/mathlib4` pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`)
- **TauCeti**: `TauCetiProject/TauCeti` pinned at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (`v4.36.0`), retrieved on demand via the `tauceti-trusted` R2 artifact cache ([scripts/lake-cache.toml](scripts/lake-cache.toml))
- **Compiler options**: Lean 4.36 `module` system, `autoImplicit = false`, `relaxedAutoImplicit = false`, `warn.sorry = true`, `warningAsError = true`

### Building Locally

```bash
# 1. Install elan (automatically selects leanprover/lean4:v4.36.0 from lean-toolchain)
#    https://github.com/leanprover/elan

# 2. Fetch prebuilt Mathlib .olean cache (avoids compiling Mathlib from source)
lake exe cache get

# 3. Fetch TauCeti R2 artifact cache mappings (avoids compiling TauCeti from source)
LAKE_CONFIG=scripts/lake-cache.toml lake cache get --mappings-only \
  --service=tauceti-trusted --package=TauCeti --repo=TauCetiProject/TauCeti

# 4. Build the library and audit executable (warnings are treated as errors)
LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=4 \
  lake build FormalChemPDE audit
```

### Dual-Gate Axiom, Contract & Source Audit

Run the built-in verifier ([scripts/AxiomAudit.lean](scripts/AxiomAudit.lean)):

```bash
LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=4 lake exe audit
```

This checks three independent gates in one pass:

1. **Gate (a1) — Full Π-type & `BinderInfo` contracts**: Verifies 163 headline declarations via `Meta.isDefEq` plus exact outer-Π `BinderInfo` matching (55 Milestone 1 + 71 Milestone 2 + 23 Pillar C + 7 Pillar D + 7 Joint Unconditional contracts).
2. **Gate (a2) — Recursive `import all` axiom & escape-hatch audit**: Verifies transitive axiom dependencies strictly within `{propext, Classical.choice, Quot.sound}` plus `isUnsafe = false` and `implemented_by = none` across all 467 compiled modules and 17,486 declarations (6,549 private): 36 core modules (7,763 decls), 2 vendor modules (167 decls), and 429 transitive `TauCeti` modules (9,556 decls).
3. **Gate (b) — Syntax-aware source scan**: Scans all 467 Lean source files (36 core + 2 vendor + 429 imported `TauCeti`) skipping comments and docstrings, confirming zero occurrences of `sorry`, `admit`, `axiom`, `megatheorem`, `native_decide`, `unsafe`, or `implemented_by`.

## Documentation

| Document | Contents |
|---|---|
| [ARCHITECTURE.md](ARCHITECTURE.md) | Verified build baseline, upstream Apache-2.0 disposition, Five-Pillar dependency DAG, Milestone 1 module specifications, and verification gates |
| [docs/MILESTONE2_ARCHITECTURE.md](docs/MILESTONE2_ARCHITECTURE.md) | Milestone 2 (Pillar B) upstream reuse architecture (`TauCeti` R2 cache and selective zero-`@[megatheorem]` ports), measure/Fourier normalization bridges, module specifications, and expanded audit design |
| [docs/MILESTONE3_AND_4_ARCHITECTURE.md](docs/MILESTONE3_AND_4_ARCHITECTURE.md) | Milestones 3 & 4 (Pillars C & D) architecture for pure-Cartesian $3N$-dim Garrigue Carleman UCP, discrete-time Trotter–Jensen periodic Feynman–Kac strict positivity, unconditional Theorem 4E(1) & 8B(1)–(4) closure, and `BinderInfo`-checked audit design |
| [ROADMAP.md](ROADMAP.md) | Milestone schedule (Milestones 1–7), acceptance gates, risk register, and unconditional theorem unlock map |
| [DECISIONS.md](DECISIONS.md) | Settled engineering, toolchain, cache, upstream dependency, and audit decisions |
| [THIRD_PARTY.md](THIRD_PARTY.md) | Provenance audit of upstream Apache-2.0 Lean 4 repositories, pinned commits, and the `@[megatheorem]` exclusion policy |
| [NOTICE](NOTICE) | Apache-2.0 attribution notices |
| [LICENSE](LICENSE) | Apache License, Version 2.0 |

## Related Projects

- [**FormalChem**](https://github.com/FormalChem/FormalChem) (`ChemPaperLib`): sister repository under the FormalChem organization providing a broad Lean 4 library of machine-checked chemistry across 19 scientific domains, companion papers with Zenodo DOIs, and frontier conjecture suites (including the Perdew–Sun, Atomic Ionization, and Lennard-Jones suites).

## Authorship & Attribution

`FormalChem-PDE` follows the FormalChem dual-record attribution convention:

- **Repository & AI-assisted formalization record**: `Gemini, Claude, GPT, DeepSeek, Keqin Hu` — explicitly crediting the AI-assisted formalization and independent cross-family review workflow alongside human architecture, verification oversight, and curation.
- **Academic & scholarly responsibility**: **Keqin Hu** (Oasis Era, `hkq@lvzhou.tech`) assumes full academic responsibility for claims, curation, and correspondence.

All upstream Apache-2.0 Lean 4 dependencies and selective ports are attributed with exact commit SHAs in [THIRD_PARTY.md](THIRD_PARTY.md) and [NOTICE](NOTICE).

## Citation

If you use `FormalChem-PDE` in your research, please cite it using [CITATION.cff](CITATION.cff).

## License

`FormalChem-PDE` is released under the **Apache License 2.0** (see [LICENSE](LICENSE)), compatible with Mathlib and the wider Lean 4 scientific ecosystem.
