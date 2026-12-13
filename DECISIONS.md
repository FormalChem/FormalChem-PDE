# FormalChem-PDE Engineering & Architecture Decisions

This document records the settled technical architecture, toolchain pinning, upstream dependency, licensing, and kernel-audit decisions for `FormalChem-PDE` (`v0.1.0-m4`).

## 1. Repository Scope & Licensing
- **Standalone open-source repository**: `FormalChem-PDE` (`https://github.com/FormalChem/FormalChem-PDE`) is maintained as an independent Apache-2.0 repository housing the Lean 4 library `FormalChemPDE`.
- **License & provenance compliance**: Every upstream dependency, clean-room adaptation, or selective port (all Apache-2.0) is pinned by exact commit SHA and attributed file-by-file in [THIRD_PARTY.md](THIRD_PARTY.md) and [NOTICE](NOTICE).

## 2. Kernel, Axiom & Compiler Invariants
- **Zero `sorry` and zero warnings**: `lakefile.toml` enforces `warn.sorry = true`, `warningAsError = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`, and `platformIndependent = true`.
- **Standard axioms only**: Every compiled declaration in `FormalChemPDE`—theorems, definitions, typeclass instances, private helpers, selectively ported vendor modules, and transitively imported `TauCeti` modules—must depend exclusively on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Banned constructs**: Zero `sorry`, zero `admit`, zero custom `axiom`, zero `@[megatheorem]` / `*.megatheoremAx`, zero `native_decide`, zero `unsafe`, and zero `implemented_by` escape hatches.
- **Lean 4.36 module system**: Every library file uses Lean 4.36's `module` header (`module`, `public import`, `public section`).
- **Smooth test functions**: All $C_c^\infty$ test functions and cutoffs use `ContDiff ℝ ∞` (never `ContDiff ℝ ⊤`, which denotes real-analytic functions in Mathlib `v4.36.0`).

## 3. Toolchain, Dependency Pinning & Artifact Cache
- **Lean toolchain**: `leanprover/lean4:v4.36.0` ([lean-toolchain](lean-toolchain)).
- **Mathlib pin**: `leanprover-community/mathlib4` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`), unpacked from prebuilt `.olean` artifacts via `lake exe cache get` (9,117 files; zero from-scratch Mathlib builds).
- **Milestone 1 pure-Mathlib baseline**: Pillar A (`ManyBody/`, `Coulomb/`, `DFT/`, and `Periodic/FiberOperatorSquare8A9.lean`) was built on Mathlib `fc4f59e5` alone—proving complex Friedrichs/Riesz self-adjoint representation, $L^2$ translation continuity for $H^1$ density, and arbitrary-Hilbert $\mathbb{T}^3$ Parseval directly—to keep incremental builds fast and establish an independent core before adding Layer-2 dependencies.
- **Milestone 2 `TauCeti` adoption & R2 artifact cache**: `TauCetiProject/TauCeti` (Apache-2.0) is pinned at commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (`v4.36.0`) in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json), with on-demand prebuilt `.olean` retrieval configured via [scripts/lake-cache.toml](scripts/lake-cache.toml) (`LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true`, `tauceti-trusted` R2 service; zero from-scratch Mathlib or `TauCeti` compilations).
- **Selective zero-`@[megatheorem]` vendor ports**: Two self-contained Apache-2.0 files from `google-deepmind/formal-papers` (`73c76b4ba5589d4214cc55baeacc7d3984d29c86`) were selectively ported without adding `FormalPapers` as a Lake dependency (preventing any transitive `@[megatheorem]` exposure):
  - `FormalChemPDE/Periodic/Vendor/TorusGaussianWindow.lean` (837 LOC, 59 declarations)
  - `FormalChemPDE/Periodic/Vendor/VectorTorusTransference.lean` (1,483 LOC, 108 declarations)
- **Milestones 3 & 4 zero new dependencies**: Both Pillar C (`FormalChemPDE/UCP/`) and Pillar D (`FormalChemPDE/FeynmanKac/`) were implemented cleanly on the existing Mathlib + R2-cached `TauCeti` stack. `scottnarmstrong/EscauriazaSereginSverak` remained reference-only (zero ported lines) and `scottnarmstrong/MarkovProcess` was rejected as a Lake dependency in favor of an elementary discrete-time Trotter–Jensen bridge on $\mathbb{T}^6$.

## 4. Verification & Audit Records
- **Dual-gate verifier (`scripts/AxiomAudit.lean`)**:
  - **Gate (a1)**: Full unapplied Π-type verification via `Meta.isDefEq` plus exact outer-Π `BinderInfo` matching (explicit, implicit, strictImplicit, instImplicit) across all headline contracts.
  - **Gate (a2)**: Recursive `import all` environment audit checking transitive axiom dependencies $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, `isUnsafe = false`, and `implemented_by = none` across all core, vendor, and transitively imported `TauCeti` declarations (including private declarations).
  - **Gate (b)**: Syntax-aware source scan across all `FormalChemPDE`, `Vendor/`, and imported `TauCeti` `.lean` files confirming zero forbidden tokens.
- **Milestone 2 verified baseline** (pre-publication build record): `lake build FormalChemPDE audit` exited 0 with 0 warnings (`18,997 jobs`); `lake exe audit` passed 126/126 Π-type contracts (55 Milestone 1 + 71 Milestone 2) across 371 modules (25 core, 2 vendor, 344 transitive `TauCeti`), 0 forbidden tokens.
- **Milestones 3 & 4 verified release baseline** (`v0.1.0-m4`): `LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=4 lake build FormalChemPDE audit` exited 0 with 0 warnings (`19,189 jobs`). `lake exe audit` passed **163/163** `BinderInfo`-checked Π-type contracts (55 Milestone 1 + 71 Milestone 2 preserved byte-for-byte + 23 Pillar C + 7 Pillar D + 7 Joint Unconditional, including unconditional Theorem 4E(1) on Garrigue $L^p + L^\infty$ ($p > 2$) and multi-center 3D Coulomb potentials while retaining Milestone 1's conditional theorem on full $L^{3/2} + L^\infty$, plus 100% unconditional Theorems 8B(1)–(4)). Gate (a2) confirmed transitive axiom union strictly `[propext, Classical.choice, Quot.sound]` (`unsafe = 0`, `implemented_by = 0`) across **467 modules / 17,486 declarations** (6,549 private): 36 core modules (7,763 declarations, 3,121 private), 2 vendor modules (167 declarations, 128 private), and 429 transitive `TauCeti` modules (9,556 declarations, 3,300 private); Gate (b) reported 0 forbidden tokens across all 467 source files.
- **Build & review discipline**: All builds run on standard CPU hardware (no GPU required). Every milestone passes independent architecture review, automated dual-gate kernel auditing, and independent code review prior to release.
