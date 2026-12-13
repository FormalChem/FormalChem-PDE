# FormalChemPDE Milestones 3 & 4 (Pillars C & D) Joint Architecture Specification

> **Status**: This document is the pre-implementation design specification for Milestones 3 & 4 (Pillars C & D). Both milestones have been completed and verified; see [ROADMAP.md](../ROADMAP.md) and [DECISIONS.md](../DECISIONS.md) for the current verified status and audit metrics.

This document is the canonical pre-implementation architecture specification for the joint parallel delivery of **Milestone 3 (Pillar C — Garrigue $3N$-dimensional coordinatewise $L^p_{\mathrm{loc}}$, $p > 2$, Carleman unique continuation)** and **Milestone 4 (Pillar D — $\mathbb{T}^3$ singular 3D Coulomb discrete-time Trotter–Jensen bridge Feynman–Kac strict positivity)** in `FormalChemPDE`. It extends [ARCHITECTURE.md](../ARCHITECTURE.md), [docs/MILESTONE2_ARCHITECTURE.md](MILESTONE2_ARCHITECTURE.md), and [DECISIONS.md](../DECISIONS.md), and serves as the technical specification for implementation, Gate (a1)/(a2)/(b) auditing, and independent code review.

Verified repository facts (as of the Milestone 2 baseline) are explicitly separated from planned Milestone 3 & 4 specifications throughout.

---

## 1. Mission, Scope & Settled Invariants

### 1.1 Joint Parallel Mission & Unconditional Closure Targets

Milestones 1 and 2 established all continuum $\mathbb{R}^{3N}$ and periodic $\mathbb{T}^3$ PDE, Calderón–Zygmund, spectral, thermal, and real-analytic inverse-problem machinery with **zero custom axioms**, isolating exactly two deferred `Prop` hypotheses:

1. **Pillar C (Milestone 3)**:
   - Pillar A (`FormalChemPDE/DFT/Theorem4E1.lean:45`): `HasUniqueContinuation (Ψ : H1As N qSpin)` (used in `X12_seminorm_eq_zero_iff_ae_const`, `X12QuotientNorm_eq_zero_iff`, and `X12QuotientAddGroupNorm`).
   - Pillar B (`FormalChemPDE/Periodic/Theorem8BHelpers.lean:46`): `HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam` (used in `theorem_8B2_ensemble_v_rep_converges`, `theorem_8B3_sequential_compactness` part 2, `theorem_8B3_boundary_and_connected_surjectivity`, `theorem_8B3_singlet_global_diffeo`, and `theorem_8B4_moreau_yosida_converges`).
2. **Pillar D (Milestone 4)**:
   - Pillar B (`FormalChemPDE/Periodic/Theorem8BHelpers.lean:61`): `HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam` (used in `singlet_groundState_is_unique_fermionic_groundState` and `theorem_8B3_singlet_global_diffeo`).

Because Pillar C (Cartesian $3N$-dimensional elliptic Carleman estimates + coordinatewise $L^p$ absorption + Lebesgue-density infinite-order vanishing + Euclidean Kato–Rellich $H^2_{\mathrm{as}}$ regularity) and Pillar D (explicit $\mathbb{T}^6$ periodic heat kernel + discrete Trotter–Jensen bridge + eigenbasis-Lipschitz Trotter/truncation semigroup convergence + Perron–Frobenius strict positivity) are mathematically disjoint, they develop **in parallel** starting from the Milestone 2 baseline, and converge in `FormalChemPDE/UnconditionalDFT.lean` to discharge **all** remaining Pillar A (Garrigue/Coulomb class) and Pillar B Theorem 8B(1)–(4) hypotheses unconditionally.

| Headline Theorem / Hypothesis | Milestone 1/2 Status | M3+M4 Target Status | Discharging Module |
|---|---|---|---|
| `HasUniqueContinuation` (Pillar A, `IsGarriguePotential` incl. `nuclearCoulomb`) | Explicit `Prop` parameter | **Discharged unconditionally** | `FormalChemPDE/UCP/EuclideanH2.lean` & `FormalChemPDE/UCP/DischargeUCP.lean` |
| `theorem_4E1_unconditional_garrigue` (stability + norm separation on `PotentialQuotient`) | Conditional on UCP (`L^{3/2}+L^\infty` preserved verbatim) | **Unconditional for $L^p + L^\infty$ ($p > 2$) & nuclear Coulomb** | `FormalChemPDE/UCP/DischargeUCP.lean` & `UnconditionalDFT.lean` |
| `HasPeriodicUniqueContinuation` (all $n, q \in \mathbb{N}$, $2 < p < 3$, $v \in L^p_0$, $w$ admissible, $\lambda \ge 0$) | Explicit `Prop` parameter | **Discharged unconditionally** | `FormalChemPDE/UCP/DischargeUCP.lean` |
| `theorem_8B2_ensemble_v_rep_converges` (uniqueness + full-net $\beta \to \infty$ strong $L^p_0$ convergence) | Conditional on `HasPeriodicUniqueContinuation` | **Unconditional** | `FormalChemPDE/UCP/DischargeUCP.lean` & `UnconditionalDFT.lean` |
| `theorem_8B3_sequential_compactness` (full sequence convergence) & `theorem_8B3_boundary_and_connected_surjectivity` | Conditional on `HasPeriodicUniqueContinuation` | **Unconditional** | `FormalChemPDE/UCP/DischargeUCP.lean` & `UnconditionalDFT.lean` |
| `theorem_8B4_moreau_yosida_converges` (strong $L^p_0$ convergence $v_\varepsilon \to v_*$ as $\varepsilon \downarrow 0$) | Conditional on `HasPeriodicUniqueContinuation` | **Unconditional** | `FormalChemPDE/UCP/DischargeUCP.lean` & `UnconditionalDFT.lean` |
| `HasStrictPositivitySingletGroundState` ($N = 2$, $2 < p < 3$, $w = G_{\mathbb{T}^3}$ or even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$, $\lambda \ge 0$) | Explicit `Prop` parameter | **Discharged unconditionally** | `FormalChemPDE/FeynmanKac/SingletPositivity.lean` |
| `theorem_8B3_singlet_global_diffeo` (interacting $N = 2$ spin-singlet global real-analytic diffeomorphism $L^p_0 \xrightarrow{\sim} \mathcal{W}_+$) | Conditional on UCP + Singlet Positivity | **Unconditional** | `FormalChemPDE/UnconditionalDFT.lean` |

### 1.2 Settled Kernel, Toolchain, Audit & Scope Invariants

1. **Zero-escape kernel invariants** ([DECISIONS.md](../DECISIONS.md)):
   - Zero `sorry`, zero `admit`, zero custom `axiom`, zero `@[megatheorem]` / `*.megatheoremAx`, zero `native_decide`, zero `unsafe`, zero `implemented_by`.
   - Every exported declaration in `FormalChemPDE` (plus vendored modules and all transitively imported `TauCeti` modules via `import all`) must depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
   - Lean 4.36 `module` syntax (`module`, `public import`, `public section`), `autoImplicit = false`, `relaxedAutoImplicit = false`, `warn.sorry = true`, `warningAsError = true`.
   - Smooth test functions and cutoffs **always** use `ContDiff ℝ ∞` (never `ContDiff ℝ ⊤`, which means real-analytic in Mathlib `fc4f59e5`).
2. **Frozen toolchain & R2 `.olean` cache pre-flight**:
   - `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `TauCeti` `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` with on-demand R2 `.olean` artifact cache (`LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true`; **zero** from-scratch Mathlib or `TauCeti` builds).
   - **Cache pre-flight**: Before implementation begins, run `LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true lake cache get --mappings-only` and verify R2 `.olean` retrieval and 3-axiom `[propext, Classical.choice, Quot.sound]` cleanliness for every newly imported `TauCeti` module (`LinearPMap.Eigenbasis`, `LinearPMap.SelfAdjointMaximal`, `Poincare.Wirtinger.Sobolev`, and `Wkp.Laplacian` only if used), avoiding unnecessary heavy `TauCeti` imports wherever Mathlib suffices.
   - Standard CPU/RAM build environment (default `LEAN_NUM_THREADS=4`, no GPU required).
3. **Contract preservation & Gate (a1) outer-Π `BinderInfo` upgrade**:
   - All **126 existing Gate (a1) contracts** in `scripts/AxiomAudit.lean` (55 Milestone 1 + 71 Milestone 2) are preserved verbatim with zero breaking changes to any Milestone 1 or Milestone 2 declaration signature.
   - During final audit integration, `scripts/AxiomAudit.lean`'s `#audit_type` elaborator is upgraded to verify **both** `Meta.isDefEq actual expected` **and** matching outer Π `BinderInfo` (explicit / implicit / strictImplicit / instImplicit across the outer Π-telescope of `actual` and `expected`), eliminating silent binder-visibility regressions while keeping all 126 existing contracts verbatim.
   - Milestone 3 + 4 adds full unapplied Π-type contracts for every headline theorem in `FormalChemPDE/UCP/`, `FormalChemPDE/FeynmanKac/`, and `FormalChemPDE/UnconditionalDFT.lean` (Section 5.1).
4. **Clean deferral boundary (Milestones 5–6)**:
   - Companion-manuscript follow-up items — specifically Theorem 8D and open-$\mathbb{R}^3$ Theorems 9A–9C (alongside Pillar E: Agmon exponential decay, Simon C.1.2, Goto radial virial, Theorems 4E(2)–(3), 4F, and 8C) — are explicitly deferred to **Milestones 5–6**, where they will build directly on M3+M4's unconditional exports.
5. **Milestone 2 documentation cleanup & attribution sync**:
   - Update `ROADMAP.md` to record the verified Milestone 2 baseline and M3+M4 verification status.
   - Tighten the docstring at `FormalChemPDE/Periodic/Theorem8BThermal.lean:202-203` so it accurately states that `theorem_8B1_global_thermal_diffeo` proves the global real-analytic diffeomorphism for `centeredGibbsDensityMap` onto `centeredDensityConeWPlus` (noting that the `canonicalGibbsDensityMap` / `DensityConeWPlus` version follows by the constant-density translation `constW2p ((n+1)/torusVol)`).
   - Add row 7 (`scottnarmstrong/MarkovProcess`) to `THIRD_PARTY.md` and update `NOTICE` if any upstream snippet is selectively ported.

---

## 2. External Practice Disposition (Upstream Audit, 2026-12-13)

An upstream repository and literature audit was conducted on **2026-12-13** across all six existing [THIRD_PARTY.md](../THIRD_PARTY.md) entries, a seventh candidate (`scottnarmstrong/MarkovProcess`), installed packages (`mathlib` `fc4f59e5`, `TauCeti` `d91980bd`), and mathematical PDE/spectral-theory references.

### 2.1 Bounded Web Search Queries & Primary Counter-Evidence (2026-12-13)

- **Query 1**: `"Garrigue" "Unique continuation for many-body" "1804.07564" OR "1901.03207" Carleman`
  - **Findings & counter-evidence**: Confirmed that Garrigue (2018 rev., *MPAG* 21:27, `arXiv:1804.07564`) proves $N$-independent many-body strong UCP for $v, w \in L^p_{\mathrm{loc}}(\mathbb{R}^d)$ ($p > \max(2d/3, 2)$) and Garrigue (2020, *Doc. Math.* 25:869–898, `arXiv:1901.03207`) extends the framework to Pauli Hamiltonians using **fractional Carleman estimates** (fractional Laplacian / Bessel-potential weights). Counter-evidence against directly translating Garrigue's fractional Carleman proof into Lean: Mathlib `fc4f59e5` lacks fractional Bessel-potential / mixed-norm Carleman machinery, whereas our Pillar C uses the elementary Cartesian $H^2$ Rellich commutator with the $r^{1+\varepsilon/2}$ weight and 3D Fourier Cauchy–Schwarz Agmon/Hölder interpolation, covering the exact $p > 2$ regime ($d = 3$) without fractional-derivative or Besov infrastructure.
- **Query 2**: `"scottnarmstrong" "MarkovProcess" OR "EscauriazaSereginSverak" Lean 4 Feynman Kac Carleman`
  - **Findings & counter-evidence**: Confirmed that `scottnarmstrong/MarkovProcess` constructs continuous-path Markov/Feller processes and **Feynman–Kac semigroups for bounded potentials** on locally compact Polish spaces (primary counter-evidence: does not cover singular 3D Coulomb potentials $G_{\mathbb{T}^3} \notin L^\infty$, and carries a separate toolchain and heavy stochastic-process dependency stack); confirmed that `scottnarmstrong/EscauriazaSereginSverak` targets 3D Navier–Stokes backward uniqueness via parabolic half-space Carleman estimates on Lean `v4.35.0-rc2` (incompatible with our `v4.36.0` `module` toolchain and elliptic radial singular weight).
- **Local `TauCeti` / Mathlib counter-evidence**: Inspecting installed `.lake/packages/TauCeti` confirmed that `TauCeti.Analysis.InnerProductSpace.Variational.Spectrum` is restricted to **real** Hilbert spaces (cannot be applied directly to complex `L2ScalarTorus2`), whereas `TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis` (`:113`) natively produces a complex `HilbertBasis` with real eigenvalues for self-adjoint operators with compact resolvent; inspecting `.lake/packages/mathlib` confirmed that `Complex.tsum_exp_neg_quadratic` (`Mathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean:84`) supplies 1D periodic Gaussian Poisson summation directly without importing `TauCeti.Analysis.Fourier.PoissonSummation`.

### 2.2 Complete Upstream Disposition Matrix (All 6 `THIRD_PARTY.md` Entries + Candidate 7 + Literature)

| # | Upstream Repository / Source | Pinned Version / Ref | License | Relevant Modules / Content Audited | Disposition in M3+M4 | Rationale |
|---|---|---|---|---|---|---|
| 1 | **`TauCeti`** (`TauCetiProject/TauCeti`) | Tag `v4.36.0`, `d91980bd` | Apache-2.0 | `LinearPMap/KatoRellich.lean` (`:118`), `LinearPMap/SelfAdjointMaximal.lean` (`:29`), `LinearPMap/Eigenbasis.lean` (`:113`), `Poincare/Wirtinger/Sobolev.lean` (`:193`); audited & **avoided** where Mathlib suffices: `Fourier/PoissonSummation.lean`, `Variational/Spectrum.lean` (real-only), `PDE/Caccioppoli/Basic.lean`, `Semigroups/*`, `Wkp/Laplacian.lean` (optional only if verified lightweight) | **`adopted`** (already installed via R2 cache) | Exact `v4.36.0` / Mathlib `fc4f59e5` match, 0 `@[megatheorem]`, 3-axiom clean. Supplies Kato–Rellich (`IsSelfAdjoint.add_of_isRelativelyBounded`), self-adjoint maximality (`eq_of_le_of_isSelfAdjoint`), complex compact-resolvent eigenbasis (`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`), and subcritical Sobolev–Poincaré on convex balls (`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_measure_rpow_of_convex`). Unnecessary heavy `TauCeti` imports are deliberately avoided wherever Mathlib suffices. |
| 2 | **`PaperLib`** (`google-deepmind/formal-papers`) | Tag `v4.36.0`, `73c76b4b` | Apache-2.0 | Milestone 2 selective ports (`TorusGaussianWindow.lean`, `VectorTorusTransference.lean`); blanket dependency audited | **`excluded`** as a blanket dependency (M2 selective ports preserved; no new M3+M4 ports) | `@[megatheorem]` (`*.megatheoremAx`) contamination risk and `cslib` bloat; no additional selective ports are needed for Milestones 3 or 4. |
| 3 | **`EllipticRegularityLean`** (`scottnarmstrong/EllipticRegularityLean`) | Branch `main`, `1e29da02` | Apache-2.0 | `CZStatements/*`, `PDEFoundation/*` (Lean `v4.35.0-rc2`) | **`reference-only`** | Incompatible Lean toolchain (`v4.35.0-rc2` vs. `v4.36.0` `module` system); not added as a Lake dependency. |
| 4 | **`EscauriazaSereginSverak`** (`scottnarmstrong/EscauriazaSereginSverak`) | Branch `main`, `ae1a0e46` | Apache-2.0 | `ESS/Statements/CarlemanHalfSpace.lean`, `ESS/Linear/*` (Lean `v4.35.0-rc2`) | **`reference-only`** | Incompatible Lean toolchain (`v4.35.0-rc2` vs. `v4.36.0`) and parabolic half-space Carleman weights, whereas Pillar C requires an elliptic radial $3N$-dim singular weight $\varphi_\varepsilon(r) = -\ln r + \frac{1}{\varepsilon} r^\varepsilon$ with coordinatewise $L^p$ absorption. |
| 5 | **`openai/math`** (`openai/math`) | Commit `231fff3d` (PRs `#275` & `#263`) | Apache-2.0 | `RegularizedHardyField.lean`, `HardyMollifier.lean` (Lean `v4.34.1`) | **`clean-room adaptation`** (M1 `Hardy3D.lean` only; no new M3+M4 imports) | Incompatible Lean toolchain (`v4.34.1`); Milestone 1 already adapted the regularized Hardy divergence technique cleanly in `FormalChemPDE/Coulomb/Hardy3D.lean`. |
| 6 | **`lieb-oxford-lean-archive`** (`scatterer/lieb-oxford-lean-archive`) | Tag `v1.1`, `c44dd4d5` | Apache-2.0 | `LO1486_Quantum.lean`, `LO1486_Coulomb.lean`, `LO1486_CoulombPot.lean` (Lean `v4.36.0`) | **`reference-only`** | Reference for Coulomb potential and spinor conventions; contains neither many-body Carleman UCP nor periodic Feynman–Kac positivity. |
| 7 | **`MarkovProcess`** (`scottnarmstrong/MarkovProcess`) | Branch `main` | Apache-2.0 | Continuous-path Markov processes & bounded-potential Feynman–Kac semigroups | **`rejected`** as a Lake dependency (logged as row 7 in `THIRD_PARTY.md`) | Separate toolchain and heavy infinite-dimensional path-space Markov infrastructure targeting bounded potentials only. Our elementary discrete-time Trotter–Jensen bridge on $\mathbb{T}^6$ uses finite-dimensional Tonelli integrals, handles singular 3D Coulomb $w = G_{\mathbb{T}^3}$ directly, and requires zero Wiener-measure machinery. |
| 8 | **Mathematical Literature Baselines** | Garrigue (2018 rev., *MPAG* 21:27, `arXiv:1804.07564`); Garrigue (2020, *Doc. Math.* 25:869–898, `arXiv:1901.03207`); de Figueiredo–Gossez (1992); Reed–Simon Vol. IV Thms. XIII.43–44 | Public math literature | Many-body Carleman UCP for $v, w \in L^p_{\mathrm{loc}}(\mathbb{R}^3)$ ($p > 2$); positive-measure $\implies$ infinite-order vanishing; positivity-improving semigroups & Perron–Frobenius simplicity; discrete Trotter–Jensen bridge lower bound | **Primary proof blueprint** | Whereas Garrigue (2018 rev. / 2020) uses fractional Carleman estimates (fractional-order weights), our Pillar C uses the elementary Cartesian $H^2$ Rellich commutator with the $r^{1+\varepsilon/2}$ weight and 3D Fourier Cauchy–Schwarz Agmon/Hölder interpolation, covering the exact $p > 2$ regime (including 3D Coulomb $p \in (2, 3)$) without fractional-derivative or Besov infrastructure. |

### 2.3 Verified Reusable Mathlib `fc4f59e5`, `TauCeti`, & Milestone 1–2 APIs

- **Mathlib `fc4f59e5`**: `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div` / `VitaliFamily.ae_tendsto_measure_inter_div` (Lebesgue density points), `ConvexOn.map_integral_le` (Jensen's inequality), `Complex.tsum_exp_neg_quadratic` (`Mathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean:84`, 1D periodic Gaussian Poisson summation with $a = t/(2\pi)$ and $b = ix/(2\pi)$), `Real.fourier_eq` (`Mathlib/Analysis/Fourier/FourierTransform.lean:434`), and `SchwartzMap.integral_norm_sq_fourier` (`Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean:309`).
- **`TauCeti` `d91980bd`** (minimal verified set): `IsSelfAdjoint.add_of_isRelativelyBounded` (`LinearPMap/KatoRellich.lean:118`), `LinearPMap.eq_of_le_of_isSelfAdjoint` (`LinearPMap/SelfAdjointMaximal.lean:29`), `IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent` (`LinearPMap/Eigenbasis.lean:113`), `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_measure_rpow_of_convex` (`Poincare/Wirtinger/Sobolev.lean:193`).
- **Milestone 1**: `Config.volume_preserving_equivSplit`, `volume_particlePos_eq_const`, `volume_particlePos_eq_particlePos`, `SobolevL6.sobolev_L6_L2_coord` (`:440`), `SobolevL6.invNorm_ae` (`:131`), `PotentialSpaceV.invNorm`, `FormBoundedPotential.ofPotentialSpaceV`, `FormBoundedPotential.nuclearCoulomb`, `coulombHamiltonian`, `manyBodyForm`, `ClosedSemiboundedForm.associatedOp_mem_domain_iff` (`ClosedFormSelfAdjoint.lean:427`), `ClosedSemiboundedForm.associatedOp_eq_of_same_form` (`ClosedFormSelfAdjoint.lean:456`), `IsGroundState`, `HasUniqueContinuation`.
- **Milestone 2**: `lebesgueTorus3`, `lebesgueTorus3N`, `CalderonZygmundTorus3.euclideanToTorus3` (`:1772`), `SobolevTorus3.periodCube` (`:1342`), `scalarFourierTorus2`, `scalarTwoBodyKinetic`, `periodicScalarTwoBodyHamiltonian`, `periodicScalarTwoBodyHamiltonian_isSelfAdjoint`, `periodicScalarTwoBodyHamiltonian_domain_eq_H2`, `periodicScalarTwoBodyHamiltonian_graph_form_bounds`, private `scalarPotential_relativeBound` (`PeriodicManyBody.lean:2419`) & private `form_lower_from_relative_bound` (`PeriodicManyBody.lean:2847`) via `import all`, private `singlet_graph` (`Theorem8BHelpers.lean:795`) & private `singlet_norm_density` (`Theorem8BHelpers.lean:818-833`) via `import all`, `eigenstate_density_mem_PeriodicW2p`.

### 2.4 R2 `.olean` Cache Pre-Flight Check

Before starting Milestone 3 & 4 module implementation, execute a mandatory **cache pre-flight check**:
1. Run `LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true lake cache get --mappings-only` to confirm R2 cache index availability.
2. Verify R2 `.olean` retrieval (zero from-scratch compilation) and 3-axiom `[propext, Classical.choice, Quot.sound]` compliance for every newly imported `TauCeti` module (`LinearPMap.Eigenbasis`, `LinearPMap.SelfAdjointMaximal`, `Poincare.Wirtinger.Sobolev`, and `Wkp.Laplacian` only if adopted over pure Mathlib weak derivatives).
3. Avoid importing any heavy `TauCeti` module (`Fourier.PoissonSummation`, `Variational.Spectrum`, `PDE.Caccioppoli.Basic`, `Semigroups.*`) where Mathlib or a direct elementary proof already suffices.

---

## 3. Pillar C Detailed Mathematical Proof Architecture (`FormalChemPDE/UCP/`)

Pillar C proves Garrigue's $3N$-dimensional unique continuation theorem for **local** $H^2_{\mathrm{loc}}(\mathbb{R}^{3N}; \mathbb{C})$ solutions of
$$-\frac{1}{2}\Delta u + \left(\sum_{j=1}^N v(x_j) + \lambda \sum_{1 \le i < j \le N} w(x_i - x_j)\right) u = E u \qquad \text{a.e. on } \mathbb{R}^{3N},$$
with $v, w \in L^p_{\mathrm{loc}}(\mathbb{R}^3; \mathbb{R})$ for some $p \in (2, \infty]$. Formulating the core theorem for **$H^2_{\mathrm{loc}}(\mathbb{R}^{3N}; \mathbb{C})$** (rather than global $H^2(\mathbb{R}^{3N})$) is an essential architectural unification: it simultaneously serves Pillar A (global eigenstates in $H^2(\mathbb{R}^{3N}) \subset H^2_{\mathrm{loc}}(\mathbb{R}^{3N})$) and Pillar B ($2\pi$-periodic pullbacks $\tilde u = u_\sigma \circ \mathrm{torusCover}\,(n+1) \in H^2_{\mathrm{loc}}(\mathbb{R}^{3(n+1)})$) with one theorem.

---

### 3.0 `FormalChemPDE/UCP/EuclideanSobolev.lean` (Shared Pillar C Sobolev Base)

To eliminate duplicate weak-derivative definitions and ensure zero cross-import between `CarlemanWeight.lean` and `CoordAbsorption.lean`, `EuclideanSobolev.lean` is the **sole owner** of all shared complex-valued Euclidean Sobolev definitions and basic compatibility lemmas for Pillar C (depending only on M1 `Config` + Mathlib weak-derivative integration-by-parts definitions; `TauCeti.Analysis.Sobolev.Wkp.Laplacian` is optional and avoided unless verified lightweight during cache pre-flight):

- **Core definitions**:
  - `weakLaplacian (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : EuclideanSpace ℝ (Fin d) → ℂ` (canonical complex-valued weak Laplacian defined via integration by parts against `ContDiff ℝ ∞` compactly supported test functions, equal to `0` if none exists) and weak gradient `weakGrad`;
  - `IsGlobalH2 (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop` ($u$, $\nabla u$, $\Delta u \in L^2(\mathbb{R}^d; \mathbb{C})$ with weak derivatives matching distributional integration by parts);
  - `IsLocalH2 (N : ℕ) (u : Config N → ℂ) : Prop` (every bounded open ball $B_R(X_0)$ has $u, \nabla u, \Delta u \in L^2(B_R(X_0); \mathbb{C})$ satisfying weak-derivative integration by parts against $C_c^\infty(B_R(X_0))$);
  - `IsAnnulusH2 (d : ℕ) (δ R : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop` (`IsGlobalH2 d u` with $u = 0$ a.e. outside the closed annulus $\{\delta \le \|x\| \le R\}$);
  - `IsShiftedAnnulusH2 (N : ℕ) (X₀ : Config N) (δ R : ℝ) (u : Config N → ℂ) : Prop` (the translate $X \mapsto u(X + X_0)$ satisfies `IsAnnulusH2 (3 * N) δ R` under the canonical `LinearIsometryEquiv` `configEquivEuclidean N : Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * N))`);
  - `LocallyMemLp (f : Pos3 → ℝ) (p : ℝ≥0∞) (μ : Measure Pos3) : Prop` ($\forall x_0, \forall R > 0,\, \mathrm{MemLp}\, f\, p\, (\mu.\mathrm{restrict}\, (\mathrm{Metric.ball}\, x_0\, R))$);
  - `schrodingerResidual (N : ℕ) (v w : Pos3 → ℝ) (lam E : ℝ) (u : Config N → ℂ) (X : Config N) : ℂ` ($-\frac{1}{2} \Delta u(X) + \big(\sum_j v(x_j) + \lambda \sum_{i < j} w(x_i - x_j) - E\big) u(X)$).
- **Shared lemmas**:
  - Weak-derivative and weak-Laplacian a.e. uniqueness (`weakLaplacian_unique`) via `AEEqOfIntegralContDiff`;
  - Restriction compatibility (`IsGlobalH2.toIsLocalH2`, `IsAnnulusH2.toIsGlobalH2`, localization $\chi u \in \mathrm{IsShiftedAnnulusH2}$ for `ContDiff ℝ ∞` annular cutoff $\chi$, and translation/isometry invariance of `weakLaplacian` via `configEquivEuclidean N`);
  - Monotonicity of `LocallyMemLp` in exponent ($p_1 \le p_2 \implies \mathrm{LocallyMemLp}\, f\, p_2\, \mathrm{volume} \to \mathrm{LocallyMemLp}\, f\, p_1\, \mathrm{volume}$, including $p_2 = \top$).

---

### 3.1 `FormalChemPDE/UCP/CarlemanWeight.lean`

Depends on `EuclideanSobolev.lean` (keeping `carlemanWeight` in `CarlemanWeight.lean`; zero import from `CoordAbsorption.lean`).

**Design principle**: Work **purely in Cartesian coordinates** on $\mathbb{R}^d \setminus \{0\}$ ($d \ge 3$, specifically `EuclideanSpace ℝ (Fin d)` bridged to `Config N` via `EuclideanSobolev.lean`'s `configEquivEuclidean N`) equipped with the dilation-invariant measure $d\mu_d(x) := r^{-d}\,dx$ ($r := \|x\|$), completely avoiding spherical coordinates, manifolds, or $\mathbb{S}^{d-1}$ Laplace–Beltrami operators.

#### Step 1: Singular Radial Weight and Euler Operator
Fix $d \ge 3$ and $0 < \varepsilon \le \frac{1}{2}$. Define `carlemanWeight ε r := -Real.log r + (1 / ε) * r ^ ε` on $\mathbb{R}^d \setminus \{0\}$:
$$\varphi_\varepsilon(r) := -\ln r + \frac{1}{\varepsilon} r^\varepsilon \qquad (r = \|x\| > 0).$$
In the logarithmic variable $t := -\ln r$ ($r = e^{-t}$), $\tilde\varphi(t) = t + \frac{1}{\varepsilon} e^{-\varepsilon t}$. Introduce the Cartesian radial Euler operator
$$D := -x \cdot \nabla = -\sum_{k=1}^d x_k \partial_k.$$
Since $D(-\ln r) = 1$, for every smooth radial function $F(x) = f(-\ln \|x\|)$ we have $D F(x) = f'(-\ln \|x\|)$. On any $r > 0$:
$$\varphi' := D\varphi_\varepsilon = 1 - r^\varepsilon, \qquad \varphi'' := D^2\varphi_\varepsilon = \varepsilon r^\varepsilon, \qquad \varphi''' = -\varepsilon^2 r^\varepsilon, \qquad \varphi'''' = \varepsilon^3 r^\varepsilon = \varepsilon^2 \varphi'',$$
and on $0 < r \le R$ with $R^\varepsilon \le \frac{1}{2}$, $\varphi' \in [\frac{1}{2}, 1)$ and $\varphi'' \in (0, \frac{\varepsilon}{2}]$.
Crucial Cartesian integration-by-parts identities on **all** $C_c^\infty(\mathbb{R}^d \setminus \{0\}; \mathbb{C})$ in $L^2(d\mu_d)$ (where $d\mu_d = r^{-d}\,dx$):
1. **Exact skew-symmetry of $D$**: Since $\operatorname{div}(r^{-d} x) = \sum_{k=1}^d (r^{-d} - d r^{-d-2} x_k^2) = 0$ on $\mathbb{R}^d \setminus \{0\}$, integration by parts yields
   $$\langle D f, g \rangle_{L^2(r^{-d}\,dx)} = -\langle f, D g \rangle_{L^2(r^{-d}\,dx)} \qquad (D^* = -D).$$
2. **Conjugation of $r^2 \Delta$**: Set $c_d := \frac{d - 2}{2} \ge \frac{1}{2}$ and define the symmetric divergence-form operator $L v := r^d \operatorname{div}(r^{2-d} \nabla v) = r^2 \Delta v + 2 c_d D v$. Using $\Delta(r^{-c_d}) = -c_d^2 r^{-c_d - 2}$, for $v := r^{c_d} u$ we obtain the exact pointwise identity:
   $$r^2 \Delta u = r^{-c_d}\big(L v - c_d^2 v\big).$$
3. **Exact commutators of $L$**:
   - $[r^2 \Delta, D] = 0$ (verified directly by expanding $\Delta(x \cdot \nabla w) = 2\Delta w + x \cdot \nabla(\Delta w)$ and $x \cdot \nabla(r^2 \Delta w) = 2r^2 \Delta w + r^2 x \cdot \nabla(\Delta w)$), hence **$[L, D] = 0$**.
   - For any smooth radial function $\psi(x) = \tilde\psi(-\ln r)$, $\nabla \psi = -(D\psi) r^{-2} x$ and $L \psi = r^d \operatorname{div}(-(D\psi) r^{-d} x) = D^2 \psi$, hence:
     $$[L, \psi] w = 2(D\psi) Dw + (D^2 \psi) w.$$

#### Step 2: Exact Cartesian Rellich Commutator Identity (Unrestricted on $C_c^\infty(\mathbb{R}^d \setminus \{0\})$)
For **every** $u \in C_c^\infty(\mathbb{R}^d \setminus \{0\}; \mathbb{C})$ (requiring **no** $r^\varepsilon \le \frac{1}{2}$ bound for the algebraic identity itself!) and $\tau \ge 1$, set $g := e^{\tau\varphi_\varepsilon} u$ and $w := r^{c_d} g = r^{c_d} e^{\tau\varphi_\varepsilon} u$. Define
$$P_\tau w := e^{\tau\varphi_\varepsilon}\big(L(e^{-\tau\varphi_\varepsilon} w) - c_d^2 e^{-\tau\varphi_\varepsilon} w\big) = r^{c_d + 2} e^{\tau\varphi_\varepsilon} \Delta u.$$
Because $2(c_d + 2) - d = (d - 2) + 4 - d = 2$, we have the exact $L^2$-norm identity
$$\|P_\tau w\|_{L^2(r^{-d}\,dx)}^2 = \int_{\mathbb{R}^d} r^2 e^{2\tau\varphi_\varepsilon(r)} |\Delta u(x)|^2\, dx = \|r e^{\tau\varphi_\varepsilon} \Delta u\|_{L^2(\mathbb{R}^d)}^2.$$
Expanding $\operatorname{div}\!\big(e^{-\tau\varphi_\varepsilon}(r^{2-d}\nabla w + \tau\varphi' r^{-d} x\, w)\big)$ using $\operatorname{div}(F r^{-d} x) = -r^{-d} D F$ splits $P_\tau = S + A$ into exact symmetric and skew-symmetric parts in $L^2(r^{-d}\,dx)$:
$$S w := L w + \big(\tau^2 (\varphi')^2 - c_d^2\big) w \quad (S^* = S), \qquad A w := -2\tau \varphi' D w - \tau \varphi'' w = -\tau(\varphi' D + D \varphi') w \quad (A^* = -A).$$
Expanding $\|P_\tau w\|^2 = \|Sw\|^2 + \|Aw\|^2 + \langle [S, A] w, w \rangle$ yields:
- $[L, A] = -2\tau(2\varphi'' D^2 + \varphi''' D) - \tau(2\varphi''' D + \varphi'''') = -4\tau D(\varphi'' D) - \tau \varphi''''$, so
  $$\langle [L, A] w, w \rangle_{L^2(r^{-d}\,dx)} = \int_{\mathbb{R}^d} \big(4\tau \varphi'' |Dw|^2 - \tau \varphi'''' |w|^2\big) r^{-d}\, dx.$$
- $[\tau^2(\varphi')^2 - c_d^2, A] = 2\tau \varphi' D\big(\tau^2(\varphi')^2\big) = 4\tau^3 (\varphi')^2 \varphi''$.

Now shift $\|Sw\|^2$ by completing the square with $\beta := \tau \varphi''$:
$$\|Sw\|^2 = \|Sw + \tau\varphi'' w\|^2 - 2\operatorname{Re}\langle Sw, \tau\varphi'' w \rangle - \|\tau\varphi'' w\|^2.$$
Integration by parts in $-2\operatorname{Re}\langle L w, \tau\varphi'' w \rangle = 2\tau \int \varphi'' r^{2-d} |\nabla w|^2\,dx + \tau \int r^{2-d} \nabla\varphi'' \cdot \nabla(|w|^2)\,dx = 2\tau \int \varphi'' r^{2-d} |\nabla w|^2\,dx - \tau \int \varphi'''' |w|^2 r^{-d}\,dx$ gives the **exact Cartesian Rellich commutator identity** on all $C_c^\infty(\mathbb{R}^d \setminus \{0\}; \mathbb{C})$:
$$\|P_\tau w\|_{L^2(r^{-d}\,dx)}^2 = \|Sw + \tau\varphi'' w\|_{L^2(r^{-d}\,dx)}^2 + \|Aw\|_{L^2(r^{-d}\,dx)}^2 + \int_{\mathbb{R}^d} \Big(4\tau \varphi'' r^{-d} |Dw|^2 + 2\tau \varphi'' r^{2-d} |\nabla w|^2 + Q_{\tau,\varepsilon}(r)\, r^{-d} |w|^2\Big)\, dx,$$
where the zeroth-order coefficient is
$$Q_{\tau,\varepsilon}(r) := 2\tau^3 (\varphi')^2 \varphi'' + 2\tau c_d^2 \varphi'' - 2\tau \varphi'''' - \tau^2 (\varphi'')^2 = \tau \varphi''\Big(2\tau^2 (\varphi')^2 + 2 c_d^2 - 2\varepsilon^2 - \tau \varphi''\Big).$$
*(Sanity check against polar form: since $|\nabla w|^2 = r^{-2}|Dw|^2 + |\nabla_{\mathbb{S}^{d-1}} w|^2/r^2$, $4\tau\varphi'' r^{-d}|Dw|^2 + 2\tau\varphi'' r^{2-d}|\nabla w|^2 = 6\tau\varphi'' |w_t|^2 r^{-d} + 2\tau\varphi'' |\nabla_\omega w|^2 r^{-d}$, matching the classical polar Carleman identity verbatim without touching $\mathbb{S}^{d-1}$.)*

#### Step 3: Exact-Identity Mollification Limit FIRST, THEN Positivity on $|x| \le R$
**Critical boundary handling at $R^\varepsilon = \frac{1}{2}$**: Because mollifying $u \in \mathrm{IsAnnulusH2}\, d\, \delta\, R$ expands its support slightly beyond radius $R$ (where $(R + \eta)^\varepsilon > \frac{1}{2}$ when $R^\varepsilon = \frac{1}{2}$), we **do NOT** apply the positivity bound before mollifying:
1. **Pass the exact Rellich commutator identity to the $H^2$ limit FIRST**: Fix $0 < \eta_0 < \delta / 2$ and the slightly larger fixed compact annulus $A_{\delta/2, R + \eta_0} := \{x : \delta/2 \le \|x\| \le R + \eta_0\} \subset \mathbb{R}^d \setminus \{0\}$. On $A_{\delta/2, R + \eta_0}$, all weight factors $r, r^{c_d}, e^{\tau\varphi_\varepsilon(r)}, \varphi', \varphi'', Q_{\tau,\varepsilon}(r)$ and their derivatives of order $\le 2$ are smooth (`ContDiff ℝ ∞`) and uniformly bounded. Standard mollification produces $u_k \in C_c^\infty(A_{\delta/2, R + \eta_0}; \mathbb{C})$ converging to $u$ in $H^2(\mathbb{R}^d)$ (hence $(w_k, Dw_k, \nabla w_k, Sw_k, Aw_k, P_\tau w_k) \to (w, Dw, \nabla w, Sw, Aw, P_\tau w)$ in $L^2(r^{-d}\,dx)$). Passing $k \to \infty$ transfers the **exact Step 2 identity** to $u$, where every integrand vanishes a.e. outside the original support $A_{\delta, R} = \{\delta \le \|x\| \le R\}$.
2. **THEN apply the positive coefficient lower bounds on $|x| \le R$**: Now on the original support $0 < r \le R$ where $d \ge 3$, $0 < \varepsilon \le \frac{1}{2}$, $R^\varepsilon \le \frac{1}{2}$ (including the boundary case $R^\varepsilon = \frac{1}{2}$!), and **every** $\tau \ge 1$:
   - $2\tau^2 (\varphi')^2 \ge 2\tau^2 \cdot \frac{1}{4} = \frac{1}{2}\tau^2$;
   - $2 c_d^2 - 2\varepsilon^2 \ge 2\cdot\frac{1}{4} - 2\cdot\frac{1}{4} = 0$;
   - $-\tau \varphi'' \ge -\frac{\varepsilon}{2}\tau \ge -\frac{1}{4}\tau^2$.

   Hence $Q_{\tau,\varepsilon}(r) \ge \frac{1}{4}\tau^3 \varphi'' = \frac{\varepsilon}{4}\tau^3 r^\varepsilon$ a.e. on the support of $w$, which immediately extracts three non-negative inequalities:
   1. $\displaystyle \int r^\varepsilon r^{-d} |w|^2\,dx \le \frac{4}{\varepsilon} \tau^{-3} \|P_\tau w\|_{L^2(r^{-d}\,dx)}^2$,
   2. $\displaystyle \int r^\varepsilon r^{-d} |Dw|^2\,dx \le \frac{1}{4\varepsilon} \tau^{-1} \|P_\tau w\|_{L^2(r^{-d}\,dx)}^2$,
   3. $\displaystyle \|Sw + \tau\varphi'' w\|_{L^2(r^{-d}\,dx)} \le \|P_\tau w\|_{L^2(r^{-d}\,dx)}$.

#### Step 4: Conversion to $f := r^{1+\varepsilon/2} e^{\tau\varphi_\varepsilon} u$ & Stage-1 $d = 3$ Corollary
Set $f := r^{1 + \varepsilon/2} g = r^\alpha w$ where $\alpha := 1 + \frac{\varepsilon}{2} - c_d = 2 - \frac{d}{2} + \frac{\varepsilon}{2}$.
- **$L^2$ bound on $f$**: Since $|f|^2 = r^{2+\varepsilon}|g|^2 = r^4 \cdot r^\varepsilon r^{-d} |w|^2 \le R^4 r^\varepsilon r^{-d} |w|^2$ a.e. on $A_{\delta, R}$,
  $$\|f\|_{L^2(\mathbb{R}^d)} \le \frac{2}{\sqrt{\varepsilon}}\, R^2 \tau^{-3/2}\, \|r e^{\tau\varphi_\varepsilon} \Delta u\|_{L^2(\mathbb{R}^d)}.$$
- **$\Delta f$ bound in $L^2(\mathbb{R}^d)$**: Expanding $\Delta(r^\alpha w)$ (for $u_k$ and passing to $u$, or directly via weak product rule on $A_{\delta, R}$) and substituting $r^2\Delta w = L w - (d - 2) Dw$ and $2\alpha + d - 2 = 2 + \varepsilon$ gives the exact identity
  $$r^{2 - \alpha} \Delta f = L w - (2 + \varepsilon) Dw + \alpha(\alpha + d - 2) w \qquad \text{a.e.}$$
  Because $2\alpha - 4 = \varepsilon - d$, we have $|\Delta f|^2 = r^\varepsilon r^{-d} |r^{2-\alpha}\Delta f|^2$. Writing $L w = (Sw + \tau\varphi'' w) - \tau^2 (\varphi')^2 w + (c_d^2 - \tau\varphi'') w$ and bounding each term via (1)–(3) above (using $r^{\varepsilon/2} \le 1$, $|\varphi'| \le 1$, $\tau \ge 1$):
  - $\|r^{\varepsilon/2}(Sw + \tau\varphi'' w)\|_{L^2(r^{-d}\,dx)} \le \|P_\tau w\|$,
  - $\|\tau^2 (\varphi')^2 r^{\varepsilon/2} w\|_{L^2(r^{-d}\,dx)} \le \frac{2}{\sqrt{\varepsilon}} \tau^{1/2} \|P_\tau w\|$,
  - $\|(c_d^2 + |\alpha(\alpha + d - 2)|) r^{\varepsilon/2} w\|_{L^2(r^{-d}\,dx)} + \|(2 + \varepsilon) r^{\varepsilon/2} Dw\|_{L^2(r^{-d}\,dx)} + \|\tau\varphi'' r^{\varepsilon/2} w\|_{L^2(r^{-d}\,dx)} \le C'_{d,\varepsilon} \tau^{-1/2} \|P_\tau w\|$.

  Summing via the triangle inequality yields `cartesian_carleman_H2`, with an explicit constant $C_{d,\varepsilon} > 0$ depending only on $(d, \varepsilon)$:
  $$\|\Delta f\|_{L^2(\mathbb{R}^d)} \le C_{d,\varepsilon}\, \tau^{1/2}\, \|r e^{\tau\varphi_\varepsilon} \Delta u\|_{L^2(\mathbb{R}^d)} \qquad (\forall\, \tau \ge 1).$$
- **Stage-1 $N = 1$ ($d = 3$) checkpoint**: Specializing to $d = 3$ validates the full weight + mollification-limit pipeline before lifting to $3N$ dimensions.

---

### 3.2 `FormalChemPDE/UCP/CoordAbsorption.lean`

Depends on `EuclideanSobolev.lean`, M1 (`Config`, `SobolevL6`), Mathlib, and `TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev` *(zero import from `CarlemanWeight.lean`)*.

#### Step 1: 3D Fourier Cauchy–Schwarz Agmon Bound & Pointwise $L^{\frac{2q}{q-2}}$ Interpolation
For $h \in H^2(\mathbb{R}^3; \mathbb{C})$ (first on `SchwartzMap` using Mathlib's `Real.fourier_eq` [`Mathlib/Analysis/Fourier/FourierTransform.lean:434`] and Plancherel isometry `SchwartzMap.integral_norm_sq_fourier` [`Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean:309`], then by density to `IsGlobalH2 3 h`) and any $\lambda > 0$:
$$|h(x)| \le \int_{\mathbb{R}^3} |\mathcal{F} h(\xi)|\,d\xi \le \left(\int_{\mathbb{R}^3} (\lambda^2 + (2\pi)^4 |\xi|^4)^{-1}\,d\xi\right)^{1/2} \left(\lambda^2 \|h\|_{L^2(\mathbb{R}^3)}^2 + \|\Delta h\|_{L^2(\mathbb{R}^3)}^2\right)^{1/2}.$$
Substituting $\xi = \lambda^{1/2}(2\pi)^{-1}\eta$ gives $\int_{\mathbb{R}^3} (\lambda^2 + (2\pi)^4 |\xi|^4)^{-1}\,d\xi = (2\pi)^{-3} I_3 \lambda^{-1/2}$ where $I_3 := \int_{\mathbb{R}^3} (1 + |\eta|^4)^{-1}\,d\eta < \infty$. Optimizing $\lambda := \|\Delta h\|_2 / \|h\|_2$ (for $h \neq 0$) gives the elementary 3D Agmon inequality:
$$\|h\|_{L^\infty(\mathbb{R}^3)} \le C_3\, \|h\|_{L^2(\mathbb{R}^3)}^{1/4}\, \|\Delta h\|_{L^2(\mathbb{R}^3)}^{3/4}, \qquad C_3 := \sqrt{2}(2\pi)^{-3/2} I_3^{1/2}.$$
For any $q > 2$, set $r_q := \frac{2q}{q - 2} \in (2, \infty)$ (so $\frac{1}{r_q} + \frac{1}{q} = \frac{1}{2}$). By the 1-line pointwise estimate $|h|^{r_q} \le |h|^2 \|h\|_{L^\infty}^{r_q - 2}$, we obtain `agmon_3D_Lp_interp` with **zero Besov spaces and zero Riesz–Thorin**:
$$\|h\|_{L^{\frac{2q}{q-2}}(\mathbb{R}^3)} \le \|h\|_{L^2(\mathbb{R}^3)}^{1 - \frac{2}{q}}\, \|h\|_{L^\infty(\mathbb{R}^3)}^{\frac{2}{q}} \le C_3^{\frac{2}{q}}\, \|h\|_{L^2(\mathbb{R}^3)}^{1 - \frac{3}{2q}}\, \|\Delta h\|_{L^2(\mathbb{R}^3)}^{\frac{3}{2q}}.$$

#### Step 2: Coordinatewise Lifting to $\mathbb{R}^{3N}$ (Single-Body & Zero-Rotation Pair Reduction)
*(Why coordinatewise 3D Sobolev/Agmon is mandatory for $N \ge 3$)*: The full $3N$-dimensional Sobolev conjugate $2^*_{3N} = \frac{2 \cdot 3N}{3N - 2}$ satisfies $2^*_{3N} < 3$ for every $N \ge 3$ (e.g., $2^*_9 = \frac{18}{7} < 3$), which is strictly too small to absorb $L^p(\mathbb{R}^3)$ ($p > 2$) or $L^{3/2}(\mathbb{R}^3)$ potentials. Lifting 3D estimates coordinatewise keeps the 3D exponent $r_q = \frac{2q}{q - 2}$ (and $2^*_3 = 6$ for $H^1$) completely independent of $N$:

Let $f \in H^2(\mathbb{R}^{3N}; \mathbb{C})$ (`IsGlobalH2 (3 * N)`) and $q > 2$:
1. **Single-particle coordinate $x_j$ ($j \in \mathrm{Fin}\, N$)**: Split $\mathbb{R}^{3N} \simeq \mathbb{R}^3_{x_j} \times \mathbb{R}^{3(N-1)}_{X'_j}$ via `Config.volume_preserving_equivSplit j`. Applying 3D Hölder with $(\frac{2q}{q-2}, q)$ in $x_j$, substituting `agmon_3D_Lp_interp`, integrating over $X'_j$ via Hölder with conjugate exponents $\big(\frac{2q}{2q-3}, \frac{2q}{3}\big)$, and using $3N$-dim Plancherel $\|\Delta_{x_j} f\|_{L^2(\mathbb{R}^{3N})} \le \|\Delta_X f\|_{L^2(\mathbb{R}^{3N})}$ (since $|\xi_j|^2 \le \sum_{k=1}^N |\xi_k|^2$) yields:
   $$\|V(x_j)\, f\|_{L^2(\mathbb{R}^{3N})} \le C_3^{\frac{2}{q}}\, \|V\|_{L^q(\mathbb{R}^3)}\, \|f\|_{L^2(\mathbb{R}^{3N})}^{1 - \frac{3}{2q}}\, \|\Delta_X f\|_{L^2(\mathbb{R}^{3N})}^{\frac{3}{2q}}.$$
2. **Pair coordinate $x_i - x_j$ ($i \neq j$) — zero orthogonal rotation needed**: Fix the remaining $N - 1$ particle coordinates $X'_i = (x_k)_{k \neq i}$ via `Config.volume_preserving_equivSplit i`. For fixed $x_j$ (a coordinate of $X'_i$), the function $x_i \mapsto W(x_i - x_j)$ is simply a 3D translate of $W$ with identical $L^q(\mathbb{R}^3)$ norm $\|W(\cdot - x_j)\|_{L^q(\mathbb{R}^3)} = \|W\|_{L^q(\mathbb{R}^3)}$. Applying the 3D bound directly in $x_i$ and integrating over $X'_i$ yields the **exact same estimate** with zero $O(3N)$ rotation matrix boilerplate:
   $$\|W(x_i - x_j)\, f\|_{L^2(\mathbb{R}^{3N})} \le C_3^{\frac{2}{q}}\, \|W\|_{L^q(\mathbb{R}^3)}\, \|f\|_{L^2(\mathbb{R}^{3N})}^{1 - \frac{3}{2q}}\, \|\Delta_X f\|_{L^2(\mathbb{R}^{3N})}^{\frac{3}{2q}}.$$
   *(An orthogonal rotation $T_{ij} \in O(3N)$ mapping $(x_i, x_j) \mapsto (\frac{x_i - x_j}{\sqrt{2}}, \frac{x_i + x_j}{\sqrt{2}})$ is an equivalent alternative yielding an extra $2^{-\frac{3}{2q}}$ factor, but fixing $X'_i$ and translating in $x_i$ is strictly simpler to formalize.)*

#### Step 3: Shifted Radial-Weight Hölder Lemma (a.e.), Eigenvalue $E$ Absorption, & $p = \top$ Unification
Fix $N \ge 1$, a center $X_0 = (x_{0,1}, \dots, x_{0,N}) \in \mathbb{R}^{3N}$, radius $R > 0$, and $v, w \in L^p_{\mathrm{loc}}(\mathbb{R}^3; \mathbb{R})$ with $(2 : \mathbb{R}_{\ge 0\infty}) < p$ (**including $p = \top$**). To handle all $p \in (2, \infty]$ uniformly with a single finite exponent:
$$p_{\mathrm{eff}} := \min\!\left(p,\; \frac{5}{2}\right) \in \left(2, \frac{5}{2}\right], \qquad q := \frac{2 + p_{\mathrm{eff}}}{2} \in (2, p_{\mathrm{eff}}), \qquad s := \frac{p_{\mathrm{eff}} q}{p_{\mathrm{eff}} - q} \quad \left(\frac{1}{p_{\mathrm{eff}}} + \frac{1}{s} = \frac{1}{q}\right),$$
$$0 < \varepsilon := \frac{1}{2}\min\!\left(\frac{1}{2},\; 6\left(\frac{1}{q} - \frac{1}{p_{\mathrm{eff}}}\right)\right) \le \frac{1}{2}.$$
Observe that $\varepsilon$ depends **only on $p$** (completely independent of $X_0$ and $R$), and satisfies both $\frac{\varepsilon}{2} s < 3$ and $\frac{\varepsilon}{2} q < 3$ (since $\frac{\varepsilon}{2} q < \frac{3}{2} q \cdot (\frac{1}{q} - \frac{1}{p_{\mathrm{eff}}}) < \frac{3}{2} < 3$), so $|y|^{-\varepsilon/2} \in L^s(B_{\sqrt{2}R}(0)) \cap L^q(B_{\sqrt{2}R}(0))$ in $\mathbb{R}^3$.

On $B_R(X_0)$ (with $r := \|X - X_0\|$), because `Real.zero_rpow` returns `0` in Lean, we state the negative-power comparisons **almost everywhere** (off the measure-zero affine subspaces $\{x_j = x_{0,j}\}$ and $\{x_i - x_j = x_{0,i} - x_{0,j}\}$, via `Config.volume_particlePos_eq_const` and `Config.volume_particlePos_eq_particlePos`):
- **Single-particle terms**: $r^{-\varepsilon/2} |v(x_j)| \le^{\text{ae}} |x_j - x_{0,j}|^{-\varepsilon/2} |v(x_j)| =: \widetilde{v}_j(x_j) \in L^q(B_R(x_{0,j}))$;
- **Pair terms**: $r^{-\varepsilon/2} |w(x_i - x_j)| \le^{\text{ae}} 2^{\varepsilon/4} |(x_i - x_j) - (x_{0,i} - x_{0,j})|^{-\varepsilon/2} |w(x_i - x_j)| =: \widetilde{w}_{ij}(x_i - x_j) \in L^q(B_{\sqrt{2}R}(x_{0,i} - x_{0,j}))$;
- **Eigenvalue constant $E$ term**: Using particle $0$ (valid for every $N \ge 1$), $r^{-\varepsilon/2} |E| \le^{\text{ae}} |x_0 - x_{0,0}|^{-\varepsilon/2} |E| \in L^q(B_{\sqrt{2}R}(x_{0,0}))$ (since $\frac{\varepsilon}{2} q < 3$), so the eigenvalue term $r^{-\varepsilon/2} |E| f$ is absorbed by the **exact same Step 2 single-particle bound** — guaranteeing that $C_{\mathrm{pot}}$ and $C_{\mathrm{abs}}$ are completely independent of $\tau$ and $\delta$ for the eigenvalue term $E$ as well!

Combining Step 2 with the three a.e. radial estimates above gives the weight-independent coordinatewise bound exported by `CoordAbsorption.lean` (zero import from `CarlemanWeight.lean`):
$$\|r^{-\varepsilon/2} (V_{\mathrm{tot}} - E) f\|_{L^2(\mathbb{R}^{3N})} \le C_{\mathrm{pot}}(X_0, R)\, \|f\|_{L^2(\mathbb{R}^{3N})}^{1 - \frac{3}{2q}}\, \|\Delta_X f\|_{L^2(\mathbb{R}^{3N})}^{\frac{3}{2q}} \qquad (\operatorname{supp}(f) \subseteq B_R(X_0)).$$

#### Step 4: de Figueiredo–Gossez / Garrigue Proposition 2.1 (Positive Measure $\implies$ Infinite-Order Vanishing)
Let $u \in H^2_{\mathrm{loc}}(\mathbb{R}^{3N}; \mathbb{C})$ satisfy $-\frac{1}{2}\Delta u + V_{\mathrm{tot}} u = E u$ a.e. on $\mathbb{R}^{3N}$ ($d = 3N \ge 3$), and suppose $E_0 := \{X \in \mathbb{R}^{3N} : u(X) = 0\}$ has positive Lebesgue measure $|E_0| > 0$. Pass to $p_{\mathrm{eff}} := \min(p, 5/2) \in (2, 5/2]$.

1. **Subcritical Sobolev–Poincaré on balls vanishing on a half-measure set (zero critical-exponent machinery)**:
   Invoke `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_measure_rpow_of_convex` (`TauCeti/Analysis/Sobolev/Poincare/Wirtinger/Sobolev.lean:193`) on the open convex ball $\Omega = B_r(X_0)$ with exponent $2$, $S := E_0 \cap B_r(X_0)$ (assuming $|S| \ge \frac{1}{2}|B_r(X_0)|$), and the subcritical exponent
   $$q_d := \frac{2d}{d - 1} > 2, \qquad \delta_d := \frac{1}{2} - \frac{1}{q_d} = \frac{1}{2d} < \frac{1}{d}.$$
   Because $u = 0$ a.e. on $S$, its average $\frac{1}{|S|}\int_S u = 0$, so `TauCeti`'s theorem gives $\|u\|_{L^{q_d}(B_r)} \le C_d r^{1 - d\delta_d} \|\nabla u\|_{L^2(B_r)}$. Applying Hölder to $u = u \cdot \mathbf{1}_{B_r \setminus S}$ with exponent $\frac{q_d}{2}$ gives $\|u\|_{L^2(B_r)} \le |B_r \setminus S|^{\delta_d} \|u\|_{L^{q_d}(B_r)}$, and squaring yields the scale-exact estimate:
   $$\int_{B_r(X_0)} |u|^2\,dx \le C_d'\, r^2 \left(\frac{|B_r(X_0) \setminus E_0|}{|B_r(X_0)|}\right)^{1/d} \int_{B_r(X_0)} |\nabla u|^2\,dx.$$
   *(Applying the real-valued `TauCeti` inequality separately to $\operatorname{Re} u$ and $\operatorname{Im} u$ and adding squares handles complex-valued $u$ cleanly without changing any constant.)*

2. **Local $H^1$ Caccioppoli inequality with exact $r^{-2}$ scaling**:
   For a smooth cutoff $\eta \in C_c^\infty(B_{2r}(X_0); [0, 1])$ (`ContDiff ℝ ∞`) with $\eta \equiv 1$ on $B_r(X_0)$ and $\|\nabla \eta\|_\infty \le C_0 / r$, directly testing $-\frac{1}{2}\Delta u + (V_{\mathrm{tot}} - E) u = 0$ against $\eta^2 u$ (zero `TauCeti.PDE.Caccioppoli` import needed) gives
   $$\frac{1}{2}\int |\nabla(\eta u)|^2\,dx = \frac{1}{2}\int |\nabla\eta|^2 |u|^2\,dx + \int (E - V_{\mathrm{tot}}) |\eta u|^2\,dx.$$
   Because $v, w \in L^{p_{\mathrm{eff}}}_{\mathrm{loc}}(\mathbb{R}^3)$ with $p_{\mathrm{eff}} > 2 > \frac{3}{2}$, Hölder on balls gives $\|\mathbf{1}_{B_{2r}} v\|_{L^{3/2}} \le C |B_{2r}|^{\frac{2}{3}-\frac{1}{p_{\mathrm{eff}}}} \|v\|_{L^{p_{\mathrm{eff}}}(B_{2r})} = O(r^{2 - 3/p_{\mathrm{eff}}}) \to 0$ as $r \to 0^+$ (and similarly for $w$ on $B_{2\sqrt{2}r}$). Using Milestone 1's coordinatewise 3D Sobolev $L^6$ bound (`SobolevL6.sobolev_L6_L2_coord` for single-particle terms, and the same 3D coordinatewise $L^6$ bound in $x_i$ at fixed $(x_k)_{k \neq i}$ via translation $x_i \mapsto x_i - x_j$ for pair terms — mandatory for $N \ge 3$ since $2^*_{3N} < 3$), there exists $r_1 > 0$ such that for all $0 < r \le r_1$, $\int |V_{\mathrm{tot}}| |\eta u|^2\,dx \le \frac{1}{4}\int |\nabla(\eta u)|^2\,dx$ (with **zero** $L^2$ error term!) and $|E| r^2 \le 1$, giving:
   $$\int_{B_r(X_0)} |\nabla u|^2\,dx \le \frac{C_{\mathrm{Cacc}}}{r^2} \int_{B_{2r}(X_0)} |u|^2\,dx \qquad (\forall\, 0 < r \le r_1).$$

3. **Lebesgue density point $\implies$ infinite-order vanishing**:
   By Mathlib's Lebesgue density theorem (`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`), since $|E_0| > 0$, there exists $X_0 \in E_0$ with $\frac{|B_r(X_0) \setminus E_0|}{|B_r(X_0)|} \to 0$ as $r \to 0^+$. Combining (1) and (2) cancels $r^2 \cdot r^{-2} = 1$:
   $$\int_{B_r(X_0)} |u|^2\,dx \le C_d' C_{\mathrm{Cacc}} \left(\frac{|B_r(X_0) \setminus E_0|}{|B_r(X_0)|}\right)^{1/d} \int_{B_{2r}(X_0)} |u|^2\,dx.$$
   Hence for every $k \in \mathbb{N}$ there exists $r_k > 0$ such that $\int_{B_r(X_0)} |u|^2 \le 2^{-k} \int_{B_{2r}(X_0)} |u|^2$ for all $0 < r \le r_k$. Dyadic induction yields $\int_{B_r(X_0)} |u|^2\,dx \le C_k r^k$ (and via Caccioppoli, $\int_{B_r(X_0)} |\nabla u|^2\,dx \le C_k' r^{k-2}$) for all $k \ge 2$ and $0 < r \le r_k$.

---

### 3.3 `FormalChemPDE/UCP/GarrigueUCP.lean`

Depends on `EuclideanSobolev.lean`, `CarlemanWeight.lean`, and `CoordAbsorption.lean`.

1. **Uniform-Radius $L^p$-Absorbed Carleman Inequality (`carleman_lp_absorption_3N`)**:
   Take $\varepsilon = \varepsilon(p) \in (0, \frac{1}{2}]$ and $q = q(p) > 2$ from `CoordAbsorption.lean` Step 3 (**independent of center $X_0$ and radius $R$**). For **every** center $X_0 \in \mathrm{Config}\, N$ and **every** valid radius $R > 0$ satisfying $R^\varepsilon \le \frac{1}{2}$, set $f = r^{1+\varepsilon/2} e^{\tau\varphi_\varepsilon(r)} u$ (so $r e^{\tau\varphi_\varepsilon(r)} u = r^{-\varepsilon/2} f$, $r = \|X - X_0\|$) and combine `CarlemanWeight.lean`'s `cartesian_carleman_H2` with `CoordAbsorption.lean`'s coordinatewise absorption bound. The $\tau$-exponent is:
   $$-\frac{3}{2}\left(1 - \frac{3}{2q}\right) + \frac{1}{2}\cdot\frac{3}{2q} = \frac{3}{q} - \frac{3}{2} < 0 \qquad (\text{since } q > 2)!$$
   Hence for every $u$ with `IsShiftedAnnulusH2 N X₀ δ R u` ($0 < \delta < R$, $\tau \ge 1$):
   $$\|r e^{\tau\varphi_\varepsilon} (V_{\mathrm{tot}} - E) u\|_{L^2(\mathbb{R}^{3N})} \le C_{\mathrm{abs}}(X_0, R)\, \tau^{\frac{3}{q} - \frac{3}{2}}\, \|r e^{\tau\varphi_\varepsilon} \Delta u\|_{L^2(\mathbb{R}^{3N})},$$
   where only $C_{\mathrm{abs}}(X_0, R)$ and $\tau_0(X_0, R) \ge 1$ (chosen so $2 C_{\mathrm{abs}}(X_0, R) \tau_0^{\frac{3}{q} - \frac{3}{2}} \le \frac{1}{2}$) depend on $(X_0, R)$ (and are completely independent of $\tau$ and $\delta$). Absorbing $2(V_{\mathrm{tot}} - E) u$ into $\Delta u$ yields, for all $\tau \ge \tau_0(X_0, R)$:
   $$\|r^{1 + \varepsilon/2} e^{\tau\varphi_\varepsilon} u\|_{L^2(\mathbb{R}^{3N})} \le C(X_0, R)\, \tau^{-3/2}\, \|r e^{\tau\varphi_\varepsilon} (\Delta u - 2(V_{\mathrm{tot}} - E) u)\|_{L^2(\mathbb{R}^{3N})}.$$

2. **Local ball vanishing at ANY center $X_0$ and ANY valid radius $R$ ($R^\varepsilon \le \frac{1}{2}$)**:
   Suppose $u \in H^2_{\mathrm{loc}}(\mathbb{R}^{3N}; \mathbb{C})$ solves $-\frac{1}{2}\Delta u + V_{\mathrm{tot}} u = E u$ a.e. and vanishes to infinite order at $X_0$. Given **any** $R > 0$ with $R^\varepsilon \le \frac{1}{2}$, form smooth (`ContDiff ℝ ∞`) radial cutoffs $\chi_{\delta, R}(X) := \eta_1(\|X - X_0\|/\delta)\,\eta_2(\|X - X_0\|/R)$ ($0 < \delta < R/8$) and set $u_{\delta, R} := \chi_{\delta, R} u$ (`IsShiftedAnnulusH2 N X₀ δ R`). Its PDE residual
   $$\Delta u_{\delta, R} - 2(V_{\mathrm{tot}} - E) u_{\delta, R} = 2\nabla\chi_{\delta, R}\cdot\nabla u + (\Delta\chi_{\delta, R}) u$$
   is supported only on the inner annulus $A_\delta = \{\delta \le r \le 2\delta\}$ and the outer annulus $A_R = \{R/2 \le r \le R\}$.
   - Apply Step 1 at $(X_0, R)$ for fixed $\tau \ge \tau_0(X_0, R)$.
   - On $A_\delta$, $e^{\tau\varphi_\varepsilon(r)} \le C_\tau \delta^{-\tau}$, $|\nabla\chi_{\delta, R}| \le C/\delta$, $|\Delta\chi_{\delta, R}| \le C/\delta^2$; using infinite-order vanishing of $u$ and $\nabla u$ with $k > 2\tau + 2$, the $A_\delta$ contribution tends to $0$ as $\delta \to 0^+$.
   - Passing to $\delta \to 0^+$ (monotone convergence on the LHS) yields:
     $$\|r^{1+\varepsilon/2} e^{\tau\varphi_\varepsilon} u\|_{L^2(B_{R/4}(X_0))} \le C(X_0, R)\, \tau^{-3/2}\, \|r e^{\tau\varphi_\varepsilon} (2\nabla\eta_2\cdot\nabla u + \Delta\eta_2\, u)\|_{L^2(A_R)}.$$
   - Because $\frac{d}{dr}\varphi_\varepsilon(r) = -\frac{1}{r}(1 - r^\varepsilon) < 0$ on $(0, R]$, $\varphi_\varepsilon$ is strictly decreasing: $\varphi_\varepsilon(r) \ge \varphi_\varepsilon(R/4)$ on $B_{R/4}(X_0)$ and $\varphi_\varepsilon(r) \le \varphi_\varepsilon(R/2)$ on $A_R$, with $\Delta\varphi := \varphi_\varepsilon(R/4) - \varphi_\varepsilon(R/2) > 0$. Dividing by $e^{\tau\varphi_\varepsilon(R/4)}$ and letting $\tau \to \infty$ forces $\|r^{1+\varepsilon/2} u\|_{L^2(B_{R/4}(X_0))} = 0$, hence **$u = 0$ a.e. on $B_{R/4}(X_0)$**.

3. **Global connectedness propagation (quantifier-matched uniform radius $R$)**:
   Fix **once and for all** $R := (1/2)^{1/\varepsilon} > 0$ (so $R^\varepsilon = \frac{1}{2}$, completely independent of center!). Define $\Omega_0 := \{X \in \mathbb{R}^{3N} : \exists \rho > 0,\ u = 0\text{ a.e. on } B_\rho(X)\}$.
   - $\Omega_0$ is open by definition and nonempty ($X_0 \in \Omega_0$ from `CoordAbsorption.lean` Step 4 + Step 2 at $(X_0, R)$).
   - $\Omega_0$ is closed: if $Y \in \overline{\Omega_0}$, pick $Z \in \Omega_0 \cap B_{R/8}(Y)$. Since $u = 0$ a.e. on a neighborhood of $Z$, $u$ trivially vanishes to infinite order at $Z$; applying Step 2 at **$(Z, R)$** with the **same fixed radius $R$** (only $\tau_0(Z, R)$ and $C(Z, R)$ vary with $Z$!) gives $u = 0$ a.e. on $B_{R/4}(Z) \supseteq B_{R/8}(Y)$, hence $Y \in \Omega_0$.
   - Since `Config N` is connected (`ConnectedSpace (Config N)`), $\Omega_0 = \mathbb{R}^{3N}$, so $u = 0$ a.e. on $\mathbb{R}^{3N}$ (`garrigue_ucp_euclidean`).

4. **Auxiliary remark (off-collision regularity)**:
   For multi-center Coulomb potentials $v = -\sum_a Z_a |x - R_a|^{-1}$ and $w = |y|^{-1}$, the potential is real-analytic off the codimension-3 collision set $\mathcal{C}$, consistent with classical elliptic analyticity; however, our Carleman proof requires **no** real-analyticity and handles general $L^p_{\mathrm{loc}}$ ($p > 2$) potentials directly.

---

### 3.4 `FormalChemPDE/UCP/EuclideanH2.lean` (Pillar A Fourier $H^2_{\mathrm{as}}$, Kato–Rellich Domain & Coulomb Equivalence)

Sits in **Layer 2** alongside `GarrigueUCP.lean` and `TrotterSemigroupLimit.lean` (dependencies: `EuclideanSobolev.lean`, `CoordAbsorption.lean`, M1 `ManyBodyHamiltonian`, `ClosedFormSelfAdjoint`, `SobolevL6`, and `TauCeti` `LinearPMap.KatoRellich` + `LinearPMap.SelfAdjointMaximal`).

1. **Full-space Fourier free kinetic operator & `H2As`**:
   - Define the free kinetic operator $T_{\mathrm{kin}} = -\frac{1}{2}\Delta$ on $L^2(\mathbb{R}^{3N}; \mathbb{C}^{q^N})$ via the full-space $L^2$ Fourier multiplier $\xi \mapsto 2\pi^2 |\xi|^2$ (`SchwartzMap.integral_norm_sq_fourier` / `Lp.fourierTransform`), verify self-adjointness and commutation with particle-exchange projections, and reduce to the antisymmetric sector `L2As N qSpin`.
   - Define `H2As (N qSpin : ℕ)` as the graph-norm domain of $T_{\mathrm{kin}}$ on `L2As N qSpin`, exporting `H2As.toL2`, `H2As.toH1As`, density of `H2As` in `H1As` (via smooth compactly supported / Schwartz antisymmetrization), graph-norm equivalence, and the compatibility lemma that every spin component $\Psi_\sigma$ of $\Psi \in \mathrm{H2As}\, N\, q$ satisfies `IsGlobalH2 (3 * N) Ψ_σ` with `T_kin Ψ` matching $-\frac{1}{2} \mathrm{weakLaplacian}\,(3N)\, \Psi_\sigma$ a.e.

2. **Garrigue potential class & $p = \top$ unification**:
   - Define `IsGarriguePotential` inside `PotentialSpaceV`:
     ```lean
     def IsGarriguePotential (v : PotentialSpaceV) : Prop :=
       ∃ (p : ℝ≥0∞), (2 : ℝ≥0∞) < p ∧ ∃ b d : Pos3 → ℝ,
         MemLp b p volume ∧ MemLp d ⊤ volume ∧ (v : Pos3 → ℝ) =ᵐ[volume] b + d
     ```
   - *(1-line embedding remark)*: `IsGarriguePotential` implies an $L^{3/2} + L^\infty$ splitting (`b * 1_{|b| ≥ 1} ∈ L^{3/2}` since $|b|^{3/2} \le |b|^p$ on $\{|b| \ge 1\}$ for finite $p > 2 > 3/2$, and `b * 1_{|b| < 1} + d ∈ L^\infty$; for $p = \top$, $b + d \in L^\infty$ directly).
   - Define `nuclearCoulombV {M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3) : PotentialSpaceV := -(∑ a : Fin M, Z a • PotentialSpaceV.invNorm (R a))` and prove `nuclearCoulombV_isGarriguePotential` (splitting `‖x - R a‖⁻¹` at radius $1$ into $L^{5/2}(\mathbb{R}^3) + L^\infty(\mathbb{R}^3)$ with $p = 5/2 \in (2, 3)$).
   - **Clean handling of `p = ⊤` & unified finite exponent**: For any `IsGarriguePotential v` (including $p = \top$!) and pair Coulomb $|x_i - x_j|^{-1} = w_{\le 1} + w_{>1} \in L^{5/2} + L^\infty$, unify both external and pair potentials onto the **single finite exponent** $p_{\mathrm{eff}} := \min(p, 5/2) \in (2, 5/2]$ for `LocallyMemLp` on balls; for Kato–Rellich infinitesimal relative boundedness on `H2As`, split $b = b \cdot \mathbf{1}_{|b| > M} + b \cdot \mathbf{1}_{|b| \le M}$ (for finite $p > 2$, $\|b \cdot \mathbf{1}_{|b| > M}\|_{L^p} \to 0$ as $M \to \infty$ so `CoordAbsorption.lean` Step 2 gives arbitrary small relative bound $\eta > 0$; for $p = \top$, $b \in L^\infty$ is already bounded, so the $L^\infty$ multiplication operator has relative bound $0$!).

3. **Explicit Kato–Rellich domain identification $\mathcal{D}(\mathrm{coulombHamiltonian}) = \mathrm{Set.range}(\mathrm{H2As.toL2})$**:
   - Step A (**Kato–Rellich self-adjointness**): Using `CoordAbsorption.lean` Step 2 (for single-particle $b$ and pair Coulomb $w_{\le 1} \in L^{5/2}$), prove $V_{\mathrm{tot}}$ is symmetric and infinitesimally $T_{\mathrm{kin}}$-operator-bounded on $\mathcal{D}(T_{\mathrm{kin}}) = \mathrm{Set.range}(\mathrm{H2As.toL2})$. Invoke **`TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich`** (`IsSelfAdjoint.add_of_isRelativelyBounded`, `KatoRellich.lean:118`) with $b = \frac{1}{2} < 1$ to prove $T_{\mathrm{kin}} + V_{\mathrm{tot}}$ is self-adjoint on $\mathrm{Set.range}(\mathrm{H2As.toL2})$.
   - Step B (**Operator inclusion via quadratic form**): For every $u \in \mathrm{H2As}$ and $w \in \mathrm{H1As}$, verify $\mathrm{manyBodyForm}\, (\mathrm{.ofPotentialSpaceV}\, n\, q\, v)\, \lambda\, w\, u = \langle w, (T_{\mathrm{kin}} + V_{\mathrm{tot}}) u \rangle$. Invoke **`FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp_mem_domain_iff_left`** (`ClosedFormSelfAdjoint.lean:440`) to deduce $T_{\mathrm{kin}} + V_{\mathrm{tot}} \le \mathrm{coulombHamiltonian}\, (\mathrm{.ofPotentialSpaceV}\, n\, q\, v)\, \lambda\, h\lambda$.
   - Step C (**Self-adjoint maximality**): Invoke **`TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal`** (`eq_of_le_of_isSelfAdjoint`, `SelfAdjointMaximal.lean:29`) to conclude exact operator equality $T_{\mathrm{kin}} + V_{\mathrm{tot}} = \mathrm{coulombHamiltonian}\, (\mathrm{.ofPotentialSpaceV}\, n\, q\, v)\, \lambda\, h\lambda$, and hence **`coulombHamiltonian_domain_eq_H2As`**: $\mathcal{D}(\mathrm{coulombHamiltonian}) = \mathrm{Set.range}(\mathrm{H2As.toL2})$.

4. **Explicit Coulomb form & operator equivalence (`ofPotentialSpaceV (nuclearCoulombV Z R)` = `nuclearCoulomb Z R`)**:
   - Using **`FormalChemPDE.PotentialSpaceV.invNorm_ae`** (`FormalChemPDE/ManyBody/SobolevL6.lean:131`, `⇑(invNorm R) =ᵐ[volume] fun x => ‖x - R‖⁻¹`) together with quasi-measure-preserving coordinate projection (`Config.volume_preserving_equivSplit j`), prove that the one-body potential integrands for `FormBoundedPotential.ofPotentialSpaceV n qSpin (nuclearCoulombV Z R)` and `FormBoundedPotential.nuclearCoulomb Z R` agree a.e. on `Config (n+1)`, hence their `ClosedSemiboundedForm`s are identical on `H1As (n+1) qSpin`.
   - Invoke **`ClosedSemiboundedForm.associatedOp_eq_of_same_form`** (`FormalChemPDE/Coulomb/ClosedFormSelfAdjoint.lean:456`) to export `coulombHamiltonian_ofPotentialSpaceV_nuclearCoulomb_eq`.

---

### 3.5 `FormalChemPDE/UCP/DischargeUCP.lean`

Depends on `GarrigueUCP.lean` and `EuclideanH2.lean`, focusing cleanly on Pillar A UCP discharge and Pillar B torus pullback & UCP discharge.

1. **Pillar A Discharge (`FormalChemPDE.DFT` / `FormalChemPDE.Coulomb`)**:
   - **Spin-component decoupling & `hasUniqueContinuation_of_garrigue_eigenstate`**:
     For any normalized eigenstate $\Psi \in \mathrm{H1As}\,(n+1)\,q$ of `coulombHamiltonian (.ofPotentialSpaceV n q v) lam hlam` with `IsGarriguePotential v`, `EuclideanH2.lean`'s `coulombHamiltonian_domain_eq_H2As` yields $\Psi \in \mathrm{H2As}\,(n+1)\,q$. Pick $\sigma : \mathrm{Fin}\,(n+1) \to \mathrm{Fin}\,q$ with $\Psi_\sigma \neq 0$ in $L^2$. Since $H_v^\lambda$ is spin-independent, $\Psi_\sigma$ satisfies `IsGlobalH2` (hence `IsLocalH2`) and solves $-\frac{1}{2}\Delta \Psi_\sigma + V_{\mathrm{tot}} \Psi_\sigma = E \Psi_\sigma$ a.e. with $v, |y|^{-1} \in L^{p_{\mathrm{eff}}}_{\mathrm{loc}}(\mathbb{R}^3)$ at the unified finite exponent $p_{\mathrm{eff}} = \min(p, 5/2) > 2$. Applying `garrigue_ucp_euclidean` rules out any positive-measure zero set of $\Psi_\sigma$, proving `FormalChemPDE.DFT.HasUniqueContinuation Ψ` (and via `coulombHamiltonian_ofPotentialSpaceV_nuclearCoulomb_eq`, directly covering `FormBoundedPotential.nuclearCoulomb Z R`).
   - Export `theorem_4E1_unconditional_garrigue` (combining `theorem_4E1_quotient_stability` and `X12QuotientNorm_eq_zero_iff` / `X12QuotientAddGroupNorm` with **zero UCP hypothesis** whenever `IsGarriguePotential v₁ ∨ IsGarriguePotential v₂`). *(As noted in §3.4, `IsGarriguePotential` already implies an $L^{3/2} + L^\infty$ splitting via `|b| ≥ 1` vs. `< 1`, while `theorem_4E1_unconditional_garrigue` keeps Milestone 1's exact `decompositionBound` constants and preserves Milestone 1's conditional theorems on $L^{3/2} + L^\infty$ verbatim.)*

2. **Pillar B Discharge (`FormalChemPDE.Periodic`)**:
   - **Type-exact periodic pullback via `FormalChemPDE.Periodic.euclideanToTorus3`**:
     Reuse existing **`FormalChemPDE.Periodic.euclideanToTorus3`** (`FormalChemPDE/Periodic/CalderonZygmundTorus3.lean:1772`, `EuclideanSpace ℝ (Fin 3) → Torus3`):
     - Pull back potentials directly as `ṽ : Pos3 → ℝ := v.val ∘ FormalChemPDE.Periodic.euclideanToTorus3` and `w̃ : Pos3 → ℝ := w.pot ∘ FormalChemPDE.Periodic.euclideanToTorus3`;
     - Define the $N$-particle covering map `torusCover (N : ℕ) : Config N → Torus3N N := fun X j => FormalChemPDE.Periodic.euclideanToTorus3 (particlePos j X)`.
   - **Cross-cell weak derivatives & $H^2_{\mathrm{loc}}$ via periodic Fourier partial sums**:
     For any $\Psi \in \mathrm{H2AsTorus}\,(n+1)\,q$ with $\Psi \neq 0$ solving `periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam Ψ = (E : ℂ) • Ψ`:
     - **Explicit `q = 0` lemma**: Since `SpinSpace (n+1) 0 = EuclideanSpace ℂ (Fin (n+1) → Fin 0)` and `Fin (n+1) → Fin 0` is empty ($n + 1 \ge 1$), prove explicitly that `H2AsTorus (n+1) 0` is a `Subsingleton`, discharging `Ψ ≠ 0` vacuously.
     - **Explicit `n = 0` handling**: For $n = 0$ ($N = 1$), the pair-interaction sum $\sum_{1 \le i < j \le 1} \tilde w(x_i - x_j)$ is empty ($0$), with zero reliance on $N \ge 2$ (`garrigue_ucp_euclidean` requires only $1 \le N$, i.e. $d = 3N \ge 3$).
     - For $q \ge 1$, pick a spin index $\sigma : \mathrm{Fin}\,(n+1) \to \mathrm{Fin}\,q$ such that $u_\sigma(X) := (\mathrm{H2AsTorus.toL2}\,\Psi\, X)\,\sigma$ is nonzero in $L^2((\mathbb{T}^3)^{n+1})$, and pull back $\tilde u := u_\sigma \circ \mathrm{torusCover}\,(n+1)$.
     - Approximate $\Psi$ in `H2AsTorus (n+1) q` by its finite periodic Fourier partial sums $\Psi_K \in C^\infty((\mathbb{T}^3)^{n+1}; \mathbb{C}^{q^{n+1}})$. Each pullback $\tilde u_K := (\Psi_K)_\sigma \circ \mathrm{torusCover}\,(n+1)$ is globally smooth (`ContDiff ℝ ∞`) on $\mathbb{R}^{3(n+1)}$, so cross-cell integration by parts against any $\phi \in C_c^\infty(B_R(X_0))$ holds with **zero cell-boundary terms**.
     - Cover each bounded ball $B_R(X_0)$ by finitely many shifted fundamental cells (`FormalChemPDE.Periodic.periodCube`, `Set.univ.pi (fun j => Set.Ioc (t j) (t j + 2 * Real.pi))`, `SobolevTorus3.lean:1342`), where `measurePreserving_torusLift` / `measurePreserving_euclideanToTorus3` transfers $H^2$ convergence $\Psi_K \to \Psi$ into $L^2(B_R(X_0))$ convergence of $(\tilde u_K, \nabla \tilde u_K, \Delta \tilde u_K)$ and $L^p$ integrability of $\tilde v, \tilde w$ (`w.pot_memLp` at $p \in (2, 3)$). Passing to the limit $K \to \infty$ yields `IsLocalH2 (n+1) ũ` and $-\frac{1}{2}\Delta \tilde u + \big(\sum_j \tilde v(x_j) + \lambda \sum_{i < j} \tilde w(x_i - x_j)\big)\tilde u = E \tilde u$ a.e.
     - Applying `garrigue_ucp_euclidean` rules out any positive-measure zero set of $u_\sigma$ on $(\mathbb{T}^3)^{n+1}$, proving **`hasPeriodicUniqueContinuation_unconditional`** for all $n, q \in \mathbb{N}$.
   - Immediately export unconditional versions of Theorems **8B(2)** (`theorem_8B2_ensemble_v_rep_converges_unconditional`), **8B(3a)** (`theorem_8B3_sequential_compactness_unconditional`), **8B(3b)** (`theorem_8B3_boundary_and_connected_surjectivity_unconditional`), and **8B(4b)** (`theorem_8B4_moreau_yosida_converges_unconditional`).

---

## 4. Pillar D Detailed Mathematical Proof Architecture (`FormalChemPDE/FeynmanKac/`)

Pillar D discharges `HasStrictPositivitySingletGroundState` (`FormalChemPDE/Periodic/Theorem8BHelpers.lean:61`) on the scalar two-body torus Hilbert space `L2ScalarTorus2 := Lp ℂ 2 (lebesgueTorus3N 2)` ($\mathbb{T}^6 = (\mathbb{T}^3)^2$, physical Lebesgue measure `lebesgueTorus3N 2` of total mass $V^2 = (2\pi)^6$) for `periodicScalarTwoBodyHamiltonian` ($T_0 = -\frac{1}{2}\Delta_X$ with eigenvalues $\frac{1}{2}|K|^2$, plus $V(x_1, x_2) = v(x_1) + v(x_2) + \lambda w(x_1 - x_2)$ for $v \in L^p_0(\mathbb{T}^3)$, $2 < p < 3$, $w : \mathrm{AdmissiblePairInteraction}$, $\lambda \ge 0$).

**Critical architectural invariant — Limit Order**:
We **ALWAYS** pass to the Trotter limit **$m \to \infty$ FIRST** at fixed truncation level $M > 0$ (which drives the endpoint factor $e^{-M/m} \to 1$ and yields a truncation-independent lower bound $\operatorname{Re}\langle g, e^{-H_{V_M}} f \rangle \ge c_* (\int g)(\int f)$), and **THEN** pass to the truncation limit **$M \to \infty$** via eigenbasis Lipschitz convergence.

---

### 4.1 `FormalChemPDE/FeynmanKac/TorusHeatKernel.lean`

1. **1D periodic heat kernel $p_t^{(1)}$ ($t > 0$, $x \in \mathbb{T}^1 = \mathbb{R}/2\pi\mathbb{Z}$, Lebesgue measure $dx$ of mass $2\pi$)**:
   Define by absolutely convergent Fourier series:
   $$p_t^{(1)}(x) := \frac{1}{2\pi} \sum_{k \in \mathbb{Z}} e^{-\frac{t}{2} k^2} \cos(k x_{\mathrm{rep}}) = \operatorname{Re}\!\left(\frac{1}{2\pi} \sum_{k \in \mathbb{Z}} e^{-\frac{t}{2} k^2} e^{i k x_{\mathrm{rep}}}\right).$$
   By Mathlib's 1D Gaussian Poisson summation theorem **`Complex.tsum_exp_neg_quadratic`** (`Mathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean:84`, zero `TauCeti.Analysis.Fourier.PoissonSummation` import needed!) instantiated at $a := \frac{t}{2\pi}$ ($\operatorname{Re} a > 0$) and $b := \frac{i x_{\mathrm{rep}}}{2\pi}$ — which turns $-\pi a n^2 + 2\pi b n = -\frac{t}{2} n^2 + i x_{\mathrm{rep}} n$ and $-\frac{\pi}{a}(n + ib)^2 = -\frac{(2\pi n - x_{\mathrm{rep}})^2}{2t}$, reindexing $m = -n$ — dividing by $2\pi$ yields:
   $$p_t^{(1)}(x) = \frac{1}{\sqrt{2\pi t}} \sum_{m \in \mathbb{Z}} \exp\!\left(-\frac{(x_{\mathrm{rep}} + 2\pi m)^2}{2t}\right) \qquad (\forall\, x \in \mathbb{T}^1,\; t > 0).$$
   Immediate consequences (taking $x_{\mathrm{rep}} \in [-\pi, \pi]$):
   - **Strict lower bound** (retaining only $m = 0$):
     $$p_t^{(1)}(x) \ge \frac{1}{\sqrt{2\pi t}} \exp\!\left(-\frac{\pi^2}{2t}\right) > 0.$$
   - **Uniform upper bound** (using $|x_{\mathrm{rep}} + 2\pi m| \ge \pi |m|$ for $|m| \ge 1$ and $\sum_{m=1}^\infty e^{-\pi^2 m^2 / (2t)} \le \int_0^\infty e^{-\pi^2 u^2 / (2t)}\,du = \sqrt{t / (2\pi)}$):
     $$p_t^{(1)}(x) \le \frac{1}{\sqrt{2\pi t}} + \frac{1}{\pi} \qquad (\forall\, x \in \mathbb{T}^1,\; t > 0).$$
   - Smoothness, evenness $p_t^{(1)}(-x) = p_t^{(1)}(x)$, and unit mass $\int_{\mathbb{T}^1} p_t^{(1)}(x)\,dx = 1$.

2. **3D and 6D periodic heat kernels ($p_t$ on $\mathbb{T}^3$, $P_t$ on $\mathbb{T}^6$)**:
   $$p_t(x) := \prod_{j=1}^3 p_t^{(1)}(x_j), \qquad P_t(X) := p_t(X\, 0)\, p_t(X\, 1) \qquad (X : \mathrm{Torus3N}\, 2).$$
   Exact properties exported:
   - **Fourier coefficients**: $\int_{\mathbb{T}^3} \overline{\mathrm{char3}\, k\, x}\, p_t(x)\, d\mathrm{lebesgueTorus3}(x) = e^{-\frac{t}{2}\mathrm{freqSq}\, k}$, and similarly on $\mathbb{T}^6$ with $e^{-\frac{t}{2}\mathrm{torusFreqSq}\, K}$.
   - **Unit mass & evenness**: $\int_{\mathbb{T}^3} p_t = 1$, $\int_{\mathbb{T}^6} P_t = 1$, $p_t(-x) = p_t(x)$, $P_t(-X) = P_t(X)$.
   - **Pointwise lower and upper bounds**:
     $$0 < c_0(t) := (2\pi t)^{-3/2} \exp\!\left(-\frac{3\pi^2}{2t}\right) \le p_t(x) \le C_0 (1 + t^{-3/2}), \qquad C_0 := 4(2\pi)^{-3/2},$$
     and $0 < c_0(t)^2 \le P_t(X) \le C_0^2 (1 + t^{-3/2})^2$ (for all $t > 0$).
   - **$L^{q'}$ norm bound** (for $1 < q < \infty$, $\frac{1}{q} + \frac{1}{q'} = 1$):
     $$\|p_t\|_{L^{q'}(\mathrm{lebesgueTorus3})} \le \|p_t\|_{L^\infty}^{1/q} \le C_0^{1/q} \big(1 + t^{-3/(2q)}\big).$$
   - **Chapman–Kolmogorov semigroup identity**: By uniqueness of Fourier coefficients of continuous periodic functions,
     $$\int_{\mathbb{T}^3} p_s(x - y) p_t(y)\, dy = p_{s+t}(x), \qquad \int_{\mathbb{T}^6} P_s(X - Y) P_t(Y)\, dY = P_{s+t}(X) \qquad (\forall\, s, t > 0).$$
   - **Single-particle and exact pair-coordinate marginals**:
     $$\int_{\mathbb{T}^6} P_t(X - Y) f(Y\, j)\, dY = \int_{\mathbb{T}^3} p_t(X\, j - z) f(z)\, dz \qquad (j \in \{0, 1\}),$$
     $$\int_{\mathbb{T}^6} P_t(X - Y) f(Y\, 0 - Y\, 1)\, dY = \int_{\mathbb{T}^3} p_{2t}\big((X\, 0 - X\, 1) - z\big) f(z)\, dz$$
     (proved by the translation substitution $z = y_0 - y_1$ at fixed $y_1$, evenness of $p_t$, and $p_t * p_t = p_{2t}$).
   - **Identification with diagonal free heat semigroup `freeHeatSemigroup t`**:
     Define `freeHeatSemigroup (t : ℝ) : L2ScalarTorus2 →L[ℂ] L2ScalarTorus2` (for $t \ge 0$) by multiplying mode $K$ in `scalarFourierTorus2` by $e^{-\frac{t}{2}\mathrm{torusFreqSq}\, K}$. Prove that for every $t > 0$ and $f \in \mathrm{L2ScalarTorus2}$:
     $$(\mathrm{freeHeatSemigroup}\, t\, f)(X) =^{\text{ae}} \int_{\mathbb{T}^6} P_t(X - Y) f(Y)\, d\mathrm{lebesgueTorus3N}\, 2(Y).$$

---

### 4.2 `FormalChemPDE/FeynmanKac/DiscreteTrotterBridge.lean`

Fix $p \in (2, 3)$, $v \in L^p_0(\mathbb{T}^3)$, $w : \mathrm{AdmissiblePairInteraction}$, $\lambda \ge 0$. Set:
- $q := \min(p, 5/2) \in (2, 3)$ (so $v \in L^q(\mathbb{T}^3)$ and $w.\mathrm{pot} \in L^q(\mathbb{T}^3)$ via `w.pot_memLp`),
- $V(X) := \mathrm{configurationPotential}\, v.\mathrm{val}\, w.\mathrm{pot}\, \lambda\, X = v(X\, 0) + v(X\, 1) + \lambda w(X\, 0 - X\, 1)$,
- Truncated real potential $V_M(X) := \max(-M, \min(M, V(X)))$ for $M > 0$, satisfying $|V_M(X)| \le \min(M, |V(X)|)$.

#### Step 1: Discrete Trotter Operator & Finite-Dimensional Tonelli Kernel
For $m \ge 1$ (`m : ℕ`, `hm : 1 ≤ m`) and $M > 0$, define the bounded operator on `L2ScalarTorus2`:
$$K_{m, M} := \Big(\mathrm{freeHeatSemigroup}\,(1/m) \circ M_{e^{-\frac{1}{m} V_M}}\Big)^m \in \mathcal{B}(\mathrm{L2ScalarTorus2}).$$
By induction on $m$ using Fubini/Tonelli (since $P_{1/m}$ and $e^{-\frac{1}{m} V_M}$ are bounded on the finite-measure space $\mathbb{T}^6$), $K_{m, M}$ is an integral operator
$$(K_{m, M} f)(X_0) =^{\text{ae}} \int_{\mathbb{T}^6} \mathcal{K}_{m, M}(X_0, X_m) f(X_m)\, dX_m,$$
with explicit positive measurable kernel $\mathcal{K}_{1, M}(X_0, X_1) := P_1(X_0 - X_1) e^{-V_M(X_1)}$ and, for $m \ge 2$:
$$\mathcal{K}_{m, M}(X_0, X_m) = e^{-\frac{1}{m} V_M(X_m)}\, P_1(X_0 - X_m) \int_{(\mathbb{T}^6)^{m-1}} \exp\!\left(-\frac{1}{m}\sum_{k=1}^{m-1} V_M(X_k)\right) d\mathbb{P}_{X_0, X_m}^{(m)}(X_1, \dots, X_{m-1}),$$
where the **discrete Brownian-bridge probability measure** on $(\mathbb{T}^6)^{m-1}$ is
$$d\mathbb{P}_{X_0, X_m}^{(m)}(X_1, \dots, X_{m-1}) := \frac{\prod_{k=0}^{m-1} P_{1/m}(X_k - X_{k+1})}{P_1(X_0 - X_m)}\, dX_1 \cdots dX_{m-1}.$$
Iterated Chapman–Kolmogorov confirms $\mathbb{P}_{X_0, X_m}^{(m)}((\mathbb{T}^6)^{m-1}) = 1$.

#### Step 2: Bridge Marginal Bound & Uniform Riemann Sum
For each $1 \le k \le m - 1$, integrating out $\{X_j : j \neq k\}$ by Chapman–Kolmogorov gives the exact step-$k$ marginal density of $X_k = Y$:
$$\rho_{k, m}(Y; X_0, X_m) = \frac{P_{k/m}(X_0 - Y)\, P_{1 - k/m}(Y - X_m)}{P_1(X_0 - X_m)}.$$
Set $u_k := k / m \in (0, 1)$, $t_k := \min(u_k, 1 - u_k) \in (0, \frac{1}{2}]$, $c_1 := c_0(1)^2 > 0$, and $C_1 := \sup_{s \ge 1/2, Z} P_s(Z) \le C_0^2(1 + 2^{3/2})^2$. Since $\max(u_k, 1 - u_k) \ge \frac{1}{2}$:
$$\rho_{k, m}(Y; X_0, X_m) \le \frac{C_1}{c_1}\, P_{t_k}(Z_k - Y), \qquad Z_k := \begin{cases} X_0 & \text{if } u_k \le 1/2, \\ X_m & \text{if } u_k > 1/2. \end{cases}$$
Applying the single-particle and pair-coordinate marginals of $P_{t_k}$ (`TorusHeatKernel.lean`), Hölder's inequality with $(q, q')$, and $\|p_s\|_{L^{q'}} \le C_0^{1/q}(1 + s^{-3/(2q)})$ (plus $(2t_k)^{-3/(2q)} \le t_k^{-3/(2q)}$):
$$\mathbb{E}_{X_0, X_m}^{(m)}\big[|V_M(X_k)|\big] \le \frac{C_1}{c_1} C_0^{1/q} \big(2\|v\|_{L^q} + \lambda \|w\|_{L^q}\big)\big(1 + t_k^{-3/(2q)}\big).$$
Summing over $k = 1, \dots, m - 1$ and bounding the **right-endpoint Riemann sum** for the decreasing function $u \mapsto u^{-3/(2q)}$ ($\frac{1}{m}(k/m)^{-3/(2q)} \le \int_{(k-1)/m}^{k/m} u^{-3/(2q)}\,du$ for $1 \le k \le \lfloor m/2 \rfloor$, doubled by $k \leftrightarrow m - k$) against the convergent integral $\int_0^{1/2} u^{-3/(2q)}\,du = \frac{2^{\frac{3}{2q} - 1}}{1 - \frac{3}{2q}} < \infty$ (since $q > 2 \implies \frac{3}{2q} < \frac{3}{4} < 1$):
$$\mathbb{E}_{X_0, X_m}^{(m)}\!\left[\frac{1}{m}\sum_{k=1}^{m-1} |V_M(X_k)|\right] \le B := \frac{C_1}{c_1} C_0^{1/q} \big(2\|v\|_{L^q} + \lambda \|w\|_{L^q}\big)\left(1 + \frac{2^{\frac{3}{2q}}}{1 - \frac{3}{2q}}\right) < \infty,$$
where $B$ is **completely independent of $m$, $M$, $X_0$, and $X_m$**.

#### Step 3: Discrete Trotter–Jensen Kernel Lower Bound ($c_* e^{-M/m}$)
Applying Jensen's inequality (`ConvexOn.map_integral_le`) to the convex function $s \mapsto e^{-s}$ under $\mathbb{P}_{X_0, X_m}^{(m)}$ and combining with $P_1(X_0 - X_m) \ge c_1$ and the endpoint bound $e^{-\frac{1}{m} V_M(X_m)} \ge e^{-M/m}$ yields:
$$\mathcal{K}_{m, M}(X_0, X_m) \ge c_*\, e^{-M/m} \qquad (\forall\, X_0, X_m \in \mathbb{T}^6,\; \forall\, m \ge 1,\; \forall\, M > 0), \qquad c_* := c_1 e^{-B} > 0.$$
Consequently, for all real-valued a.e. nonnegative $f, g \in \mathrm{L2ScalarTorus2}$ (i.e. `(f X).im = 0 ∧ 0 ≤ (f X).re` a.e.):
$$\operatorname{Re}\langle g, K_{m, M} f \rangle_{\mathbb{C}} \ge c_*\, e^{-M/m} \left(\int_{\mathbb{T}^6} (g X).\mathrm{re}\, dX\right)\left(\int_{\mathbb{T}^6} (f X).\mathrm{re}\, dX\right).$$
Furthermore, $K_{m, M}$ commutes with pointwise complex conjugation on `L2ScalarTorus2`.

---

### 4.3 `FormalChemPDE/FeynmanKac/TrotterSemigroupLimit.lean`

**Explicit `import all` dependency**: `TrotterSemigroupLimit.lean` uses **`import all FormalChemPDE.Periodic.PeriodicManyBody`** to access the private Milestone 2 theorems `scalarPotential_relativeBound` (`PeriodicManyBody.lean:2419`) and `form_lower_from_relative_bound` (`PeriodicManyBody.lean:2847`), and imports **`TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis`** (`:113`) — requiring **neither** `TauCeti.Analysis.InnerProductSpace.Variational.Spectrum` (real-only) **nor** `ThermalSemigroupAnalytic` (Hankel contours).

#### Step 1: Uniform-in-$M$ Semiboundedness, Complex Compact-Resolvent Eigenbasis & Spectral Semigroup
For $M > 0$, define $H_{V_M} := \mathrm{scalarTwoBodyKinetic} + M_{V_M}$ on `L2ScalarTorus2`, and let $H := \mathrm{periodicScalarTwoBodyHamiltonian}\, hp2.\mathrm{le}\, hp3\, v\, w\, \lambda\, h\lambda$.
- **Uniform lower bound via Milestone 2**: Because $|V_M(X)| \le |V(X)|$ pointwise everywhere, private `scalarPotential_relativeBound` (`:2419`) immediately gives the **identical** relative bound for $V_M$ (with constants completely independent of $M$), and private `form_lower_from_relative_bound` (`:2847`) yields a single constant $C_0 \ge 0$ (independent of $M$) such that:
  - $\mathcal{D}(H_{V_M}) = \mathcal{D}(H) = \mathcal{D}(T_0) = \mathrm{Set.range}\, \mathrm{H2ScalarTorus2.toL2}$;
  - $H_{V_M}$ and $H$ are self-adjoint with $\operatorname{Re}\langle u, H_{V_M} u \rangle \ge -C_0 \|u\|^2$ and $\operatorname{Re}\langle u, H u \rangle \ge -C_0 \|u\|^2$ for all $u \in \mathcal{D}(T_0)$.
- **Complex spectral decomposition via `LinearPMap.Eigenbasis`**:
  1. Prove `H2ScalarTorus2.toL2 : H2ScalarTorus2 →L[ℂ] L2ScalarTorus2` is compact (diagonal Fourier multiplier $(1 + \mathrm{torusFreqSq}\, K)^{-1} \to 0$ along `Filter.cofinite`).
  2. Using the graph-norm equivalence $\mathcal{D}(A) = \mathrm{Set.range}(\mathrm{H2ScalarTorus2.toL2})$ for $A \in \{H_{V_M}, H\}$, prove the resolvent $(i - A)^{-1}$ maps `L2ScalarTorus2` boundedly into `H2ScalarTorus2`, hence `A.HasCompactResolvent`.
  3. Invoke **`TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis`** (`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`, `Eigenbasis.lean:113`) directly on the complex Hilbert space `L2ScalarTorus2` to obtain an orthonormal `HilbertBasis` $\{\phi_a\}_{a \in \kappa}$ of eigenvectors of $A$ with real eigenvalues $\lambda_a \ge -C_0$.
  4. **Lowest eigenvalue attainment**: Because $(1 + \lambda_a^2)^{-1}$ are the eigenvalues of the compact positive operator `A.invOneAddSq`, only finitely many indices satisfy $\lambda_a \le \lambda_{a_*} + 1$, so the infimum $E_0 := \inf_a \lambda_a \ge -C_0$ is attained at some basis index $a_0$ (with $A \phi_{a_0} = E_0 \phi_{a_0}$).
- **Spectral semigroup**:
  Define for any compact-resolvent self-adjoint $A \ge -C_0$ on `L2ScalarTorus2` and $t \ge 0$ the bounded self-adjoint spectral semigroup
  $$S_A(t) f := \sum_a e^{-t \lambda_a} \langle \phi_a, f \rangle \phi_a \in \mathcal{B}(\mathrm{L2ScalarTorus2}), \qquad \|S_A(t)\| \le e^{t C_0},$$
  setting `scalarTwoBodySemigroup hp2.le hp3 v w lam hlam t := S_H(t)`.

#### Step 2: Limit 1 — Eigenbasis 1-Step Error & Telescoping Trotter Convergence ($m \to \infty$ at Fixed $M$)
Fix $M > 0$, write $B := M_{V_M} \in \mathcal{B}(\mathrm{L2ScalarTorus2})$ ($\|B\| \le M$), $U_m := \mathrm{freeHeatSemigroup}\,(1/m) \circ M_{e^{-\frac{1}{m} V_M}}$ (so $K_{m, M} = U_m^m$), and $S(t) := S_{H_{V_M}}(t)$.
- Uniform operator bounds: $\|U_m^k\| \le e^{k M/m} \le e^M$ and $\|S(t)\| \le e^{C_0 t} \le e^{C_0}$ for $0 \le k \le m$, $t \in [0, 1]$.
- **1-step error $o(1/m)$ on eigenvectors (zero compact-orbit machinery!)**: Let $u \in \mathcal{D}(T_0)$ be any eigenvector of $H_{V_M}$ with $H_{V_M} u = \lambda u$ (so $S(t) u = e^{-t\lambda} u$ and $T_0 u = \lambda u - B u$). With $h := 1/m$, split:
  $$(U_m - S(h)) u = e^{-h T_0}(e^{-h B} - I + h B) u - h(e^{-h T_0} - I) B u + \Big((e^{-h T_0} - I + h T_0) - (e^{-h\lambda} - 1 + h\lambda) I\Big) u.$$
  Bounding the three pieces individually on the single fixed vector $u \in \mathcal{D}(T_0)$:
  1. $\|e^{-h T_0}(e^{-h B} - I + h B) u\|_2 \le \frac{1}{2} h^2 M^2 e^M \|u\|_2 = O(1/m^2)$;
  2. $\|h(e^{-h T_0} - I) B u\|_2 = h \cdot \|(e^{-h T_0} - I)(B u)\|_2 = o(1/m)$ by strong continuity of `freeHeatSemigroup` at the fixed vector $B u$;
  3. $|e^{-h\lambda} - 1 + h\lambda| = O(h^2)$, and $\|(e^{-h T_0} - I + h T_0) u\|_2 = h \big(\sum_K |\frac{e^{-h E_K} - 1 + h E_K}{h E_K}|^2 |E_K \hat u_K|^2\big)^{1/2} = o(1/m)$ directly by dominated convergence on the diagonal Fourier series of $T_0 u \in \mathrm{L2ScalarTorus2}$ (since $|\frac{e^{-s} - 1 + s}{s}| \le 1$ and $\to 0$ as $s \to 0^+$)!
- **Telescoping & density**: For any eigenvector $u$ of $H_{V_M}$:
  $$\|U_m^m u - S(1) u\|_2 = \left\|\sum_{k=0}^{m-1} U_m^{m-1-k}(U_m - S(1/m)) e^{-\frac{k}{m}\lambda} u\right\|_2 \le m\, e^M e^{C_0} \|(U_m - S(1/m)) u\|_2 \xrightarrow{m \to \infty} 0.$$
  By linearity this extends to finite linear combinations of the `HilbertBasis` eigenvectors of $H_{V_M}$ (which are dense in `L2ScalarTorus2`), and the uniform operator bound $\|U_m^m - S(1)\| \le e^M + e^{C_0}$ extends strong convergence to all $f \in \mathrm{L2ScalarTorus2}$:
  $$\lim_{m \to \infty} \|K_{m, M} f - e^{-H_{V_M}} f\|_2 = 0 \qquad (\forall\, f \in \mathrm{L2ScalarTorus2}).$$
- Passing to $m \to \infty$ in `DiscreteTrotterBridge.lean`'s lower bound sends $e^{-M/m} \to 1$, yielding:
  $$\operatorname{Re}\langle g, e^{-H_{V_M}} f \rangle_{\mathbb{C}} \ge c_* \left(\int_{\mathbb{T}^6} (g X).\mathrm{re}\, dX\right)\left(\int_{\mathbb{T}^6} (f X).\mathrm{re}\, dX\right) \qquad (\forall\, M > 0,\; c_* \text{ independent of } M)!$$

#### Step 3: Limit 2 — Direct Eigenbasis Lipschitz Truncation Convergence ($M \to \infty$, Zero Hankel Contours!)
Let $u \in \mathcal{D}(T_0) = \mathcal{D}(H) = \mathcal{D}(H_{V_M})$ be any eigenvector of $H = H_v^\lambda$ with $H u = E u$ (so $E \ge -C_0$ and $e^{-H} u = e^{-E} u$). Expand $u$ in the orthonormal eigenbasis $\{(\lambda_a^{(M)}, \phi_a^{(M)})\}$ of $H_{V_M}$ (where every $\lambda_a^{(M)} \ge -C_0$):
- Using the elementary Mean Value Theorem Lipschitz bound $|e^{-a} - e^{-b}| \le e^{C_0} |a - b|$ for all $a, b \ge -C_0$ and self-adjointness $\langle \phi_a^{(M)}, (H_{V_M} - E) u \rangle = (\lambda_a^{(M)} - E)\langle \phi_a^{(M)}, u \rangle$:
  $$\|(e^{-H_{V_M}} - e^{-E}) u\|_2^2 = \sum_a \big|e^{-\lambda_a^{(M)}} - e^{-E}\big|^2 |\langle \phi_a^{(M)}, u \rangle|^2 \le e^{2 C_0} \sum_a |\lambda_a^{(M)} - E|^2 |\langle \phi_a^{(M)}, u \rangle|^2 = e^{2 C_0} \|(H_{V_M} - H) u\|_2^2.$$
- Hence
  $$\|(e^{-H_{V_M}} - e^{-H}) u\|_2 \le e^{C_0} \|(V_M - V) u\|_2 \xrightarrow{M \to \infty} 0$$
  directly by Lebesgue dominated convergence (since $|(V_M - V) u|^2 \to 0$ a.e. with integrable majorant $4|V u|^2 \in L^1(\mathbb{T}^6)$)!
- Extending from the dense linear span of the `HilbertBasis` eigenvectors of $H$ via the uniform bound $\|e^{-H_{V_M}} - e^{-H}\| \le 2 e^{C_0}$ yields strong convergence $e^{-H_{V_M}} f \to e^{-H} f$ for all $f \in \mathrm{L2ScalarTorus2}$.
- Passing $M \to \infty$ exports:
  1. **`scalarTwoBodySemigroup_positivity_improving`**:
     $$\operatorname{Re}\langle g, e^{-H} f \rangle_{\mathbb{C}} \ge c_* \left(\int_{\mathbb{T}^6} (g X).\mathrm{re}\, dX\right)\left(\int_{\mathbb{T}^6} (f X).\mathrm{re}\, dX\right)$$
     for all real-valued a.e. nonnegative $f, g \in \mathrm{L2ScalarTorus2}$;
  2. **`scalarTwoBodySemigroup_conj`**: Pointwise complex conjugation commutes with $e^{-H_v^\lambda}$ on `L2ScalarTorus2` (inherited directly from $K_{m, M}$ through the two strong limits $m \to \infty$ and $M \to \infty$).

---

### 4.4 `FormalChemPDE/FeynmanKac/SingletPositivity.lean`

**Explicit `import all` dependency**: `SingletPositivity.lean` uses **`import all FormalChemPDE.Periodic.Theorem8BHelpers`** to access Milestone 2's private singlet-lift lemmas `singlet_graph` (`Theorem8BHelpers.lean:795`) and `singlet_norm_density` (`Theorem8BHelpers.lean:818-833`).

Let $S := e^{-H}$ on `L2ScalarTorus2`, where $H = \mathrm{periodicScalarTwoBodyHamiltonian}\, hp2.\mathrm{le}\, hp3\, v\, w\, \lambda\, h\lambda$ has lowest eigenvalue $E_0 := \inf \sigma(H)$ attained at some eigenstate $\Phi_0$ (`TrotterSemigroupLimit.lean` Step 1), and largest $S$-eigenvalue $\mu_0 := e^{-E_0} = \|S\| > 0$.

1. **Cone preservation & uniform pointwise lower bound**:
   Testing $\operatorname{Re}\langle \mathbf{1}_A, S f \rangle \ge c_* |A| \int f$ over all measurable $A \subseteq \mathbb{T}^6$ gives, for every real-valued $f \ge 0$ a.e.: $S f$ is real-valued (by `scalarTwoBodySemigroup_conj`) and $(S f)(X) \ge c_* \int_{\mathbb{T}^6} f$ for a.e. $X \in \mathbb{T}^6$.
2. **Reed–Simon Theorem XIII.43 — Real ground state construction, strict positivity & simplicity**:
   - **Constructing a real-valued ground state**: From any nonzero complex ground eigenstate $\Phi_0$ ($H \Phi_0 = E_0 \Phi_0$, hence $S \Phi_0 = \mu_0 \Phi_0$), apply `scalarTwoBodySemigroup_conj` (`TrotterSemigroupLimit.lean`) to deduce that both $\operatorname{Re}\Phi_0 = \frac{1}{2}(\Phi_0 + \overline{\Phi_0})$ and $\operatorname{Im}\Phi_0 = \frac{1}{2i}(\Phi_0 - \overline{\Phi_0})$ satisfy $S w = \mu_0 w$ (and hence $H w = E_0 w$ via the spectral expansion of $S = e^{-H}$). Since $\Phi_0 \neq 0$, at least one of $\operatorname{Re}\Phi_0, \operatorname{Im}\Phi_0$ is nonzero; normalizing it gives a real-valued normalized ground state $u \in \mathcal{D}(H)$ with $H u = E_0 u$ and $S u = \mu_0 u$.
   - Decompose $u = u_+ - u_-$ with $u_\pm \ge 0$ a.e., so $|u| = u_+ + u_-$ has $\||u|\|_2 = 1$. Then:
     $$\mu_0 = \langle u, S u \rangle = \langle u_+, S u_+ \rangle + \langle u_-, S u_- \rangle - 2\langle u_+, S u_- \rangle \le \langle |u|, S |u| \rangle \le \mu_0 \||u|\|_2^2 = \mu_0,$$
     forcing $\langle u_+, S u_- \rangle = 0$. Since $\langle u_+, S u_- \rangle \ge c_* (\int u_+)(\int u_-)$ and $c_* > 0$, either $u_+ = 0$ a.e. or $u_- = 0$ a.e.
   - Replacing $u$ by $-u$ if needed, $u \ge 0$ a.e. and $\|u\|_2 = 1 \implies \int_{\mathbb{T}^6} u > 0$, hence:
     $$u(X) = \mu_0^{-1} (S u)(X) \ge \eta := \frac{c_*}{\mu_0} \int_{\mathbb{T}^6} u > 0 \qquad \text{for a.e. } X \in \mathbb{T}^6.$$
   - **Simplicity**: If $\Phi \in \mathcal{D}(H)$ satisfies $H \Phi = E_0 \Phi$ and $\langle u, \Phi \rangle = 0$, then (again by `scalarTwoBodySemigroup_conj`) both $\operatorname{Re}\Phi$ and $\operatorname{Im}\Phi$ are real ground states orthogonal to $u$. If either were nonzero, normalizing it would give a ground state strictly positive or strictly negative a.e., contradicting orthogonality to $u \ge \eta > 0$ a.e. Hence $\Phi = 0$, proving $\Phi = \langle u, \Phi \rangle \cdot u$ for all $\Phi \in \ker(H - E_0)$.
3. **Exchange symmetry**:
   Let $\tau(X) := X \circ \mathrm{Equiv.swap}\, 0\, 1$ on `Torus3N 2`. Since $T_0$ and $V(x_0, x_1) = v(x_0) + v(x_1) + \lambda w(x_0 - x_1)$ both commute with $\tau$ (using `w.even : ∀ x, w (-x) = w x`), $u \circ \tau \in \mathcal{D}(H)$ is also an $E_0$-eigenstate. By simplicity, $u \circ \tau = c \cdot u$ with $c^2 = 1$; positivity $u \ge \eta > 0$ a.e. rules out $c = -1$, so $u(X \circ \mathrm{Equiv.swap}\, 0\, 1) = u(X)$ a.e.
4. **Regularity & strict positivity of one-body density $\rho_0$**:
   - Let $\Psi_0 \in \mathrm{H2ScalarTorus2}$ be the unique preimage of $u$ under `H2ScalarTorus2.toL2` (via `periodicScalarTwoBodyHamiltonian_domain_eq_H2`).
   - Since $|u(X)|^2 \ge \eta^2$ a.e. on $\mathbb{T}^6$, Fubini gives for a.e. $x \in \mathbb{T}^3$:
     $$\mathrm{scalarTwoBodyDensity}\, u\, x = 2 \int_{\mathbb{T}^3} |u(x, y)|^2\, dy \ge 2 (2\pi)^3 \eta^2 > 0.$$
   - Reuse private `singlet_graph` (`Theorem8BHelpers.lean:795`) and `singlet_norm_density` (`Theorem8BHelpers.lean:818-833`) via `import all FormalChemPDE.Periodic.Theorem8BHelpers` to lift $\Psi_0$ to the fermionic $N = 2, q = 2$ antisymmetric singlet eigenstate $\Psi_f \in \mathrm{H2AsTorus}\, 2\, 2$ with `periodicHamiltonian 2 2 hp2.le hp3 v w lam hlam Ψ_f = (E₀ : ℂ) • Ψ_f` and `periodicDensity Ψ_f =ᵐ scalarTwoBodyDensity u`.
   - Apply Milestone 2's `PeriodicDensityIdentity.eigenstate_density_mem_PeriodicW2p` to $\Psi_f$ to obtain $\rho_0 \in \mathrm{PeriodicW2p}\, p$ with `scalarTwoBodyDensity u =ᵐ ρ₀.toLp`.
   - Since `ρ₀.contRep hp2` is continuous on $\mathbb{T}^3$ and `lebesgueTorus3` has full support (`IsOpenPosMeasure`), $\rho_0.\mathrm{contRep}\, hp2\, x \ge 2(2\pi)^3 \eta^2$ for **every** $x \in \mathbb{T}^3$, hence $0 < 2(2\pi)^3 \eta^2 \le \mathrm{sInf}(\mathrm{Set.range}(\rho_0.\mathrm{contRep}\, hp2))$.
   - Package all six conjuncts to export **`hasStrictPositivitySingletGroundState_unconditional`**.

---

## 5. Joint Closure, Exact Π-Type Contracts & Module Dependency DAG

### 5.1 Exact Lean 4.36 Π-Type Contracts for Gate (a1) (`scripts/AxiomAudit.lean`)

Every contract below has been checked verbatim against existing definitions and binder orders in `FormalChemPDE/DFT/Theorem4E1.lean`, `FormalChemPDE/Coulomb/ManyBodyHamiltonian.lean`, `FormalChemPDE/Coulomb/ClosedFormSelfAdjoint.lean`, `FormalChemPDE/ManyBody/SobolevL6.lean`, `FormalChemPDE/Periodic/Theorem8BHelpers.lean`, `FormalChemPDE/Periodic/PeriodicManyBody.lean`, `FormalChemPDE/Periodic/CalderonZygmundTorus3.lean`, `FormalChemPDE/Periodic/SobolevTorus3.lean`, and `FormalChemPDE/Periodic/Theorem8B.lean`. Each block includes explicit `open` / qualified names so it elaborates verbatim, omits unnecessary binders (e.g., `hptop : p ≠ ⊤` is eliminated by $p_{\mathrm{eff}} = \min(p, 5/2)$), and in `scripts/AxiomAudit.lean` (`#audit_type`) all non-dependent `Prop` hypotheses use anonymous arrows `→` or `_`-prefixed names with matching outer Π `BinderInfo` (Gate (a1) upgrade).

#### Pillar C Contracts (`namespace FormalChemPDE.UCP`)

```lean
open MeasureTheory FormalChemPDE FormalChemPDE.Coulomb FormalChemPDE.DFT FormalChemPDE.Periodic
open scoped ENNReal InnerProductSpace

namespace FormalChemPDE.UCP

-- FormalChemPDE/UCP/EuclideanSobolev.lean
-- Shared complex-valued weak Laplacian, H² predicates, LocallyMemLp, schrodingerResidual
theorem weakLaplacian_unique
    (d : ℕ) (u g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ)
    (h₁ : HasWeakLaplacian d u g₁) (h₂ : HasWeakLaplacian d u g₂) :
    g₁ =ᵐ[volume] g₂

theorem IsGlobalH2.toIsLocalH2
    {N : ℕ} {u : Config N → ℂ} (hu : IsGlobalH2 (3 * N) (u ∘ (configEquivEuclidean N).symm)) :
    IsLocalH2 N u

-- FormalChemPDE/UCP/CarlemanWeight.lean (depends on EuclideanSobolev; zero CoordAbsorption import)
-- Pure Cartesian strong Carleman estimate on annulus-supported H² functions in ℝ^d (d ≥ 3)
theorem cartesian_carleman_H2
    (d : ℕ) : 3 ≤ d →
    ∀ {ε R : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < R → R ^ ε ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ {δ τ : ℝ}, 0 < δ → δ < R → 1 ≤ τ →
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℂ),
        IsAnnulusH2 d δ R u →
        let f : EuclideanSpace ℝ (Fin d) → ℂ :=
          fun x => ((‖x‖ ^ (1 + ε / 2) * Real.exp (τ * carlemanWeight ε ‖x‖) : ℝ) : ℂ) * u x
        let rhs : ℝ :=
          (∫ x, ‖x‖ ^ 2 * Real.exp (2 * τ * carlemanWeight ε ‖x‖) * ‖weakLaplacian d u x‖ ^ 2) ^ (1 / 2 : ℝ)
        (∫ x, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ C * R ^ 2 * τ ^ (-(3 / 2 : ℝ)) * rhs ∧
        (∫ x, ‖weakLaplacian d f x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ C * τ ^ (1 / 2 : ℝ) * rhs

-- FormalChemPDE/UCP/CoordAbsorption.lean (depends on EuclideanSobolev; zero CarlemanWeight import)
-- 3D Fourier Agmon + pointwise L^{2q/(q-2)} interpolation, 3N-dim coordinatewise lifting,
-- shifted radial-weight Hölder (a.e.), and positive-measure → infinite-order vanishing (all 2 < p ≤ ⊤)
theorem agmon_3D_Lp_interp
    {q : ℝ} : 2 < q →
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : Pos3 → ℂ), IsGlobalH2 3 h →
        eLpNorm h (ENNReal.ofReal (2 * q / (q - 2))) volume ≤
          ENNReal.ofReal C * (eLpNorm h 2 volume) ^ (1 - 3 / (2 * q)) *
            (eLpNorm (weakLaplacian 3 h) 2 volume) ^ (3 / (2 * q))

theorem infinite_order_vanishing_of_pos_measure
    (N : ℕ) : 1 ≤ N →
    ∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) < p →
    ∀ (v w : Pos3 → ℝ) (lam E : ℝ),
      LocallyMemLp v p volume → LocallyMemLp w p volume →
      ∀ (u : Config N → ℂ), IsLocalH2 N u →
        (∀ᵐ X ∂volume, schrodingerResidual N v w lam E u X = 0) →
        0 < volume {X : Config N | u X = 0} →
        ∃ X₀ : Config N, ∀ k : ℕ, ∃ C r₀ : ℝ, 0 < r₀ ∧
          ∀ r : ℝ, 0 < r → r ≤ r₀ →
            ∫ X in Metric.ball X₀ r, ‖u X‖ ^ 2 ≤ C * r ^ k

-- FormalChemPDE/UCP/GarrigueUCP.lean
-- Uniform-radius L^p-absorbed Carleman (ε depends only on p; valid for every center X₀ and R^ε ≤ 1/2)
-- & global Euclidean Garrigue UCP (all 2 < p ≤ ⊤)
theorem carleman_lp_absorption_3N
    (N : ℕ) : 1 ≤ N →
    ∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) < p →
    ∀ (v w : Pos3 → ℝ) (lam E : ℝ),
      LocallyMemLp v p volume → LocallyMemLp w p volume →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
        ∀ (X₀ : Config N) (R : ℝ), 0 < R → R ^ ε ≤ 1 / 2 →
          ∃ (τ₀ C : ℝ), 1 ≤ τ₀ ∧ 0 < C ∧
            ∀ {δ τ : ℝ}, 0 < δ → δ < R → τ₀ ≤ τ →
            ∀ (u : Config N → ℂ),
              IsShiftedAnnulusH2 N X₀ δ R u →
              (∫ X, ‖X - X₀‖ ^ (2 + ε) * Real.exp (2 * τ * carlemanWeight ε ‖X - X₀‖) * ‖u X‖ ^ 2) ^ (1 / 2 : ℝ) ≤
                C * τ ^ (-(3 / 2 : ℝ)) *
                  (∫ X, ‖X - X₀‖ ^ 2 * Real.exp (2 * τ * carlemanWeight ε ‖X - X₀‖) *
                    ‖schrodingerResidual N v w lam E u X‖ ^ 2) ^ (1 / 2 : ℝ)

theorem garrigue_ucp_euclidean
    (N : ℕ) : 1 ≤ N →
    ∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) < p →
    ∀ (v w : Pos3 → ℝ) (lam E : ℝ),
      LocallyMemLp v p volume → LocallyMemLp w p volume →
      ∀ (u : Config N → ℂ), IsLocalH2 N u →
        (∀ᵐ X ∂volume, schrodingerResidual N v w lam E u X = 0) →
        0 < volume {X : Config N | u X = 0} →
        ∀ᵐ X ∂volume, u X = 0

-- FormalChemPDE/UCP/EuclideanH2.lean
-- Full-space Fourier H2As, Kato–Rellich domain identification & nuclear Coulomb form equivalence
theorem nuclearCoulombV_isGarriguePotential
    {M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3) :
    IsGarriguePotential (nuclearCoulombV Z R)

theorem coulombHamiltonian_domain_eq_H2As
    {n qSpin : ℕ} (v : PotentialSpaceV) (hv : IsGarriguePotential v)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam).domain : Set (L2As (n + 1) qSpin)) =
      Set.range (H2As.toL2 (N := n + 1) (q := qSpin))

theorem coulombHamiltonian_ofPotentialSpaceV_nuclearCoulomb_eq
    {n qSpin M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3) {lam : ℝ} (hlam : 0 ≤ lam) :
    coulombHamiltonian (.ofPotentialSpaceV n qSpin (nuclearCoulombV Z R)) lam hlam =
      coulombHamiltonian (.nuclearCoulomb Z R) lam hlam

-- FormalChemPDE/UCP/DischargeUCP.lean
theorem hasUniqueContinuation_of_garrigue_eigenstate
    {n qSpin : ℕ} (v : PotentialSpaceV) (_hv : IsGarriguePotential v)
    {lam E : ℝ} (hlam : 0 ≤ lam) (Ψ : H1As (n + 1) qSpin)
    (_hnorm : ‖H1As.toL2As Ψ‖ = 1)
    (_heig : ∃ h : H1As.toL2As Ψ ∈ (coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam).domain,
      coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam ⟨H1As.toL2As Ψ, h⟩ =
        (E : ℂ) • H1As.toL2As Ψ) :
    FormalChemPDE.DFT.HasUniqueContinuation Ψ

theorem hasPeriodicUniqueContinuation_unconditional
    (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    FormalChemPDE.Periodic.HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam

end FormalChemPDE.UCP
```

#### Pillar D Contracts (`namespace FormalChemPDE.FeynmanKac`)

```lean
open MeasureTheory FormalChemPDE FormalChemPDE.Periodic
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace FormalChemPDE.FeynmanKac

-- FormalChemPDE/FeynmanKac/TorusHeatKernel.lean
theorem torusHeatKernel3_bounds {t : ℝ} (ht : 0 < t) (x : Torus3) :
    (2 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(3 * Real.pi ^ 2) / (2 * t)) ≤ torusHeatKernel3 t x ∧
    torusHeatKernel3 t x ≤ 4 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (1 + t ^ (-(3 / 2 : ℝ)))

theorem torusHeatKernel6_pair_marginal {t : ℝ} (ht : 0 < t)
    {f : Torus3 → ℝ} (hf : Integrable f lebesgueTorus3) (X : Torus3N 2) :
    ∫ Y : Torus3N 2, torusHeatKernel6 t (X - Y) * f (Y 0 - Y 1) ∂lebesgueTorus3N 2 =
      ∫ z : Torus3, torusHeatKernel3 (2 * t) ((X 0 - X 1) - z) * f z ∂lebesgueTorus3

theorem freeHeatSemigroup_eq_conv {t : ℝ} (ht : 0 < t) (f : L2ScalarTorus2) :
    ∀ᵐ X ∂lebesgueTorus3N 2,
      (freeHeatSemigroup t f : Torus3N 2 → ℂ) X =
        ∫ Y : Torus3N 2, (torusHeatKernel6 t (X - Y) : ℂ) * (f : Torus3N 2 → ℂ) Y ∂lebesgueTorus3N 2

-- FormalChemPDE/FeynmanKac/DiscreteTrotterBridge.lean
theorem discreteTrotter_jensen_lower_bound
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (M : ℝ), 0 < M →
      ∀ (f g : L2ScalarTorus2),
        (∀ᵐ X ∂lebesgueTorus3N 2, (f X).im = 0 ∧ 0 ≤ (f X).re) →
        (∀ᵐ X ∂lebesgueTorus3N 2, (g X).im = 0 ∧ 0 ≤ (g X).re) →
        c_star * Real.exp (-(M / (m : ℝ))) *
          (∫ X, (g X).re ∂lebesgueTorus3N 2) * (∫ X, (f X).re ∂lebesgueTorus3N 2) ≤
          (⟪g, discreteTrotterOp v w lam m M f⟫_ℂ).re

-- FormalChemPDE/FeynmanKac/TrotterSemigroupLimit.lean
theorem scalarTwoBodySemigroup_positivity_improving
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ (f g : L2ScalarTorus2),
        (∀ᵐ X ∂lebesgueTorus3N 2, (f X).im = 0 ∧ 0 ≤ (f X).re) →
        (∀ᵐ X ∂lebesgueTorus3N 2, (g X).im = 0 ∧ 0 ≤ (g X).re) →
        c_star * (∫ X, (g X).re ∂lebesgueTorus3N 2) * (∫ X, (f X).re ∂lebesgueTorus3N 2) ≤
          (⟪g, scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 f⟫_ℂ).re

theorem scalarTwoBodySemigroup_conj
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) (f : L2ScalarTorus2) :
    ∀ᵐ X ∂lebesgueTorus3N 2,
      (scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 (conjL2ScalarTorus2 f) : Torus3N 2 → ℂ) X =
        conj ((scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 f : Torus3N 2 → ℂ) X)

-- FormalChemPDE/FeynmanKac/SingletPositivity.lean
theorem hasStrictPositivitySingletGroundState_unconditional
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    FormalChemPDE.Periodic.HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam

end FormalChemPDE.FeynmanKac
```

#### Joint Unconditional Closure Contracts (`FormalChemPDE/UnconditionalDFT.lean`)

*(Note on `theorem_4E1_unconditional_garrigue`: `IsGarriguePotential` already implies an $L^{3/2} + L^\infty$ splitting via `|b| ≥ 1` vs. `< 1`, while `theorem_4E1_unconditional_garrigue` accepts the explicit $L^{3/2} + L^\infty$ decompositions `(b₁, d₁)`, `(b₂, d₂)` so it preserves Milestone 1's exact `decompositionBound` constants verbatim.)*

```lean
open MeasureTheory
open scoped ENNReal

namespace FormalChemPDE

-- Unconditional Pillar A Theorem 4E(1) (stability + true quotient norm for Garrigue potentials)
theorem theorem_4E1_unconditional_garrigue
    {n qSpin : ℕ} (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
    (_hb₁ : MemLp b₁ (3/2) volume) (_hd₁ : MemLp d₁ ⊤ volume) (_hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
    (_hb₂ : MemLp b₂ (3/2) volume) (_hd₂ : MemLp d₂ ⊤ volume) (_hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
    (_hgarr : UCP.IsGarriguePotential v₁ ∨ UCP.IsGarriguePotential v₂)
    {lam E₁ E₂ : ℝ} (_hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (hg₁ : DFT.IsGroundState (Coulomb.manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
    (hg₂ : DFT.IsGroundState (Coulomb.manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂) :
    let p := DFT.X12QuotientNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let L := DFT.quotientDensityDiff Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := DFT.X12QuotientDualNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1 L
    let w : DFT.PotentialQuotient := Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂
    let M := max (DFT.decompositionBound n b₁ d₁ lam E₁) (DFT.decompositionBound n b₂ d₂ lam E₂)
    (∀ x : DFT.PotentialQuotient, p x = 0 ↔ x = 0) ∧
    p w ^ 2 ≤ M * DFT.HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧ p w ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
      ∀ x, |L x| ≤ √2 * p x * ‖Ψ₁ - Ψ₂‖

-- Unconditional Pillar B Theorem 8B(2) (uniqueness + full-net β → ∞ strong L^p_0 convergence)
theorem theorem_8B2_ensemble_v_rep_converges_unconditional
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ Periodic.DensityConeWPlus p hp2 hp3 (n + 1)) :
    let Represents (v : Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : Periodic.PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        Periodic.groundEnsembleDensity Γ =ᵐ[Periodic.lebesgueTorus3] (ρ_star.toLp : Periodic.Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_β : ∀ β : ℝ, 0 < β →
          Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ β (hβ : 0 < β),
          Periodic.canonicalGibbsDensityMap n q (by rcases hq with rfl | rfl <;> omega)
            hp2 hp3 w lam hlam β hβ (v_of_β β hβ) = ρ_star) →
        Filter.Tendsto
          (fun β : ℝ => if hβ : 0 < β then v_of_β β hβ else 0)
          Filter.atTop (nhds v_star)

-- Unconditional Pillar B Theorem 8B(3a) (full-sequence strong L^p_0 compactness)
theorem theorem_8B3_sequential_compactness_unconditional
    (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (ρ : ℕ → Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρk : ∀ k, ρ k ∈ Periodic.DensityConeWPlus p hp2 hp3 (n + 1))
    (_hρs : ρ_star ∈ Periodic.DensityConeWPlus p hp2 hp3 (n + 1))
    (_hconv : Filter.Tendsto ρ Filter.atTop (nhds ρ_star))
    (_hrep : ∀ k, ∃ Γ : Periodic.PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 (v k) w lam hlam,
      Periodic.groundEnsembleDensity Γ =ᵐ[Periodic.lebesgueTorus3] ((ρ k).toLp : Periodic.Torus3 → ℝ)) :
    ∃ (v_star : Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
      (Γ_star : Periodic.PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
      Periodic.groundEnsembleDensity Γ_star =ᵐ[Periodic.lebesgueTorus3] (ρ_star.toLp : Periodic.Torus3 → ℝ) ∧
      Filter.Tendsto v Filter.atTop (nhds v_star)

-- Unconditional Pillar B Theorem 8B(3b) (openness, boundary, connected-region surjectivity)
theorem theorem_8B3_boundary_and_connected_surjectivity_unconditional
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    let U := Periodic.nonDegeneratePotentialSet n q hp2 hp3 w lam hlam
    let V := Periodic.nonDegenerateDensitySet n q hp2 hp3 w lam hlam
    let W := Periodic.DensityConeWPlus p hp2 hp3 (n + 1)
    let D := Periodic.degenerateDensitySet n q hp2 hp3 w lam hlam
    IsOpen U ∧
    AnalyticOnNhd ℝ (Periodic.centeredPureStateMap n q hp2 hp3 w lam hlam) U ∧
    (∀ v ∈ U, ∃ e : Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3) ≃L[ℝ]
        Periodic.PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      fderiv ℝ (Periodic.centeredPureStateMap n q hp2 hp3 w lam hlam) v = e.toContinuousLinearMap) ∧
    (∃ O_open : Set (Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      IsOpen O_open ∧ V = W ∩ O_open) ∧
    (frontier (Subtype.val ⁻¹' V : Set ↥W) ⊆ (Subtype.val ⁻¹' D : Set ↥W)) ∧
    (∀ O : Set (Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      (∃ O' : Set _, IsOpen O' ∧ O = W ∩ O') → IsConnected O → O ⊆ W \ D →
      (O ∩ V).Nonempty → O ⊆ V)

-- Unconditional Pillar B Theorem 8B(3c) (interacting N = 2 spin-singlet global diffeomorphism)
theorem theorem_8B3_singlet_global_diffeo_unconditional
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    let hp1 := lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2
    let hptop := ne_top_of_lt hp3
    let f := Periodic.centeredPureStateMap 1 2 hp2 hp3 w lam hlam
    let V := Periodic.centeredDensityConeWPlus p hp2 hp3 2
    Periodic.nonDegeneratePotentialSet 1 2 hp2 hp3 w lam hlam = Set.univ ∧
    Periodic.degenerateDensitySet 1 2 hp2 hp3 w lam hlam = ∅ ∧
    AnalyticOnNhd ℝ f Set.univ ∧
    ∃ g : Periodic.PeriodicW2p0 p hp1 hptop → Periodic.Lp0Torus3 p (le_of_lt hp1) hptop,
      AnalyticOnNhd ℝ g V ∧
      Set.MapsTo f Set.univ V ∧
      (∀ v, g (f v) = v) ∧
      (∀ y ∈ V, f (g y) = y)

-- Unconditional Pillar B Theorem 8B(4b) (primal L² Moreau–Yosida strong L^p_0 convergence)
theorem theorem_8B4_moreau_yosida_converges_unconditional
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ Periodic.DensityConeWPlus p hp2 hp3 (n + 1)) :
    let Represents (v : Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : Periodic.PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        Periodic.groundEnsembleDensity Γ =ᵐ[Periodic.lebesgueTorus3] (ρ_star.toLp : Periodic.Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_ε : ∀ ε : ℝ, 0 < ε →
          Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ ε (hε : 0 < ε), ∃ ρ_ε : Lp ℝ 2 Periodic.lebesgueTorus3,
          (∀ σ, Periodic.moreauYosidaFunctional n q w lam (Periodic.toL2Lp ρ_star.toLp) ε ρ_ε ≤
            Periodic.moreauYosidaFunctional n q w lam (Periodic.toL2Lp ρ_star.toLp) ε σ) ∧
          ((v_of_ε ε hε).val : Periodic.Torus3 → ℝ) =ᵐ[Periodic.lebesgueTorus3]
            (fun x => ((ρ_ε : Periodic.Torus3 → ℝ) x - (ρ_star.toLp : Periodic.Torus3 → ℝ) x) / ε)) →
        Filter.Tendsto
          (fun ε : ℝ => if hε : 0 < ε then v_of_ε ε hε else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v_star)

end FormalChemPDE
```

---

### 5.2 Module Dependency DAG & Layer Structure

Following a mandatory **R2 `.olean` cache pre-flight check**, Milestones 3 and 4 are organized into **13 modular components** across dependency layers with disjoint file ownership and zero sibling cross-imports.

*(Decoupling note: `EuclideanSobolev.lean` is the sole owner of Pillar C's shared Sobolev predicates and `weakLaplacian`, so `CarlemanWeight.lean` (owning `carlemanWeight`) and `CoordAbsorption.lean` both depend on `EuclideanSobolev.lean` with zero cross-import between them. Keeping `EuclideanH2.lean` separate from `DischargeUCP.lean` decouples Pillar A's Fourier `H2As` + Kato–Rellich domain identification + Coulomb form equivalence from `GarrigueUCP.lean` and `TrotterSemigroupLimit.lean`.)*

```mermaid
flowchart TD
    PF["Pre-Flight - R2 Cache & TauCeti 3-Axiom Check"]

    L1a_ES["Layer 1a - UCP/EuclideanSobolev"]
    L1a_THK["Layer 1a - FeynmanKac/TorusHeatKernel"]

    L1b_CW["Layer 1b - UCP/CarlemanWeight"]
    L1b_CA["Layer 1b - UCP/CoordAbsorption"]
    L1b_DTB["Layer 1b - FeynmanKac/DiscreteTrotterBridge"]

    L2_GUCP["Layer 2 - UCP/GarrigueUCP"]
    L2_EH2["Layer 2 - UCP/EuclideanH2"]
    L2_TSL["Layer 2 - FeynmanKac/TrotterSemigroupLimit"]

    L3_DUCP["Layer 3 - UCP/DischargeUCP"]
    L3_SP["Layer 3 - FeynmanKac/SingletPositivity"]

    L4a_UDFT["Layer 4a - UnconditionalDFT"]
    INT_AUDIT["Layer 4b - Root Exports, AxiomAudit BinderInfo & Docstring Sync"]
    DOC_SYNC["Layer 4c - Documentation & Provenance Sync"]
    REV["Post-Integration - Independent Code Review"]

    PF --> L1a_ES
    PF --> L1a_THK

    L1a_ES --> L1b_CW
    L1a_ES --> L1b_CA
    L1a_THK --> L1b_DTB

    L1b_CW --> L2_GUCP
    L1b_CA --> L2_GUCP
    L1b_CA --> L2_EH2
    L1b_DTB --> L2_TSL

    L2_GUCP --> L3_DUCP
    L2_EH2 --> L3_DUCP
    L2_TSL --> L3_SP

    L3_DUCP --> L4a_UDFT
    L3_SP --> L4a_UDFT

    L4a_UDFT --> INT_AUDIT
    INT_AUDIT --> DOC_SYNC
    DOC_SYNC --> REV
```

| Layer | Component | Owned Files | Direct Module Dependencies | Core Deliverables |
|---|---|---|---|---|
| **Pre-Flight** | **Cache & Axiom Check** | *(read-only verification)* | `scripts/lake-cache.toml`, `TauCeti` | `lake cache get --mappings-only`, verify R2 `.olean` fetch and 3-axiom cleanliness of newly imported `TauCeti` modules (`LinearPMap.Eigenbasis`, `LinearPMap.SelfAdjointMaximal`, `Poincare.Wirtinger.Sobolev`), confirming zero from-scratch builds |
| **Layer 1a** | **Euclidean Sobolev Base** | `FormalChemPDE/UCP/EuclideanSobolev.lean` | M1 (`Config`) + Mathlib *(pure Mathlib weak-deriv defs preferred; `TauCeti.Wkp.Laplacian` optional only if lightweight)* | Sole owner of complex-valued `weakLaplacian`, `IsGlobalH2`, `IsLocalH2`, `IsAnnulusH2`, `IsShiftedAnnulusH2`, `LocallyMemLp`, `schrodingerResidual`, `weakLaplacian_unique`, restriction compatibility, `configEquivEuclidean` |
| **Layer 1a** | **Torus Heat Kernel** | `FormalChemPDE/FeynmanKac/TorusHeatKernel.lean` | M2 (`FiberOperatorSquare8A9`, `SobolevTorus3`, `PeriodicManyBody`) + Mathlib (`Complex.tsum_exp_neg_quadratic`) *(zero `TauCeti` PoissonSummation import)* | 1D/3D/6D periodic heat kernels $p_t^{(1)}, p_t, P_t$, Mathlib Poisson summation (`a = t/(2π)`, `b = ix/(2π)`), strict positivity & `torusHeatKernel3_bounds`, $L^{q'}$ bound, Chapman–Kolmogorov, single-body & `torusHeatKernel6_pair_marginal` ($p_{2t}$), `freeHeatSemigroup_eq_conv` |
| **Layer 1b** | **Carleman Weight** | `FormalChemPDE/UCP/CarlemanWeight.lean` | `EuclideanSobolev`, M1 (`Config`), Mathlib *(zero `CoordAbsorption` import)* | `carlemanWeight`, Euler operator $D = -x\cdot\nabla$, unrestricted exact Cartesian Rellich commutator identity in $L^2(r^{-d}\,dx)$, mollification of exact identity on larger annulus $A_{\delta/2, R+\eta_0}$ FIRST then $Q_{\tau,\varepsilon} \ge \frac{\varepsilon}{4}\tau^3 r^\varepsilon$ on $|x| \le R$, `cartesian_carleman_H2`, Stage-1 $d = 3$ corollary |
| **Layer 1b** | **Coordinate Absorption** | `FormalChemPDE/UCP/CoordAbsorption.lean` | `EuclideanSobolev`, M1 (`Config`, `SobolevL6`), Mathlib (`Real.fourier_eq`, `SchwartzMap.integral_norm_sq_fourier`), `TauCeti` (`Poincare.Wirtinger.Sobolev`) *(zero `CarlemanWeight` import)* | `agmon_3D_Lp_interp`, $3N$-dim single-particle & zero-rotation translation pair $L^q$ bounds, a.e. shifted radial-weight Hölder lemma + eigenvalue $E$ absorption + $p = \top$ unification via $p_{\mathrm{eff}} = \min(p, 5/2)$, `TauCeti.W1p` subcritical Sobolev–Poincaré ($\delta = \frac{1}{2d}$), direct local $H^1$ Caccioppoli, `infinite_order_vanishing_of_pos_measure` |
| **Layer 1b** | **Discrete Trotter Bridge** | `FormalChemPDE/FeynmanKac/DiscreteTrotterBridge.lean` | `TorusHeatKernel`, M2 (`CalderonZygmundTorus3`, `PeriodicManyBody`) | Truncation $V_M$, `discreteTrotterOp`, $(m-1)$-fold Tonelli kernel $\mathcal{K}_{m,M}$, discrete bridge probability measure $\mathbb{P}_{X_0, X_m}^{(m)}$, step-$k$ marginal bound, right-endpoint Riemann-sum bound, `discreteTrotter_jensen_lower_bound` ($c_* e^{-M/m}$, $c_*$ independent of $(m, M)$) |
| **Layer 2** | **Garrigue UCP Core** | `FormalChemPDE/UCP/GarrigueUCP.lean` | `EuclideanSobolev`, `CarlemanWeight`, `CoordAbsorption` | Combine `cartesian_carleman_H2` + `CoordAbsorption` into uniform-radius `carleman_lp_absorption_3N` ($\varepsilon(p)$ independent of $X_0, R$; valid for all $R^\varepsilon \le 1/2$), annular cutoff $\chi_{\delta,R}$, $\delta \to 0^+$ + $\tau \to \infty$ local ball vanishing, quantifier-matched clopen propagation `garrigue_ucp_euclidean` (all $2 < p \le \top$) |
| **Layer 2** | **Euclidean $H^2$ & Kato–Rellich** | `FormalChemPDE/UCP/EuclideanH2.lean` | `EuclideanSobolev`, `CoordAbsorption`, M1 (`ManyBodyHamiltonian`, `ClosedFormSelfAdjoint`, `SobolevL6`), `TauCeti` (`LinearPMap.KatoRellich`, `LinearPMap.SelfAdjointMaximal`) | Full-space Fourier free kinetic operator & antisymmetric `H2As`, `IsGarriguePotential`, `nuclearCoulombV`, `nuclearCoulombV_isGarriguePotential`, `p = ⊤` unification on $\min(p, 5/2) > 2$, Kato–Rellich domain identification `coulombHamiltonian_domain_eq_H2As` (`KatoRellich:118` + `associatedOp_mem_domain_iff:427` + `SelfAdjointMaximal:29`), `coulombHamiltonian_ofPotentialSpaceV_nuclearCoulomb_eq` (`SobolevL6.invNorm_ae:131` + `associatedOp_eq_of_same_form:456`) |
| **Layer 2** | **Trotter Semigroup Limit** | `FormalChemPDE/FeynmanKac/TrotterSemigroupLimit.lean` | `DiscreteTrotterBridge`, **`import all` M2 (`PeriodicManyBody`)**, `TauCeti` (`LinearPMap.Eigenbasis`) *(zero `ThermalSemigroupAnalytic` / `Variational.Spectrum` import)* | Uniform-in-$M$ semiboundedness $H_{V_M} \ge -C_0$ via private `scalarPotential_relativeBound:2419` & `form_lower_from_relative_bound:2847`, complex orthonormal eigenbasis via `LinearPMap.Eigenbasis:113` + `H2ScalarTorus2` compact embedding + lowest eigenvalue attainment, Limit 1 ($m \to \infty$ first) via eigenvector 1-step $o(1/m)$ error + telescoping + density, Limit 2 ($M \to \infty$ second) via eigenbasis Lipschitz bound $|e^{-a}-e^{-b}| \le e^{C_0}|a-b|$, `scalarTwoBodySemigroup_positivity_improving`, `scalarTwoBodySemigroup_conj` |
| **Layer 3** | **UCP Discharge** | `FormalChemPDE/UCP/DischargeUCP.lean` | `GarrigueUCP`, `EuclideanH2`, M1 (`Theorem4E1`, `ManyBodyHamiltonian`), M2 (`CalderonZygmundTorus3`, `SobolevTorus3`, `Theorem8B`, `Theorem8BHelpers`) | Pillar A `hasUniqueContinuation_of_garrigue_eigenstate` & `theorem_4E1_unconditional_garrigue`; Pillar B pullback via `CalderonZygmundTorus3.euclideanToTorus3:1772`, cross-cell $H^2_{\mathrm{loc}}$ via periodic Fourier partial sums + `SobolevTorus3.periodCube` (`Ioc`, `:1342`), explicit `n = 0` & `q = 0` lemmas, `hasPeriodicUniqueContinuation_unconditional` |
| **Layer 3** | **Singlet Positivity** | `FormalChemPDE/FeynmanKac/SingletPositivity.lean` | `TrotterSemigroupLimit`, M2 (`PeriodicDensityIdentity`), **`import all` M2 (`Theorem8BHelpers`)** | Real ground state from nonzero $\operatorname{Re}/\operatorname{Im}$ part via `scalarTwoBodySemigroup_conj`, Reed–Simon XIII.43 strict uniform a.e. lower bound $\Psi_0 \ge \eta > 0$ & simplicity, swap symmetry via `w.even`, antisymmetric singlet lift via private `singlet_graph:795` & `singlet_norm_density:818-833` + `eigenstate_density_mem_PeriodicW2p` $\implies \inf_{\mathbb{T}^3}\rho_0^{\mathrm{cont}} \ge 2(2\pi)^3 \eta^2 > 0$, `hasStrictPositivitySingletGroundState_unconditional` |
| **Layer 4a** | **Unconditional Closure** | `FormalChemPDE/UnconditionalDFT.lean` | `DischargeUCP`, `SingletPositivity`, M1 (`Theorem4E1`), M2 (`Theorem8B`) | Unified unconditional re-exports: `theorem_4E1_unconditional_garrigue`, `theorem_8B2_ensemble_v_rep_converges_unconditional`, `theorem_8B3_sequential_compactness_unconditional`, `theorem_8B3_boundary_and_connected_surjectivity_unconditional`, `theorem_8B3_singlet_global_diffeo_unconditional`, `theorem_8B4_moreau_yosida_converges_unconditional` |
| **Layer 4b** | **Root Exports & Audit Upgrade** | `FormalChemPDE.lean`, `scripts/AxiomAudit.lean`, `FormalChemPDE/Periodic/Theorem8BThermal.lean` (docstring lines 202–203 only) | `UnconditionalDFT` | Root exports, upgrade `#audit_type` in `scripts/AxiomAudit.lean` to verify BOTH `Meta.isDefEq` AND matching outer Π `BinderInfo`, expand Gate (a1) with all M3+M4 full Π-type contracts (126 existing preserved verbatim), Gate (a2)/(b) full `import all` + source scan verification, M2 docstring precision fix |
| **Layer 4c** | **Docs & Provenance Sync** | `DECISIONS.md`, `README.md`, `ROADMAP.md`, `THIRD_PARTY.md`, `NOTICE` | Root Exports & Audit | Synchronize verified M3+M4 audit metrics, closeout records, `ROADMAP.md` cleanup, add row 7 (`scottnarmstrong/MarkovProcess`) to `THIRD_PARTY.md`, and update `NOTICE` if any upstream snippet is ported |

---

### 5.3 Go/No-Go Acceptance Criteria, Audit Requirements & Risk Mitigations

#### Go Criteria
1. **R2 `.olean` cache pre-flight & zero-warning cached build**: `LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true lake cache get --mappings-only` succeeds before implementation, newly imported `TauCeti` modules are verified 3-axiom clean from R2, and `LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=4 lake build FormalChemPDE audit` exits `0` with `0` warnings and `0` from-scratch Mathlib/`TauCeti` compilations.
2. **Gate (a1) — Full unapplied Π-type + outer-Π `BinderInfo` verification**: Upgraded `scripts/AxiomAudit.lean` `#audit_type` checks **both** `Meta.isDefEq actual expected` **and** matching outer Π `BinderInfo` (explicit/implicit/strictImplicit/instImplicit) across all **126 existing contracts verbatim** plus all **new Milestone 3 + 4 contracts** (Section 5.1), with zero missing binders, weakened hypotheses, or silent binder-visibility regressions.
3. **Gate (a2) — Recursive `import all` axiom & escape-hatch audit**: Transitive axiom union across every declaration (theorems, definitions, instances, private helpers) in `FormalChemPDE` core, `FormalChemPDE/Periodic/Vendor/`, and all transitively imported `TauCeti` modules is strictly a subset of `[propext, Classical.choice, Quot.sound]`, with `unsafe = 0`, `implemented_by = 0`.
4. **Gate (b) — Syntax-aware source scan**: `0` forbidden tokens (`sorry`, `admit`, `axiom`, `megatheorem`, `native_decide`, `unsafe`, `implemented_by`) across all `FormalChemPDE` and imported `TauCeti` `.lean` files.
5. **Independent code review**: All blocking review findings resolved prior to release.

#### No-Go Triggers
- Restricting Pillar C to $N = 1$, to $V \in L^\infty$, or to global $H^2$ (breaking periodic $H^2_{\mathrm{loc}}$ pullbacks).
- Restricting Pillar D to bounded/smooth pair interactions while excluding singular 3D Coulomb `periodicCoulombGreen`.
- Reversing the Pillar D limit order (taking $M \to \infty$ before $m \to \infty$, which breaks $e^{-M/m} \to 1$).
- Using `ContDiff ℝ ⊤` instead of `ContDiff ℝ ∞` for smooth cutoffs or test functions.
- Modifying any existing Milestone 1 or Milestone 2 theorem signature (breaking the 126 existing Gate (a1) contracts) or weakening Gate (a1) `BinderInfo` checks.
- Adding `EscauriazaSereginSverak`, `MarkovProcess`, or `FormalPapers` as a Lake dependency.

#### Key Technical Risks & Pre-Planned Mitigations

| Risk | Likelihood | Impact | Concrete Mitigation |
|---|---|---|---|
| **C1**: Integrating by parts `div(r^{2-d} ∇w)` in `CarlemanWeight.lean` triggers heavy `fderiv`/`iteratedFDeriv` coercion boilerplate | Medium | Medium | Work on `EuclideanSpace ℝ (Fin d)` using explicit partial derivatives `∂_k` (`fderiv ℝ · x (EuclideanSpace.single k 1)`), proving one reusable 15-line divergence-theorem / product-rule lemma for $C_c^\infty(\mathbb{R}^d \setminus \{0\})$ and reusing it for $D^* = -D$, $S^* = S$, and $[L, A]$. Pass the exact identity to the $H^2$ limit on $A_{\delta/2, R+\eta_0}$ FIRST before applying positivity on $|x| \le R$. |
| **C2**: Bridging `TauCeti.W1p` (on open convex balls) with `EuclideanSobolev.lean`'s `IsLocalH2` in `CoordAbsorption.lean` | Medium | Medium | Restrict `u` to `Metric.ball X₀ r` via a thin `IsLocalH2.toW1pBall` constructor (checking real/imag parts separately), then invoke `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_measure_rpow_of_convex` verbatim at $\delta = \frac{1}{2d}$. |
| **C3**: `Config N` ($3N$-dim) vs. `EuclideanSpace ℝ (Fin d)` type mismatch across Pillar C modules | Low | Medium | Define the canonical measure- and Laplacian-preserving `LinearIsometryEquiv` `configEquivEuclidean N : Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * N))` once in `EuclideanSobolev.lean` and reuse it across `CarlemanWeight`, `CoordAbsorption`, `GarrigueUCP`, `EuclideanH2`, and `DischargeUCP`. |
| **D1**: 1D Poisson summation normalization drift (`2π`-torus vs. `1`-torus in Mathlib `Complex.tsum_exp_neg_quadratic`) | Low | High | Instantiate `Complex.tsum_exp_neg_quadratic` (`PoissonSummation.lean:84`) with exact parameters $a = t/(2\pi)$ and $b = i x_{\mathrm{rep}}/(2\pi)$, and verify both Fourier coefficients and unit mass `∫ p_t^{(1)} = 1` in `TorusHeatKernel.lean` before building `DiscreteTrotterBridge.lean`. |
| **D2**: Heartbeat pressure or private-lemma access in `TrotterSemigroupLimit.lean` / `SingletPositivity.lean` | Low | Low | Use `import all FormalChemPDE.Periodic.PeriodicManyBody` in `TrotterSemigroupLimit.lean` (private `scalarPotential_relativeBound:2419`, `form_lower_from_relative_bound:2847`) and `import all FormalChemPDE.Periodic.Theorem8BHelpers` in `SingletPositivity.lean` (private `singlet_graph:795`, `singlet_norm_density:818-833`), follow `Theorem8BHelpers.lean`'s `local instance (priority := 4000)` pattern, and keep `TrotterSemigroupLimit.lean` decoupled from `ThermalSemigroupAnalytic`. |
