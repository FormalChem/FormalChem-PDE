# FormalChemPDE Development Roadmap

This roadmap tracks `FormalChemPDE` from its verified initial scaffold through Milestones 1–7 (Pillars A–G), detailing acceptance gates, risk mitigations for the open formalization frontiers, and the schedule by which the theorems of the companion 3D Coulomb Hohenberg–Kohn / $v$-representability manuscript become unconditionally machine-checked with zero custom axioms.

---

## 1. Milestone Overview & Dependency Schedule

| Milestone | Pillar | Target Mathematical Scope | Dependencies | Upstream Reuse Plan | Status |
|---|---|---|---|---|---|
| **Step 0** | Scaffold | Standalone repo, `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`, `module` system, 9,117 cached `.olean` files, `lake build` 0 warnings | None | Mathlib `fc4f59e5` only | **Verified** |
| **Milestone 1** | **Pillar A + Eq. (8A.9)** | $\mathbb{R}^{3N}$ $H^1_{\mathrm{as}}$ (`Config.lean`, `SobolevH1.lean`, `Antisymmetric.lean`), coordinatewise 3D Sobolev $L^6_{x_j} L^2_{X'_j}$ & full potential space $\mathcal{V} = L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$ (`SobolevL6.lean`), one-body marginal density $\rho_\Psi$, 3D nuclear & pair Hardy inequalities + summed repulsion bound (`Hardy3D.lean`), complex Friedrichs–KLMN multi-center Coulomb & $L^{3/2}+L^\infty$ self-adjoint Hamiltonian (`ClosedFormSelfAdjoint.lean`, `ManyBodyHamiltonian.lean`), full $L^{3/2}+L^\infty$ continuous Theorem 4E(1) with `hN : 1 ≤ N`, explicit `IsGroundState`, and explicit `HasUniqueContinuation` (`AbstractTwoStateHK.lean`, `Theorem4E1.lean`), physical-space & all-mode Fourier $\mathbb{T}^3$ Eq. (8A.9) with $H$-valued Parseval, closed-operator commutation, and `NonnegSelfAdjointWithSqrt` (concrete discrete-spectrum/diagonal instance; general unbounded spectral $A^{1/2}$ construction is M2/M4) (`FiberOperatorSquare8A9.lean`), dual-gate axiom & continuum-type audit (`scripts/AxiomAudit.lean`) | Step 0 + Design Review | Pure Mathlib; clean-room adaptation of `openai/math` regularized 3D Hardy and reference/adaptation of `lieb-oxford-lean-archive` `ℝ≥0∞` conventions | **Completed & Verified** |
| **Milestone 2** | **Pillar B** | Periodic $\mathbb{T}^3$ Sobolev spaces $H^s, W^{2,p}$ (`SobolevTorus3.lean`), periodic $L^p$ Mihlin–Calderón–Zygmund isomorphism `negHalfLaplacianCLE : PeriodicW2p0 p ≃L[ℝ] Lp0Torus3 p` ($1 < p < \infty$), explicit 3D periodic Coulomb Green's function `periodicCoulombGreen`, periodic Hardy bound, open convex `DensityConeWPlus` / `centeredDensityConeWPlus` (`CalderonZygmundTorus3.lean`), Kato–Rellich periodic many-body Hamiltonian on `H2AsTorus` ($2 \le p < 3$, including $p = 2$) & discrete-spectrum/compact-resolvent infinite-multiplicity fiber operator `fiberOp_of_nonneg` for Theorem 8A (`PeriodicManyBody.lean`), Gibbs/Lieb functionals (`PeriodicGibbs.lean`), compact-resolvent real spectral decomposition, Weyl counting & norm-resolvent continuity (`PeriodicSpectrum.lean`), all-$N$ distributional density identity Eq. (1.1) (`PeriodicDensityIdentity.lean`), unconditional Theorem 8A(1)–(2) (`Theorem8A.lean`, `Theorem8ABounds.lean`), real-analytic thermal semigroup/diffeomorphism & all 8 Theorem 8B(1)–(4) theorems (`ThermalSemigroupAnalytic.lean`, `ThermalAnalyticity.lean`, `Theorem8BThermal.lean`, `Theorem8BHelpers.lean`, `Theorem8B.lean`) with explicit zero-axiom `HasPeriodicUniqueContinuation` (Pillar C) and `HasStrictPositivitySingletGroundState` (Pillar D) | Milestone 1 | Adopted `TauCeti` `d91980bd` (`v4.36.0`) via R2 cache (`scripts/lake-cache.toml`) + selective zero-`@[megatheorem]` Apache-2.0 ports of `TorusGaussianWindow.lean` & `VectorTorusTransference.lean` from `google-deepmind/formal-papers` (`73c76b4b`) | **Completed & Verified** |
| **Milestone 3** | **Pillar C** | Pure-Cartesian $d$-dim singular Carleman Rellich commutator ($\varphi_\varepsilon(r) = -\ln r + \varepsilon^{-1} r^\varepsilon$), 3D Agmon–Hölder coordinatewise & pair $L^p$ ($p > 2$) absorption, de Figueiredo–Gossez positive-measure $\implies$ infinite-order vanishing, global $3N$-dim Garrigue strong UCP (`garrigue_ucp_euclidean`), local scalar $H^2_{\mathrm{loc}}$ UCP (`HasLocalScalarUCP` / `garrigue_local_scalar_ucp` & `garrigue_local_scalar_ucp_torus`, ready for Milestone 7 / Pillar G), and Euclidean $H^2_{\mathrm{as}}$ Kato–Rellich domain identification & multi-center Coulomb equivalence (`FormalChemPDE/UCP/`: `EuclideanSobolev.lean`, `CarlemanWeight.lean`, `CoordAbsorption.lean`, `GarrigueUCP.lean`, `EuclideanH2.lean`, `DischargeUCP.lean`; 6 modules, 6,735 LOC, 945 decls), unconditionally discharging `HasUniqueContinuation` (Pillar A) and `HasPeriodicUniqueContinuation` (Pillar B), plus joint unconditional exports in `UnconditionalDFT.lean` (188 LOC, 13 decls) | Milestones 1–2 | Clean-room Lean `v4.36.0` proof on Mathlib + R2-cached `TauCeti` (`SelfAdjointMaximal`, `Poincare.Wirtinger.Sobolev`); `EscauriazaSereginSverak` kept `reference-only` (0 ported lines) | **Completed & Verified** |
| **Milestone 4** | **Pillar D** | Poisson-summation 1D/3D/6D periodic heat kernels & exact pair-coordinate marginal $p_{2t}$, discrete-time Trotter product $(e^{-\frac{1}{m}T_0}e^{-\frac{1}{m}V_M})^m$ & finite-dimensional Chapman–Kolmogorov bridge with Jensen kernel lower bound $c_* e^{-M/m}$ ($c_* > 0$ independent of $(m, M)$, yielding an $M$-independent lower bound $c_*$ as $m \to \infty$ at fixed $M$), sequential eigenbasis Trotter ($m \to \infty$) & truncation ($M \to \infty$) positivity-improving semigroup $e^{-H_v^\lambda}$ for singular 3D periodic Coulomb $w = G_{\mathbb{T}^3}$ and even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$, and Reed–Simon Perron–Frobenius strict positivity, simplicity, exchange symmetry, and strictly positive continuous $W^{2,p}$ singlet density (`FormalChemPDE/FeynmanKac/`: `TorusHeatKernel.lean`, `DiscreteTrotterBridge.lean`, `TrotterSemigroupLimit.lean`, `SingletPositivity.lean`; 4 modules, 3,034 LOC, 543 decls), unconditionally discharging `HasStrictPositivitySingletGroundState` and closing 100% unconditional Theorems 8B(1)–(4) (including 8B(3c)) via `UnconditionalDFT.lean` | Milestones 1–2 (and M3 for joint 8B closure) | Clean-room Lean `v4.36.0` proof on Mathlib (`Complex.tsum_exp_neg_quadratic`) + R2-cached `TauCeti` (`LinearPMap.Eigenbasis`); `scottnarmstrong/MarkovProcess` rejected as a Lake dependency | **Completed & Verified** |
| **Milestone 5** | **Pillar E** | Fermionic antisymmetry-preserving many-body Agmon exponential decay, Simon C.1.2 $3N$-dim Kato-class subsolution bound, Goto radial virial log-convexity, Theorem 4E(2)–(3), Theorem 4F (large-$Z/\lambda$ (H3) verification & obstructions), and Theorem 8C ($\mathcal{D}_{\mathrm{deg}}$ interior & spin-parity classification) | Milestones 1–3 | Builds on Pillars A–C; selective reference to `PaperLib` `RellichPotential` (zero-`megatheorem` only) | **Planned** |
| **Milestone 6** | **Pillar F** | Theorem 8D and open-$\mathbb{R}^3$ Theorems 9A–9C building on Milestones 1–4 unconditional DFT and UCP exports | Milestones 1–4 | Builds on Pillars A–D (`UnconditionalDFT.lean` & `FormalChemPDE/UCP/`) | **Planned** |
| **Milestone 7** | **Pillar G** | Theorems 10A–11B reusing Milestone 3's local scalar $H^2_{\mathrm{loc}}$ UCP (`HasLocalScalarUCP` / `garrigue_local_scalar_ucp` & `garrigue_local_scalar_ucp_torus`) | Milestones 3–6 | Reuses `HasLocalScalarUCP` directly from `FormalChemPDE/UCP/DischargeUCP.lean` | **Planned** |

---

## 2. Dependency Graph

```mermaid
flowchart LR
    S0["Step 0: Verified Scaffold"]
    M1["Milestone 1: Pillar A + Physical-Space Eq. 8A.9"]
    M2["Milestone 2: Pillar B (T^3 CZ, Thm 8A & 8B 1-4)"]
    M3["Milestone 3: Pillar C (Garrigue 3N-dim UCP)"]
    M4["Milestone 4: Pillar D (T^3 Coulomb Feynman-Kac)"]
    M5["Milestone 5: Pillar E (Agmon, Simon C.1.2, Goto, Thm 4F & 8C)"]
    M6["Milestone 6: Pillar F (Thm 8D & Open-R^3 9A-9C)"]
    M7["Milestone 7: Pillar G (Thm 10A-11B via HasLocalScalarUCP)"]

    S0 --> M1
    M1 --> M2
    M1 --> M3
    M2 --> M3
    M2 --> M4
    M3 --> M4
    M2 --> M5
    M3 --> M5
    M3 --> M6
    M4 --> M6
    M3 --> M7
    M6 --> M7
```

*Note: Milestones 3 and 4 have independent core analytic machinery (pure-Cartesian radial Carleman estimates vs. discrete-time Trotter–Jensen periodic heat-kernel bridge) and were implemented in parallel after Milestone 2 closeout; their outputs combine in `FormalChemPDE/UnconditionalDFT.lean` to make Theorem 4E(1) (on Garrigue $L^p + L^\infty$, $p > 2$, and multi-center Coulomb) and all of Theorems 8A(1)–(2) and 8B(1)–(4) completely unconditional.*

---

## 3. Concrete Go/No-Go Acceptance Gates

Every milestone inherits the global invariants from [DECISIONS.md](DECISIONS.md): `lake build` with 0 warnings (`warningAsError = true`, `warn.sorry = true`), automated dual-gate audit verifying transitive axioms strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ across all declarations (theorems, definitions, and instances) plus syntax-aware source scan rejecting `sorry` / `admit` / custom `axiom` / `*.megatheoremAx` / `native_decide` / `unsafe` / `implemented_by`, and independent code review prior to release.

### Milestone 1 Gate (Pillar A + Physical-Space Eq. (8A.9))
- **Module Scope**: 10 modular Lean components across three dependency layers covering `Config.lean`, `SobolevH1.lean`, `Antisymmetric.lean`, `SobolevL6.lean`, `Hardy3D.lean`, `ClosedFormSelfAdjoint.lean`, `ManyBodyHamiltonian.lean`, `AbstractTwoStateHK.lean`, `Theorem4E1.lean`, `FiberOperatorSquare8A9.lean`, `FormalChemPDE.lean`, and `scripts/AxiomAudit.lean`.
- **Go Criteria**:
  1. All Milestone 1 modules specified in [ARCHITECTURE.md](ARCHITECTURE.md) build cleanly with zero warnings using Mathlib `fc4f59e5` alone, using smooth `ContDiff ℝ ∞` test functions (never real-analytic `ContDiff ℝ ⊤`).
  2. Exported machine-checked theorems include:
     - `ManyBody/`: `Config.volume_preserving_equivSplit`, `dense_smoothCompactSupport_H1`, `dense_H1As_in_L2As`, `marginalDensity_integral`, `oneBodyPotential_pairing_eq_density_integral`, `sobolev_L6_L2_coord`, full $L^{3/2} + L^\infty$ form bound & `potential_mul_H1_mem_L1loc`;
     - `Coulomb/`: `hardy3D_shifted`, `hardy3D_pair`, `coulomb_repulsion_form_bound`, `associatedOp_isSelfAdjoint` (general complex Friedrichs with non-circular $\mathcal{D}(A^\dagger) \subseteq \mathcal{D}(A)$), `coulombHamiltonian_isSelfAdjoint` (covering $L^{3/2} + L^\infty$, multi-center nuclear Coulomb, and $L^\infty$, with separate honest lower coercive and upper continuous form bounds);
     - `DFT/`: `theorem_4E1_stability` over the **full potential space** $\mathcal{V} = L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$ with explicit `hN : 1 ≤ N`, explicit `IsGroundState` predicate (matching Theorem 4E(1) verbatim; Zhislin ground-state existence is a later milestone), exact $M_k$, all three bounds of (4E.2), and `X12_seminorm_eq_zero_iff_ae_const` under explicit `HasUniqueContinuation` (leaving ONLY Garrigue's UCP deferred to Milestone 3);
     - `Periodic/FiberOperatorSquare8A9.lean`: `parsevalEquivTorus3` (elementary $H$-valued Parseval for arbitrary complex Hilbert space $H$), `fourierCoeff_closedOp_comm` (closed-operator Bochner/Fourier commutation), physical weak periodic derivatives on $\mathbb{T}^3$, `NonnegSelfAdjointWithSqrt` together with a concrete discrete-spectrum / diagonal nonnegative self-adjoint fiber operator instance (matching $H_{v,\lambda}^{(N-1)} + s$ in its eigenbasis on $\mathbb{T}^{3(N-1)}$, while general unbounded spectral-calculus construction of $A^{1/2}$ from arbitrary $A \ge 0$ is explicitly tracked as a Milestone 2/4 deliverable), and **physical-space** `fiber_operator_square_identity_8A9_physical` (all-mode $\mathbb{Z}^3$, no truncation) + exact $\frac{1}{4}$-absorption identity.
  3. **Dual-Gate Audit**: `lake exe audit` (`scripts/AxiomAudit.lean`) verifies both required full-continuum declaration types and the transitive 3-axiom allowlist across all theorems, definitions, and instances in `FormalChemPDE`; syntax-aware source scan covering `FormalChemPDE.lean` and `FormalChemPDE/**/*.lean` passes cleanly.
- **No-Go Triggers**: Any `ContDiff ℝ ⊤` test-function trap; any deferral of $L^{3/2} + L^\infty$ out of Milestone 1; any missing `hN : 1 ≤ N` or `IsGroundState`; any finite-dimensional or finite-cutoff substitute for continuum $H^1(\mathbb{R}^{3N})$ or physical-space all-mode $\mathbb{T}^3$; any unproved `axiom` for UCP or Hardy; any transitive dependency introducing `*.megatheoremAx`.

### Milestone 2 Gate (Pillar B: Periodic $\mathbb{T}^3$ & Theorems 8A, 8B(1)–(4))
- **Go Criteria**:
  1. Upstream dependency & cache verified and recorded in `DECISIONS.md`: `TauCeti` `d91980bd` (`v4.36.0`) with R2 on-demand `.olean` cache (`scripts/lake-cache.toml`, 0 from-scratch compilations), selective zero-`@[megatheorem]` ports (`TorusGaussianWindow.lean`, `VectorTorusTransference.lean`), and expanded `import all` 3-axiom dual-gate audit.
  2. Machine-checked periodic $L^p$ Mihlin–Calderón–Zygmund isomorphism `negHalfLaplacianCLE : PeriodicW2p0 p ≃L[ℝ] Lp0Torus3 p` ($1 < p < \infty$), explicit 3D periodic Coulomb Green's function `periodicCoulombGreen` and periodic Hardy bound, compact Fourier embeddings, Kato–Rellich periodic many-body Hamiltonian on `H2AsTorus` ($2 \le p < 3$, including $p = 2$), and discrete-spectrum/compact-resolvent infinite-multiplicity fiber operator `fiberOp_of_nonneg` supplying `NonnegSelfAdjointWithSqrt` for Theorem 8A.
  3. Machine-checked Theorem 8A(1)–(2) (unconditional zero-temperature and uniform $\beta \ge \beta_0$ global $L^p_0$ and $H^2(\mathbb{T}^{3N})$ a priori bounds for $w = G_{\mathbb{T}^3}$ and even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$) and all 8 Theorem 8B(1)–(4) theorems (unconditional 8B(1), 8B(2) existence, 8B(3a) compactness, and 8B(4a) uniform $L^p_0$ bound; UCP-conditional 8B(2) uniqueness/convergence, 8B(3b) openness/boundary/connected surjectivity, and 8B(4b) convergence; UCP + `HasStrictPositivitySingletGroundState` conditional 8B(3c) global $N = 2$ singlet diffeomorphism).
  4. **Verification Status**: `lake build FormalChemPDE audit` (0 warnings, `18,997 jobs`) and `lake exe audit` (126/126 contracts, 371 source files, 0 forbidden tokens) passed; Milestone 2 completed independent review and established the verified Milestone 2 baseline.
- **No-Go Triggers**: Restricting $w$ to bounded/smooth potentials while excluding singular 3D Coulomb $G_{\mathbb{T}^3}$; introducing `@[megatheorem]` from `PaperLib`.

### Milestone 3 Gate (Pillar C: Garrigue $3N$-Dim Unique Continuation)
- **Go Criteria**:
  1. Machine-checked $3N$-dimensional Carleman inequality with coordinatewise $L^p_{\mathrm{loc}}$ ($p > 2$) potential absorption (covering both single-particle $v(x_j)$ and pair $w(x_i - x_j)$ terms).
  2. Machine-checked strong/weak unique continuation proving `HasUniqueContinuation Ψ` for any nonzero eigenstate $\Psi \in H^2_{\mathrm{loc}}$ of $H_v^\lambda$ with $v, w \in L^p_{\mathrm{loc}}$ ($p > 2$) — explicitly covering 3D Coulomb $1/|r| \in L^{3-\varepsilon}_{\mathrm{loc}}$ — plus local scalar $H^2_{\mathrm{loc}}$ UCP (`HasLocalScalarUCP` / `garrigue_local_scalar_ucp` & `garrigue_local_scalar_ucp_torus`) ready for Milestone 7 / Pillar G.
  3. Unconditional re-export of Theorem 4E(1) (`theorem_4E1_unconditional_garrigue` & `theorem_4E1_unconditional_nuclearCoulomb`, while Milestone 1's conditional `X12_seminorm_eq_zero_iff_ae_const` continues to hold on full $L^{3/2} + L^\infty$) and Theorems 8B(2), 8B(3a)–(3b), and 8B(4b) with `HasUniqueContinuation` / `HasPeriodicUniqueContinuation` completely discharged.
  4. **Verification Status**: **Completed & Verified** (`FormalChemPDE/UCP/`, 6 modules, 6,735 LOC, 945 declarations [569 private], 23 Pillar C + 7 Joint Unconditional `BinderInfo`-checked contracts in `scripts/AxiomAudit.lean`; full build `19,189 jobs`, 0 warnings; `lake exe audit` 163/163 contracts, 467 modules / 17,486 declarations, strictly `[propext, Classical.choice, Quot.sound]`, 0 forbidden tokens; independent code review completed).

### Milestone 4 Gate (Pillar D: Singular 3D Coulomb Torus Feynman–Kac)
- **Go Criteria**:
  1. Machine-checked Poisson-summation 1D/3D/6D periodic heat kernels (with exact pair-coordinate marginal $p_{2t}$) and discrete-time Trotter product $(e^{-\frac{1}{m}T_0} e^{-\frac{1}{m}V_M})^m$ / finite-dimensional Chapman–Kolmogorov bridge on $\mathbb{T}^6$ ($N = 2$).
  2. Machine-checked discrete Trotter–Jensen kernel lower bound $c_* e^{-M/m}$ (with constant $c_* > 0$ independent of $(m, M)$, yielding an $M$-independent uniform positive lower bound $c_*$ as $m \to \infty$ at fixed $M$) via uniform bridge-marginal Hölder estimates for $v, w \in L^p(\mathbb{T}^3)$ ($p > 2$, covering singular 3D periodic Coulomb $w = G_{\mathbb{T}^3}$ and even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$).
  3. Sequential eigenbasis Trotter ($m \to \infty$) and truncation ($M \to \infty$) semigroup limits proving positivity-improving $e^{-H_v^\lambda}$, Reed–Simon Perron–Frobenius strict positivity, simplicity, exchange symmetry, and strictly positive continuous $W^{2,p}$ singlet one-body density — unconditionally discharging `HasStrictPositivitySingletGroundState` and closing 100% unconditional Theorem 8B(3c) interacting $N = 2$ spin-singlet global diffeomorphism in `FormalChemPDE/UnconditionalDFT.lean`.
  4. **Verification Status**: **Completed & Verified** (`FormalChemPDE/FeynmanKac/`, 4 modules, 3,034 LOC, 543 declarations [302 private], plus `FormalChemPDE/UnconditionalDFT.lean`, 188 LOC, 13 declarations [3 private]; 7 Pillar D + 7 Joint Unconditional `BinderInfo`-checked contracts; full build `19,189 jobs`, 0 warnings; `lake exe audit` 163/163 contracts, 467 modules / 17,486 declarations, strictly `[propext, Classical.choice, Quot.sound]`, 0 forbidden tokens; independent code review completed).

### Milestone 5 Gate (Pillar E: Agmon Decay, Simon C.1.2, Goto Virial, Theorems 4F & 8C)
- **Go Criteria**:
  1. Fermionic antisymmetry-preserving many-body Agmon exponential decay estimate on $\mathbb{R}^{3N}$ and Simon C.1.2 $3N$-dim Kato-class subsolution bound.
  2. Goto radial virial identity and log-convexity bound on $P_u(r) = r^2\widetilde{\rho}_u(r)$, closing Theorem 4F(1) (large-$Z/\lambda$ (H3) verification for spherically symmetric $N \ge 3$ spin-$\frac{1}{2}$ atoms) alongside Theorem 4E(2)–(3) and Theorem 4F(2) obstructions.
  3. Transversal $d$-fold shell Jacobian isomorphism, explicit 6-fold degenerate potential $t\sum_{i=1}^3\cos(5x_i)$ with core-size adjustment, and Theorem 8C spin-parity classification of strictly ensemble-only open sets on $\mathbb{T}^3$.

---

## 4. Risk Register for the Three Global Open Formalization Frontiers

Pillars C, D, and E enter territory where no complete Lean 4 formalizations currently exist in public libraries. Each frontier carries concrete technical risks and pre-planned mitigations:

### Frontier 1: Garrigue $3N$-Dim Coordinatewise $L^p_{\mathrm{loc}}$ ($p > 2$) Carleman UCP (Milestone 3 — Resolved & Verified)
- **Why it is hard**: Standard Jerison–Kenig / Wolff Carleman estimates treat $V \in L^{d/2}_{\mathrm{loc}}(\mathbb{R}^d)$, which fails for $N$-body potentials in $d = 3N$ dimensions because $v(x_j)$ and $w(x_i - x_j)$ depend only on 3 coordinates and never belong to $L^{3N/2}_{\mathrm{loc}}(\mathbb{R}^{3N})$ for $N \ge 2$. Garrigue (2018, *MPAG* 21, 27) resolves this via mixed-norm / fractional Carleman estimates tailored to 3D projections.
- **Resolution in Milestone 3**:
  1. Implemented a clean-room Lean `v4.36.0` pure-Cartesian $d$-dim singular Carleman Rellich commutator ($\varphi_\varepsilon(r) = -\ln r + \varepsilon^{-1} r^\varepsilon$) paired with 3D Agmon–Hölder coordinatewise and pair $L^p$ ($p > 2$) absorption and de Figueiredo–Gossez positive-measure vanishing (`FormalChemPDE/UCP/`), avoiding fractional Bessel-potential machinery and keeping `EscauriazaSereginSverak` strictly `reference-only`.
  2. Discharged both `HasUniqueContinuation` (Pillar A, including all multi-center 3D Coulomb systems) and `HasPeriodicUniqueContinuation` (Pillar B), and exported `HasLocalScalarUCP` for Milestone 7 / Pillar G.

### Frontier 2: Singular 3D Coulomb Torus Feynman–Kac Strict Positivity (Milestone 4 — Resolved & Verified)
- **Why it is hard**: Mathlib `fc4f59e5` does not ship a full continuous-time Brownian-bridge stochastic calculus library on compact manifolds $\mathbb{T}^6$. Naive construction of Wiener measure on path space $C([0,1]; \mathbb{T}^6)$ can easily balloon into thousands of lines of probability-theory boilerplate unrelated to the PDE goal.
- **Resolution in Milestone 4**:
  1. Implemented the **discrete-time Trotter–Jensen bridge** on $\mathbb{T}^6$ (`FormalChemPDE/FeynmanKac/`) using Mathlib's 1D Gaussian Poisson summation (`Complex.tsum_exp_neg_quadratic`), explicit 1D/3D/6D periodic heat kernels with exact pair-coordinate marginal $p_{2t}$, and finite-dimensional Chapman–Kolmogorov product integrals of $(e^{-\frac{1}{m}T_0} e^{-\frac{1}{m}V_M})^m$ (rejecting `scottnarmstrong/MarkovProcess` as a Lake dependency).
  2. Derived the discrete Trotter–Jensen kernel lower bound $c_* e^{-M/m}$ (with constant $c_* > 0$ independent of $(m, M)$, yielding an $M$-independent uniform positive lower bound $c_*$ upon taking $m \to \infty$ at fixed $M$) and passed sequential eigenbasis limits $m \to \infty$ and $M \to \infty$ to prove $e^{-H_v^\lambda}$ is positivity-improving for singular $w = G_{\mathbb{T}^3}$ and even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$, unconditionally discharging `HasStrictPositivitySingletGroundState`.

### Frontier 3: Fermionic Agmon Decay + Simon C.1.2 + Goto Radial Virial (Milestone 5)
- **Why it is hard**: Combining antisymmetry-preserving Agmon localization (IMS localization formula preserving the fermionic sector), $3N$-dim subsolution pointwise estimates (Simon C.1.2 for Kato-class potentials), and Goto's 2026 radial virial identity ($P_u''(r) = 4 D_u + 4\int_r^\infty S_u/s\,ds - 2\int_r^\infty P_u/s^2\,ds + 2u I_u$) requires delicate distributional integration by parts across spherical shells and singular Coulomb points.
- **Mitigation**:
  1. Isolate the pure-ODE radial log-convexity implication (`log P_u(r) - μ⁻¹ log r` convex $\implies$ asymptotic decay bound) and finite-shell hydrogenic limit (`P_*` asymptotic coefficient) as standalone, fast-verifying modules decoupled from the $3N$-dim IMS/Agmon layer.
  2. Reuse Milestone 1's regularized-cutoff + mollification machinery for IMS localization and radial virial integration by parts so singular Coulomb points are handled via smooth approximations and monotone/dominated convergence rather than ad-hoc distributional calculus.

---

## 5. Unconditional Theorem Unlock Map

The table below tracks exactly when each target theorem of the companion 3D Coulomb Hohenberg–Kohn / $v$-representability manuscript transitions from analytic proof to conditional Lean theorem (explicit hypothesis, zero custom axioms) to fully unconditional Lean theorem:

| Target Theorem | Milestone 1 | Milestone 2 | Milestones 3 & 4 (Completed & Verified) | Milestones 5–7 (Planned) |
|---|---|---|---|---|
| **Theorem 4E(1)** ($\mathbb{R}^3$ two-state quotient Hilbert HK stability over full $L^{3/2} + L^\infty$, $N \ge 1$) | Proved in Lean (full $L^{3/2}+L^\infty$, `IsGroundState`, explicit `HasUniqueContinuation` only) | — | **Unconditional** on Garrigue $L^p + L^\infty$ ($p > 2$) (`theorem_4E1_unconditional_garrigue`) & multi-center 3D Coulomb (`theorem_4E1_unconditional_nuclearCoulomb`) in `UnconditionalDFT.lean`; Milestone 1 conditional `X12_seminorm_eq_zero_iff_ae_const` retained on full $L^{3/2}+L^\infty$ | — |
| **Eq. (8A.9)** (Physical-space & all-mode $\mathbb{T}^3$ fiber-operator square identity) | **Unconditional** (given `NonnegSelfAdjointWithSqrt`; discrete-spectrum/diagonal concrete instance in M1) | Discrete-spectrum/compact-resolvent infinite-multiplicity fiber operator `fiberOp_of_nonneg` instantiated for Theorem 8A | — | — |
| **Theorem 8A(1)–(2)** ($\mathbb{T}^3$ global $L^p_0$ & $H^2(\mathbb{T}^{3N})$ a priori bounds) | — | **Unconditional** ($w = G_{\mathbb{T}^3}$ and even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$) | **Unconditional** (all of Theorem 8A(1)–(2) unconditional with zero deferred hypotheses) | — |
| **Theorem 8B(1)** ($\mathbb{T}^3$ finite-$T$ real-analytic diffeomorphism $D_\beta$) | — | **Unconditional** | **Unconditional** | — |
| **Theorem 8B(2)** ($\mathcal{V}_{\mathrm{ens}}^+(\lambda) = \mathcal{W}_+$, zero-$T$ uniqueness & $v_\beta \to v_*$ convergence) | — | **Existence unconditional** ($\mathcal{V}_{\mathrm{ens}}^+(\lambda) = \mathcal{W}_+$); uniqueness & convergence proved conditional on `HasPeriodicUniqueContinuation` | **Unconditional** (`UnconditionalDFT.lean`; Pillar C discharges `HasPeriodicUniqueContinuation`) | — |
| **Theorem 8B(3a)–(3c)** (Sequential compactness, boundary/connected pure-state surjectivity, and interacting $N=2$ spin-singlet global diffeomorphism) | — | **8B(3a) compactness unconditional**; **8B(3b)** conditional on `HasPeriodicUniqueContinuation`; **8B(3c)** conditional on `HasPeriodicUniqueContinuation` + `HasStrictPositivitySingletGroundState` | **Unconditional** — ALL of **8B(3a)**, **8B(3b)**, and **8B(3c)** (global $N = 2$ interacting spin-singlet diffeomorphism) unconditional in `UnconditionalDFT.lean` (Pillar C discharges UCP + Pillar D discharges `HasStrictPositivitySingletGroundState`, zero deferred hypotheses) | — |
| **Theorem 8B(4a)–(4b)** (Primal $L^2$ Moreau–Yosida uniform $L^p_0$ bound & strong $L^p_0$ convergence) | — | **8B(4a) uniform $L^p_0$ bound unconditional**; **8B(4b)** strong $L^p_0$ convergence proved conditional on `HasPeriodicUniqueContinuation` | **Unconditional** — ALL of **8B(4a)–(4b)** unconditional in `UnconditionalDFT.lean` (Pillar C discharges `HasPeriodicUniqueContinuation`) | — |
| **Theorem 4E(2)–(3)** ($\mathbb{R}^3$ linear response isomorphism & weighted $H^{-1}$ stability) | — | — | Partial (via M3 UCP) | **Unconditional** (Milestone 5 / Pillar E) |
| **Theorem 4F** (Large-$Z/\lambda$ (H3) verification & obstructions) | — | — | — | **Unconditional** (Milestone 5 / Pillar E) |
| **Theorem 8C** ($\mathcal{D}_{\mathrm{deg}}$ interior & spin-parity classification on $\mathbb{T}^3$) | — | Partial (Fredholm linear response) | — | **Unconditional** (Milestone 5 / Pillar E) |
| **Theorem 8D & Open-$\mathbb{R}^3$ Theorems 9A–9C** | — | — | Foundation exported (`UnconditionalDFT.lean` & `FormalChemPDE/UCP/`) | **Unconditional** (Milestone 6 / Pillar F) |
| **Theorems 10A–11B** | — | — | Local scalar UCP foundation exported (`HasLocalScalarUCP` in `DischargeUCP.lean`) | **Unconditional** (Milestone 7 / Pillar G) |
