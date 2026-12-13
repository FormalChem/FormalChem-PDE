# FormalChemPDE Milestone 2 (Pillar B) Architecture Specification

> **Status**: This document is the pre-implementation design specification for Milestone 2 (Pillar B). Milestone 2 has been completed and verified; see [ROADMAP.md](../ROADMAP.md) and [DECISIONS.md](../DECISIONS.md) for the current verified status and audit metrics.

This document specifies the upstream reuse architecture, measure and Fourier normalizations, modular dependency DAG, Lean 4.36 module interfaces, proof architecture, axiom-audit expansion, and risk mitigations for **Milestone 2 (Pillar B)** of `FormalChemPDE`. It follows the conventions and kernel invariants established in [ARCHITECTURE.md](../ARCHITECTURE.md) and [DECISIONS.md](../DECISIONS.md).

Verified repository and upstream facts are explicitly separated from planned Milestone 2 specifications throughout this document.

---

## 1. Scope, Upstream Reuse Architecture & Kernel Invariants

### 1.1 Exact Milestone 2 Scope vs. Deferred Pillar C / Pillar D Boundaries

Milestone 2 delivers the periodic three-torus ($\mathbb{T}^3 = (\mathbb{R}/2\pi\mathbb{Z})^3$) PDE, spectral, Gibbs, and inverse-problem layer of Pillar B, formalizing **Theorems 8A and 8B(1)–(4)** (from the companion 3D Coulomb Hohenberg–Kohn / periodic $v$-representability manuscript) with zero `sorry` and zero custom axioms:

| Mathematical Target | Milestone 2 Status | Deferred Hypotheses (Explicit `Prop` Parameters, Zero Axioms) | Unconditional Unlock |
|---|---|---|---|
| Periodic Sobolev spaces $H^s, H^1, H^2$ on $\mathbb{T}^3$ and $(\mathbb{T}^3)^N$, mixed-norm embeddings (Lemma 1.1), compact embeddings via Fourier cutoffs (Lemma 1.2), Schatten $\mathfrak{S}_r$ embedding $H^2 \hookrightarrow L^2$ | **Unconditional** | None | Milestone 2 |
| Periodic $L^p$ Calderón–Zygmund isomorphism $-\frac{1}{2}\Delta : W^{2,p}_0(\mathbb{T}^3) \xrightarrow{\sim} L^p_0(\mathbb{T}^3)$ ($1 < p < \infty$), periodic Coulomb Green's function $G_{\mathbb{T}^3} = \chi/|x| + g \in L^p$ ($1 \le p < 3$), periodic Hardy Eq. (8A.3) | **Unconditional** | None | Milestone 2 |
| Periodic many-body Hamiltonian $H_v^\lambda$ self-adjointness on $\mathcal{D}(H_v^\lambda) = \mathcal{H}^2_N$, compact-resolvent real eigenbasis, `NonnegSelfAdjointWithSqrt` for compact-resolvent $A \ge 0$, Weyl & $H^2$ bounds Eq. (8A.5), distributional density identity Eq. (1.1), norm-resolvent continuity | **Unconditional** | None | Milestone 2 |
| Gibbs free energy $F_\beta[\sigma]$, Slater trial determinant, uniform 1-body spectral floor $h_v \ge -C_h$ Eq. (8A.4), thermal spectral tail Eq. (8A.6) | **Unconditional** | None | Milestone 2 |
| **Theorem 8A(1)–(2)**: Unified zero-temperature and uniform $\beta \ge \beta_0$ global $L^p_0(\mathbb{T}^3)$ and $H^2((\mathbb{T}^3)^N)$ a priori bounds for $w = G_{\mathbb{T}^3}$ and even ($w(-x) = w(x)$), essentially bounded-below $w \in L^3(\mathbb{T}^3)$ | **Unconditional** | None | Milestone 2 |
| **Theorem 8B(1)**: Global finite-temperature real-analytic diffeomorphism $D_\beta : L^p_0(\mathbb{T}^3) \xrightarrow{\sim} \mathcal{W}_+$ ($\forall \beta > 0$) | **Unconditional** | None (BKM covariance injectivity uses plane-wave determinants, not UCP) | Milestone 2 |
| **Theorem 8B(2)** (Existence): Complete global 3D interacting ensemble $v$-representability $\mathcal{V}_{\mathrm{ens}}^+(\lambda) = \mathcal{W}_+$ ($\forall N \ge 1, q \in \{1, 2\}, \lambda \ge 0$) | **Unconditional** | None | Milestone 2 |
| **Theorem 8B(2)** (Uniqueness & full-net strong convergence $v_\beta \to v_*$ in $L^p_0$) | **Proved in M2 (conditional)** | `HasPeriodicUniqueContinuation` (Pillar C) | Milestone 3 |
| **Theorem 8B(3)** (Sequential strong $L^p_0$-compactness, $\partial_{\mathcal{W}_+}\mathcal{V}_{\mathrm{nd}}^+(\lambda) \subseteq \mathcal{D}_{\mathrm{deg}}(\lambda)$, connected-region pure-state surjectivity) | **Proved in M2 (conditional)** | `HasPeriodicUniqueContinuation` (Pillar C) | Milestone 3 |
| **Theorem 8B(3)** (Interacting $N = 2$ spin-singlet global diffeomorphism $\widetilde{D}_\lambda : L^p_0 \xrightarrow{\sim} \mathcal{W}_+$) | **Proved in M2 (conditional)** | `HasPeriodicUniqueContinuation` (Pillar C) + `HasStrictPositivitySingletGroundState` (Pillar D) | Milestone 4 |
| **Theorem 8B(4)** (Primal $L^2$ Moreau–Yosida uniform $L^p_0$ bound $\sup_{\varepsilon > 0}\|v_\varepsilon\|_{L^p_0} < \infty$) | **Unconditional** | None (uses unconditional 8B(2) existence of some $v_* \in -\partial F_{\mathrm{Lieb}}^\lambda(\rho_*)$) | Milestone 2 |
| **Theorem 8B(4)** (Strong $L^p_0$ convergence $v_\varepsilon \to v_*$ as $\varepsilon \downarrow 0$) | **Proved in M2 (conditional)** | `HasPeriodicUniqueContinuation` (Pillar C) | Milestone 3 |

> **Scope note (Theorem 8B(3) vs. [ROADMAP.md](../ROADMAP.md))**: Including the conditional forms of Theorem 8B(3) in Milestone 2 is a deliberate forward extension over the initial Milestone 2 summary table in [ROADMAP.md](../ROADMAP.md). Because the real-analyticity, Lemma 1.2 compactness, Fredholm index-0, and Banach real-analytic inverse function theorem machinery is already built unconditionally in `ThermalAnalyticity.lean`, proving conditional Theorem 8B(3) in `Theorem8B.lean` reuses that infrastructure immediately and reduces Milestones 3 and 4 to clean hypothesis-discharge milestones; [ROADMAP.md](../ROADMAP.md) is synchronized in Stage 5 (final integration and audit).

**Explicitly excluded from Milestone 2**:
- **Milestone 3 (Pillar C)**: Garrigue's $3N$-dimensional coordinatewise $L^p_{\mathrm{loc}}$ ($p > 2$) Carleman unique continuation theorem (which discharges `HasPeriodicUniqueContinuation` and Milestone 1's `HasUniqueContinuation`).
- **Milestone 4 (Pillar D)**: Singular 3D Coulomb periodic torus Brownian-bridge / Trotter Feynman–Kac positivity-improving semigroup $e^{-H_v^\lambda}$ (which discharges `HasStrictPositivitySingletGroundState` for $N = 2$ spin-singlet) and general non-compact-resolvent continuous-spectrum functional calculus on $\mathbb{R}^{3N}$.

### 1.2 Verified Toolchain, `TauCeti v4.36.0` R2 Cache & Selective Zero-`megatheorem` Port

The following upstream facts were established during Milestone 2 Step 2.0 isolated probe and direct repository inspection (probe build/LOC metrics noted below are to be re-verified on this checkout during initial cache and vendor setup):

1. **Toolchain & Compiler Invariants (Unchanged from Milestone 1)**:
   - `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (exact `v4.36.0` tag).
   - Lean 4.36 `module` syntax (`module`, `public import`, `public section`), `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`, `warn.sorry = true`, `warningAsError = true`, `platformIndependent = true`.
   - Kernel invariant: every declaration (theorems, definitions, and instances) in `FormalChemPDE`—including vendored modules and all transitively imported `TauCeti` modules—must depend exclusively on a subset of `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `@[megatheorem]` / `*.megatheoremAx`, 0 `native_decide`, 0 `unsafe`, and 0 `implemented_by`.

2. **Adopted Dependency — `TauCeti v4.36.0`** (`https://github.com/TauCetiProject/TauCeti.git`, rev `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, Apache-2.0):
   - Exact Lean `v4.36.0` and Mathlib `fc4f59e5` match; **zero `@[megatheorem]`**; verified `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
   - Repo-local on-demand R2 `.olean` artifact cache in `scripts/lake-cache.toml`:
     ```toml
     [[cache.service]]
     name = "tauceti-trusted"
     kind = "s3"
     artifactEndpoint = "https://trusted-cache.taucetiproject.org/artifacts"
     revisionEndpoint = "https://trusted-cache.taucetiproject.org/revisions"
     ```
   - Mapping fetch and cached build commands (45.9 s build of `MihlinHormander` + `CompactPerturbation` with zero from-scratch `TauCeti` compilation observed in Step 2.0 isolated probe; to be re-verified during initial setup on this checkout):
     ```bash
     LAKE_CONFIG=scripts/lake-cache.toml lake cache get --mappings-only \
       --service=tauceti-trusted --package=TauCeti --repo=TauCetiProject/TauCeti
     LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=4 lake build
     ```
   - **Prebuilt R2 `.olean` Trust Model**: Using `trusted-cache.taucetiproject.org` for pinned commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` follows the **same official upstream CI cache trust model** as Mathlib's `lake exe cache get` (trusting upstream CI build integrity for the pinned revision rather than triggering a multi-hour full-repo `TauCeti` rebuild from scratch). To close the verification loop locally without rebuilding `TauCeti`, `scripts/AxiomAudit.lean` (Section 4.2) audits **both** (i) every transitively imported `TauCeti` declaration in the compiled environment (axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, `isUnsafe = false`, `implemented_by = false`), and (ii) the plain `.lean` source files of every imported `TauCeti` module under `.lake/packages/TauCeti` via syntax-aware forbidden-token scanning.
   - **Verified `TauCeti` Declarations Used in Milestone 2** (checked verbatim against commit `d91980bd`):
     - `TauCeti/Analysis/Fourier/MihlinHormander.lean`: `TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`.
     - `TauCeti/Analysis/Fourier/HessianMultiplier.lean`: `TauCeti.hessianSymbol`, `TauCeti.norm_hessianSymbol_le`, `TauCeti.sum_hessianSymbol_self`.
     - `TauCeti/Analysis/Fourier/Torus/Smooth.lean`: `TauCeti.UnitAddTorus.smoothFunctions`, `TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions`, `TauCeti.UnitAddTorus.mFourierCoeff_lineDeriv`.
     - `TauCeti/MeasureTheory/Measure/Haar/UnitAddTorus.lean`: `TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`, `TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume`.
     - `TauCeti/Analysis/Fredholm/Basic.lean`: `ContinuousLinearMap.IsFredholm`, `ContinuousLinearMap.IsFredholm.isInvertible_of_injective_of_index_eq_zero`, `ContinuousLinearMap.IsFredholm.neg`, `ContinuousLinearMap.IsFredholm.comp_equiv`, `ContinuousLinearMap.IsFredholm.equiv_comp`.
     - `TauCeti/Analysis/Fredholm/CompactPerturbation.lean`: `ContinuousLinearMap.IsFredholm.add_of_isCompactOperator`, `ContinuousLinearMap.index_add_of_isCompactOperator`, `ContinuousLinearMap.index_one_add_eq_zero`, `ContinuousLinearMap.index_one_sub_eq_zero`.
     - `TauCeti/Analysis/Fredholm/Criteria.lean`: `ContinuousLinearMap.IsFredholm.of_bijective`, `ContinuousLinearMap.IsFredholm.of_injective`, `ContinuousLinearMap.IsFredholm.of_surjective`.
     - `TauCeti/Analysis/InnerProductSpace/Variational/Spectrum.lean`: `IsCoercive.formSolutionMap`, `IsCoercive.formSolutionOperator`, `IsCoercive.isCompactOperator_formSolutionOperator`, `IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner`, `IsCoercive.finite_setOf_le_of_orthonormal`.
     - `TauCeti/Analysis/InnerProductSpace/LinearPMap/KatoRellich.lean`: `IsSelfAdjoint.add_of_isRelativelyBounded`.
     - `TauCeti/Analysis/InnerProductSpace/LinearPMap/Resolvent.lean`: `IsSelfAdjoint.norm_resolvent_le` (line 83; used on complex contour rays where $\operatorname{Im}(z) \neq 0$).
     - `TauCeti/Analysis/InnerProductSpace/LinearPMap/SpectralGap.lean`: `IsSelfAdjoint.norm_resolvent_le_of_spectrum_gap`, `IsSelfAdjoint.mul_norm_le_norm_smul_sub_of_spectrum_gap` (used strictly for real spectral gaps, never complex contour rays).
     - `TauCeti/Analysis/InnerProductSpace/Spectral/CompactNormal.lean`: `IsStarNormal.exists_hilbertBasis_forall_hasEigenvector`.
     - `TauCeti/Analysis/InnerProductSpace/HilbertSchmidt/Basic.lean`: `ContinuousLinearMap.hilbertSchmidtEnergy`, `ContinuousLinearMap.hilbertSchmidtNorm`, `ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le`, `ContinuousLinearMap.norm_le_hilbertSchmidtNorm`.
     - `TauCeti/Analysis/OperatorIdeal/Family/HilbertSchmidt.lean`: finite-energy Hilbert–Schmidt Banach ideal carrier (line 94, certifying `hilbertSchmidtEnergy < ⊤` directly rather than relying on `.toReal`-valued `hilbertSchmidtNorm`).
     - `TauCeti/Analysis/OperatorIdeal/Family/Schatten.lean` & `TraceClass.lean`: `TauCeti.OperatorIdealFamily.schatten`, `TauCeti.OperatorIdealFamily.traceClass`, `TauCeti.OperatorIdealFamily.schatten_one`.
     - `TauCeti/Analysis/Normed/Operator/Resolvent/Analytic.lean`: `LinearPMap.analyticOnNhd_resolvent`.
     - *Note on `TauCeti/Analysis/Sobolev/RellichKondrachov.lean`*: Inspection confirmed that `W1p0.isCompactOperator_valueL` is formulated for Euclidean `W1p0` domains, not periodic tori. On $(\mathbb{T}^3)^N$, all compact embeddings (Lemma 1.2 and $H^1(\mathbb{T}^3) \Subset L^q(\mathbb{T}^3)$) are proved directly and more cleanly by operator-norm convergence of finite-rank Fourier mode projections $P_{\le R}$.

3. **Selective Zero-`megatheorem` Vendor Port from `google-deepmind/formal-papers`** (`v4.36.0`, rev `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, Apache-2.0):
   - **Never** add `FormalPapers` as a Lake dependency (the upstream repo permits `@[megatheorem]` and pulls `cslib` bloat).
   - Port **only** the two self-contained, zero-`megatheorem` files (2,310 LOC combined and 0 forbidden audit tokens observed in Step 2.0 isolated probe; to be re-verified during initial setup on this checkout):
     - `PaperLib/Analysis/Fourier/TorusGaussianWindow.lean` $\to$ `FormalChemPDE/Periodic/Vendor/TorusGaussianWindow.lean`
     - `PaperLib/Analysis/Fourier/VectorTorusTransference.lean` $\to$ `FormalChemPDE/Periodic/Vendor/VectorTorusTransference.lean`
   - Verified imports of these two files: strictly `Mathlib.*` and `TauCeti.*`, plus `VectorTorusTransference.lean` importing `TorusGaussianWindow.lean` (changed from `PaperLib.Analysis.Fourier.TorusGaussianWindow` to `FormalChemPDE.Periodic.Vendor.TorusGaussianWindow`).
   - Verified main declaration ported:
     ```lean
     theorem UnitAddTorus.eLpNorm_vectorTrigPoly_mihlin_le
         {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
         {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
         {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
         ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
           ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
           ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H),
             eLpNorm (vectorTrigPoly s (fun k ↦
                 (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k)) p volume ≤
               (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm (vectorTrigPoly s c) p volume
     ```
     together with `UnitAddTorus.dense_torusTrigPoly_lp` and `UnitAddTorus.dense_vectorTrigPoly_lp` for $1 \le p < \infty$.
   - Preserve original Google LLC Apache-2.0 copyright headers, add file-level provenance comments citing commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, and update `THIRD_PARTY.md` and `NOTICE`.

4. **Verified Mathlib `fc4f59e5` Banach Real-Analytic Inverse Function Theorem APIs**:
   - Inspection of `.lake/packages/mathlib/Mathlib/Analysis/Calculus/InverseFunctionTheorem/Analytic.lean` confirmed that Mathlib's `AnalyticAt.analyticAt_localInverse` is **restricted to 1D scalars (`f : 𝕜 → 𝕜`)**.
   - However, Mathlib **already provides** both Banach-space building blocks:
     1. `HasFPowerSeriesAt.hasStrictFDerivAt` & `HasFPowerSeriesAt.fderiv_eq` (`Mathlib/Analysis/Calculus/FDeriv/Analytic.lean:94,139`) + `HasStrictFDerivAt.toOpenPartialHomeomorph` & `HasStrictFDerivAt.localInverse` & `HasStrictFDerivAt.localInverse_unique` (`Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean:118,150,180`);
     2. `OpenPartialHomeomorph.hasFPowerSeriesAt_symm` (`Mathlib/Analysis/Analytic/Inverse.lean:656`), which works for **arbitrary Banach spaces `E, F`** over any `NontriviallyNormedField 𝕜` (including `ℝ`): given `R : OpenPartialHomeomorph E F`, `a ∈ R.source`, `h : HasFPowerSeriesAt R p a`, and `hp : p 1 = (continuousMultilinearCurryFin1 𝕜 E F).symm i`, it proves `HasFPowerSeriesAt R.symm (p.leftInv i a) (R a)`.
   - Consequently, `ThermalAnalyticity.lean` includes a ~25-line reusable helper theorem `analyticAt_localInverse_banach` / `analyticOnNhd_globalInverse_banach` composing these two Mathlib results for arbitrary real Banach spaces `E, F`.

### 1.3 Exact Measure, Volume, and Fourier Scaling Conventions

To eliminate all factor-of-$2\pi$ or normalization ambiguity across upstream `UnitAddTorus (Fin 3)`, Milestone 1's `Torus3` (`haarTorus3`), and physical Lebesgue integrals on $\mathbb{T}^3$, the following three conventions and exact bridges are frozen across all Milestone 2 modules:

| Space & Measure | Definition | Total Volume | Characters | Partial Derivative Symbol ($\partial_j$) | Symbol of $-\frac{1}{2}\Delta$ |
|---|---|---|---|---|---|
| **Unit torus** (`Mathlib` / `TauCeti` / `Vendor`) | `UnitAddTorus (Fin 3) := Fin 3 → AddCircle (1 : ℝ)`, measure `volume` (`TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle`) | $1$ | `mFourier k y = exp(2πi k · y)` | $2\pi i k_j$ | $2\pi^2 |k|^2$ |
| **Milestone 1 Haar $2\pi$-torus** (`FiberOperatorSquare8A9.lean`) | `Torus3 := Fin 3 → AddCircle (2 * Real.pi)`, measure `haarTorus3` (`IsProbabilityMeasure`) | $1$ | `char3 k x = exp(i k · x)` | $i k_j$ (`fourierCoeff3_hasWeakPeriodicDeriv`) | $\frac{1}{2}|k|^2 = \frac{1}{2}\text{freqSq }k$ |
| **Physical Lebesgue $2\pi$-torus** (Theorems 8A & 8B) | `Torus3`, measure `lebesgueTorus3 := ENNReal.ofReal torusVol • haarTorus3`, `torusVol := (2 * Real.pi) ^ 3` | $V = (2\pi)^3$ | `char3 k x = exp(i k · x)`; $L^2$-unit plane wave $e_k(x) = V^{-1/2}\text{char3 }k\,x$ | $i k_j$ | $\frac{1}{2}|k|^2$ |

**Exact Canonical Bridges (Zero Normalization Drift)**:
1. **Unit-to-$2\pi$ torus isomorphism**: Construct `unitToTorus3 : UnitAddTorus (Fin 3) ≃ₜ+ Torus3` coordinatewise from Mathlib's `AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero two_pi_ne_zero` and `AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero two_pi_ne_zero` (with explicit nonzero-period proofs `one_ne_zero` and `two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0`, scaling $t \mapsto 2\pi t$ on $\mathbb{R}$). It satisfies:
   - `measurePreserving_unitToTorus3 : MeasurePreserving unitToTorus3 volume haarTorus3`;
   - `char3_comp_unitToTorus3 : ∀ k y, char3 k (unitToTorus3 y) = UnitAddTorus.mFourier k y` (exact equality, no extra phase or $2\pi$ factor!);
   - Exact $L^1$ Fourier-coefficient preservation: defining `fourierCoeff3L1 (f : Lp H 1 haarTorus3) (k : Fin 3 → ℤ) : H := ∫ x, (starRingEnd ℂ) (char3 k x) • (f : Torus3 → H) x ∂haarTorus3` (and proving `fourierCoeff3L1_eq_fourierCoeff3` on `Lp H 2 haarTorus3` via the probability-space inclusion $L^2 \hookrightarrow L^1$), every $f \in L^1(\mathbb{T}^3; H)$ satisfies `fourierCoeff3L1 f k = mFourierCoeff (f ∘ unitToTorus3) k`.
   - **Multiplier norm invariance**: Because `unitToTorus3` is measure-preserving between `volume` and `haarTorus3`, and scaling `haarTorus3` by $V = (2\pi)^3$ multiplies `eLpNorm` on **both** sides of $\|T_m f\|_{L^p} \le C \|f\|_{L^p}$ by the identical factor $V^{1/p}$, any Fourier multiplier bound on `UnitAddTorus (Fin 3)` transfers verbatim with the **exact same constant** to `Lp H p haarTorus3` and `Lp H p lebesgueTorus3`.
2. **Haar-to-Lebesgue integral and norm scaling**:
   - $\int_{\mathbb{T}^3} f\,d\text{lebesgueTorus3} = V \int_{\mathbb{T}^3} f\,d\text{haarTorus3}$;
   - $\|f\|_{L^p(\text{lebesgueTorus3})} = V^{1/p} \|f\|_{L^p(\text{haarTorus3})}$ for $1 \le p < \infty$, and $\|f\|_{L^\infty(\text{lebesgueTorus3})} = \|f\|_{L^\infty(\text{haarTorus3})}$;
   - For $N$-particle torus `Torus3N N := Fin N → Torus3`: `haarTorus3N N := Measure.pi (fun _ => haarTorus3)` (`IsProbabilityMeasure`), `lebesgueTorus3N N := Measure.pi (fun _ => lebesgueTorus3) = (ENNReal.ofReal torusVol) ^ N • haarTorus3N N`.
   - Parseval with `haarTorus3`-normalized Fourier coefficients $\hat{u}(k) = \int_{\mathbb{T}^3} \overline{\text{char3 }k\,x}\,u(x)\,d\text{haarTorus3} = V^{-1}\int_{\mathbb{T}^3} \overline{\text{char3 }k\,x}\,u(x)\,dx$:
     $$\int_{\mathbb{T}^3} \|u(x)\|_H^2\,dx = V \sum_{k \in \mathbb{Z}^3} \|\hat{u}(k)\|_H^2.$$
   - All Milestone 2 Banach spaces `Lp0Torus3`, `PeriodicW2p`, and `PeriodicW2p0` are normed directly with physical Lebesgue measure `lebesgueTorus3`, eliminating Haar-vs-Lebesgue norm drift across Theorems 8A and 8B. When invoking Milestone 1's `fiber_operator_square_identity_8A9_physical` (stated on `haarTorus3`), multiplying both sides by $V$ recovers the exact `lebesgueTorus3` identity (8A.9) without changing any coefficient.
3. **Physical one-body and pair densities**:
   - For $\Psi \in L^2_{\mathrm{as}}((\mathbb{T}^3)^N; \mathrm{SpinSpace}\,N\,q)$ with $\int_{(\mathbb{T}^3)^N} \|\Psi(X)\|^2\,d\text{lebesgueTorus3N} = 1$:
     $$\rho_\Psi(x) := N \int_{(\mathbb{T}^3)^{N-1}} \|\Psi(x, X')\|_{\mathrm{Spin}}^2\,d\text{lebesgueTorus3N}(X'), \qquad \int_{\mathbb{T}^3} \rho_\Psi(x)\,d\text{lebesgueTorus3}(x) = N, \qquad \bar{\rho} := \frac{N}{V}.$$
   - Defined uniformly for **all** $N \in \mathbb{N}$:
     $$\rho_\Psi^{(2)}(x, y) := \begin{cases} 0 & \text{if } N \le 1, \\ N(N - 1)\displaystyle\int_{(\mathbb{T}^3)^{N-2}} \|\Psi(x, y, X'')\|_{\mathrm{Spin}}^2\,d\text{lebesgueTorus3N}(X'') & \text{if } N \ge 2, \end{cases}$$
     so Eq. (1.1) covers $N = 1$ and $N \ge 2$ uniformly.
4. **Periodic Coulomb Green's function $G_{\mathbb{T}^3}$**:
   $$G_{\mathbb{T}^3}(x) := \frac{4\pi}{(2\pi)^3} \sum_{k \in \mathbb{Z}^3 \setminus \{0\}} \frac{e^{i k \cdot x}}{|k|^2} \quad \text{(in } L^2(\mathbb{T}^3)\text{)}, \qquad -\Delta G_{\mathbb{T}^3} = 4\pi(\delta_0 - V^{-1}) \quad \text{in }\mathcal{D}'(\mathbb{T}^3),$$
   constructed explicitly as $G_{\mathbb{T}^3}(x) = \chi(x)/|x| + g(x)$ on $[-\pi, \pi)^3$ with smooth radial cutoff $\chi \in C_c^\infty(B_{\pi/2}(0))$ equal to $1$ on $B_{\pi/4}(0)$ and $g \in C^\infty(\mathbb{T}^3)$ (see Section 3.2).

---

## 2. Module Dependency DAG & Modular Layers (Stages 0–5)

Milestone 2 is partitioned into **9 modular components** across **6 dependency layers** (Stages 0–5), with disjoint file ownership and zero cross-imports between sibling modules within each layer.

```mermaid
flowchart TD
    S0["Stage 0 - Setup & Vendor: lake-cache.toml, lakefile.toml, lake-manifest.json, Periodic/Vendor/*, THIRD_PARTY, NOTICE"]

    S1a["Stage 1 - Periodic/SobolevTorus3"]
    S1b["Stage 1 - Periodic/CalderonZygmundTorus3"]

    S2a["Stage 2 - Periodic/PeriodicManyBody"]
    S2b["Stage 2 - Periodic/PeriodicGibbs"]

    S3a["Stage 3 - Periodic/Theorem8A"]
    S3b["Stage 3 - Periodic/ThermalAnalyticity"]

    S4["Stage 4 - Periodic/Theorem8B"]
    S5["Stage 5 - FormalChemPDE, AxiomAudit, DECISIONS, README, ROADMAP"]

    S0 --> S1a
    S0 --> S1b

    S1a --> S2a
    S1b --> S2a
    S1a --> S2b
    S1b --> S2b

    S2a --> S3a
    S2b --> S3a
    S2a --> S3b
    S2b --> S3b

    S3a --> S4
    S3b --> S4

    S4 --> S5
```

### Module Ownership Table

| Stage | Component | Owned Files | Direct Module Dependencies | Core Deliverable & Freeze Boundary |
|---|---|---|---|---|
| **Stage 0** | **Setup & Vendor** | `scripts/lake-cache.toml`, `lakefile.toml`, `lake-manifest.json`, `FormalChemPDE/Periodic/Vendor/TorusGaussianWindow.lean`, `FormalChemPDE/Periodic/Vendor/VectorTorusTransference.lean`, `THIRD_PARTY.md`, `NOTICE` | M1 + `TauCeti v4.36.0` (R2 cache) | Configure R2 cache & `TauCeti` pin (`lake-manifest.json`); port 2 zero-`megatheorem` `PaperLib` Fourier files; re-verify cached build, LOC, & 3-axiom check on vendored files |
| **Stage 1** *(independent)* | **Periodic Sobolev** | `FormalChemPDE/Periodic/SobolevTorus3.lean` | M1 (`FiberOperatorSquare8A9`, `Config`) + `TauCeti` | `torusVol`, `lebesgueTorus3`, `Torus3N`, `spinSpaceSplit`, `L2AsTorus`, `PeriodicH1`, `H1AsTorus`, `H1AsTorusReal`, `H2AsTorus`, `PeriodicHs`, all-$N$ `periodicPairDensity`, `HasPeriodicHardyBound`, `periodicForm`, `periodicGroundEnergy`, mixed-norm embeddings (Lemma 1.1), compact Fourier-cutoff embeddings (Lemma 1.2) & Rellich–Kondrachov, finite-energy Schatten/HS embedding $H^2 \hookrightarrow L^2$, Gagliardo–Nirenberg interpolation |
| **Stage 1** *(independent)* | **Periodic Calderón–Zygmund** | `FormalChemPDE/Periodic/CalderonZygmundTorus3.lean` | M1 (`FiberOperatorSquare8A9`, `Hardy3D`) + `Vendor/VectorTorusTransference` + `TauCeti` | `unitToTorus3`, `fourierCoeff3L1`, closed-submodule real Banach spaces `Lp0Torus3`, `PeriodicW2p`, `PeriodicW2p0` on `lebesgueTorus3`, `PeriodicW2p.contRep`, `centeredDensityConeWPlus`, `DensityConeWPlus`, Mihlin–CZ isomorphism `negHalfLaplacianCLE : PeriodicW2p0 p ≃L[ℝ] Lp0Torus3 p` ($1 < p < \infty$), explicit `periodicCoulombGreen` ($G_{\mathbb{T}^3} = \chi/|x| + g \in L^p$, $p < 3$, bounded below), `AdmissiblePairInteraction`, periodic Hardy bound Eq. (8A.3) |
| **Stage 2** *(independent)* | **Periodic Many-Body** | `FormalChemPDE/Periodic/PeriodicManyBody.lean` | `SobolevTorus3`, `CalderonZygmundTorus3`, M1 (`ClosedFormSelfAdjoint`, `FiberOperatorSquare8A9`) + `TauCeti` | $H^{7/4}$ multiplier bound (valid on constant modes), Kato–Rellich self-adjoint `periodicHamiltonian` for **`2 ≤ p < 3`** (including `p = 2`), `m`-particle `PeriodicSpectralDecomp` (`Variational.Spectrum`), `NonnegSelfAdjointWithSqrt.ofCompactResolvent` (single copy) + infinite-multiplicity `fiberOp_of_nonneg` via M1 `ofDiagonal` with explicit lower bound `hs`, Eq. (8A.5) Weyl & $H^2$ bounds, all-$N$ Eq. (1.1), `canonicalGibbsState`, `canonicalGibbsDensity`, `PeriodicGroundStateEnsemble`, `IsNonDegenerateGroundState`, `periodicScalarTwoBodyHamiltonian`, norm-resolvent continuity |
| **Stage 2** *(independent)* | **Periodic Gibbs** | `FormalChemPDE/Periodic/PeriodicGibbs.lean` | `SobolevTorus3`, `CalderonZygmundTorus3` *(zero `PeriodicManyBody` import)* | `PeriodicEnsemble`, `EReal`-valued `gibbsFreeEnergy` (proper, bounded below, `= ⊤` outside representable densities) & `liebFunctional` (proper, convex, bounded below, weakly lsc on `Lp ℝ 2 lebesgueTorus3`), `SpectralBundle`, Slater trial determinant $\phi_\ell$, `entropy_le_kinetic_add_const`, variational subdifferential $-v \in \partial F_\beta[\rho]$, spectator-subspace $P$ uniform 1-body spectral floor `one_body_spectral_floor_8A4` (purely from `periodicForm` & `periodicGroundEnergy`), abstract thermal spectral tail `thermal_spectral_tail_8A6` |
| **Stage 3** *(independent)* | **Theorem 8A** | `FormalChemPDE/Periodic/Theorem8A.lean` | `PeriodicManyBody`, `PeriodicGibbs`, M1 (`FiberOperatorSquare8A9`) | Real-symmetrized active conditional state on `ActiveFiberH := lp (fun _ : 𝒜_+ × Fin q => L2AsTorus n q) 2`, infinite-multiplicity fiber operator $A$ via `fiberOp_of_nonneg` + M1 `ofDiagonal`, M1 `fiber_operator_square_identity_8A9_physical` & `quarter_coeff_absorption_8A9`, `hasWeakPeriodicDeriv_sqrtA_apply`, $\sqrt{Q+\delta^2} \to \sqrt{Q} \in H^1$, Eqs. (8A.7)–(8A.13), logarithmic absorption, `theorem_8A_zero_temp` & `theorem_8A_finite_temp` |
| **Stage 3** *(independent)* | **Thermal Analyticity** | `FormalChemPDE/Periodic/ThermalAnalyticity.lean` | `PeriodicManyBody`, `PeriodicGibbs`, `TauCeti` (`Fredholm`, `Resolvent`, `OperatorIdeal/Family/HilbertSchmidt`, `Schatten`) | Sectorial Neumann-series `HasFPowerSeriesOnBall` via `IsSelfAdjoint.norm_resolvent_le` into $\mathcal{B}(L^2, H^2)$ and finite-energy $\mathfrak{S}_2(L^2, H^2)$ carrier, `centeredGibbsDensityMap` & `canonicalGibbsDensityMap_analytic`, finite-rank $B = B_R + (B - B_R)$ compactness of $K$, $\min_{\mathbb{T}^3}\rho_\Gamma > 0$, BKM covariance injectivity via bounded truncations $f_M \to f$, Fredholm index 0 isomorphism, Banach real-analytic IFT helper, local diffeomorphism & global injectivity of $D_\beta$ |
| **Stage 4** | **Theorem 8B** | `FormalChemPDE/Periodic/Theorem8B.lean` | `Theorem8A`, `ThermalAnalyticity` | `theorem_8B1_global_thermal_diffeo`, `theorem_8B2_ensemble_v_rep_exists`, `theorem_8B2_ensemble_v_rep_converges`, `theorem_8B3_sequential_compactness`, `theorem_8B3_boundary_and_connected_surjectivity`, `singlet_groundState_is_unique_fermionic_groundState` + `theorem_8B3_singlet_global_diffeo`, `theorem_8B4_moreau_yosida_bound` (direct `p = 2` construction + large-$\varepsilon$ branch) & `theorem_8B4_moreau_yosida_converges` |
| **Stage 5** | **Integration & Audit** | `FormalChemPDE.lean`, `scripts/AxiomAudit.lean`, `DECISIONS.md`, `README.md`, `ROADMAP.md` | Stages 0–4 | Root exports, Milestone 2 Gate (a1) full unapplied Π-type contracts + Gate (a2)/Gate (b) recursive audit covering `FormalChemPDE`, `Periodic/Vendor/` (reported separately), and all transitively imported `TauCeti` modules (compiled env + `.lake/packages/TauCeti` sources), closeout decision & roadmap sync |

### Layer Decoupling Notes
- **Stage 1 (`SobolevTorus3` & `CalderonZygmundTorus3`)**: `CalderonZygmundTorus3.lean` has **zero imports** from `SobolevTorus3.lean`: it builds directly on M1's `haarTorus3` and writes `ENNReal.ofReal ((2 * Real.pi) ^ 3) • haarTorus3` directly (definitionally equal by `rfl` to `SobolevTorus3.lean`'s `abbrev lebesgueTorus3`). Conversely, `SobolevTorus3.lean` builds $L^2$-Fourier / $H^s$ / $H^1$ / $H^2$ theory, `PeriodicH1`, `H1AsTorusReal`, the abstract predicate `HasPeriodicHardyBound`, `periodicForm`, `periodicGroundEnergy`, and compact Fourier-cutoff embeddings with **zero imports** from `CalderonZygmundTorus3.lean`.
- **Stage 2 (`PeriodicManyBody` & `PeriodicGibbs`)**: Both siblings import **only** `SobolevTorus3` + `CalderonZygmundTorus3` with **zero cross-imports** between them. `PeriodicGibbs.lean` proves `one_body_spectral_floor_8A4` purely from `SobolevTorus3.lean`'s `periodicForm` and `periodicGroundEnergy` together with $-v \in \partial F_\beta[\rho]$, and proves `thermal_spectral_tail_8A6` over its abstract `SpectralBundle` record. `PeriodicManyBody.lean` parameterizes `PeriodicSpectralDecomp` by particle count `m : ℕ` directly and parameterizes `fiberOp_of_nonneg` by an explicit lower-bound proof `hs` (without importing `one_body_spectral_floor_8A4`). Stage 3 joins `PeriodicManyBody` and `PeriodicGibbs`.
- **Stage 3 (`Theorem8A` & `ThermalAnalyticity`)**: Both siblings import `PeriodicManyBody` + `PeriodicGibbs` with **zero cross-imports** between them. `ThermalAnalyticity.lean` proves real-analyticity, Fredholm index 0, local real-analytic diffeomorphism, and global injectivity of `centeredGibbsDensityMap` without invoking Theorem 8A. Only closedness of $D_\beta(L^p_0)$ in $\mathcal{W}_+$ uses Theorem 8A(2), and that assembly lives in Stage 4 (`Theorem8B.lean`).

---

## 3. Detailed Mathematical & Lean 4.36 Module Specifications

Throughout all specifications below:
- Smooth periodic test functions use **`ContDiff ℝ ∞`** (NEVER `ContDiff ℝ ⊤`, which is real-analytic in Mathlib `fc4f59e5`).
- Internal many-body constructions use `n + 1` electrons (avoiding `N - 1` `Nat`-subtraction friction, matching Milestone 1's `Config.lean` and `Theorem4E1.lean`); top-level theorems additionally export explicit `∀ (N : ℕ) (hN : 1 ≤ N)` forms where appropriate.
- Explicit parameter hypotheses are always carried verbatim: `hN : 1 ≤ N` (or `n + 1`), `hq : q = 1 ∨ q = 2`, `hp : (2 : ℝ) < p ∧ p < 3`, `hlam : 0 ≤ lam`, `hβ0 : 0 < β₀`.

---

### 3.1 `FormalChemPDE/Periodic/SobolevTorus3.lean`

**Purpose**: Establish the physical Lebesgue torus measure, single-particle and $N$-particle periodic Sobolev spaces $H^s, H^1, H^2$ (complex and real), spin-fiber splitting, antisymmetric subspaces, one-body and all-$N$ two-body periodic densities, the periodic quadratic form and variational ground-state energy (decoupling `PeriodicManyBody` and `PeriodicGibbs`), mixed-norm embeddings (Lemma 1.1), compact Fourier-cutoff embeddings (Lemma 1.2), and finite-energy Schatten/Hilbert–Schmidt $H^2 \hookrightarrow L^2$ embeddings. Zero imports from `CalderonZygmundTorus3.lean`.

**Key Definitions & Types**:
```lean
namespace FormalChemPDE.Periodic

/-- Physical volume `|𝕋³| = (2π)³`. -/
abbrev torusVol : ℝ := (2 * Real.pi) ^ 3

/-- Physical Lebesgue measure `dx = (2π)³ dμ_Haar` on `𝕋³`. -/
noncomputable abbrev lebesgueTorus3 : Measure Torus3 :=
  ENNReal.ofReal torusVol • haarTorus3

/-- The `N`-particle periodic configuration space `(𝕋³)^N`. -/
abbrev Torus3N (N : ℕ) : Type := Fin N → Torus3

/-- Normalised Haar probability measure and physical Lebesgue measure on `(𝕋³)^N`. -/
noncomputable def haarTorus3N (N : ℕ) : Measure (Torus3N N) :=
  Measure.pi fun _ : Fin N => haarTorus3

noncomputable def lebesgueTorus3N (N : ℕ) : Measure (Torus3N N) :=
  Measure.pi fun _ : Fin N => lebesgueTorus3

/-- Coordinate split `(𝕋³)^{n+1} ≃ᵐ 𝕋³ × (𝕋³)^n` preserving `lebesgueTorus3N` and `haarTorus3N`. -/
noncomputable def torusSplit {n : ℕ} (i : Fin (n + 1)) :
    Torus3N (n + 1) ≃ᵐ Torus3 × Torus3N n

/-- Unitary spin-fiber split `SpinSpace (n+1) q ≃ₗᵢ[ℂ] WithLp 2 (Fin q → SpinSpace n q)`,
    extracting spin `σ_i : Fin q` of particle `i` (works uniformly for `n = 0`, where
    `SpinSpace 0 q ≃ₗᵢ[ℂ] ℂ` and `SpinSpace 1 q ≃ₗᵢ[ℂ] WithLp 2 (Fin q → ℂ)`). -/
noncomputable def spinSpaceSplit {n q : ℕ} (i : Fin (n + 1)) :
    SpinSpace (n + 1) q ≃ₗᵢ[ℂ] WithLp 2 (Fin q → SpinSpace n q)

/-- Ambient `L²((𝕋³)^N; SpinSpace N q)` and antisymmetric closed subspace `L2AsTorus N q`. -/
abbrev L2Torus3N (N q : ℕ) := Lp (SpinSpace N q) 2 (lebesgueTorus3N N)
def L2AsTorus (N q : ℕ) : Type := ... -- range of self-adjoint projector P_as on L2Torus3N N q

/-- Real-valued antisymmetric spaces `L2AsTorusReal N q` and `H1AsTorusReal N q`
    (for real-symmetric diagonalization via `TauCeti.Variational.Spectrum`). -/
abbrev RealSpinSpace (N q : ℕ) := EuclideanSpace ℝ (Fin N → Fin q)
def L2AsTorusReal (N q : ℕ) : Type := ... -- antisymmetric closed subspace of Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N)

/-- Single-particle periodic Sobolev space `H¹(𝕋³; H)` (closed `Submodule ℂ` of
    `WithLp 2 (Lp H 2 lebesgueTorus3 × WithLp 2 (Fin 3 → Lp H 2 lebesgueTorus3))` cut out by
    `HasWeakPeriodicDeriv`, with inner product `⟪u, v⟫_{H¹} = ⟪u.toL2, v.toL2⟫ + ∑ i, ⟪u.d1 i, v.d1 i⟫`
    and `CompleteSpace` via `IsClosed.completeSpace_coe`; plus real counterpart `PeriodicH1Real`). -/
def PeriodicH1 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type _
def PeriodicH1Real : Type

/-- Fourier-weighted periodic Sobolev spaces `H^s(𝕋³; H)` (`s : ℝ`, `0 ≤ s`),
    and `H^1`, `H^2` on `(𝕋³)^N` (complex and real) with exact Hilbert graph norms and `CompleteSpace`. -/
def PeriodicHs (s : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type _
def H1Torus3N (N q : ℕ) : Type
def H1Torus3NReal (N q : ℕ) : Type -- real Hilbert graph subspace of Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N)
def H2Torus3N (N q : ℕ) : Type
def H1AsTorus (N q : ℕ) : Type
def H1AsTorusReal (N q : ℕ) : Type -- real antisymmetric closed Hilbert subspace of H1Torus3NReal N q
def H2AsTorus (N q : ℕ) : Type

/-- One-body periodic marginal density (under `lebesgueTorus3N`). -/
noncomputable def periodicDensity {n q : ℕ} (Ψ : L2AsTorus (n + 1) q) : Torus3 → ℝ

/-- All-`N` two-body periodic pair density (returns `0` for `N ≤ 1`, and
    `N(N - 1) ∫ ‖Ψ(x, y, X'')‖² dX''` for `N = n + 2`), so Eq. (1.1) covers `N = 1` uniformly. -/
noncomputable def periodicPairDensity {N q : ℕ} (Ψ : L2AsTorus N q) : Torus3 × Torus3 → ℝ :=
  match N with
  | 0 | 1 => fun _ => 0
  | n + 2 => fun (x, y) =>
      ((n + 2 : ℕ) * (n + 1 : ℕ) : ℝ) *
        ∫ X'' : Torus3N n,
          ‖Ψ.toL2 ((torusSplitPair 0 1).symm ((x, y), X''))‖ ^ 2 ∂lebesgueTorus3N n

/-- Abstract periodic Hardy / `L²`-relative-to-`H¹` bound predicate on a pair potential `w`
    (zero dependency on `CalderonZygmundTorus3`; `CalderonZygmundTorus3`/`PeriodicManyBody`/`PeriodicGibbs` verify it for `w = G_{𝕋³}` and `w ∈ L³`). -/
def HasPeriodicHardyBound (w : Torus3 → ℝ) : Prop :=
  Measurable w ∧ (∀ x, w (-x) = w x) ∧
  ∃ (m a_w : ℝ), 0 ≤ a_w ∧ (∀ᵐ x ∂lebesgueTorus3, m ≤ w x) ∧
    ∀ u : PeriodicH1 ℂ,
      Integrable (fun x => (w x - m) ^ 2 * ‖(u.toL2 : Torus3 → ℂ) x‖ ^ 2) lebesgueTorus3 ∧
      ∫ x, (w x - m) ^ 2 * ‖(u.toL2 : Torus3 → ℂ) x‖ ^ 2 ∂lebesgueTorus3 ≤
        a_w ^ 2 * (‖u.toL2‖ ^ 2 + ∑ i : Fin 3, ‖u.d1 i‖ ^ 2)

/-- Periodic many-body sesquilinear quadratic form `q_{v,w,λ}(u, z)` on `H1AsTorus N q`
    (for any `v ∈ L²(𝕋³; ℝ)` and `w` satisfying `HasPeriodicHardyBound w`, `0 ≤ λ`). -/
noncomputable def periodicForm {N q : ℕ} (v : Lp ℝ 2 lebesgueTorus3)
    (w : Torus3 → ℝ) (lam : ℝ) (u z : H1AsTorus N q) : ℂ :=
  (1 / 2 : ℂ) * (∑ j : Fin N, ∑ i : Fin 3, ⟪u.d1 j i, z.d1 j i⟫_ℂ)
    + ∑ j : Fin N, ∫ X, (v (X j) : ℂ) * ⟪u.toL2 X, z.toL2 X⟫_ℂ ∂lebesgueTorus3N N
    + (lam : ℂ) * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        ∫ X, (w (X i - X j) : ℂ) * ⟪u.toL2 X, z.toL2 X⟫_ℂ ∂lebesgueTorus3N N

/-- Variational many-body ground-state energy `E_0(v, w, λ) := inf { q(Ψ, Ψ) | ‖Ψ‖₂ = 1 }`. -/
noncomputable def periodicGroundEnergy (N q : ℕ) (v : Lp ℝ 2 lebesgueTorus3)
    (w : Torus3 → ℝ) (lam : ℝ) : ℝ :=
  sInf { E : ℝ | ∃ Ψ : H1AsTorus N q, ‖Ψ.toL2As‖ = 1 ∧ E = (periodicForm v w lam Ψ Ψ).re }
```

**Main Exported Theorems**:
1. **Measure & Parseval scaling**:
   - `lebesgueTorus3N_eq_smul_haarTorus3N (N : ℕ) : lebesgueTorus3N N = (ENNReal.ofReal torusVol) ^ N • haarTorus3N N`
   - `measurePreserving_torusSplit`, `periodicDensity_integral : ∫ x, periodicDensity Ψ x ∂lebesgueTorus3 = ((n + 1 : ℕ) : ℝ) * ‖Ψ‖ ^ 2`.
   - `parsevalEquivTorus3N (N q : ℕ)` : exact unitary isometry on the Haar probability product space
     `Lp (SpinSpace N q) 2 (haarTorus3N N) ≃ₗᵢ[ℂ] lp (fun _ : Fin N → Fin 3 → ℤ => SpinSpace N q) 2`,
     paired with the explicit scaling lemma `norm_lebesgueTorus3N_eq_haar : ‖u‖_{L²(lebesgueTorus3N N)} = torusVol ^ ((N : ℝ) / 2) * ‖u‖_{L²(haarTorus3N N)}` (and scaled unitary equivalence `lebesgueToHaarL2Equiv`), identifying `H1Torus3N` and `H2Torus3N` with the $(1 + |K|^2)^{1/2}$- and $(1 + |K|^2)$-weighted $\ell^2(\mathbb{Z}^{3N})$ spaces and matching physical weak periodic derivatives (`HasWeakPeriodicDeriv`).
   - Exact $N = 0$ case: `L2AsTorus 0 q ≃ₗᵢ[ℂ] ℂ` (used cleanly for the $(N - 1)$-body fiber when $N = 1$, while the fixed particle's spin `Fin q` is carried explicitly by `spinSpaceSplit 0`).
2. **Lemma 1.1 (Mixed-norm embeddings on $(\mathbb{T}^3)^N$)**:
   - `embedding_H2_C0L2 (n q : ℕ)` : continuous linear map `H2Torus3N (n + 1) q →L[ℂ] C(Torus3, Lp (SpinSpace (n + 1) q) 2 (lebesgueTorus3N n))`, preserving the full `(Fin (n + 1) → Fin q)` spin fiber uniformly (and yielding `C(Torus3, WithLp 2 (Fin q → L2AsTorus n q))` on `H2AsTorus (n + 1) q` via `spinSpaceSplit 0`).
   - `embedding_H1_LqL2 (n q : ℕ) {r : ℝ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6)` : $\|F\|_{L^r_{x_1} L^2_{X'}} \le C \|F\|_{H^1((\mathbb{T}^3)^{n+1})}$, and corollary `embedding_H2_grad_L6L2` for $\nabla_{x_j}\Psi$.
   - `embedding_H2_L6_pair (n q : ℕ)` : for $N = n + 2$, $\|\Psi\|_{L^6_{x_1, x_2} L^2_{X''}} \le C \|\Psi\|_{H^2((\mathbb{T}^3)^{n+2})}$ and `periodicPairDensity_memLp3 : eLpNorm (periodicPairDensity Ψ) 3 (lebesgueTorus3.prod lebesgueTorus3) ≤ C * ‖Ψ‖_{H^2}^2` (trivially $0 \le C\|\Psi\|_{H^2}^2$ when $N \le 1$).
   - Single-particle embeddings & interpolation:
     - `sobolev_periodic_Hs_Lq` : $H^s(\mathbb{T}^3) \hookrightarrow L^q(\mathbb{T}^3)$ for $0 < s < 3/2$, $1/q = 1/2 - s/3$ (in particular $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ and $H^{3/(2p)}(\mathbb{T}^3) \hookrightarrow L^{2p/(p-1)}(\mathbb{T}^3)$ for $p \in (2, 3)$).
     - `gagliardo_nirenberg_L2p'_H1_L1` : for $p \in (2, 3)$, $2p' = \frac{2p}{p-1} \in (3, 4) < 6$, and every $\eta > 0$, $\exists C_\eta > 0$ such that $\|u\|_{L^{2p'}(\mathbb{T}^3)}^2 \le \eta \|\nabla u\|_{L^2(\mathbb{T}^3)}^2 + C_\eta \|u\|_{L^1(\mathbb{T}^3)}^2$ for all $u \in \mathrm{PeriodicH1Real}$ (proved by $L^1$–$L^6$ Hölder interpolation + $H^1 \hookrightarrow L^6$ + Young's inequality!).
3. **Lemma 1.2 (Compact mixed-norm embeddings via finite-rank Fourier projections $P_{\le R}$)**:
   - `isCompactOperator_H2_to_C0L2` : `IsCompactOperator (embedding_H2_C0L2 n q)` ($\|P_{>R}\| = O(R^{-1/2})$).
   - `isCompactOperator_H1_to_LqL2` : for $p \in [2, 3)$ and $r = \frac{6p}{6-p} \in [3, 6)$, $H^1((\mathbb{T}^3)^{n+1}) \Subset L^r_{x_1} L^2_{X'}$ ($\|P_{>R}\| = O(R^{-(3/p - 1)/2})$, matching $(1 - \theta_r)/2$ with $\theta_r = 2 - 3/p$).
   - `isCompactOperator_H2_to_LqHthetaL2` : for $N = n + 2$, $p \in [2, 3)$, $q = \frac{6p}{6-p} \in [3, 6)$, $\theta = \frac{3}{2p} \in (\frac{1}{2}, \frac{3}{4}]$, $H^2((\mathbb{T}^3)^{n+2}) \Subset L^q_{x_1}(\mathbb{T}^3; H^\theta_{x_j}(\mathbb{T}^3; L^2_{X''_j}))$ with explicit tail decay $\|P_{>R}\| \le C (1 + R^2)^{-3/(4p)} = O(R^{-3/(2p)})$.
   - Standard Rellich–Kondrachov corollaries: `isCompactOperator_H1Torus3_to_Lp` ($1 \le r < 6$, covering $L^{2p'}$ and $L^p$), `isCompactOperator_H1As_to_L2As`, `isCompactOperator_H2As_to_L2As`.
4. **Finite-Energy Schatten/Hilbert–Schmidt $H^2 \hookrightarrow L^2$ embedding**:
   - `H2As_to_L2As_singular_summable (N q : ℕ) {r : ℝ} (hr : (3 * N : ℝ) / 2 < r)` : in the orthonormal Fourier basis of `L2Torus3N N q`, $\sum_{K \in \mathbb{Z}^{3N}} (1 + |K|^2)^{-r} < \infty$; consequently for $m = N$ ($2m = 2N > 3N/2$ for all $N \ge 1$), any $m$-fold composition of bounded operators factoring through `H2AsTorus N q →L[ℂ] L2AsTorus N q` has **strictly finite Hilbert–Schmidt energy** (`hilbertSchmidtEnergy < ⊤`, certifying genuine membership in `TauCeti`'s finite-energy Hilbert–Schmidt Banach ideal carrier `TauCeti/Analysis/OperatorIdeal/Family/HilbertSchmidt.lean:94`!):
     `hilbertSchmidt_comp_H2_pow_mem` (with explicit energy and norm bound `hilbertSchmidtNorm_comp_H2_pow_le`, proved directly from diagonal approximation-number submultiplicativity + $\ell^{2m}$ Hölder, feeding `ThermalAnalyticity.lean`).

**Proof-Seam Notes**:
- **Avoiding heavy fractional-Sobolev machinery**:
  - $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ follows in ~25 lines by multiplying a periodic function by a smooth cutoff $\chi \in C_c^\infty((-2\pi, 2\pi)^3)$ equal to $1$ on $[-\pi, \pi]^3$ and applying Milestone 1's 3D Euclidean Sobolev inequality (`Mathlib`'s `eLpNorm_le_eLpNorm_fderiv_of_eq`), and extends verbatim to Hilbert-space-valued $H^1(\mathbb{T}^3; \mathcal{H}) \hookrightarrow L^6(\mathbb{T}^3; \mathcal{H})$ via Kato's diamagnetic inequality $|\nabla \|u(x)\|_{\mathcal{H}}| \le \|\nabla u(x)\|_{\mathcal{H}}$.
  - For Lemma 1.2(2) and Rellich–Kondrachov, any target exponent $r \in [2, 6)$ has $\theta_r := \frac{3}{2} - \frac{3}{r} \in [0, 1)$. Elementary $L^2$–$L^6$ Hölder interpolation + $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ gives $\|u\|_{L^r} \le \|u\|_{L^2}^{1 - \theta_r} \|u\|_{L^6}^{\theta_r} \le C \|u\|_{L^2}^{1 - \theta_r} \|u\|_{H^1}^{\theta_r}$; applying this to $P_{>R} u$ (with $\|P_{>R} u\|_{L^2} \le (1 + R^2)^{-1/2}\|P_{>R} u\|_{H^1}$) gives $\|P_{>R} u\|_{L^r} \le C(1 + R^2)^{-(1-\theta_r)/2}\|u\|_{H^1}$.
  - For **Lemma 1.2(3)** into the exact target space $L^q_{x_1}(\mathbb{T}^3; H^\theta_{x_j}(\mathbb{T}^3; L^2_{X''_j}))$ ($q = \frac{6p}{6-p}$, $\theta = \frac{3}{2p}$): apply the diagonal Fourier multiplier $J_{x_j}^\theta := (1 - \Delta_{x_j})^{\theta/2}$ (multiplying mode $K = (k_1, \dots, k_N)$ by $(1 + |k_j|^2)^{\theta/2}$, which isometrically identifies $H^\theta_{x_j}(\mathbb{T}^3; L^2_{X''_j}) \simeqₗᵢ L^2_{x_j}(\mathbb{T}^3; L^2_{X''_j})$) to $P_{>R} u$, setting $v := J_{x_j}^\theta P_{>R} u$. Then apply the outer $L^2$–$L^6$ Hölder interpolation + $H^1_{x_1} \hookrightarrow L^6_{x_1}$ in $x_1$ (with values in $\mathcal{H} = L^2_{x_j, X''_j}$) at exponent $s := \frac{3}{2} - \frac{3}{q} = 2 - \frac{3}{p} \in [\frac{1}{2}, 1)$:
    $$\|P_{>R} u\|_{L^q_{x_1} H^\theta_{x_j} L^2_{X''_j}} = \|v\|_{L^q_{x_1} \mathcal{H}} \le C \|v\|_{L^2_{x_1} \mathcal{H}}^{1 - s} \|v\|_{H^1_{x_1} \mathcal{H}}^s.$$
    On Fourier modes $|K| > R$, $(1 + |k_j|^2)^\theta \le (1 + |K|^2)^\theta$ and $(1 + |k_1|^2)(1 + |k_j|^2)^\theta \le (1 + |K|^2)^{1 + \theta}$ (more generally $(1 + |k_1|^2)^s (1 + |k_j|^2)^\theta \le (1 + |K|^2)^{s + \theta}$), with strict Sobolev margin
    $$2 - (s + \theta) = 2 - \left(2 - \frac{3}{p} + \frac{3}{2p}\right) = \frac{3}{2p} > \frac{1}{2} \qquad (p < 3),$$
    so $\|v\|_{L^2_{x_1}\mathcal{H}} \le (1 + R^2)^{(\theta - 2)/2}\|u\|_{H^2}$ and $\|v\|_{H^1_{x_1}\mathcal{H}} \le (1 + R^2)^{(\theta - 1)/2}\|u\|_{H^2}$, giving the exact operator-norm decay
    $$\|P_{>R} u\|_{L^q_{x_1} H^\theta_{x_j} L^2_{X''_j}} \le C (1 + R^2)^{-(2 - s - \theta)/2} \|u\|_{H^2} = C (1 + R^2)^{-3/(4p)} \|u\|_{H^2},$$
    proving compactness of $H^2((\mathbb{T}^3)^N) \hookrightarrow L^q_{x_1}(\mathbb{T}^3; H^\theta_{x_j}(\mathbb{T}^3; L^2_{X''_j}))$ directly without Besov or complex interpolation!
- **Direct 6D embedding $H^2(\mathbb{T}^6) \hookrightarrow L^6(\mathbb{T}^6)$ (Lemma 1.1(3))**: Applying 3D $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ in $x_2$ first gives
  $$\int_{\mathbb{T}^6} |u(x_1, x_2)|^6\,dx_1\,dx_2 = \int_{\mathbb{T}^3} \left(\int_{\mathbb{T}^3} |u(x_1, x_2)|^6\,dx_2\right) dx_1 \le S^6 \int_{\mathbb{T}^3} \|u(x_1, \cdot)\|_{H^1_{x_2}}^6\,dx_1,$$
  and since $x_1 \mapsto (u(x_1, \cdot), \nabla_{x_2} u(x_1, \cdot))$ lies in $H^1_{x_1}(\mathbb{T}^3; L^2_{x_2} \times (L^2_{x_2})^3)$ with norm bounded by $\|u\|_{H^2(\mathbb{T}^6)}$, applying 3D $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ in $x_1$ yields $\|u\|_{L^6(\mathbb{T}^6)} \le S^2 \|u\|_{H^2(\mathbb{T}^6)}$ in four lines using only the 3D embedding twice.

---

### 3.2 `FormalChemPDE/Periodic/CalderonZygmundTorus3.lean`

**Purpose**: Establish the $L^p$ periodic Calderón–Zygmund isomorphism $-\frac{1}{2}\Delta : W^{2,p}_0(\mathbb{T}^3) \xrightarrow{\sim} L^p_0(\mathbb{T}^3)$ for $1 < p < \infty$ via the vendored `VectorTorusTransference` Mihlin–Hörmander theorem, define the real Banach spaces `Lp0Torus3`, `PeriodicW2p`, `PeriodicW2p0` on physical Lebesgue measure `lebesgueTorus3` as closed `Submodule ℝ`s, define the $W^{2,p}$ density cones `DensityConeWPlus` and `centeredDensityConeWPlus`, construct the periodic Coulomb Green's function $G_{\mathbb{T}^3} = \chi/|x| + g$ and `AdmissiblePairInteraction`, and prove the periodic Hardy bound Eq. (8A.3). Zero imports from `SobolevTorus3.lean`.

**Key Definitions & Types**:
```lean
namespace FormalChemPDE.Periodic

/- NOTE (Stage 1 decoupling): `CalderonZygmundTorus3.lean` writes `(2 * Real.pi) ^ 3` directly (instead of importing
   `torusVol`/`lebesgueTorus3` from `SobolevTorus3.lean`) so it has zero import of `SobolevTorus3.lean`; because both
   `torusVol` and `lebesgueTorus3` are `abbrev`s in `SobolevTorus3.lean`, `ENNReal.ofReal ((2 * Real.pi) ^ 3) • haarTorus3`
   is definitionally equal (`rfl`) to `lebesgueTorus3` wherever both modules are imported. -/
private noncomputable abbrev lebesgueTorus3CZ : Measure Torus3 :=
  ENNReal.ofReal ((2 * Real.pi) ^ 3) • haarTorus3

/-- Canonical measure-preserving topological additive equivalence `UnitAddTorus (Fin 3) ≃ₜ+ Torus3`,
    constructed coordinatewise from Mathlib's `AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero two_pi_ne_zero`
    and `AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero two_pi_ne_zero`. -/
noncomputable def unitToTorus3 : UnitAddTorus (Fin 3) ≃ₜ+ Torus3

/-- `L¹` Fourier coefficient on `(Torus3, haarTorus3)` (with `fourierCoeff3L1_eq_fourierCoeff3`
    proving exact agreement with Milestone 1's `fourierCoeff3` on `Lp H 2 haarTorus3`). -/
noncomputable def fourierCoeff3L1 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (f : Lp H 1 haarTorus3) (k : Fin 3 → ℤ) : H :=
  ∫ x, (starRingEnd ℂ) (char3 k x) • (f : Torus3 → H) x ∂haarTorus3

/-- Continuous physical-measure integral functional `f ↦ ∫ f d(lebesgueTorus3)` on `Lp ℝ p` (`1 ≤ p < ∞`). -/
noncomputable def integralTorus3CLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    Lp ℝ p lebesgueTorus3CZ →L[ℝ] ℝ

/-- Real zero-mean `L^p_0(𝕋³; ℝ)` as a **closed `Submodule ℝ`** of `Lp ℝ p lebesgueTorus3`
    (`ker (integralTorus3CLM p hptop)`). Using `[Fact (1 ≤ p)]` connects Mathlib's `NormedAddCommGroup`
    and `CompleteSpace` instances on `Lp`, and `IsClosed.completeSpace_coe` provides `CompleteSpace`
    for `Lp0Torus3` automatically (together with helper `fact_one_le_of_lt` / `fact_one_le_of_le`). -/
def Lp0Submodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    Submodule ℝ (Lp ℝ p lebesgueTorus3CZ) :=
  LinearMap.ker (integralTorus3CLM p hptop).toLinearMap

abbrev Lp0Torus3 (p : ℝ≥0∞) (hp1 : (1 : ℝ≥0∞) ≤ p) (hptop : p ≠ ⊤) : Type :=
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  Lp0Submodule p hptop

instance instNormedAddCommGroupLp0Torus3 {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) ≤ p} {hptop : p ≠ ⊤} :
    NormedAddCommGroup (Lp0Torus3 p hp1 hptop)
instance instNormedSpaceLp0Torus3 {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) ≤ p} {hptop : p ≠ ⊤} :
    NormedSpace ℝ (Lp0Torus3 p hp1 hptop)
instance instCompleteSpaceLp0Torus3 {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) ≤ p} {hptop : p ≠ ⊤} :
    CompleteSpace (Lp0Torus3 p hp1 hptop) -- via `(integralTorus3CLM p hptop).ker_isClosed.completeSpace_coe`

/-- Non-degenerate physical weak periodic derivative in `L^p(𝕋³; E)` (`[CompleteSpace E]` prevents
    Bochner-integral degeneration to `0`, and `1 ≤ p` ensures integrability against smooth `ContDiff ℝ ∞` tests). -/
def HasWeakPeriodicDerivLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp1 : (1 : ℝ≥0∞) ≤ p)
    (u g : Lp E p lebesgueTorus3CZ) (j : Fin 3) : Prop :=
  ∀ φ : Torus3 → ℝ, ContDiff ℝ ∞ (φ ∘ torusLift) →
    ∫ x, (periodicPartialReal j φ x) • (u : Torus3 → E) x ∂lebesgueTorus3CZ =
      - ∫ x, φ x • (g : Torus3 → E) x ∂lebesgueTorus3CZ

/-- Ambient `WithLp 2` product Banach space `L^p × (Fin 3 → L^p) × (Fin 3 → Fin 3 → L^p)`
    (with `[Fact (1 ≤ p)]` providing `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace`). -/
abbrev W2pAmbient (p : ℝ≥0∞) : Type :=
  WithLp 2 (Lp ℝ p lebesgueTorus3CZ ×
    WithLp 2 (Fin 3 → Lp ℝ p lebesgueTorus3CZ) ×
    WithLp 2 (Fin 3 → Fin 3 → Lp ℝ p lebesgueTorus3CZ))

/-- Periodic `W^{2,p}(𝕋³; ℝ)` (`1 < p < ∞`) defined as the **closed `Submodule ℝ`** of
    `W2pAmbient p` cut out by the continuous linear weak-derivative equations `HasWeakPeriodicDerivLp`,
    with explicit `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` instances derived from
    `letI : Fact (1 ≤ p) := ⟨le_of_lt hp1⟩` and `IsClosed.completeSpace_coe`. -/
def PeriodicW2pSubmodule (p : ℝ≥0∞) (hp1 : (1 : ℝ≥0∞) < p) (hptop : p ≠ ⊤) :
    Submodule ℝ (W2pAmbient p)

abbrev PeriodicW2p (p : ℝ≥0∞) (hp1 : (1 : ℝ≥0∞) < p) (hptop : p ≠ ⊤) : Type :=
  PeriodicW2pSubmodule p hp1 hptop

instance instNormedAddCommGroupPeriodicW2p {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) < p} {hptop : p ≠ ⊤} :
    NormedAddCommGroup (PeriodicW2p p hp1 hptop)
instance instNormedSpacePeriodicW2p {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) < p} {hptop : p ≠ ⊤} :
    NormedSpace ℝ (PeriodicW2p p hp1 hptop)
instance instCompleteSpacePeriodicW2p {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) < p} {hptop : p ≠ ⊤} :
    CompleteSpace (PeriodicW2p p hp1 hptop)

/-- Projection accessors on `u : PeriodicW2p p hp1 hptop`: `u.toLp`, `u.d1 i`, `u.d2 i j`,
    `u.hasDeriv1 i`, `u.hasDeriv2 i j`, and constant function `constW2p c : PeriodicW2p p hp1 hptop`. -/
noncomputable def constW2p {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) < p} {hptop : p ≠ ⊤} (c : ℝ) :
    PeriodicW2p p hp1 hptop

/-- Zero-mean `W^{2,p}_0(𝕋³; ℝ)` as the closed `Submodule ℝ` `ker (u ↦ ∫ u.toLp)` of `PeriodicW2p`,
    with explicit `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` instances. -/
def PeriodicW2p0Submodule (p : ℝ≥0∞) (hp1 : (1 : ℝ≥0∞) < p) (hptop : p ≠ ⊤) :
    Submodule ℝ (PeriodicW2p p hp1 hptop)

abbrev PeriodicW2p0 (p : ℝ≥0∞) (hp1 : (1 : ℝ≥0∞) < p) (hptop : p ≠ ⊤) : Type :=
  PeriodicW2p0Submodule p hp1 hptop

instance instNormedAddCommGroupPeriodicW2p0 {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) < p} {hptop : p ≠ ⊤} :
    NormedAddCommGroup (PeriodicW2p0 p hp1 hptop)
instance instNormedSpacePeriodicW2p0 {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) < p} {hptop : p ≠ ⊤} :
    NormedSpace ℝ (PeriodicW2p0 p hp1 hptop)
instance instCompleteSpacePeriodicW2p0 {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) < p} {hptop : p ≠ ⊤} :
    CompleteSpace (PeriodicW2p0 p hp1 hptop)

/-- Continuous representative of `u : PeriodicW2p p hp1 hptop` for `p > 2` (`u` is the FIRST explicit
    argument so dot notation `ρ.contRep hp2` typechecks cleanly everywhere). -/
noncomputable def PeriodicW2p.contRep {p : ℝ≥0∞} {hp1 : (1 : ℝ≥0∞) < p} {hptop : p ≠ ⊤}
    (u : PeriodicW2p p hp1 hptop) (hp2 : (2 : ℝ≥0∞) < p) : C(Torus3, ℝ)

/-- Strictly positive mass-`N` `W^{2,p}` density cone `𝒲_+` (`2 < p < 3`), and its centered
    Banach-space counterpart `centeredDensityConeWPlus ⊆ PeriodicW2p0 p` (obtained by subtracting `N / V`). -/
def DensityConeWPlus (p : ℝ≥0∞) (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (N : ℕ) :
    Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :=
  { ρ | ∫ x, (ρ.toLp : Torus3 → ℝ) x ∂lebesgueTorus3CZ = (N : ℝ) ∧
        0 < sInf (Set.range (ρ.contRep hp2)) }

def centeredDensityConeWPlus (p : ℝ≥0∞) (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (N : ℕ) :
    Set (PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :=
  { w | 0 < sInf (Set.range ((w.val + constW2p ((N : ℝ) / (2 * Real.pi) ^ 3)).contRep hp2)) }

/-- The 3D periodic Coulomb Green's function `G_{𝕋³} = χ/|x| + g - c₀`. -/
noncomputable def periodicCoulombGreen : Torus3 → ℝ

/-- Admissible pair interaction `w` on `𝕋³`: real, even, essentially bounded below,
    and either `w = periodicCoulombGreen` or `w ∈ L^3(𝕋³)`.
    (Defined in `CalderonZygmundTorus3.lean` so Stage 2 siblings `PeriodicManyBody.lean` and `PeriodicGibbs.lean` share it with zero cross-import.) -/
structure AdmissiblePairInteraction where
  pot : Torus3 → ℝ
  measurable : Measurable pot
  even : ∀ x, pot (-x) = pot x
  lowerBound : ℝ
  ae_ge : ∀ᵐ x ∂lebesgueTorus3CZ, lowerBound ≤ pot x
  isCoulombOrL3 : (pot =ᵐ[lebesgueTorus3CZ] periodicCoulombGreen) ∨ MemLp pot 3 lebesgueTorus3CZ

/-- Nonnegatively shifted pair interaction `w_+ = w - lowerBound ≥ 0` a.e. -/
def AdmissiblePairInteraction.shifted (w : AdmissiblePairInteraction) : Torus3 → ℝ :=
  fun x => w.pot x - w.lowerBound
```

**Main Exported Theorems & Proof Strategy**:
1. **Mihlin–Hörmander Extension from Trigonometric Polynomials to $L^p(\mathbb{T}^3)$ ($1 < p < \infty$)**:
   - Transport `UnitAddTorus.eLpNorm_vectorTrigPoly_mihlin_le` (`Vendor/VectorTorusTransference.lean:836`) at $d = 3$, $N = 2$ ($3 < 2 \cdot 2 = 4$), $H = \mathbb{C}$ along `unitToTorus3` (`measurePreserving_unitToTorus3`, `char3_comp_unitToTorus3`, `fourierCoeff3L1_eq_mFourierCoeff`). Because scaling `haarTorus3` to `lebesgueTorus3CZ` multiplies `eLpNorm` on both sides by $V^{1/p}$, the multiplier bound transfers with the exact same constant to `Lp ℂ p lebesgueTorus3CZ`.
   - Verify the Mihlin derivative bounds (`k ≤ 2`) on $\{0\}^c \subset \mathbb{R}^3$ for the three homogeneous/elliptic symbols:
     - $m_{ij}(\xi) := \frac{\xi_i \xi_j}{|\xi|^2}$ (homogeneous of degree $0$, smooth on $\{0\}^c$; uses `TauCeti.hessianSymbol`);
     - $m_j(\xi) := \psi(\xi)\frac{i \xi_j}{|\xi|^2}$ (where $\psi \in C^\infty(\mathbb{R}^3)$ vanishes on $B_{1/4}(0)$ and equals $1$ on $\{|\xi| \ge 1/2\}$; agrees with $i k_j/|k|^2$ on all nonzero lattice points $k \in \mathbb{Z}^3 \setminus \{0\}$ where $|k| \ge 1$, and satisfies Mihlin's condition on ALL of $\{0\}^c$!);
     - $m_0(\xi) := \psi(\xi) \frac{2}{|\xi|^2}$ (exact inverse of $-\frac{1}{2}\Delta$ on nonzero modes $k \in \mathbb{Z}^3 \setminus \{0\}$!).
   - Extend each bounded multiplier from the dense subspace of trigonometric polynomials (`UnitAddTorus.dense_torusTrigPoly_lp`) by `ContinuousLinearMap.extend` to a bounded linear operator on `Lp ℂ p lebesgueTorus3CZ` (and restrict to real-valued functions via even/Hermitian symmetry $m(-k) = \overline{m(k)}$, preserving `Lp ℝ p lebesgueTorus3CZ` and zero mean!).
   - **Main CZ Isomorphism**:
     ```lean
     noncomputable def negHalfLaplacianCLE {p : ℝ≥0∞} (hp1 : (1 : ℝ≥0∞) < p) (hptop : p ≠ ⊤) :
         PeriodicW2p0 p hp1 hptop ≃L[ℝ] Lp0Torus3 p (le_of_lt hp1) hptop
     ```
     with exact inverse `invNegHalfLaplacianCLM` (Fourier multiplier $\frac{2}{|k|^2}$ on $k \neq 0$, $0$ on $k = 0$), proving:
     - `negHalfLaplacianCLE_apply : ∀ u, (negHalfLaplacianCLE hp1 hptop u).val = -(1 / 2 : ℝ) • ∑ i : Fin 3, u.val.d2 i i` (explicitly pinning the differential operator and ruling out any degenerate/zero equivalence in Gate (a1)!);
     - `norm_hessian_le_cz : ∑ i, ∑ j, ‖u.val.d2 i j‖ ≤ C_cz p * ‖negHalfLaplacianCLE hp1 hptop u‖`.
   - **Continuous representative & Morrey/Sobolev embeddings for $p > 2$**:
     - `PeriodicW2p.contRep (u : PeriodicW2p p hp1 hptop) (hp2 : (2 : ℝ≥0∞) < p) : C(Torus3, ℝ)` (since $L^p(\mathbb{T}^3) \hookrightarrow L^2(\mathbb{T}^3)$ on finite-measure `lebesgueTorus3CZ`, $u \in H^2(\mathbb{T}^3)$, so $\sum_k |\hat{u}(k)| \le (\sum_k (1+|k|^2)^{-2})^{1/2} \|u\|_{H^2} < \infty$ gives uniform convergence to a continuous representative `u.contRep hp2` with `‖u.contRep hp2‖_∞ ≤ C * ‖u‖_{W^{2,p}}`!).
     - `PeriodicW2p.grad_memLp_sobolev {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)`: for $q = \frac{3p}{3-p} > 6$, `u.d1 i` belongs to $L^q(\mathbb{T}^3)$ (proved via $W^{1,p}(\mathbb{T}^3) \hookrightarrow L^{3p/(3-p)}(\mathbb{T}^3)$ by smooth cutoff lift to $\mathbb{R}^3$ + `Mathlib`'s `eLpNorm_le_eLpNorm_fderiv_of_eq`!), yielding `grad_div_rho_sq_memLp : ‖∇ρ/ρ‖^2 ∈ L^{q/2} ↪ L^p` and `laplacian_sqrt_memLp : Δ(√ρ)/(2√ρ) = Δρ/(4ρ) - |∇ρ|^2/(8ρ^2) ∈ L^p` (needed in Theorem 8A Step 3!).
   - **`centeredDensityConeWPlus` & `DensityConeWPlus` topology**:
     - `isOpen_centeredDensityConeWPlus : IsOpen (centeredDensityConeWPlus p hp2 hp3 N)` and `convex_centeredDensityConeWPlus : Convex ℝ (centeredDensityConeWPlus p hp2 hp3 N)` (hence connected open subset of the Banach space `PeriodicW2p0 p ...`, and `DensityConeWPlus p hp2 hp3 N` is its affine translate by `+ constW2p (N / (2π)³)`!).
2. **Explicit Construction of $G_{\mathbb{T}^3}$ and Periodic Hardy Eq. (8A.3)**:
   - On the fundamental cube $[-\pi, \pi)^3 \leftrightarrow \mathbb{T}^3$, pick a fixed even radial smooth cutoff $\chi \in C_c^\infty(B_{\pi/2}(0); [0, 1])$ equal to $1$ on $B_{\pi/4}(0)$.
   - Set $h(x) := -2\nabla\chi(x)\cdot\nabla(|x|^{-1}) - (\Delta\chi(x))|x|^{-1}$ (supported in the smooth annulus $B_{\pi/2}(0) \setminus B_{\pi/4}(0)$, hence $h \in C^\infty(\mathbb{T}^3)$).
   - Define $g \in C^\infty(\mathbb{T}^3)$ via its rapidly decaying Fourier series $\hat{g}(k) := -\frac{\hat{h}(k)}{|k|^2}$ ($k \neq 0$, $\hat{g}(0) = 0$) using `TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions` (since $\hat{h}(k)$ decays faster than $|k|^{-M}$ for all $M$ by `TauCeti`'s `one_add_norm_pow_mul_norm_mFourierCoeff_le`).
   - Set `periodicCoulombGreen x := χ(x)/|x| + g(x) - c₀` where $c_0 = \int_{\mathbb{T}^3} (\chi/|x|)\,d\text{haarTorus3}$ (with $L^2$ representative `periodicCoulombGreenL2 : Lp ℂ 2 haarTorus3`).
   - Exported theorems:
     - `periodicCoulombGreen_even : ∀ x, periodicCoulombGreen (-x) = periodicCoulombGreen x`
     - `periodicCoulombGreen_bddBelow : ∃ m : ℝ, ∀ x, m ≤ periodicCoulombGreen x`
     - `periodicCoulombGreen_memLp {p : ℝ≥0∞} (hp : p < 3) : MemLp periodicCoulombGreen p lebesgueTorus3CZ`
     - `fourierCoeff3_periodicCoulombGreen (k : Fin 3 → ℤ) : fourierCoeff3 periodicCoulombGreenL2 k = if k = 0 then 0 else ((4 * Real.pi / ((2 * Real.pi) ^ 3)) / (freqSq k : ℝ) : ℂ)` (exact Coulomb Green's function verification registered in Gate (a1)!)
     - `periodic_hardy_coulomb_bound` (Eq. 8A.3 for $w = G_{\mathbb{T}^3}$): lifting $\chi(x) u(x)$ to $\mathbb{R}^3$ and applying Milestone 1's `hardy3D_shifted` (`FormalChemPDE/Coulomb/Hardy3D.lean`) yields
       $$\|G_{\mathbb{T}^3} u\|_{L^2(\mathbb{T}^3)} \le 2\|\nabla u\|_{L^2(\mathbb{T}^3)} + \bigl(2\|\nabla\chi\|_\infty + \|g - c_0\|_\infty\bigr)\|u\|_{L^2(\mathbb{T}^3)}.$$

---

### 3.3 `FormalChemPDE/Periodic/PeriodicManyBody.lean`

**Purpose**: Construct the interacting periodic $m$-electron Hamiltonian $H_v^\lambda$ on `L2AsTorus m q` for all **`2 ≤ p < 3`** (explicitly including **`p = 2`**, eliminating circularity in Theorem 8B(4)), prove Kato–Rellich self-adjointness on domain `H2AsTorus m q`, establish the compact-resolvent real orthonormal eigenbasis, build the single-copy `NonnegSelfAdjointWithSqrt.ofCompactResolvent` and infinite-multiplicity product-diagonal fiber operator `fiberOp_of_nonneg` (parameterized by an explicit lower bound `hs`, with **zero import** from `PeriodicGibbs.lean`), prove Eq. (8A.5) Weyl/eigenfunction bounds, all-$N$ distributional density identity Eq. (1.1), norm-resolvent continuity, and pin the concrete types `canonicalGibbsState`, `canonicalGibbsDensity`, `PeriodicGroundStateEnsemble`, `IsNonDegenerateGroundState`, and `periodicScalarTwoBodyHamiltonian`.

**Key Definitions & Types**:
```lean
namespace FormalChemPDE.Periodic

/-- The periodic `m`-body Hamiltonian `H_v^λ : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q`
    with exact domain `H2AsTorus m q`, parameterized over `2 ≤ p < 3` (including `p = 2`!)
    and arbitrary particle count `m : ℕ` (for `m = 0`, the zero operator on `L2AsTorus 0 q ≃ₗᵢ[ℂ] ℂ`). -/
noncomputable def periodicHamiltonian (m q : ℕ) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q

/-- Full spinless two-body scalar space `L²(𝕋⁶; ℂ)` and `H²(𝕋⁶; ℂ)` and scalar Hamiltonian
    `H_{v,scal}^λ` (for the `N = 2` spin-singlet bridge in Theorem 8B(3)). -/
abbrev L2ScalarTorus2 : Type := Lp ℂ 2 (lebesgueTorus3N 2)
def H2ScalarTorus2 : Type := ... -- Fourier-(1 + |k₁|² + |k₂|²)-weighted closed Hilbert subspace of L2ScalarTorus2

noncomputable def periodicScalarTwoBodyHamiltonian {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    L2ScalarTorus2 →ₗ.[ℂ] L2ScalarTorus2

/-- Bundled compact-resolvent real-orthonormal spectral decomposition of `H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q`
    (parameterized directly by particle count `m : ℕ` to avoid `(n - 1) + 1` Nat subtraction). -/
structure PeriodicSpectralDecomp (m q : ℕ) (H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q) where
  index : Type
  [decEq : DecidableEq index]
  [countable : Countable index]
  eigval : index → ℝ
  eigvec : index → H2AsTorus m q
  eigvec_real : ∀ a, IsRealValued (eigvec a)
  orthonormal : Orthonormal ℂ (fun a => (eigvec a).toL2As)
  basis : HilbertBasis index ℂ (L2AsTorus m q)
  basis_eq : ∀ a, basis a = (eigvec a).toL2As
  eigen_eq : ∀ a, ∃ h : (eigvec a).toL2As ∈ H.domain,
    H ⟨(eigvec a).toL2As, h⟩ = (eigval a : ℂ) • (eigvec a).toL2As
  bddBelow : BddBelow (Set.range eigval)
  finite_below : ∀ t : ℝ, {a : index | eigval a ≤ t}.Finite

/-- Simplicity (non-degeneracy) of the ground state of a self-adjoint operator `A : H →ₗ.[ℂ] H`. -/
def IsNonDegenerateGroundState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →ₗ.[ℂ] H) : Prop :=
  ∃ (E₀ : ℝ) (Ψ₀ : A.domain), ‖(Ψ₀ : H)‖ = 1 ∧
    (∀ x : A.domain, E₀ * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re) ∧
    A Ψ₀ = (E₀ : ℂ) • (Ψ₀ : H) ∧
    (∀ Φ : A.domain, A Φ = (E₀ : ℂ) • (Φ : H) → ∃ c : ℂ, (Φ : H) = c • (Ψ₀ : H))

/-- Concrete zero-temperature ground-state ensemble of `H_v^λ` (`2 ≤ p < 3`): convex mixture of
    orthonormal `H²` ground states solving `H_v^λ Ψ_a = E₀ Ψ_a` with `E₀ = periodicGroundEnergy`. -/
structure PeriodicGroundStateEnsemble (n q : ℕ) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) where
  index : Type
  [countable : Countable index]
  weight : index → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  weight_tsum : ∑' a, weight a = 1
  stateH2 : index → H2AsTorus (n + 1) q
  orthonormal : Orthonormal ℂ (fun a => (stateH2 a).toL2As)
  is_ground_eigen : ∀ a, ∃ h : (stateH2 a).toL2As ∈ (periodicHamiltonian (n + 1) q hp2 hp3 v w lam hlam).domain,
    periodicHamiltonian (n + 1) q hp2 hp3 v w lam hlam ⟨(stateH2 a).toL2As, h⟩ =
      (periodicGroundEnergy (n + 1) q (toL2Lp v) w.pot lam : ℂ) • (stateH2 a).toL2As

/-- Concrete canonical Gibbs state `Γ_{β,v} = Z_{β,v}⁻¹ exp(-β H_v^λ)` (`β > 0`, `2 ≤ p < 3`),
    built directly from `periodicSpectralDecomp` and Weyl summability Eq. (8A.5):
    `Z_{β,v} = ∑' a, exp(-β E_a) > 0`, `weight a = exp(-β E_a) / Z_{β,v} > 0`. -/
noncomputable def canonicalGibbsPartition (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) : ℝ

structure CanonicalGibbsState (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) where
  spec : PeriodicSpectralDecomp (n + 1) q (periodicHamiltonian (n + 1) q hp2 hp3 v w lam hlam)
  partition : ℝ
  partition_pos : 0 < partition
  weight : spec.index → ℝ
  weight_eq : ∀ a, weight a = Real.exp (-β * spec.eigval a) / partition
  weight_tsum : ∑' a, weight a = 1

noncomputable def canonicalGibbsState (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :
    CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v

/-- Canonical Gibbs one-body density `ρ_{Γ_{β,v}}(x) = ∑' a, s_a ρ_{Ψ_a}(x)` (requiring `0 < q`
    so `L2AsTorus (n + 1) q` is nontrivial and `Z_{β,v} > 0`; raw function for `2 ≤ p < 3`, plus
    bundled `PeriodicW2p` element `canonicalGibbsDensityW2p` for `2 < p < 3` via Eq. (1.1) +
    `negHalfLaplacianCLE.symm`). -/
noncomputable def canonicalGibbsDensity (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :
    Torus3 → ℝ :=
  let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
  fun x => ∑' a : Γ.spec.index, Γ.weight a * periodicDensity (Γ.spec.eigvec a).toL2As x

noncomputable def canonicalGibbsDensityW2p (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :
    PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)
```

**Main Exported Theorems & Proof Strategy**:
1. **Periodic Hardy / $L^3$ pair bound Eq. (8A.3) & $H^{7/4}$ multiplier bound**:
   - `AdmissiblePairInteraction.hasPeriodicHardyBound (w : AdmissiblePairInteraction) : HasPeriodicHardyBound w.pot` and `periodic_pair_bound_8A3`: for shifted $w_+ \ge 0$, $i \neq j$, and $u \in H^1((\mathbb{T}^3)^N)$, $\|w_+(x_i - x_j) u\|_{L^2} \le a_w (\|u\|_{L^2}^2 + \|\nabla_{x_j} u\|_{L^2}^2)^{1/2}$. For $w = G_{\mathbb{T}^3}$ this applies `periodic_hardy_coulomb_bound`; for $w \in L^3(\mathbb{T}^3)$ this fixes $x_i$ (and the remaining $N - 2$ coordinates), uses translation invariance $\|w_+(x_i - \cdot)\|_{L^3(\mathbb{T}^3)} = \|w_+\|_{L^3(\mathbb{T}^3)}$, and applies **single-coordinate 3D Sobolev $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ in $x_j$** + Hölder $(3, 6)$ + Fubini (never 6D $H^1(\mathbb{T}^6) \hookrightarrow L^6(\mathbb{T}^6)$!).
   - `multiplier_H74_bound`: for any $z \in L^2(\mathbb{T}^3)$ and every $\varepsilon > 0$,
     $$\|z(x_j) u\|_{L^2} \le \varepsilon \|(1 + T_N) u\|_{L^2} + C' \varepsilon^{-7} \|z\|_{L^2}^8 \|u\|_{L^2}$$
     (equivalently $\|z(x_j) u\|_{L^2} \le \varepsilon \|T_N u\|_{L^2} + (\varepsilon + C' \varepsilon^{-7} \|z\|_{L^2}^8) \|u\|_{L^2}$).
     *Proof*: Fixing the remaining coordinates and applying 3D Fourier Cauchy–Schwarz ($\sum_{k \in \mathbb{Z}^3} (1 + |k|^2)^{-7/4} < \infty$ since $7/2 > 3$) yields $\|z(x_j) u\|_{L^2} \le C_s \|z\|_{L^2} \|(1 + T_N)^{7/8} u\|_{L^2}$. Spectral/Hölder interpolation of $(1 + T_N)^{7/8}$ between $1$ and $1 + T_N$ (note $1 + |K|^2/2 \ge 1$ even on constant modes $K = 0$ where $T_N u = 0$!) gives $\|(1 + T_N)^{7/8} u\|_{L^2} \le \|(1 + T_N) u\|_{L^2}^{7/8} \|u\|_{L^2}^{1/8}$, and Young's inequality $a^{7/8} b^{1/8} \le \varepsilon a + C'' \varepsilon^{-7} b$ gives the stated bound—holding identically on constant modes ($T_N u = 0$) while still providing arbitrary relative bound $\varepsilon > 0$ (relative bound $0$) for Kato–Rellich! The identical bound holds for $w(x_i - x_j)$ via the unimodular torus shear $(x_i, x_j) \mapsto (x_i - x_j, x_j)$.
2. **Kato–Rellich Self-Adjointness on $\mathcal{H}^2_m$ (for all `2 ≤ p < 3`, including `p = 2`)**:
   - The free periodic kinetic operator $T_m = -\frac{1}{2}\sum_{j=1}^m \Delta_{x_j}$ is unitarily equivalent via `HilbertBasis.repr` (on an orthonormal Fourier basis of `L2AsTorus m q`) to `Diagonal.diagOp` on `Diagonal.Hd`, so transporting `Diagonal.diagOp_selfAdjoint` via unitary conjugation (`conjEquiv` / `LinearPMap.conjEquiv`) yields `IsSelfAdjoint T_m` with exact domain `H2AsTorus m q`.
   - Because $L^p(\mathbb{T}^3) \hookrightarrow L^2(\mathbb{T}^3)$ for **all** `2 ≤ p < 3` (including `p = 2`), `multiplier_H74_bound` shows $V_v^\lambda$ is $T_m$-relatively bounded with relative bound $0 < 1$ and symmetric; `TauCeti`'s `IsSelfAdjoint.add_of_isRelativelyBounded` (`TauCeti/Analysis/InnerProductSpace/LinearPMap/KatoRellich.lean:118`) immediately proves:
     `periodicHamiltonian_isSelfAdjoint : IsSelfAdjoint (periodicHamiltonian m q hp2 hp3 v w lam hlam)` with exact domain `H2AsTorus m q` and locally uniform graph-norm equivalence $\frac{1}{2}\|T_m u\|_2 - C(1 + \|v\|_p)^8\|u\|_2 \le \|H_v^\lambda u\|_2 \le \frac{3}{2}\|T_m u\|_2 + C(1 + \|v\|_p)^8\|u\|_2$ (and identically for `periodicScalarTwoBodyHamiltonian` on `H2ScalarTorus2`).
3. **Real Compact-Resolvent Spectral Decomposition & Infinite-Multiplicity `NonnegSelfAdjointWithSqrt` Bridge**:
   - Because $v$ and $w$ are real-valued, the shifted quadratic form $B(u, \phi) := q_{v,w,\lambda}(u, \phi) + \gamma \langle u, \phi \rangle$ restricts to a **real** symmetric coercive continuous bilinear form on `H1AsTorusReal m q`, with compact dense embedding `J : H1AsTorusReal m q →L[ℝ] L2AsTorusReal m q` (`isCompactOperator_H1As_to_L2As`).
   - Apply `TauCeti`'s `IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner` and `IsCoercive.finite_setOf_le_of_orthonormal` (`TauCeti/Analysis/InnerProductSpace/Variational/Spectrum.lean:598,640`) to obtain a **real orthonormal eigenbasis** `{Ψ_a}` with eigenvalues `E_a → +∞`, and complexify (`L2AsTorusReal ⊗_ℝ ℂ ≃ₗᵢ[ℂ] L2AsTorus`) to build `periodicSpectralDecomp : PeriodicSpectralDecomp m q (periodicHamiltonian m q hp2 hp3 v w lam hlam)`.
   - **Single-Copy Compact-Resolvent Square-Root Constructor**:
     - Prove unitary conjugation `NonnegSelfAdjointWithSqrt.conjEquiv (e : H₁ ≃ₗᵢ[ℂ] H₂) (A : NonnegSelfAdjointWithSqrt H₁) : NonnegSelfAdjointWithSqrt H₂`.
     - Prove `NonnegSelfAdjointWithSqrt.ofCompactResolvent`: given a **single** nonnegative self-adjoint operator $A_0 \ge 0$ with compact resolvent (complex Hilbert eigenbasis `{Φ_j}_{j ∈ J}` with $\mu_j \ge 0$), conjugating Milestone 1's `NonnegSelfAdjointWithSqrt.ofDiagonal μ hμ` (`FiberOperatorSquare8A9.lean:879`) by `b.repr` constructs a genuine `NonnegSelfAdjointWithSqrt H` whose `.op` equals $A_0$.
   - **Infinite-Multiplicity Replicated Fiber Operator `fiberOp_of_nonneg`** (critical for finite temperature $\beta < \infty$ where $\mathcal{A}_+$ is infinite!):
     - *Never* apply `ofCompactResolvent` to the replicated operator across $\mathcal{A}_+ \times \mathrm{Fin}\,q$ (whose eigenvalues have infinite multiplicity when $\beta < \infty$).
     - Instead, given ANY countable index type `I` (`[DecidableEq I]`, e.g., `I := 𝒜_+ × Fin q`), a particle count `m : ℕ`, a shift `s : ℝ`, and an explicit lower-bound proof `hs : ∀ x : (periodicHamiltonian m q ...).domain, -s * ‖(x : L2AsTorus m q)‖^2 ≤ (⟪(x : L2AsTorus m q), H x⟫_ℂ).re` (decoupling `PeriodicManyBody.lean` from `one_body_spectral_floor_8A4`!):
       1. Extract the single-copy complex Hilbert eigenbasis $\{(\Phi_j, \mu_j)\}_{j \in J}$ of $A_0 := H_{v,\lambda}^{(m)} + s \ge 0$ on `L2AsTorus m q` (with $\mu_j = E_j^{(m)} + s \ge 0$; for $m = 0$, $J := \mathrm{Unit}$, $\mu_* = s \ge 0$ from `hs`, and $A_0 = s \cdot I$ on `L2AsTorus 0 q ≃ₗᵢ[ℂ] ℂ`, matching $s = 0$ in Theorem 8A!).
       2. Instantiate Milestone 1's `NonnegSelfAdjointWithSqrt.ofDiagonal` (`FiberOperatorSquare8A9.lean:879`, which allows arbitrary/infinite multiplicity!) on the product index `ι := I × J` with eigenvalues `fun (_, j) => μ_j ≥ 0` on `Diagonal.Hd (I × J) = lp (fun _ : I × J => ℂ) 2`.
       3. Transport back via the unitary equivalence
          `fiberDiagonalEquiv : lp (fun _ : I => L2AsTorus m q) 2 ≃ₗᵢ[ℂ] lp (fun _ : I × J => ℂ) 2`
          (coordinatewise `b.repr` followed by `lp` uncurrying) using `NonnegSelfAdjointWithSqrt.conjEquiv`, producing `fiberOp_of_nonneg : NonnegSelfAdjointWithSqrt (lp (fun _ : I => L2AsTorus m q) 2)`.
       4. Prove the exact **domain-equality & componentwise-action lemma** `fiberOp_of_nonneg_mem_domain_iff`:
          ```lean
          theorem fiberOp_of_nonneg_mem_domain_iff
              (x : lp (fun _ : I => L2AsTorus m q) 2) :
              (x ∈ (fiberOp_of_nonneg ...).op.domain ↔
                ∃ h : ∀ α : I, x α ∈ A₀.domain,
                  Summable (fun α : I => ‖A₀ ⟨x α, h α⟩‖ ^ 2)) ∧
              (∀ (hx : x ∈ (fiberOp_of_nonneg ...).op.domain) (α : I),
                ∃ hα : x α ∈ A₀.domain,
                  ((fiberOp_of_nonneg ...).op ⟨x, hx⟩) α = A₀ ⟨x α, hα⟩)
          ```
          (plus the analogous componentwise lemma for `.sqrtOp`).
4. **Polynomial Weyl Counting & $H^2$ Eigenfunction Bounds (Eq. (8A.5), valid for `2 ≤ p < 3`)**:
   - From $H_v^\lambda \ge \frac{1}{2} T_N - C(1 + R)^8$ ($R = \|v\|_{L^p_0}$) and min-max comparison against the explicit free Laplacian eigenvalues $\frac{1}{2}|K|^2$ ($K \in \mathbb{Z}^{3N}$, with lattice-point ball bound $\#\{K \in \mathbb{Z}^{3N} : |K|^2 \le M\} \le (2\sqrt{M} + 1)^{3N}$):
     ```lean
     theorem weyl_counting_8A5 ... :
         Nat.card {a : spec.index | spec.eigval a ≤ t} ≤ C * (1 + R + max t 0) ^ d
     theorem eigvec_H2_bound_8A5 ... (a : spec.index) :
         ‖spec.eigvec a‖_{H^2} ≤ C * (1 + R + |spec.eigval a|) ^ d
     ```
     with explicit fixed exponent $d$ depending only on $N$ (specifically $d = \max(8, 12 N)$).
5. **All-$N$ Distributional Density Identity Eq. (1.1) (valid for `2 ≤ p < 3`, including `p = 2` and `N = 1`)**:
   - For any $N = n + 1 \ge 1$, $\Psi \in \mathcal{H}^2_N$, and $E \in \mathbb{R}$ solving $H_v^\lambda \Psi = E\Psi$, testing $-\frac{1}{2}\Delta \rho_\Psi$ against any smooth periodic $\varphi \in C^\infty(\mathbb{T}^3; \mathbb{R})$ (`ContDiff ℝ ∞`), integrating by parts in $x_1$, substituting $-\frac{1}{2}\Delta_{x_1}\Psi = (E - v(x_1))\Psi - \dots$, and integrating by parts in $x_j$ ($j \ge 2$) proves the exact $L^p(\mathbb{T}^3)$ identity:
     ```lean
     theorem distributional_density_identity_1_1 ... :
         negHalfLaplacianWeak (periodicDensity Ψ) =
           2 * (E - v) * periodicDensity Ψ
           - N * ∑ j, ∫_Y ‖∇_{x_j} Ψ(·, Y)‖^2
           - 2 * ∫_y v(y) * periodicPairDensity Ψ(·, y)
           - 2 * lam * ∫_y w(· - y) * periodicPairDensity Ψ(·, y)
           - 2 * lam * N * ∑_{2 ≤ i < j} ∫_Y w(x_i - x_j) * ‖Ψ(·, Y)‖^2
     ```
     (where the last three terms vanish identically for $N = 1$ since `periodicPairDensity` is `0` for $N \le 1$ and the pair sum is empty!), together with its $L^p(\mathbb{T}^3)$ multilinear continuity bound (Terms 1–5 of the density identity, valid for all `2 ≤ p < 3`) and its extension to any trace-class ensemble $\Gamma = \sum_a s_a |\Psi_a\rangle\langle\Psi_a|$ with $\sum_a s_a (1 + |E_a| + \|\Psi_a\|_{H^2}^2) < \infty$ (yielding `canonicalGibbsDensityW2p` immediately via `negHalfLaplacianCLE.symm`).
6. **Norm-Resolvent Convergence Under Weak $L^p_0$ Convergence (`2 ≤ p < 3`)**:
   - `norm_resolvent_tendsto_of_weak_Lp0`: if $v_k \rightharpoonup v$ weakly in $L^p_0(\mathbb{T}^3)$ ($p \in [2, 3)$), then because $H^1(\mathbb{T}^3) \Subset L^{2p'}(\mathbb{T}^3)$ (`isCompactOperator_H1Torus3_to_Lp`, since $2p' \le 4 < 6$), multiplication by $v_k - v$ converges to $0$ in operator norm $\mathcal{B}(\mathcal{H}^1_N, \mathcal{H}^{-1}_N)$, hence $(H_{v_k}^\lambda + \gamma)^{-1} \to (H_v^\lambda + \gamma)^{-1}$ in $\mathcal{B}(\mathcal{H}_N, \mathcal{H}_N)$ (and spectral projections $\mathbf{1}_{(-\infty, \Lambda]}(H_{v_k}^\lambda) \to \mathbf{1}_{(-\infty, \Lambda]}(H_v^\lambda)$ in operator norm for any $\Lambda \notin \sigma(H_v^\lambda)$).

---

### 3.4 `FormalChemPDE/Periodic/PeriodicGibbs.lean`

**Purpose**: Formalize the `EReal`-valued Gibbs intrinsic free-energy functional $F_\beta[\sigma]$ (proper, bounded below, `= ⊤` outside representable densities) and Lieb functional $F_{\mathrm{Lieb}}^\lambda[\sigma]$ (proper, convex, bounded below, weakly lower semicontinuous on physical-measure `Lp ℝ 2 lebesgueTorus3`), construct the explicit Slater trial determinant $\phi_\ell$ with arbitrary strictly positive density $\sigma$, prove the relative-entropy kinetic lower bound, variational subdifferential bounds $-v \in \partial F_\beta[\rho]$, the spectator-subspace $P$ uniform 1-body spectral floor $h_v \ge -C_h$ (Eq. (8A.4), purely from `SobolevTorus3.lean`'s `periodicForm` and `periodicGroundEnergy`), and the abstract logarithmic thermal spectral tail (Eq. (8A.6)) over `SpectralBundle`. **Zero imports from `PeriodicManyBody.lean`**, keeping the two Stage 2 modules decoupled.

**Key Definitions & Types**:
```lean
namespace FormalChemPDE.Periodic

/-- Abstract density-matrix / ensemble state on `H1AsTorus (n+1) q` represented by
    weights `s : ι → ℝ` (`s a ≥ 0`, `∑' a, s a = 1`) and orthonormal `Ψ : ι → H1AsTorus (n+1) q`. -/
structure PeriodicEnsemble (n q : ℕ) where
  index : Type
  [countable : Countable index]
  weight : index → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  weight_tsum : ∑' a, weight a = 1
  state : index → H1AsTorus (n + 1) q
  orthonormal : Orthonormal ℂ (fun a => (state a).toL2As)
  kinetic_summable : Summable (fun a => weight a * kineticEnergy (state a))

/-- Von Neumann entropy `S(Γ) = -∑' a, s_a log s_a` (with `0 log 0 = 0`). -/
noncomputable def vonNeumannEntropy (Γ : PeriodicEnsemble n q) : ℝ :=
  ∑' a, Real.negMulLog (Γ.weight a)

/-- `EReal`-valued Gibbs intrinsic free energy `F_β[σ]` on physical-measure `Lp ℝ 2 lebesgueTorus3`
    (`invTemp : ℝ≥0`, where `invTemp = 0` is zero temperature `β = ∞`, `F_∞ = F_Lieb^λ`,
    and `invTemp = β⁻¹ > 0` is finite temperature `β > 0`).
    Using codomain `EReal` ensures `sInf ∅ = ⊤` on non-representable densities (e.g. `σ = 0` for `N ≥ 1`),
    preventing `Real.sInf_empty = 0` corruption in Moreau–Yosida minimization. -/
noncomputable def gibbsFreeEnergy (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ) (invTemp : ℝ≥0)
    (σ : Lp ℝ 2 lebesgueTorus3) : EReal :=
  sInf { E : EReal | ∃ Γ : PeriodicEnsemble n q,
    ensembleDensity Γ =ᵐ[lebesgueTorus3] (σ : Torus3 → ℝ) ∧
    E = ((ensembleKinetic Γ + lam * ensembleInteraction w Γ
          - (invTemp : ℝ) * vonNeumannEntropy Γ : ℝ) : EReal) }

/-- Zero-temperature Lieb functional `F_Lieb^λ := F_∞` (`invTemp = 0`). -/
noncomputable abbrev liebFunctional (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ)
    (σ : Lp ℝ 2 lebesgueTorus3) : EReal :=
  gibbsFreeEnergy n q w lam 0 σ

/-- `L²(𝕋³, lebesgueTorus3)` subdifferential membership `g ∈ ∂F_β[ρ]` in `EReal`. -/
def InGibbsSubdiff (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ) (invTemp : ℝ≥0)
    (ρ g : Lp ℝ 2 lebesgueTorus3) : Prop :=
  gibbsFreeEnergy n q w lam invTemp ρ ≠ ⊤ ∧
  ∀ σ : Lp ℝ 2 lebesgueTorus3,
    gibbsFreeEnergy n q w lam invTemp ρ + (⟪g, σ - ρ⟫_ℝ : EReal) ≤
      gibbsFreeEnergy n q w lam invTemp σ

abbrev InLiebSubdiff (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ)
    (ρ g : Lp ℝ 2 lebesgueTorus3) : Prop :=
  InGibbsSubdiff n q w lam 0 ρ g

/-- Abstract spectral bundle decoupling `PeriodicGibbs.lean` from `PeriodicManyBody.lean`:
    nonempty orthonormal `H²` eigenstates with finite sublevel sets (`Set.Finite`, since Mathlib's
    `Nat.card` returns `0` on infinite sets!) and Eq. (8A.5) polynomial Weyl counting & `H²` bounds
    with explicit uniform parameters `(C_w, d_w)`. -/
structure SpectralBundle (n q : ℕ) (R C_w : ℝ) (d_w : ℕ) where
  index : Type
  [nonempty : Nonempty index]
  [decEq : DecidableEq index]
  [countable : Countable index]
  eigval : index → ℝ
  eigvec : index → H2AsTorus (n + 1) q
  orthonormal : Orthonormal ℂ (fun a => (eigvec a).toL2As)
  bddBelow : BddBelow (Set.range eigval)
  finite_below : ∀ t : ℝ, {a : index | eigval a ≤ t}.Finite
  weyl_counting : ∀ t : ℝ,
    (Nat.card {a : index | eigval a ≤ t} : ℝ) ≤ C_w * (1 + R + max t 0) ^ d_w
  eigvec_H2_bound : ∀ a : index,
    ‖eigvec a‖ ≤ C_w * (1 + R + |eigval a|) ^ d_w
```
*(Design note: parameterizing temperature by `invTemp : ℝ≥0` = $\beta^{-1} \in [0, \beta_0^{-1}]$ unifies $\beta = \infty$ (`invTemp = 0`) and $\beta \ge \beta_0$ (`0 < invTemp ≤ β₀⁻¹`) into a **single** definition and theorem statement with zero case-duplication!)*

**Main Exported Theorems & Proof Strategy**:
1. **Explicit Slater Trial Determinant with Exact Density $\sigma$**:
   - Given any strictly positive $\sigma \in H^1(\mathbb{T}^3; \mathbb{R}) \cap L^\infty(\mathbb{T}^3; \mathbb{R})$ with $\int_{\mathbb{T}^3} \sigma\,dx = N$ and $\inf \sigma \ge c > 0$:
   - Define the cumulative phase function $\theta_\sigma(x_1) := \frac{2\pi}{N}\int_0^{x_1}\!\int_{\mathbb{T}^2} \sigma(t, y_2, y_3)\,dy_2\,dy_3\,dt$ (well-defined modulo $2\pi$ because $\int_0^{2\pi}\!\int_{\mathbb{T}^2} \sigma = N$!) and orbitals
     $$\phi_\ell(x) := \sqrt{\frac{\sigma(x)}{N}}\,e^{i \ell \theta_\sigma(x_1)} \qquad (0 \le \ell < N).$$
   - Prove `slaterTrial_orthonormal` (by Fubini in $(y_2, y_3)$ and the exact 1D change of variables $u = \theta_\sigma(x_1)$ with $du = \frac{2\pi}{N}(\int_{\mathbb{T}^2}\sigma)\,dx_1$!), `slaterTrial_density_eq` ($\sum_{\ell=0}^{N-1} |\phi_\ell(x)|^2 = \sigma(x)$), and explicit antisymmetric determinant `slaterTrialState σ : H1AsTorus (n + 1) q` (spin-polarized in spin component `0` for $q \in \{1, 2\}$) satisfying:
     - `slaterTrial_kinetic_le`: $\text{kinetic}(\Phi_\sigma) \le d(\sigma) := \frac{\|\nabla\sigma\|_2^2}{8\min\sigma} + \frac{1}{2}\sum_{\ell=0}^{N-1} \ell^2 (V \|\sigma\|_\infty / N)^2$;
     - `slaterTrial_interaction_le`: for shifted $w_+ \ge 0$ satisfying `HasPeriodicHardyBound w`, $\lambda \text{interaction}_{w_+}(\Phi_\sigma) \le K\sqrt{1 + 2d(\sigma)}$ ($K := \binom{N}{2}\lambda a_w$).
2. **Relative-Entropy Kinetic Lower Bound & `EReal` Convex-Analysis Properties of $F_\beta$ / $F_{\mathrm{Lieb}}^\lambda$**:
   - Using $\log \operatorname{Tr}(e^{-\beta_0 T_N / 2}) < \infty$ (from the explicit free plane-wave sum $\sum_{K \in \mathbb{Z}^{3N}} e^{-\beta_0 |K|^2 / 4} < \infty$) and Jensen / Gibbs inequality $p \log(p/q) \ge p - q$ on the eigenbasis of $T_N$:
     ```lean
     theorem entropy_le_kinetic_add_const (n q : ℕ) {β₀ : ℝ} (hβ0 : 0 < β₀)
         (Γ : PeriodicEnsemble n q) :
         vonNeumannEntropy Γ ≤ (β₀ / 2) * ensembleKinetic Γ + freePartitionLog n q (β₀ / 2)
     ```
     Corollary: for all `invTemp ≤ β₀⁻¹` and $w_+ \ge 0$, $\operatorname{Tr}(T_N + \lambda W_N)\Gamma - \beta^{-1} S(\Gamma) \ge \frac{1}{2}\operatorname{Tr}(T_N \Gamma) - C_0$.
   - **`EReal` Structural Properties of `liebFunctional` (feeding Moreau–Yosida existence/uniqueness in 8B(4))**:
     - `gibbsFreeEnergy_eq_top_of_not_representable`: whenever no `PeriodicEnsemble n q` realizes `σ`, `gibbsFreeEnergy n q w lam invTemp σ = ⊤`.
     - `liebFunctional_proper`: for every $\rho \in \mathrm{DensityConeWPlus}\ p\ hp2\ hp3\ (n + 1)$, the Slater trial determinant certifies `liebFunctional n q w.pot lam (toL2Lp ρ.toLp) < ⊤`, and `liebFunctional_bddBelow`: $\exists c_0 \in \mathbb{R}, \forall \sigma : \mathrm{Lp}\ \mathbb{R}\ 2\ \mathrm{lebesgueTorus3}, (c_0 : \mathrm{EReal}) \le \mathrm{liebFunctional}\ n\ q\ w.\mathrm{pot}\ \mathrm{lam}\ \sigma$ (hence `≠ ⊥` everywhere!).
     - `liebFunctional_convex`: for all $t \in [0, 1]$ and $\sigma_1, \sigma_2 \in L^2(\mathbb{T}^3)$, $F_{\mathrm{Lieb}}^\lambda[t\sigma_1 + (1 - t)\sigma_2] \le t F_{\mathrm{Lieb}}^\lambda[\sigma_1] + (1 - t) F_{\mathrm{Lieb}}^\lambda[\sigma_2]$ (by convex combination of trace-class ensembles + spectral diagonalization of the combined density operator).
     - `liebFunctional_weakly_lsc`: if $\sigma_k \rightharpoonup \sigma$ weakly in `Lp ℝ 2 lebesgueTorus3` and $\liminf_k F_{\mathrm{Lieb}}^\lambda[\sigma_k] \le \alpha < \top$, the uniform kinetic bound + compact embedding `isCompactOperator_H1As_to_L2As` + trace-class weak-* compactness extract a limit `PeriodicEnsemble n q` with density $\sigma$, proving $F_{\mathrm{Lieb}}^\lambda[\sigma] \le \liminf_k F_{\mathrm{Lieb}}^\lambda[\sigma_k]$.
3. **Variational Subdifferential Bounds ($-v \in \partial F_\beta[\rho]$)**:
   - For any state $\Gamma$ minimizing $\operatorname{Tr}(H_v^\lambda \Gamma') - \beta^{-1} S(\Gamma')$ (equivalently `InGibbsSubdiff n q w.pot lam invTemp (toL2Lp ρ.toLp) (-toL2Lp v)` with density $\rho \in \mathcal{W}_+$, $\|\rho\|_{W^{2,p}} \le M$, $\min \rho \ge c > 0$):
     - Testing $\sigma = \rho$ gives `gibbs_kinetic_entropy_interaction_bounds`: $\operatorname{Tr}(T_N \Gamma) \le C_1$, $S(\Gamma) \le C_1$, $\operatorname{Tr}(W_N \Gamma) \le C_1$.
     - Testing $\sigma = \bar{\rho}$ and $\sigma = (1 + \theta)\rho - \theta\bar{\rho}$ ($\theta = c / (2\bar{\rho})$) gives `gibbs_potential_pairing_bound`: $|\int v \rho\,dx| \le C_2$, hence `gibbs_ground_energy_bound`: $|E_0(v, w, \lambda)| \le C_3$ (stated directly for `periodicGroundEnergy`).
     - Testing $\sigma = \rho \pm \tau f$ for any bounded zero-mean $f \in H^1 \cap L^\infty$ ($\tau\|f\|_\infty \le c/2$) gives $|\int v f\,dx| \le C_f$.
4. **Spectator-Subspace $P$ Uniform 1-Body Spectral Floor (Eq. (8A.4), pure `periodicForm` / `periodicGroundEnergy` proof)**:
   - Define the $N$-dimensional plane-wave subspace $P := \operatorname{span}\{V^{-1/2} e^{i\ell x_1} : 0 \le \ell < N\} \subset H^1(\mathbb{T}^3)$.
   - For ANY unit orbital $\phi_1 \in H^1(\mathbb{T}^3)$, linear algebra (`Module.finrank`) guarantees $\dim(P \cap \phi_1^\perp) \ge N - 1$, yielding $N - 1$ orthonormal spectator orbitals $\xi_1, \dots, \xi_{N-1} \in P \cap \phi_1^\perp$ (empty when $N = 1$).
   - Every unit $\xi \in P$ satisfies $\|\xi\|_\infty \le \sqrt{N/V}$ and $\|\nabla\xi\|_2 \le N - 1$ (exact Cauchy–Schwarz on $N$ coefficients).
   - Setting $\tau := c V / (2(N + 1))$, $\eta_\xi := \rho - \tau(|\xi|^2 - 1/V)$ satisfies $\min \eta_\xi \ge c/2$, $\int \eta_\xi = N$, and uniform $H^1 \cap L^\infty$ bounds; testing `InGibbsSubdiff` ($-v \in \partial F_\beta[\rho]$) yields $\int v|\xi|^2\,dx \le (B_P + C_0)/\tau$ uniformly for all unit $\xi \in P$.
   - Forming the $N$-electron trial Slater determinant $\phi_1 \wedge \xi_1 \wedge \dots \wedge \xi_{N-1}$ (every pair contains at least one $\xi_m \in P$, so direct pair integral $\le (N/V)\|w_+\|_1$ and exchange integral bounded by direct via $2|ab| \le |a|^2 + |b|^2$) and applying the variational definition `periodicGroundEnergy ≤ (periodicForm v w lam Φ_trial Φ_trial).re` proves (with `C_h` quantified **OUTSIDE** `∀ v invTemp ρ`, depending ONLY on `(n, q, p, lam, w, β₀, M, c)`!):
     ```lean
     theorem one_body_spectral_floor_8A4
         (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
         (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ}
         (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) (hM : 0 < M) (hc : 0 < c) :
         ∃ C_h : ℝ, 0 ≤ C_h ∧
           ∀ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
             (invTemp : ℝ≥0) (hT : (invTemp : ℝ) ≤ β₀⁻¹)
             (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
             (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1))
             (hρM : ‖ρ‖ ≤ M) (hρc : c ≤ sInf (Set.range (ρ.contRep hp2)))
             (hsub : InGibbsSubdiff n q w.pot lam invTemp (toL2Lp ρ.toLp) (-toL2Lp v.val))
             (φ : PeriodicH1 ℂ),
             -C_h * ‖φ.toL2‖ ^ 2 ≤
               (1 / 2 : ℝ) * (∑ i : Fin 3, ‖φ.d1 i‖ ^ 2) +
                 ∫ x, (v.val : Torus3 → ℝ) x * ‖(φ.toL2 : Torus3 → ℂ) x‖ ^ 2 ∂lebesgueTorus3
     ```
5. **Abstract Logarithmic Thermal Spectral Tail (Eq. (8A.6))**:
   - Given ANY `B : SpectralBundle n q R C_w d_w` (uniform Weyl constants `C_w > 0, d_w : ℕ`) with **both** a lower spectral bound `∀ a, -C₃ ≤ B.eigval a` AND a ground-state upper bound `∃ a₀ : B.index, B.eigval a₀ ≤ C₃` (which certifies the partition-function lower bound $Z_\beta \ge e^{-\beta B.\mathrm{eigval}(a_0)} \ge e^{-\beta C_3}$ and therefore $s_a = e^{-\beta E_a}/Z_\beta \le e^{-\beta(E_a - C_3)} \le e^{-\beta_0(E_a - C_3)}$ for all $E_a > L \ge C_3 + 1$ and $\beta \ge \beta_0$!), splitting $\{E_a > L\}$ into finite unit intervals $[k, k+1)$ (using `B.finite_below`) and summing geometric-polynomial decay $k^{2 d_w + 2} e^{-\beta_0 k}$ proves:
     ```lean
     theorem thermal_spectral_tail_8A6 (n q : ℕ) {C_w β₀ C₃ : ℝ} (d_w : ℕ)
         (hCw : 0 < C_w) (hβ0 : 0 < β₀) (hC3 : 0 ≤ C₃) :
         ∃ (C : ℝ) (d' : ℕ), 0 < C ∧
           ∀ {R β L : ℝ} (_hR : 0 ≤ R) (hβ : β₀ ≤ β) (hL : C₃ + 1 ≤ L)
             (B : SpectralBundle n q R C_w d_w)
             (_hE0_ge : ∀ a, -C₃ ≤ B.eigval a)
             (_hE0_le : ∃ a₀ : B.index, B.eigval a₀ ≤ C₃)
             (x : Torus3),
             ∑' a : {a : B.index // L < B.eigval a},
               gibbsWeightOfBundle B β (lt_of_lt_of_le hβ0 hβ) a.1 *
                 (1 + (B.eigval a.1) ^ 2) * ‖sliceH2 (B.eigvec a.1) x‖ ^ 2 ≤
               C * (1 + R) ^ d' * Real.exp (-β₀ * L / 2)
     ```
     and corollary `exists_log_cutoff_8A6`: choosing $L := C_1' + C_2' \log(2 + R)$ forces the tail $\le 1$ (at $\beta = \infty$, $L := C_3$ directly!). In Stage 3 (`Theorem8A.lean`), `SpectralBundle.ofDecomp` builds a `SpectralBundle n q ‖v‖ C_w d_w` directly from `PeriodicSpectralDecomp` + `weyl_counting_8A5` + `eigvec_H2_bound_8A5`.

---

### 3.5 `FormalChemPDE/Periodic/Theorem8A.lean`

**Purpose**: Assemble the unified global a priori bound Theorem 8A(1)–(2) by constructing the real-symmetrized active conditional state on `ActiveFiberH := lp (fun _ : 𝒜_+ × Fin q => L2AsTorus n q) 2`, instantiating the infinite-multiplicity $(N - 1)$-body fiber operator $A$ via `fiberOp_of_nonneg` (M1 `NonnegSelfAdjointWithSqrt.ofDiagonal` on `𝒜_+ × Fin q × J` + unitary transport), invoking Milestone 1's `fiber_operator_square_identity_8A9_physical` and `quarter_coeff_absorption_8A9`, proving `hasWeakPeriodicDeriv_sqrtA_apply` (`∂_i(A^{1/2} u) = sqrtA_d1 i`), carrying out the $\sqrt{Q + \delta^2} \to \sqrt{Q} \in H^1$ derivation, Eqs. (8A.7)–(8A.13), logarithmic absorption, and the full $H^2((\mathbb{T}^3)^N)$ bound at $\beta = \infty$.

**Exact Lean Architecture & Proof Steps**:
1. **Real-Symmetrization & Active Conditional State (Including Fixed-Particle Spin `Fin q`)**:
   - At $\beta < \infty$: use `canonicalGibbsState` (already real-valued eigenfunctions $\{\Psi_a\}$ from `periodicSpectralDecomp`) with $\mathcal{A}_+ := \text{spec.index}$ and $s_a = e^{-\beta E_a}/Z_{\beta, v} > 0$.
   - At $\beta = \infty$: for any (possibly complex) `Γ : PeriodicGroundStateEnsemble`, construct its real symmetrization $\widetilde{\Gamma} := \frac{1}{2}(\Gamma + \overline{\Gamma})$ on the finite-dimensional real ground-state eigenspace (`spec.finite_below E₀`), and diagonalize the finite-dimensional real symmetric positive-semidefinite operator $\widetilde{\Gamma}$ (using Mathlib's `Matrix.IsHermitian.eigenvectorBasis`!) to obtain real orthonormal ground states $\{\Psi_a\}_{a \in \mathcal{A}_+}$ with $t_a > 0$, preserving $\rho$, kinetic energy, interaction energy, and $\sum_a t_a \|\Psi_a\|_{H^2}^2 = \operatorname{Tr}((1 - \Delta_X)^2 \Gamma)$.
   - Define $r := \sqrt{\rho} \in W^{2,p}(\mathbb{T}^3)$ ($r \ge \sqrt{c} > 0$), $b := \nabla\rho/\rho = 2\nabla r / r \in L^q(\mathbb{T}^3)$ ($q = \frac{3p}{3-p} > 6$), and the active fiber Hilbert space explicitly carrying the fixed particle's spin `σ₁ : Fin q`:
     ```lean
     abbrev ActiveFiberH (𝒜_+ : Type*) (n q : ℕ) :=
       lp (fun _ : 𝒜_+ × Fin q => L2AsTorus n q) 2
     ```
     (with `L2AsTorus 0 q ≃ₗᵢ[ℂ] ℂ` for $n = 0$, i.e. $N = 1$, where fixing $x_1$ still leaves the $\mathbb{C}^q$ spin fiber `Fin q → ℂ`, e.g. $\mathbb{C}^2$ when $N = 1, q = 2$!).
   - Under `torusSplit 0` and `spinSpaceSplit 0 : SpinSpace (n + 1) q ≃ₗᵢ[ℂ] WithLp 2 (Fin q → SpinSpace n q)`, define the unit-sphere conditional state $u \in H^2(\mathbb{T}^3; \mathrm{ActiveFiberH}\,\mathcal{A}_+\,n\,q)$ with components indexed by `(a, σ₁) : 𝒜_+ × Fin q`:
     $$u_{a, \sigma_1}(x, Y) := \frac{\sqrt{(n + 1)\,s_a}\,\Psi_a(x, \sigma_1, Y)}{r(x)} \in L^2_{\mathrm{as}}((\mathbb{T}^3)^n; \mathrm{SpinSpace}\,n\,q).$$
     For **all** $N = n + 1 \ge 1$ and $q \in \{1, 2\}$, this satisfies the exact unit-norm identity
     $$\|u(x)\|_{\mathrm{ActiveFiberH}}^2 = \sum_{a \in \mathcal{A}_+} \sum_{\sigma_1 : \mathrm{Fin}\,q} \|u_{a, \sigma_1}(x, \cdot)\|_{L^2_{\mathrm{as}}((\mathbb{T}^3)^n)}^2 = \frac{\rho(x)}{r(x)^2} = 1$$
     and real-valuedness (so $\langle u(x), \partial_i u(x)\rangle_{\mathbb{C}} = 0$ identically, zero imaginary Berry-phase term!).
2. **Shifted Interaction $w_+ \ge 0$, Infinite-Multiplicity Fiber Operator & Exact Instantiation of Milestone 1 Eq. (8A.9)**:
   - Work throughout Theorem 8A with the shifted nonnegative pair interaction `w_+ := w.shifted = w.pot - w.lowerBound ≥ 0` a.e. For every particle count $m \ge 0$, the shifted Hamiltonian satisfies the exact constant-shift identity
     $$H_{v, \lambda, w_+}^{(m)} = H_{v, \lambda, w}^{(m)} - \lambda \binom{m}{2} w.\mathrm{lowerBound} \cdot I,$$
     which leaves all eigenstates $\{\Psi_a\}$, Gibbs weights $\{s_a\}$, and densities $\{\rho\}$ identically unchanged while shifting $E_a \mapsto \widetilde{E}_a := E_a - \lambda\binom{N}{2} w.\mathrm{lowerBound}$!
   - By Eq. (8A.4) (`one_body_spectral_floor_8A4`) and $w_+ \ge 0$, for $N = n + 1 \ge 2$ the shifted $(N - 1)$-body operator $H_{v,\lambda, w_+}^{(n)} \ge -n C_h$ (summing $n$ copies of $h_v \ge -C_h$ and dropping nonnegative $\lambda W_{n, w_+} \ge 0$), so setting $s := n C_h \ge 0$ (and $s = 0$ for $n = 0$) ensures $A_0 := H_{v,\lambda, w_+}^{(n)} + s \ge 0$ on `L2AsTorus n q` (with $A_0 = 0$ when $n = 0$).
   - Instantiate `A := fiberOp_of_nonneg (I := 𝒜_+ × Fin q) n q ... w_shifted s hs : NonnegSelfAdjointWithSqrt (ActiveFiberH 𝒜_+ n q)` (`PeriodicManyBody.lean`), which builds $A$ via Milestone 1's `NonnegSelfAdjointWithSqrt.ofDiagonal` (`FiberOperatorSquare8A9.lean:879`) on product index `ι := (𝒜_+ × Fin q) × J` (supporting infinite multiplicity across $\mathcal{A}_+$ when $\beta < \infty$!) + unitary transport, with componentwise action of $A_0$ on every `(a, σ₁)` slot certified by `fiberOp_of_nonneg_mem_domain_iff`.
   - Verify the qualitative domain hypotheses (`u : PeriodicH2 (ActiveFiberH 𝒜_+ n q)` via $\sum_a s_a \|\Psi_a\|_{H^2}^2 < \infty$ and $r^{-1} \in W^{2,p} \hookrightarrow H^2 \cap W^{1,6} \cap C^0$, and $Au \in L^2$ via commutativity of $r(x)^{-1}$ with $A$ and `fiberOp_of_nonneg_mem_domain_iff`).
   - **Invoke Milestone 1 directly**: `fiber_operator_square_identity_8A9_physical A u Au hAu` yields `sqrtA_d1 : Fin 3 → Lp (ActiveFiberH 𝒜_+ n q) 2 haarTorus3` and the exact identity (8A.9) (rescaled by `torusVol` to `lebesgueTorus3`).
   - **Weak Derivative of $A^{1/2} u$ (`hasWeakPeriodicDeriv_sqrtA_apply`)**:
     ```lean
     theorem hasWeakPeriodicDeriv_sqrtA_apply
         {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
         (A : NonnegSelfAdjointWithSqrt H) (u : PeriodicH2 H) (Au : Lp H 2 haarTorus3)
         (hAu : ∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ A.op.domain, A.op ⟨u.toL2 x, h⟩ = Au x)
         (sqrtA_d1 : Fin 3 → Lp H 2 haarTorus3)
         (hmode : ∀ i k, ∃ hd : fourierCoeff3 (u.d1 i) k ∈ A.sqrtOp.domain,
           fourierCoeff3 (sqrtA_d1 i) k = A.sqrtOp ⟨fourierCoeff3 (u.d1 i) k, hd⟩) :
         ∃ sqrtA_u : Lp H 2 haarTorus3,
           (∀ᵐ x ∂haarTorus3, ∃ hx : u.toL2 x ∈ A.sqrtOp.domain,
             A.sqrtOp ⟨u.toL2 x, hx⟩ = sqrtA_u x) ∧
           (∀ i : Fin 3, HasWeakPeriodicDeriv sqrtA_u (sqrtA_d1 i) i)
     ```
     *Proof*: Construct `sqrtA_u : Lp H 2 haarTorus3` via `(parsevalEquivTorus3 H).symm` of the $\ell^2$-summable Fourier coefficient sequence `k ↦ A.sqrtOp ⟨fourierCoeff3 u.toL2 k, A.dom_le (hm k)⟩` (where `hm k` comes from M1 `fourierCoeff3_closedOp_comm` at `FiberOperatorSquare8A9.lean:492`, and $\ell^2$-summability follows from $\|A^{1/2} \hat{u}_k\|^2 = \langle \hat{u}_k, A \hat{u}_k\rangle \le \frac{1}{2}(\|\hat{u}_k\|^2 + \|A\hat{u}_k\|^2)$). Apply M1 `ae_graph_of_fourierCoeff3_closedOp` (`FiberOperatorSquare8A9.lean:522`, using `A.sqrt_selfAdjoint.isClosed`) to prove `A.sqrtOp ⟨u.toL2 x, hx⟩ = sqrtA_u x` a.e. Then for every `i : Fin 3` and `k : Fin 3 → ℤ`, `fourierCoeff3 (sqrtA_d1 i) k = A.sqrtOp ⟨(I * k_i) • fourierCoeff3 u.toL2 k, _⟩ = (I * k_i) • fourierCoeff3 sqrtA_u k`, so M1 `fourierCoeff3_hasWeakPeriodicDeriv` (`FiberOperatorSquare8A9.lean:1321`) yields `HasWeakPeriodicDeriv sqrtA_u (sqrtA_d1 i) i`!
3. **Radial/Tangential Splitting (Eq. (8A.7)) & Uniform Bounds (Eq. (8A.8))**:
   - Define $D := \operatorname{diag}(\widetilde{E}_a + s)$ (acting as $\widetilde{E}_a + s$ on every `(a, σ₁)` component), $W(x) := \lambda \sum_{j=2}^N w_+(x - x_j) \ge 0$ (0 when $N = 1$), $\bar{D} := \langle u, Du\rangle$, $\bar{W} := \langle u, Wu\rangle \ge 0$, $F := \sum_{i=1}^3 \|\partial_i u\|^2$, $H_c := \|\mathrm{sqrtA\_u}\|^2$, and $Q := F + 2 H_c \ge 0$.
   - Derive Eq. (8A.7) (`v = Δr/(2r) + D̄ - W̄ - Q/2` and `(-Δ_x + 2A)u = Q u + b·∇_x u + 2(D - D̄)u - 2(W - W̄)u` with the last three terms pointwise orthogonal to $u$).
   - Derive Eq. (8A.8): $\|Q\|_{L^1} \le C$, $\int \|(W - \bar{W})u\|^2\,dx \le C$, and $\sup_{x \in \mathbb{T}^3} \|Du(x)\| \le C(1 + L)$ (feeding `SpectralBundle.ofDecomp` into `thermal_spectral_tail_8A6` to split $\widetilde{E}_a \le L$ vs $\widetilde{E}_a > L$).
4. **$\sqrt{Q + \delta^2} \in H^1 \to \sqrt{Q} \in H^1$ Passage & $\frac{1}{4}$-Absorption**:
   - Prove the periodic $H^1$ inner-product Leibniz rule ($f, g \in H^1(\mathbb{T}^3; H_{\mathrm{act}}) \implies \operatorname{Re}\langle f, g\rangle \in W^{1, 3/2}$ by finite Fourier truncation).
   - Apply to $\partial_i u \in H^1$ and `sqrtA_u` $\in H^1$ (whose weak derivative is `sqrtA_d1 j`, now established rigorously by `hasWeakPeriodicDeriv_sqrtA_apply`!) to obtain $Q \in W^{1, 3/2}$ and the radial/tangential Hessian decomposition $\partial_{ij} u = T_{ij} - G_{ij} u$ with $T_{ij} \perp u$, $G_{ij} = \langle \partial_i u, \partial_j u\rangle$, and 3D Gram inequality $\sum_{i,j} G_{ij}^2 \ge \frac{1}{3} F^2$.
   - For $\delta > 0$, $Q_\delta := \sqrt{Q + \delta^2} \in H^1(\mathbb{T}^3)$ satisfies $|\partial_j Q_\delta|^2 \le \frac{Q}{Q+\delta^2}(\sum_i \|T_{ij}\|^2 + 2\|\mathrm{sqrtA\_d1}_j\|^2)$ uniformly bounded in $L^1$ by Eq. (8A.9); passing $\delta_k = 1/k \downarrow 0$ via weak $H^1$-compactness gives $\sqrt{Q} \in H^1(\mathbb{T}^3)$ with $\|\nabla\sqrt{Q}\|_2^2 \le \sum_{i,j} \|T_{ij}\|_2^2 + 2\sum_i \|\mathrm{sqrtA\_d1}_i\|_2^2$.
   - Combine $\|Au\|^2 \ge H_c^2$ (Cauchy–Schwarz on $\|u\| = 1$) with Milestone 1's `quarter_coeff_absorption_8A9 F H_c` ($\frac{F^2}{3} + 4 H_c^2 \ge \frac{1}{4} Q^2$) to obtain $\|(-\Delta_x + 2A)u\|_2^2 \ge \|\nabla\sqrt{Q}\|_2^2 + \frac{1}{4}\|Q\|_2^2$, hence Eq. (8A.10).
   - Test Eq. (8A.4) ($h_v \ge -C_h$) with $\sqrt{Q} \in H^1(\mathbb{T}^3)$ using the first equation of (8A.7) (dropping $\int \bar{W} Q \ge 0$) to obtain Eq. (8A.11), substitute into Eq. (8A.10), absorb $\int (|\Delta r/r| + |b|^2) Q$ via `gagliardo_nirenberg_L2p'_H1_L1` ($2p' < 6$), and conclude Eq. (8A.12): $\|\sqrt{Q}\|_{H^1} \le C(1 + L)$ and $\|Q\|_{L^3} \le C(1 + L)^2$.
5. **$L^p$ Boost for $\bar{W}$, Logarithmic Absorption, and $H^2((\mathbb{T}^3)^N)$ Bound**:
   - Plug (8A.8) and (8A.12) back into (8A.7) & (8A.9) to get $\|u\|_{H^2_x L^2_Y} \le C(1 + L)^2$.
   - Apply Minkowski's integral inequality ($p > 1$) and $H^2(\mathbb{T}^3) \hookrightarrow L^\infty(\mathbb{T}^3)$ to prove Eq. (8A.13): $\|\bar{W}\|_{L^p} \le C'(1 + L)^4$.
   - Substitute (8A.12) and (8A.13) into (8A.7) to obtain $R = \|v\|_{L^p_0} \le C'' (1 + \log(2 + R))^4$; prove the elementary real-analysis lemma `exists_bound_of_le_mul_log_pow : ∀ C > 0, ∃ R_max > 0, ∀ R ≥ 0, R ≤ C * (1 + Real.log (2 + R)) ^ 4 → R ≤ R_max`, concluding Eq. (8A.2).
   - At $\beta = \infty$ ($L = C_3$ constant): bound $\|D_{x_1}^2 \Phi\|_2 \le C$ for $\Phi = r u / \sqrt{N}$, invoke particle permutation symmetry $\|\Delta_{x_j}\Phi\|_2 = \|\Delta_{x_1}\Phi\|_2 \le C$ for all $j$, and Parseval on $(\mathbb{T}^3)^N$ ($\|\Phi\|_{H^2((\mathbb{T}^3)^N)} = \|(1 - \Delta_X)\Phi\|_2 \le \|\Phi\|_2 + \sum_j \|\Delta_{x_j}\Phi\|_2$) to prove Eq. (8A.1).

**Main Exported Theorem Signatures**:
```lean
/-- Theorem 8A(1): Zero-temperature pure-state and ensemble global `L^p_0` and `H^2((𝕋³)^N)` bound. -/
theorem theorem_8A_zero_temp
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ Φ : ℝ → ℝ → ℝ,
      (∀ M c, 0 < M → 0 < c → 0 < Φ M c) ∧
      (∀ M₁ M₂ c₁ c₂, 0 < M₁ → M₁ ≤ M₂ → 0 < c₁ → c₁ ≤ c₂ → Φ M₁ c₁ ≤ Φ M₂ c₂) ∧
      ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ∀ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam)
        (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1))
        (hmatch : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ)),
        ‖v‖ + Real.sqrt (∑' a, Γ.weight a * ‖Γ.stateH2 a‖ ^ 2) ≤
          Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹

/-- Theorem 8A(2): Uniform finite-temperature canonical Gibbs global `L^p_0` bound for `β ≥ β₀`. -/
theorem theorem_8A_finite_temp
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) :
    ∃ Φ : ℝ → ℝ → ℝ,
      (∀ M c, 0 < M → 0 < c → 0 < Φ M c) ∧
      (∀ M₁ M₂ c₁ c₂, 0 < M₁ → M₁ ≤ M₂ → 0 < c₁ → c₁ ≤ c₂ → Φ M₁ c₁ ≤ Φ M₂ c₂) ∧
      ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β)
        (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1))
        (hmatch : canonicalGibbsDensity n q (by rcases hq with rfl | rfl <;> omega)
          (le_of_lt hp2) hp3 w lam hlam β (lt_of_lt_of_le hβ0 hβ) v
          =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ)),
        ‖v‖ ≤ Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹
```
*(Plus `∀ (N : ℕ) (hN : 1 ≤ N)` wrappers matching Milestone 1's `theorem_4E1_stability_N` convention.)*

---

### 3.6 `FormalChemPDE/Periodic/ThermalAnalyticity.lean`

**Purpose**: Establish real-analyticity of the centered canonical Gibbs density map `centeredGibbsDensityMap : Lp0Torus3 p → PeriodicW2p0 p` and its `+ N/V` translate `canonicalGibbsDensityMap : Lp0Torus3 p → PeriodicW2p p` ($\beta > 0$), the compact perturbation decomposition $(-\frac{1}{2}\Delta)(-D_\beta'(v)) = M_{2\rho_\Gamma} + K$, strict positivity $\min_{\mathbb{T}^3}\rho_{\Gamma_{\beta,v}} > 0$, Bogoliubov–Kubo–Mori (BKM) covariance injectivity for unbounded $L^p_0$ directions via bounded truncations $f_M \to f$, Fredholm index $0$ invertibility of $D_\beta'(v)$, the Banach real-analytic inverse function theorem helper, local real-analytic diffeomorphism onto `centeredDensityConeWPlus`, and global injectivity of $D_\beta$ (without requiring Theorem 8A or UCP).

**Key Definitions & Proof Architecture**:
```lean
namespace FormalChemPDE.Periodic

/-- Centered canonical Gibbs density map `D_β(v) - N/V` landing directly in the real Banach space
    `PeriodicW2p0 p` (mapping into the open convex subset `centeredDensityConeWPlus p hp2 hp3 (n+1)`). -/
noncomputable def centeredGibbsDensityMap (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :
    PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3) :=
  ⟨canonicalGibbsDensityW2p n q hq hp2 hp3 w lam hlam β hβ v -
      constW2p (((n + 1 : ℕ) : ℝ) / torusVol),
    ...⟩

/-- Mass-`N` canonical Gibbs density map `D_β(v) = centeredGibbsDensityMap v + N/V ∈ DensityConeWPlus`. -/
noncomputable def canonicalGibbsDensityMap (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :
    PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3) :=
  (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).val +
    constW2p (((n + 1 : ℕ) : ℝ) / torusVol)
```

1. **Banach Real-Analytic Inverse Function Theorem Helper** (bridging Mathlib's `OpenPartialHomeomorph.hasFPowerSeriesAt_symm` and `HasFPowerSeriesAt.hasStrictFDerivAt`):
   ```lean
   theorem analyticAt_localInverse_banach
       {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
       [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
       {f : E → F} {a : E} (hf : AnalyticAt ℝ f a) (e : E ≃L[ℝ] F)
       (hderiv : fderiv ℝ f a = e.toContinuousLinearMap) :
       let hfd : HasStrictFDerivAt f e.toContinuousLinearMap a := hderiv ▸ hf.hasStrictFDerivAt
       AnalyticAt ℝ (hfd.localInverse f e a) (f a)

   theorem analyticOnNhd_globalInverse_banach
       {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
       [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
       {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
       {f : E → F} {g : F → E} (hf : AnalyticOnNhd ℝ f U)
       (hinv : ∀ a ∈ U, ∃ e : E ≃L[ℝ] F, fderiv ℝ f a = e.toContinuousLinearMap)
       (hleft : ∀ x ∈ U, g (f x) = x) (hright : ∀ y ∈ V, f (g y) = y)
       (hmaps : Set.MapsTo g V U) :
       AnalyticOnNhd ℝ g V
   ```
2. **Sectorial Neumann-Series `HasFPowerSeriesOnBall` for $e^{-t H_v^\lambda}$ and $H_v^\lambda e^{-t H_v^\lambda}$**:
   - Fix $v_0 \in L^p_0(\mathbb{T}^3)$ and $t > 0$. Pick a piecewise-linear Hankel/sectorial contour $\Gamma_{\mathrm{sect}}$ in $\mathbb{C}$ consisting of the vertical segment $\{\operatorname{Re} z = E_0 - 1, |\operatorname{Im} z| \le 1\}$ joined to two rays $z = (E_0 - 1 \pm i) + r e^{\pm i\pi/4}$ ($r \ge 0$) opening into $\operatorname{Re}(z) \to +\infty$.
   - **Resolvent estimates on $\Gamma_{\mathrm{sect}}$**: *Do NOT apply `norm_resolvent_le_of_spectrum_gap` to complex contour rays.* Instead use `IsSelfAdjoint.norm_resolvent_le` (`TauCeti/Analysis/InnerProductSpace/LinearPMap/Resolvent.lean:83`) together with the direct eigenbasis resolvent estimate $\|R_0(z)\|_{L^2 \to L^2} = \sup_a |E_a - z|^{-1}$:
     - On the two far rays: $\|R_0(z)\|_{L^2 \to L^2} \le 1 / |\operatorname{Im} z|$ (and $\le C_1 / (1 + |z|)$ since $|E_a - z| \ge c_0 (1 + |z| + (E_a - E_0 + 1))$ on $\Gamma_{\mathrm{sect}}$);
     - On the vertical segment $\operatorname{Re} z = E_0 - 1$: $\|R_0(z)\|_{L^2 \to L^2} \le 1 / (E_0 - \operatorname{Re} z) = 1$;
     - Since $\|(H_0 - (E_0 - 1)) R_0(z)\|_{L^2 \to L^2} = \sup_a \frac{E_a - E_0 + 1}{|E_a - z|} \le C_2$ uniformly along all of $\Gamma_{\mathrm{sect}}$, graph-norm equivalence yields uniform $\|R_0(z)\|_{L^2 \to H^2} \le C'$ along $\Gamma_{\mathrm{sect}}$;
     - Applying the $H^{7/4}$ multiplier bound (`multiplier_H74_bound`) yields uniform $\|U_h R_0(z)\|_{L^2 \to L^2} \le C'' \|h\|_p$ along the **entire** sectorial Hankel contour $\Gamma_{\mathrm{sect}}$.
   - For $\|h\|_p < (2 C'')^{-1}$, the Neumann series $(H_{v_0 + h}^\lambda - z)^{-1} = \sum_{n=0}^\infty R_0(z)(-U_h R_0(z))^n$ converges uniformly in $\mathcal{B}(L^2, H^2)$ along $\Gamma_{\mathrm{sect}}$; Bochner contour integration against $\frac{1}{2\pi i} e^{-t z}\,dz$ (using exponential decay $|e^{-tz}| = e^{-t\operatorname{Re}(z)}$) constructs an explicit `FormalMultilinearSeries ℝ (Lp0Torus3 p ...) (L2AsTorus (n+1) q →L[ℂ] H2AsTorus (n+1) q)` satisfying `HasFPowerSeriesOnBall` for $v \mapsto e^{-t H_v^\lambda}$ and $v \mapsto H_v^\lambda e^{-t H_v^\lambda}$ (agreeing with the eigenbasis functional calculus $\sum_a e^{-t E_a} |\Psi_a\rangle\langle\Psi_a|$ by scalar Cauchy residue on each mode!).
3. **Promotion to the Finite-Energy $\mathfrak{S}_2(L^2, H^2)$ Banach Ideal Carrier**:
   - Write $B(v) := e^{-\beta H_v^\lambda / 2} = e^{-\tau H_v^\lambda} \circ (\iota \circ e^{-\tau H_v^\lambda})^m$ with $m := N = n + 1$ ($\tau := \frac{\beta}{2(m+1)}$, $\iota : H^2 \hookrightarrow L^2$).
   - **Never rely on `.toReal`-valued `hilbertSchmidtNorm` alone to prove $\mathfrak{S}_2$ membership** (since `ENNReal.toReal ⊤ = 0`). Instead, land every power-series coefficient directly in `TauCeti`'s **finite-energy Hilbert–Schmidt Banach ideal carrier** (`TauCeti/Analysis/OperatorIdeal/Family/HilbertSchmidt.lean:94`, where carrier membership explicitly certifies `hilbertSchmidtEnergy < ⊤`) using `hilbertSchmidt_comp_H2_pow_mem` (`SobolevTorus3.lean`).
   - Thus the $(m+1)$-fold Cauchy product of the $\mathcal{B}(L^2, H^2)$ power series converges in the complete Hilbert–Schmidt ideal Banach space $\mathfrak{S}_2(\mathcal{H}_N, \mathcal{H}^2_N)$, proving `AnalyticOnNhd ℝ B Set.univ` and `AnalyticOnNhd ℝ (fun v => H_v^λ ∘ B v) Set.univ` into the finite-energy $\mathfrak{S}_2(\mathcal{H}_N, \mathcal{H}^2_N)$ carrier, and `AnalyticOnNhd ℝ Z_β Set.univ` into $(0, \infty)$ ($Z_\beta(v) = \|B(v)\|_{\mathfrak{S}_2(L^2, L^2)}^2 > 0$).
   - Summing Eq. (1.1) over $\Gamma_{\beta, v} = Z_\beta(v)^{-1} B(v)^2$ expresses $(-\frac{1}{2}\Delta) D_\beta(v)$ as a continuous multilinear expression in $(v, B(v), H_v^\lambda B(v), Z_\beta(v)^{-1})$ landing in `Lp0Torus3 p`; composing with `(negHalfLaplacianCLE hp1 hp_top).symm` proves:
     `centeredGibbsDensityMap_analytic : AnalyticOnNhd ℝ (centeredGibbsDensityMap n q hp2 hp3 w lam hlam β hβ) Set.univ`
     and (translating by `+ constW2p (N/V)`)
     `canonicalGibbsDensityMap_analytic : AnalyticOnNhd ℝ (canonicalGibbsDensityMap n q hp2 hp3 w lam hlam β hβ) Set.univ`.
4. **Compact Perturbation Decomposition $(-\frac{1}{2}\Delta)(-D_\beta'(v)) = M_{2\rho_\Gamma} + K$**:
   - Differentiating the Eq. (1.1) representation in direction $-f \in L^p_0(\mathbb{T}^3)$ produces $M_{2\rho_\Gamma} f + K f$.
   - Split $B(v) = B_R + (B(v) - B_R)$ where $B_R$ is the finite-rank truncation onto the first $R$ eigenstates of $H_v^\lambda$, with $\|B(v) - B_R\|_{\mathfrak{S}_2(L^2, H^2)} \to 0$ and $\|H_v^\lambda(B(v) - B_R)\|_{\mathfrak{S}_2(L^2, H^2)} \to 0$ as $R \to \infty$.
   - Each finite-rank piece $K^{(R)}$ is compact on $L^p(\mathbb{T}^3)$ by applying Lemma 1.2 (`isCompactOperator_H2_to_C0L2`, `isCompactOperator_H1_to_LqL2`, `isCompactOperator_H2_to_LqHthetaL2`) to each of the 6 terms $K_1, \dots, K_6$.
   - The operator-norm tail satisfies $\|K - K^{(R)}\|_{\mathcal{B}(L^p, L^p)} \le C(\|B - B_R\|_{\mathfrak{S}_2(L^2, H^2)} + \|H_v^\lambda(B - B_R)\|_{\mathfrak{S}_2(L^2, H^2)}) \to 0$; since compact operators form a closed subspace in $\mathcal{B}(L^p, L^p)$, `IsCompactOperator K` follows!
5. **Strict Positivity, BKM Injectivity (Unbounded $L^p_0$ via Truncations), Fredholm Index 0, and Global Injectivity**:
   - **Strict positivity (`canonicalGibbsDensity_pos`)**: If $\rho_\Gamma(x_0) = 0$, then every eigenfunction $\Psi_a$ has zero $x_0$-slice ($\|\Psi_a(x_0, \cdot)\|_{L^2_Y} = 0$, since $s_a > 0$ for every $a$). By density of `span {Ψ_a}` in the $H^2$ graph norm (since $H_v^\lambda$ is self-adjoint on $\mathcal{D}(H_v^\lambda) = H^2_{\mathrm{as}}$) and continuity of `embedding_H2_C0L2`, every $\Phi \in \mathcal{H}^2_N$ would have zero $x_0$-slice, contradicting the explicit plane-wave Slater determinant $\Phi_{\mathrm{pw}}(X) = \det(e^{i \ell_m \cdot x_j})$ which has nonzero $x_0$-slice! Since $\rho_\Gamma \in W^{2,p} \hookrightarrow C^0(\mathbb{T}^3)$ on compact $\mathbb{T}^3$, $\min_{\mathbb{T}^3}\rho_\Gamma > 0$, certifying `centeredGibbsDensityMap ... v ∈ centeredDensityConeWPlus` and `canonicalGibbsDensityMap ... v ∈ DensityConeWPlus`.
   - **BKM covariance injectivity (`thermal_derivative_injective`)**: Equip the real pairing with physical Lebesgue measure `lebesgueTorus3`: $\langle g, h\rangle_{dx} := \int_{\mathbb{T}^3} g(x) h(x)\,d\mathrm{lebesgueTorus3}(x)$. For an unbounded direction $f \in L^p_0(\mathbb{T}^3)$ ($p \in (2, 3)$), define the logarithmic mean $L(s, t) := \frac{s - t}{\log s - \log t}$ ($s \neq t > 0$), $L(s, s) := s > 0$:
     1. First take zero-mean bounded truncations $f_M := P_0(\operatorname{clamp}(-M, M, f)) \in L^\infty_0(\mathbb{T}^3)$ (where $U_{f_M} \in \mathcal{B}(L^2, L^2)$ is bounded!) and prove the exact Duhamel + eigenbasis log-mean identity:
        $$\langle f_M, (-D_\beta'(v)) f_M\rangle_{dx} = \beta \sum_{a, b} L(s_a, s_b) \bigl|\langle \Psi_a, (U_{f_M} - \operatorname{Tr}(\Gamma U_{f_M}))\Psi_b\rangle\bigr|^2.$$
     2. Pass $M \to \infty$ using the elementary inequality $L(s, t) \le \frac{s + t}{2}$ and Parseval on the second eigenbasis index: for any $g \in L^p_0(\mathbb{T}^3)$, setting $\widetilde{U}_g := U_g - \operatorname{Tr}(\Gamma U_g)$ and using symmetry of $L(s_a, s_b)$ and $U_g$,
        $$\sum_{a, b} L(s_a, s_b) |\langle \Psi_a, \widetilde{U}_g \Psi_b\rangle|^2 \le \sum_a s_a \sum_b |\langle \Psi_b, \widetilde{U}_g \Psi_a\rangle|^2 = \sum_a s_a \|\widetilde{U}_g \Psi_a\|_{L^2}^2 \le C \|g\|_{L^p}^2 \sum_a s_a \|\Psi_a\|_{H^2}^2 < \infty.$$
        Applying this to $g = f_M - f$ (with $\|f_M - f\|_{L^p} \to 0$ by dominated convergence and $f_M \in L^p_0$) shows the weighted $\ell^2$-norm of the matrix elements converges, yielding for all $f \in L^p_0(\mathbb{T}^3)$:
        $$\langle f, (-D_\beta'(v)) f\rangle_{dx} = \beta \sum_{a, b} L(s_a, s_b) \bigl|\langle \Psi_a, (U_f - \operatorname{Tr}(\Gamma U_f))\Psi_b\rangle\bigr|^2 \ge 0.$$
     3. If $D_\beta'(v) f = 0$, then $L(s_a, s_b) > 0$ for all $a, b$ forces $(U_f - c)\Psi_a = 0$ for every $a$ ($c := \operatorname{Tr}(\Gamma U_f)$), hence $(U_f - c)\Psi = 0$ on $\operatorname{span}\{\Psi_a\}$.
     4. Extend $(U_f - c)\Psi = 0$ to **all** $\Psi \in H^2_{\mathrm{as}}((\mathbb{T}^3)^N)$ via density of $\operatorname{span}\{\Psi_a\}$ in the **$H^2$ graph norm** (as $H_v^\lambda$ is self-adjoint on $\mathcal{D}(H_v^\lambda) = H^2_{\mathrm{as}}$) + continuity of $U_f - c : H^2_{\mathrm{as}} \to L^2_{\mathrm{as}}$.
     5. Test $(U_f - c)\Phi_{\mathrm{pw}} = 0$ on an explicit a.e.-nonvanishing plane-wave Slater determinant $\Phi_{\mathrm{pw}} \in H^2_{\mathrm{as}}$ (zero UCP needed!) and apply Fubini to conclude $f = c/N$ a.e.; zero mean forces $f = 0$.
   - **Fredholm index 0 (`thermal_derivative_isEquiv`)**: Extend $A_\beta(v) := (-\frac{1}{2}\Delta)(-D_\beta'(v))$ to $L^p(\mathbb{T}^3)$ by $A_\beta(v)(1) = 0$. Since $\min_{\mathbb{T}^3}\rho_\Gamma > 0$, multiplication $M_{2\rho_\Gamma} : L^p(\mathbb{T}^3) \simeqL[\mathbb{R}] L^p(\mathbb{T}^3)$ is invertible (hence Fredholm of index $0$ by `IsFredholm.of_bijective`). By `TauCeti`'s `IsFredholm.add_of_isCompactOperator` and `index_add_of_isCompactOperator`, $A_\beta(v) = M_{2\rho_\Gamma} + K$ is Fredholm of index $0$. Since $\ker A_\beta(v) = \operatorname{span}\{1\}$ (dimension $1$) and $\operatorname{ran} A_\beta(v) \subseteq L^p_0(\mathbb{T}^3)$ (codimension $1$), $\operatorname{ran} A_\beta(v) = L^p_0(\mathbb{T}^3)$, so $A_\beta(v)|_{L^p_0}$ and `fderiv ℝ (centeredGibbsDensityMap ...) v : Lp0Torus3 p ≃L[ℝ] PeriodicW2p0 p` are topological linear isomorphisms (`IsFredholm.isInvertible_of_injective_of_index_eq_zero` on the quotient/restriction!).
   - **Global injectivity (`canonicalGibbsDensityMap_injective`)**: For $v_1 \neq v_2$ in `Lp0Torus3 p`, consider the scalar real-analytic function $\phi(t) := \log Z_\beta(v_1 + t(v_2 - v_1))$ on $[0, 1]$. Its first derivative is $\phi'(t) = -\beta \int (v_2 - v_1) D_\beta(v_1 + t(v_2 - v_1))\,d\mathrm{lebesgueTorus3}$, and its second derivative is $\phi''(t) = \beta \langle v_2 - v_1, (-D_\beta'(v_1 + t(v_2 - v_1)))(v_2 - v_1)\rangle_{dx} > 0$ (strictly positive by BKM injectivity!). Hence $\phi'(1) > \phi'(0)$, proving `centeredGibbsDensityMap ... v₁ ≠ centeredGibbsDensityMap ... v₂` and `canonicalGibbsDensityMap ... v₁ ≠ canonicalGibbsDensityMap ... v₂`!

---

### 3.7 `FormalChemPDE/Periodic/Theorem8B.lean`

**Purpose**: Combine `Theorem8A.lean` and `ThermalAnalyticity.lean` to prove all four parts of Theorem 8B, keeping Pillar C (`HasPeriodicUniqueContinuation`) and Pillar D (`HasStrictPositivitySingletGroundState`) as explicit, zero-axiom `Prop` hypotheses only where mathematically required, and pinning full unapplied Π-type signatures for Gate (a1).

**Explicit Deferred Hypothesis & Auxiliary Definitions (Zero Axioms)**:
```lean
namespace FormalChemPDE.Periodic

/-- Pillar C deferred hypothesis (discharged in Milestone 3 via Garrigue 3N-dim Carleman UCP):
    every nonzero eigenstate of `H_v^λ` has a spin component nonzero a.e. on `(𝕋³)^{n+1}`. -/
@[expose] def HasPeriodicUniqueContinuation (n q : ℕ) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) : Prop :=
  ∀ (E : ℝ) (Ψ : H2AsTorus (n + 1) q), Ψ ≠ 0 →
    (∃ h : Ψ.toL2As ∈ (periodicHamiltonian (n + 1) q (le_of_lt hp2) hp3 v w lam hlam).domain,
      periodicHamiltonian (n + 1) q (le_of_lt hp2) hp3 v w lam hlam ⟨Ψ.toL2As, h⟩ =
        (E : ℂ) • Ψ.toL2As) →
    ∃ σ : Fin (n + 1) → Fin q, ∀ᵐ X ∂lebesgueTorus3N (n + 1), (Ψ.toL2 X) σ ≠ 0

/-- Pillar D deferred hypothesis (discharged in Milestone 4 via 𝕋⁶ Brownian-bridge / Trotter
    Feynman–Kac positivity), stated existentially on the **full scalar two-body Hamiltonian**
    `periodicScalarTwoBodyHamiltonian` on `L²(𝕋⁶; ℂ)`: for every `v ∈ L^p_0`, there exists a
    normalized ground state `Ψ₀ ∈ H²(𝕋⁶; ℂ)` that is unique up to phase, exchange-symmetric
    `Ψ₀(x₂, x₁) = Ψ₀(x₁, x₂)`, and has strictly positive continuous one-body density `ρ_{Ψ₀}`. -/
@[expose] def HasStrictPositivitySingletGroundState {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) : Prop :=
  ∀ v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3),
    ∃ (E₀ : ℝ) (Ψ₀ : H2ScalarTorus2),
      ‖Ψ₀.toL2‖ = 1 ∧
      (∀ x : (periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam).domain,
        E₀ * ‖(x : L2ScalarTorus2)‖ ^ 2 ≤
          (⟪(x : L2ScalarTorus2),
            periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam x⟫_ℂ).re) ∧
      (∃ h : Ψ₀.toL2 ∈ (periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam).domain,
        periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam ⟨Ψ₀.toL2, h⟩ =
          (E₀ : ℂ) • Ψ₀.toL2) ∧
      (∀ Φ : (periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam).domain,
        periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam Φ =
          (E₀ : ℂ) • (Φ : L2ScalarTorus2) →
          ∃ c : ℂ, (Φ : L2ScalarTorus2) = c • Ψ₀.toL2) ∧
      (∀ᵐ X ∂lebesgueTorus3N 2,
        Ψ₀.toL2 (fun i => X (Equiv.swap 0 1 i)) = Ψ₀.toL2 X) ∧
      (∃ ρ₀ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
        scalarTwoBodyDensity Ψ₀.toL2 =ᵐ[lebesgueTorus3] (ρ₀.toLp : Torus3 → ℝ) ∧
        0 < sInf (Set.range (ρ₀.contRep hp2)))

/-- Algebraic singlet-to-full-fermionic bridge (`N = 2, q = 2`): attaching the antisymmetric spin
    singlet `χ_sing = (e₀⊗e₁ - e₁⊗e₀)/√2` lifts the unique exchange-symmetric scalar ground state
    `Ψ₀` of `H_{v,scal}^λ` to the **unique (simple) ground state `Ψ₀ ⊗ χ_sing`** of the full
    antisymmetric fermionic Hamiltonian `periodicHamiltonian 2 2` on `L2AsTorus 2 2` (because the
    antisymmetric-spatial / spin-triplet sector is orthogonal to `Ψ₀` and thus lies strictly above `E₀`),
    with identical one-body density `ρ_{Ψ₀ ⊗ χ_sing} = ρ_{Ψ₀} ∈ 𝒲_+`. -/
theorem singlet_groundState_is_unique_fermionic_groundState {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hsing : HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :
    IsNonDegenerateGroundState (periodicHamiltonian 2 2 (le_of_lt hp2) hp3 v w lam hlam) ∧
    ∃ (Ψ_f : H2AsTorus 2 2) (ρ₀ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ‖Ψ_f.toL2As‖ = 1 ∧
      IsGroundEigenstate (periodicHamiltonian 2 2 (le_of_lt hp2) hp3 v w lam hlam) Ψ_f ∧
      ρ₀ ∈ DensityConeWPlus p hp2 hp3 2 ∧
      periodicDensity Ψ_f.toL2As =ᵐ[lebesgueTorus3] (ρ₀.toLp : Torus3 → ℝ)

/-- Non-degenerate pure-state potential set `𝒰_nd^+(λ) ⊆ L^p_0`, non-degenerate pure-state density
    set `𝒱_nd^+(λ) ⊆ 𝒲_+`, degenerate-ground-state density set `𝒟_deg(λ) ⊆ 𝒲_+`, and centered
    non-degenerate pure-state map `centeredPureStateMap : Lp0Torus3 p → PeriodicW2p0 p` (taking
    `ρ_{Ψ_0(v)} - N/V` on `𝒰_nd^+(λ)`, and `0` outside `𝒰_nd^+(λ)`). -/
def nonDegeneratePotentialSet (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    Set (Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :=
  { v | ∃ (Ψ : H2AsTorus (n + 1) q) (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      IsNonDegenerateGroundState (periodicHamiltonian (n + 1) q (le_of_lt hp2) hp3 v w lam hlam) Ψ ∧
      ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1) ∧
      periodicDensity Ψ.toL2As =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ) }

noncomputable def centeredPureStateMap (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :
    PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3) :=
  -- Classical.choose on `v ∈ nonDegeneratePotentialSet`, subtracting `constW2p ((n+1) / torusVol)`,
  -- certified uniquely by `centeredPureStateMap_spec` for every `v ∈ nonDegeneratePotentialSet`.
  ...

def nonDegenerateDensitySet (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :=
  { ρ | ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1) ∧
        ∃ v ∈ nonDegeneratePotentialSet n q hp2 hp3 w lam hlam,
          (centeredPureStateMap n q hp2 hp3 w lam hlam v).val +
            constW2p (((n + 1 : ℕ) : ℝ) / torusVol) = ρ }

def degenerateDensitySet (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :=
  { ρ | ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1) ∧
        ∃ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
          (Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam),
          groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ) ∧
          ¬ (∃ Ψ : H2AsTorus (n + 1) q,
            IsNonDegenerateGroundState (periodicHamiltonian (n + 1) q (le_of_lt hp2) hp3 v w lam hlam) Ψ) }

/-- Primal `L²(𝕋³, lebesgueTorus3)` Moreau–Yosida functional in `EReal`:
    `Φ_ε(ρ) := F_Lieb^λ[ρ] + (1 / (2ε)) ‖ρ - ρ_*‖_{L²}²` (attaining `⊤` outside `dom(F_Lieb^λ)`). -/
noncomputable def moreauYosidaFunctional (n q : ℕ) (w : AdmissiblePairInteraction) (lam : ℝ)
    (ρ_star : Lp ℝ 2 lebesgueTorus3) (ε : ℝ) (ρ : Lp ℝ 2 lebesgueTorus3) : EReal :=
  liebFunctional n q w.pot lam ρ + ((1 / (2 * ε)) * ‖ρ - ρ_star‖ ^ 2 : ℝ)

theorem moreauYosida_exists_unique_minimizer (n q : ℕ) (hq : q = 1 ∨ q = 2)
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    ∃! ρ_ε : Lp ℝ 2 lebesgueTorus3,
      liebFunctional n q w.pot lam ρ_ε < ⊤ ∧
      ∀ σ : Lp ℝ 2 lebesgueTorus3,
        moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
          moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ
```

**Proof Strategy for Each Part of Theorem 8B**:
1. **Theorem 8B(1) (`theorem_8B1_global_thermal_diffeo`) — UNCONDITIONAL**:
   - Work in the centered Banach coordinates `centeredGibbsDensityMap : Lp0Torus3 p → PeriodicW2p0 p` into the open convex subset `centeredDensityConeWPlus ⊆ PeriodicW2p0 p`.
   - From `ThermalAnalyticity.lean`: `centeredGibbsDensityMap` is `AnalyticOnNhd ℝ` on `Set.univ`, globally injective, and has invertible Fréchet derivative at every $v \in L^p_0$, so its image is **nonempty and open** in `centeredDensityConeWPlus`.
   - **Closedness in `centeredDensityConeWPlus`**: If `centeredGibbsDensityMap v_k → w_∞ ∈ centeredDensityConeWPlus`, then `theorem_8A_finite_temp` bounds $\|v_k\|_{L^p_0} \le C$. By reflexivity of `Lp0Torus3 p` ($1 < p < \infty$, Eberlein–Šmulian / Banach–Alaoglu), pass to a weakly convergent subsequence $v_{k_j} \rightharpoonup v$ in `Lp0Torus3 p`. Norm-resolvent convergence `norm_resolvent_tendsto_of_weak_Lp0` together with the uniform spectral tail Eq. (8A.5)–(8A.6) proves trace-norm convergence $\Gamma_{\beta, v_{k_j}} \to \Gamma_{\beta, v}$ and `centeredGibbsDensityMap v = w_∞`.
   - Since `centeredDensityConeWPlus` is convex (hence connected), `centeredGibbsDensityMap` maps `Lp0Torus3 p` bijectively onto `centeredDensityConeWPlus`. Applying `analyticOnNhd_globalInverse_banach` yields a two-sided real-analytic inverse `g : PeriodicW2p0 p → Lp0Torus3 p` satisfying `AnalyticOnNhd ℝ g centeredDensityConeWPlus`, and translating by `+ constW2p ((n + 1 : ℝ) / torusVol)` yields the global real-analytic diffeomorphism `canonicalGibbsDensityMap : Lp0Torus3 p ≃ DensityConeWPlus p hp2 hp3 (n + 1)`!
2. **Theorem 8B(2) (`theorem_8B2_ensemble_v_rep_exists` — UNCONDITIONAL, and `theorem_8B2_ensemble_v_rep_converges` — under `HasPeriodicUniqueContinuation`)**:
   - Fix $\rho_* \in \mathcal{W}_+$ and set $v_\beta := D_\beta^{-1}(\rho_*)$ ($\beta \ge 1$, using the inverse from `theorem_8B1_global_thermal_diffeo`).
   - By `theorem_8A_finite_temp` ($\beta_0 = 1$), $\|v_\beta\|_{L^p_0} \le C$ uniformly for $\beta \ge 1$.
   - Along any sequence $\beta_k \to \infty$ with $v_{\beta_k} \rightharpoonup v_*$ in `Lp0Torus3 p`, norm-resolvent convergence + Gibbs optimality $0 \le \operatorname{Tr}((H_{v_{\beta_k}}^\lambda - E_0)\Gamma_{\beta_k}) \le S(\Gamma_{\beta_k})/\beta_k \le C/\beta_k \to 0$ + spectral projection cut in the first spectral gap of $H_{v_*}^\lambda$ yields trace-norm convergence of $\Gamma_{\beta_k}$ (along a subsequence) to a `PeriodicGroundStateEnsemble` $\Gamma_*$ of $H_{v_*}^\lambda$ with density $\rho_*$, proving **unconditionally** that $\mathcal{V}_{\mathrm{ens}}^+(\lambda) = \mathcal{W}_+$!
   - Under `HasPeriodicUniqueContinuation`, any two zero-temperature ensemble potentials $v_*, \tilde{v}_*$ for $\rho_*$ share a ground state $\Psi_*$ (by Rayleigh–Ritz on the convex decomposition of $\Gamma_*$), forcing $v_* = \tilde{v}_*$ in `Lp0Torus3 p`; thus $v_\beta \rightharpoonup v_*$ along the full net $\beta \to \infty$.
   - **Strong $L^p_0$ convergence $v_\beta \to v_*$**: Prove precompactness in $L^p(\mathbb{T}^3)$ of all three terms on the right-hand side of Eq. (8A.7):
     - $\{Q_\beta\} = \{(\sqrt{Q_\beta})^2\}$: bounded in $H^1(\mathbb{T}^3)$ for $\sqrt{Q_\beta}$ by Eq. (8A.12), hence precompact in $L^{2p}(\mathbb{T}^3)$ ($2p < 6$) by Rellich–Kondrachov, so $Q_\beta$ is precompact in $L^p(\mathbb{T}^3)$;
     - $\{\bar{D}_\beta\}$: $\nabla\bar{D}_\beta = 2\operatorname{Re}\langle D_\beta u_\beta, \nabla u_\beta\rangle$ uniformly bounded in $L^2(\mathbb{T}^3)$ by Eq. (8A.8) and (8A.12), hence precompact in $L^p(\mathbb{T}^3)$;
     - $\{\bar{W}_\beta\}$: approximate $w_+$ in $L^p(\mathbb{T}^3)$ by smooth $w_m \in C^\infty(\mathbb{T}^3)$; Eq. (8A.13) gives uniform tail $\|\bar{W}_\beta - \bar{W}_{\beta, m}\|_{L^p} \le C\|w_+ - w_m\|_{L^p} \to 0$ while each $\{\bar{W}_{\beta, m}\}_{\beta \ge 1}$ is bounded in $H^1(\mathbb{T}^3) \Subset L^p(\mathbb{T}^3)$, yielding total boundedness (precompactness) of $\{\bar{W}_\beta\}$ in $L^p(\mathbb{T}^3)$!
     - Precompactness + unique weak limit $v_*$ forces strong norm convergence `Tendsto v_β atTop (nhds v_*)` in `Lp0Torus3 p`.
3. **Theorem 8B(3) (`theorem_8B3_sequential_compactness`, `theorem_8B3_boundary_and_connected_surjectivity`, `theorem_8B3_singlet_global_diffeo`)**:
   - **Sequential strong $L^p_0$-compactness**: for $\rho_k \to \rho_*$ in `PeriodicW2p p` ($\rho_k, \rho_* \in \mathcal{W}_+$) with ground-state ensembles $\Gamma_k$ of $H_{v_k}^\lambda$, `theorem_8A_zero_temp` + Eq. (8A.5) give uniform bounds on $\|v_k\|_{L^p_0}$, ground-state degeneracy dimension, and $\|\Psi_{a, k}\|_{H^2}$; passing to the limit in Eq. (1.1) via $H^\sigma$ ($\sigma < 2$) strong convergence + $L^1$-strong / $L^3$-bounded interpolation to $L^p$ gives strong `Lp0Torus3 p` convergence (along a subsequence unconditionally; along the full sequence under `HasPeriodicUniqueContinuation`).
   - **Openness, boundary inclusion, and connected-region surjectivity** (under `HasPeriodicUniqueContinuation`): prove local real-analytic diffeomorphism of `centeredPureStateMap` on the open set `nonDegeneratePotentialSet` ($\mathcal{U}_{\mathrm{nd}}^+(\lambda)$) by reusing Lemma 1.2 compactness + Fredholm index 0 + `analyticAt_localInverse_banach` on the rank-1 Riesz projection $P(v)$, yielding openness of $\mathcal{V}_{\mathrm{nd}}^+(\lambda)$ in $\mathcal{W}_+$, boundary inclusion $\partial_{\mathcal{W}_+}\mathcal{V}_{\mathrm{nd}}^+(\lambda) \subseteq \mathcal{D}_{\mathrm{deg}}(\lambda)$, and connected-region surjectivity ($\mathcal{O} \subseteq \mathcal{V}_{\mathrm{nd}}^+(\lambda)$ whenever $\mathcal{O} \subseteq \mathcal{W}_+ \setminus \mathcal{D}_{\mathrm{deg}}(\lambda)$ is open, connected, and meets $\mathcal{V}_{\mathrm{nd}}^+(\lambda)$).
   - **Conditional interacting $N = 2, q = 2$ spin-singlet global real-analytic diffeomorphism** (`theorem_8B3_singlet_global_diffeo`): under `HasPeriodicUniqueContinuation` + `HasStrictPositivitySingletGroundState`, `singlet_groundState_is_unique_fermionic_groundState` proves that EVERY $v \in L^p_0$ has a unique simple fermionic ground state on `L2AsTorus 2 2` with density in $\mathcal{W}_+$, so $\mathcal{U}_{\mathrm{nd}}^+(\lambda) = \mathrm{Set.univ}$, $\mathcal{D}_{\mathrm{deg}}(\lambda) = \emptyset$, and connected-region surjectivity + `analyticOnNhd_globalInverse_banach` yield the global real-analytic diffeomorphism onto `centeredDensityConeWPlus` / `DensityConeWPlus`!
4. **Theorem 8B(4) (`theorem_8B4_moreau_yosida_bound` — UNCONDITIONAL, and `theorem_8B4_moreau_yosida_converges` — under `HasPeriodicUniqueContinuation`)**:
   - By `moreauYosida_exists_unique_minimizer` (from `EReal`-valued `liebFunctional` being proper, convex, bounded below, and weakly lsc), for every $\varepsilon > 0$ there is a **unique** minimizer $\rho_\varepsilon \in \mathrm{Lp}\ \mathbb{R}\ 2\ \mathrm{lebesgueTorus3}$ with $F_{\mathrm{Lieb}}^\lambda[\rho_\varepsilon] < \top$ and $v_\varepsilon := (\rho_\varepsilon - \rho_*)/\varepsilon \in -\partial F_{\mathrm{Lieb}}^\lambda(\rho_\varepsilon) \cap L^2_0(\mathbb{T}^3)$.
   - By unconditional `theorem_8B2_ensemble_v_rep_exists`, $\exists v_* \in L^p_0 \subset L^2_0$ with $-v_* \in \partial F_{\mathrm{Lieb}}^\lambda(\rho_*)$; Hilbert monotonicity of $\partial F_{\mathrm{Lieb}}^\lambda$ gives $\|v_\varepsilon\|_{L^2_0} \le \|v_*\|_{L^2_0}$ uniformly for all $\varepsilon > 0$.
   - **Direct `p = 2` construction (zero circularity!)**: Because `periodicHamiltonian`, `periodicSpectralDecomp`, Weyl/Eq. (8A.5), and `distributional_density_identity_1_1` are all proved for **`2 ≤ p < 3`** (explicitly including **`p = 2`**!), construct $H_{v_\varepsilon}^\lambda$ directly at `p = 2` for $v_\varepsilon \in L^2_0(\mathbb{T}^3)$, deduce uniform $H^2((\mathbb{T}^3)^N)$ bounds on all ground states $\Psi_a^\varepsilon$ and uniform $H^2(\mathbb{T}^3) \hookrightarrow C^0(\mathbb{T}^3)$ bounds on $\rho_\varepsilon$, and use $\|\rho_\varepsilon - \rho_*\|_{L^2} = \varepsilon \|v_\varepsilon\|_{L^2} \to 0$ + $H^2 \Subset C^0$ to obtain $\varepsilon_0 > 0$ such that $\min_{\mathbb{T}^3} \rho_\varepsilon \ge \frac{1}{2}\min_{\mathbb{T}^3}\rho_* > 0$ for all $0 < \varepsilon < \varepsilon_0$.
   - **Small-$\varepsilon$ branch ($0 < \varepsilon < \varepsilon_0$)**: For each fixed $\varepsilon \in (0, \varepsilon_0)$, bootstrap $v_\varepsilon = (\rho_\varepsilon - \rho_*)/\varepsilon \in H^2(\mathbb{T}^3) \hookrightarrow L^\infty(\mathbb{T}^3) \implies \Delta v_\varepsilon \in L^p(\mathbb{T}^3)$ via Eq. (1.1) $\implies v_\varepsilon \in W^{2,p}_0(\mathbb{T}^3) \hookrightarrow H^2 \cap C^0$ via `negHalfLaplacianCLE`, justifying $|v_\varepsilon|^{p-2} v_\varepsilon \in H^1(\mathbb{T}^3)$ ($p > 2$). Substituting $\rho_\varepsilon = \rho_* + \varepsilon v_\varepsilon$ into Eq. (1.1) yields Eq. (8B.1):
     $$\left(-\frac{\varepsilon}{4}\Delta + \rho_\varepsilon\right) v_\varepsilon = \mathrm{RHS}_\varepsilon,$$
     with $\sup_{0 < \varepsilon < \varepsilon_0} \|\mathrm{RHS}_\varepsilon\|_{L^p} \le C$. Testing Eq. (8B.1) against $|v_\varepsilon|^{p-2} v_\varepsilon$ (using $-\int (\Delta v_\varepsilon)|v_\varepsilon|^{p-2} v_\varepsilon = (p - 1)\int |v_\varepsilon|^{p-2}|\nabla v_\varepsilon|^2 \ge 0$) gives $\|v_\varepsilon\|_{L^p_0} \le C_1$ uniformly for $0 < \varepsilon < \varepsilon_0$.
   - **Large-$\varepsilon$ branch ($\varepsilon \ge \varepsilon_0$)**: Bound directly without Eq. (8B.1):
     $$\|v_\varepsilon\|_{L^p_0} = \frac{\|\rho_\varepsilon - \rho_*\|_{L^p}}{\varepsilon} \le \frac{\|\rho_\varepsilon\|_{L^p} + \|\rho_*\|_{L^p}}{\varepsilon_0} \le \frac{C \|\rho_\varepsilon\|_{H^2} + \|\rho_*\|_{L^p}}{\varepsilon_0} \le C_2.$$
     Together, $\sup_{\varepsilon > 0} \|v_\varepsilon\|_{L^p_0} \le \max(C_1, C_2) < \infty$ unconditionally!
   - **Strong $L^p_0$ convergence under `HasPeriodicUniqueContinuation`**: Weak limit uniqueness gives $v_\varepsilon \rightharpoonup v_*$ in `Lp0Torus3 p` and $L^2_0$; $\|v_\varepsilon\|_{L^2_0} \le \|v_*\|_{L^2_0}$ + Radon–Riesz gives strong $L^2_0$ convergence $v_\varepsilon \to v_*$; pairing against $\rho_\varepsilon^{(2)} \to \rho_*^{(2)}$ in $L^p_x L^2_y$ yields $\mathrm{RHS}_{\varepsilon_k} \to \rho_* v_*$ strongly in $L^p$; testing Eq. (8B.1) shifted by smooth $\tilde{v} \in C^\infty_0(\mathbb{T}^3)$ against $|v_{\varepsilon_k} - \tilde{v}|^{p-2}(v_{\varepsilon_k} - \tilde{v}) \in H^1$ and using density of $C^\infty_0$ in $L^p_0$ proves strong convergence `Tendsto v_ε (nhdsWithin 0 (Set.Ioi 0)) (nhds v_*)` in `Lp0Torus3 p`.

**Pinned Full Unapplied Π-Type Signatures (Registered Verbatim in Gate (a1))**:
```lean
/-- Theorem 8B(1) — UNCONDITIONAL: global real-analytic diffeomorphism of `centeredGibbsDensityMap`
    onto `centeredDensityConeWPlus` (and of `canonicalGibbsDensityMap` onto `DensityConeWPlus`). -/
theorem theorem_8B1_global_thermal_diffeo
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) :
    let hp1 := lt_trans (by norm_num) hp2
    let hptop := ne_top_of_lt hp3
    let f := centeredGibbsDensityMap n q (by rcases hq with rfl | rfl <;> omega) hp2 hp3 w lam hlam β hβ
    let V := centeredDensityConeWPlus p hp2 hp3 (n + 1)
    AnalyticOnNhd ℝ f Set.univ ∧
    ∃ g : PeriodicW2p0 p hp1 hptop → Lp0Torus3 p (le_of_lt hp1) hptop,
      AnalyticOnNhd ℝ g V ∧
      Set.MapsTo f Set.univ V ∧
      (∀ v, g (f v) = v) ∧
      (∀ y ∈ V, f (g y) = y)

/-- Theorem 8B(2) (Existence) — UNCONDITIONAL: global interacting ensemble `v`-representability
    `𝒱_ens^+(λ) = 𝒲_+`. -/
theorem theorem_8B2_ensemble_v_rep_exists
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    ∃ (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
      (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
      groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ)

/-- Theorem 8B(2) (Uniqueness & Strong Convergence) — Conditional on Pillar C UCP:
    unique ensemble representing potential `v_*` (asserted independently of the convergence clause)
    and strong `L^p_0` convergence `D_β⁻¹(ρ_*) → v_*` as `β → ∞`. -/
theorem theorem_8B2_ensemble_v_rep_converges
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    let Represents (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_β : ∀ β : ℝ, 0 < β →
          Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ β (hβ : 0 < β),
          canonicalGibbsDensityMap n q (by rcases hq with rfl | rfl <;> omega)
            hp2 hp3 w lam hlam β hβ (v_of_β β hβ) = ρ_star) →
        Filter.Tendsto
          (fun β : ℝ => if hβ : 0 < β then v_of_β β hβ else 0)
          Filter.atTop (nhds v_star)

/-- Theorem 8B(3a) — Sequential strong `L^p_0` compactness of ground-state ensemble potentials
    (subsequentially unconditional; full-sequence convergence under Pillar C UCP). -/
theorem theorem_8B3_sequential_compactness
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (ρ : ℕ → PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρk : ∀ k, ρ k ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (hρs : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (hconv : Filter.Tendsto ρ Filter.atTop (nhds ρ_star))
    (hrep : ∀ k, ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 (v k) w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ((ρ k).toLp : Torus3 → ℝ)) :
    (∃ (φ : ℕ → ℕ) (_hφ : StrictMono φ)
        (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
        groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) ∧
        Filter.Tendsto (v ∘ φ) Filter.atTop (nhds v_star)) ∧
    ((∀ u, HasPeriodicUniqueContinuation n q hp2 hp3 u w lam hlam) →
      ∃ (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
        groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) ∧
        Filter.Tendsto v Filter.atTop (nhds v_star))

/-- Theorem 8B(3b) — Conditional on Pillar C UCP: openness of `𝒱_nd^+(λ)` in `𝒲_+`, local real-analytic
    diffeomorphism of `centeredPureStateMap` on `𝒰_nd^+(λ)`, boundary inclusion
    `∂_{𝒲_+} 𝒱_nd^+(λ) ⊆ 𝒟_deg(λ)`, and connected-region pure-state surjectivity. -/
theorem theorem_8B3_boundary_and_connected_surjectivity
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam) :
    let U := nonDegeneratePotentialSet n q hp2 hp3 w lam hlam
    let V := nonDegenerateDensitySet n q hp2 hp3 w lam hlam
    let W := DensityConeWPlus p hp2 hp3 (n + 1)
    let D := degenerateDensitySet n q hp2 hp3 w lam hlam
    IsOpen U ∧
    AnalyticOnNhd ℝ (centeredPureStateMap n q hp2 hp3 w lam hlam) U ∧
    (∀ v ∈ U, ∃ e : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3) ≃L[ℝ]
        PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      fderiv ℝ (centeredPureStateMap n q hp2 hp3 w lam hlam) v = e.toContinuousLinearMap) ∧
    (∃ O_open : Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      IsOpen O_open ∧ V = W ∩ O_open) ∧
    (frontier (Subtype.val ⁻¹' V : Set ↥W) ⊆ (Subtype.val ⁻¹' D : Set ↥W)) ∧
    (∀ O : Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      (∃ O' : Set _, IsOpen O' ∧ O = W ∩ O') → IsConnected O → O ⊆ W \ D →
      (O ∩ V).Nonempty → O ⊆ V)

/-- Theorem 8B(3c) — Conditional on Pillar C UCP + Pillar D Singlet Positivity:
    interacting `N = 2, q = 2` spin-singlet global real-analytic diffeomorphism onto `𝒲_+`
    in the full antisymmetric fermionic space `L2AsTorus 2 2`. -/
theorem theorem_8B3_singlet_global_diffeo
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation 1 2 hp2 hp3 v w lam hlam)
    (hsing : HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam) :
    let hp1 := lt_trans (by norm_num) hp2
    let hptop := ne_top_of_lt hp3
    let f := centeredPureStateMap 1 2 hp2 hp3 w lam hlam
    let V := centeredDensityConeWPlus p hp2 hp3 2
    nonDegeneratePotentialSet 1 2 hp2 hp3 w lam hlam = Set.univ ∧
    degenerateDensitySet 1 2 hp2 hp3 w lam hlam = ∅ ∧
    AnalyticOnNhd ℝ f Set.univ ∧
    ∃ g : PeriodicW2p0 p hp1 hptop → Lp0Torus3 p (le_of_lt hp1) hptop,
      AnalyticOnNhd ℝ g V ∧
      Set.MapsTo f Set.univ V ∧
      (∀ v, g (f v) = v) ∧
      (∀ y ∈ V, f (g y) = y)

/-- Theorem 8B(4a) — UNCONDITIONAL: uniform `L^p_0` bound on the primal `L²` Moreau–Yosida
    regularized potentials `v_ε = (ρ_ε - ρ_*) / ε` across all `ε > 0`. -/
theorem theorem_8B4_moreau_yosida_bound
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (ρ_ε : Lp ℝ 2 lebesgueTorus3),
        (∀ σ : Lp ℝ 2 lebesgueTorus3,
          moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
            moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ) →
        ∃ v_ε : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3),
          (v_ε.val : Torus3 → ℝ) =ᵐ[lebesgueTorus3]
            (fun x => ((ρ_ε : Torus3 → ℝ) x - (ρ_star.toLp : Torus3 → ℝ) x) / ε) ∧
          ‖v_ε‖ ≤ C

/-- Theorem 8B(4b) — Conditional on Pillar C UCP: unique ensemble representing potential `v_*`
    (asserted independently of the convergence clause) and strong `L^p_0` convergence `v_ε → v_*` as `ε ↓ 0`. -/
theorem theorem_8B4_moreau_yosida_converges
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    let Represents (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_ε : ∀ ε : ℝ, 0 < ε →
          Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ ε (hε : 0 < ε), ∃ ρ_ε : Lp ℝ 2 lebesgueTorus3,
          (∀ σ, moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
            moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ) ∧
          ((v_of_ε ε hε).val : Torus3 → ℝ) =ᵐ[lebesgueTorus3]
            (fun x => ((ρ_ε : Torus3 → ℝ) x - (ρ_star.toLp : Torus3 → ℝ) x) / ε)) →
        Filter.Tendsto
          (fun ε : ℝ => if hε : 0 < ε then v_of_ε ε hε else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v_star)
```

---

## 4. Axiom Audit Expansion & Verification Plan

### 4.1 Gate (a1) — Full Π-Type Contracts to Register in `scripts/AxiomAudit.lean`

In Stage 5 (final integration and audit), append full unapplied Π-type `#audit_type` checks to `scripts/AxiomAudit.lean` (preserving all existing Milestone 1 contracts verbatim) matching the exact signatures pinned in Section 3 for every Milestone 2 pillar and critical-path theorem:

1. **Vendor, Sobolev & Periodic CZ Layer (`Periodic/Vendor/*`, `SobolevTorus3`, `CalderonZygmundTorus3`)**:
   - `UnitAddTorus.eLpNorm_vectorTrigPoly_mihlin_le`
   - `FormalChemPDE.Periodic.measurePreserving_unitToTorus3`
   - `FormalChemPDE.Periodic.fourierCoeff3L1_eq_fourierCoeff3`
   - `FormalChemPDE.Periodic.negHalfLaplacianCLE`
   - `FormalChemPDE.Periodic.negHalfLaplacianCLE_apply` *(rules out degenerate/zero equivalence)*
   - `FormalChemPDE.Periodic.periodicCoulombGreen_even`
   - `FormalChemPDE.Periodic.periodicCoulombGreen_bddBelow`
   - `FormalChemPDE.Periodic.periodicCoulombGreen_memLp`
   - `FormalChemPDE.Periodic.fourierCoeff3_periodicCoulombGreen` *(verifies `if k = 0 then 0 else (4π / (2π)³) / freqSq k`)*
   - `FormalChemPDE.Periodic.periodic_hardy_coulomb_bound`
   - `FormalChemPDE.Periodic.grad_div_rho_sq_memLp`
   - `FormalChemPDE.Periodic.laplacian_sqrt_memLp`
   - `FormalChemPDE.Periodic.embedding_H2_C0L2`
   - `FormalChemPDE.Periodic.embedding_H1_LqL2`
   - `FormalChemPDE.Periodic.periodicPairDensity_memLp3`
   - `FormalChemPDE.Periodic.gagliardo_nirenberg_L2p'_H1_L1`
   - `FormalChemPDE.Periodic.isCompactOperator_H2_to_C0L2`
   - `FormalChemPDE.Periodic.isCompactOperator_H1_to_LqL2`
   - `FormalChemPDE.Periodic.isCompactOperator_H2_to_LqHthetaL2`
   - `FormalChemPDE.Periodic.isCompactOperator_H1Torus3_to_Lp`
   - `FormalChemPDE.Periodic.isCompactOperator_H1As_to_L2As`
   - `FormalChemPDE.Periodic.isCompactOperator_H2As_to_L2As`
   - `FormalChemPDE.Periodic.isOpen_centeredDensityConeWPlus`
   - `FormalChemPDE.Periodic.hilbertSchmidt_comp_H2_pow_mem` *(certifies `hilbertSchmidtEnergy < ⊤`)*
2. **Periodic Many-Body & Gibbs Layer (`PeriodicManyBody`, `PeriodicGibbs`)**:
   - `FormalChemPDE.Periodic.periodic_pair_bound_8A3`
   - `FormalChemPDE.Periodic.multiplier_H74_bound`
   - `FormalChemPDE.Periodic.periodicHamiltonian_isSelfAdjoint` *(parameterized over `2 ≤ p < 3`, including `p = 2`)*
   - `FormalChemPDE.Periodic.periodicSpectralDecomp`
   - `FormalChemPDE.Periodic.NonnegSelfAdjointWithSqrt.ofCompactResolvent`
   - `FormalChemPDE.Periodic.fiberOp_of_nonneg_mem_domain_iff`
   - `FormalChemPDE.Periodic.weyl_counting_8A5`
   - `FormalChemPDE.Periodic.eigvec_H2_bound_8A5`
   - `FormalChemPDE.Periodic.distributional_density_identity_1_1`
   - `FormalChemPDE.Periodic.norm_resolvent_tendsto_of_weak_Lp0`
   - `FormalChemPDE.Periodic.entropy_le_kinetic_add_const`
   - `FormalChemPDE.Periodic.gibbsFreeEnergy_eq_top_of_not_representable`
   - `FormalChemPDE.Periodic.liebFunctional_proper`
   - `FormalChemPDE.Periodic.liebFunctional_bddBelow`
   - `FormalChemPDE.Periodic.liebFunctional_convex`
   - `FormalChemPDE.Periodic.liebFunctional_weakly_lsc`
   - `FormalChemPDE.Periodic.one_body_spectral_floor_8A4` *(quantifier order `∃ C_h, ∀ v invTemp ...`)*
   - `FormalChemPDE.Periodic.thermal_spectral_tail_8A6`
   - `FormalChemPDE.Periodic.exists_log_cutoff_8A6`
3. **Theorem 8A, Thermal Analyticity & Theorem 8B (`Theorem8A`, `ThermalAnalyticity`, `Theorem8B`)**:
   - `FormalChemPDE.Periodic.hasWeakPeriodicDeriv_sqrtA_apply`
   - `FormalChemPDE.Periodic.theorem_8A_zero_temp` *(full Π-type from Section 3.5)*
   - `FormalChemPDE.Periodic.theorem_8A_finite_temp` *(full Π-type from Section 3.5, with explicit `β`)*
   - `FormalChemPDE.Periodic.analyticAt_localInverse_banach`
   - `FormalChemPDE.Periodic.analyticOnNhd_globalInverse_banach`
   - `FormalChemPDE.Periodic.centeredGibbsDensityMap_analytic`
   - `FormalChemPDE.Periodic.canonicalGibbsDensityMap_analytic`
   - `FormalChemPDE.Periodic.canonicalGibbsDensity_pos`
   - `FormalChemPDE.Periodic.thermal_derivative_injective`
   - `FormalChemPDE.Periodic.thermal_derivative_isEquiv`
   - `FormalChemPDE.Periodic.canonicalGibbsDensityMap_injective`
   - `FormalChemPDE.Periodic.singlet_groundState_is_unique_fermionic_groundState`
   - `FormalChemPDE.Periodic.moreauYosida_exists_unique_minimizer`
   - `FormalChemPDE.Periodic.theorem_8B1_global_thermal_diffeo` *(full Π-type from Section 3.7)*
   - `FormalChemPDE.Periodic.theorem_8B2_ensemble_v_rep_exists` *(full Π-type from Section 3.7)*
   - `FormalChemPDE.Periodic.theorem_8B2_ensemble_v_rep_converges` *(full Π-type from Section 3.7)*
   - `FormalChemPDE.Periodic.theorem_8B3_sequential_compactness` *(full Π-type from Section 3.7)*
   - `FormalChemPDE.Periodic.theorem_8B3_boundary_and_connected_surjectivity` *(full Π-type from Section 3.7)*
   - `FormalChemPDE.Periodic.theorem_8B3_singlet_global_diffeo` *(full Π-type from Section 3.7)*
   - `FormalChemPDE.Periodic.theorem_8B4_moreau_yosida_bound` *(full Π-type from Section 3.7)*
   - `FormalChemPDE.Periodic.theorem_8B4_moreau_yosida_converges` *(full Π-type from Section 3.7)*

### 4.2 Gate (a2) & Gate (b) — Recursive Compiled-Env (`FormalChemPDE` + `TauCeti`), `Vendor/`, and Source-Scan Coverage

In Stage 5 (final integration and audit), expand `scripts/AxiomAudit.lean` so that both compiled-environment and source-level gates cover `FormalChemPDE`, `FormalChemPDE/Periodic/Vendor/`, and every transitively imported `TauCeti` module:

1. **Gate (a2) — Compiled-Environment Recursive Audit (`#audit_axioms` + `importModules` private-decl loading)**:
   - Load `import all` for every `FormalChemPDE` module (including `FormalChemPDE.Periodic.Vendor.TorusGaussianWindow` and `FormalChemPDE.Periodic.Vendor.VectorTorusTransference`).
   - Because `import all` does not automatically expose private declarations of transitively imported `TauCeti` modules, enumerate every transitively imported `TauCeti` module from `env.header.moduleNames` and load all of them with `importAll := true` (via `Lean.importModules` in `scripts/AxiomAudit.lean`'s runtime audit executable, or explicit `import all` list verified against `env.header.moduleNames`), then audit **both** `(`FormalChemPDE).isPrefixOf mod` **and** `(`TauCeti).isPrefixOf mod` (covering public AND private declarations of every imported `TauCeti` module!).
   - Verify for every audited declaration: transitive axioms strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ (catching any transitive `*.megatheoremAx`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`), `cinfo.isUnsafe = false`, and `Lean.Compiler.getImplementedBy? env name = none`.
   - Emit separate summary counts in stdout for:
     - `FormalChemPDE` core modules;
     - `FormalChemPDE/Periodic/Vendor/` (noting that although `Vendor/` declares theorems in `namespace UnitAddTorus`, filtering by compiled module prefix `FormalChemPDE.Periodic.Vendor` captures every declaration regardless of Lean namespace);
     - transitively imported `TauCeti` modules.
2. **Gate (b) — Syntax-Aware Source Scan (`#audit_source`)**:
   - Scan `FormalChemPDE.lean` and every file under `FormalChemPDE/**/*.lean`, reporting `FormalChemPDE/Periodic/Vendor/` counts separately.
   - Additionally locate the plain `.lean` source file under `.lake/packages/TauCeti/` for **every** transitively imported `TauCeti` module appearing in `env.header.moduleNames`, and run the exact same forbidden-token syntax-aware scan (`sorry`, `admit`, `axiom`, `megatheorem`, `native_decide`, `unsafe`, `implemented_by`) over all imported `TauCeti` source files (requiring 0 forbidden tokens). Together with Gate (a2), this locally verifies the R2 `.olean` trust model documented in Section 1.2 without triggering a full-repo `TauCeti` from-scratch rebuild.

### 4.3 Exact Build & Audit Commands

```bash
# 1. Fetch TauCeti R2 cache mappings (run once after Stage 0 updates lakefile.toml / lake-cache.toml / lake-manifest.json)
LAKE_CONFIG=scripts/lake-cache.toml lake cache get --mappings-only \
  --service=tauceti-trusted --package=TauCeti --repo=TauCetiProject/TauCeti

# 2. Full zero-warning library + audit executable build (using R2 artifact cache)
LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=4 \
  lake build FormalChemPDE audit

# 3. Dual-gate axiom, Π-type contract, and syntax-aware source audit
LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=4 \
  lake exe audit
```

**Milestone 2 Closeout Go/No-Go Gate**:
1. `lake build FormalChemPDE audit` passes with 0 warnings (`warningAsError = true`, `warn.sorry = true`) and zero from-scratch `TauCeti` rebuilds.
2. `lake exe audit` passes Gate (a1) (all Milestone 1 + Milestone 2 full unapplied Π-type contracts), Gate (a2) (all `FormalChemPDE`, `Vendor/`, and transitively imported `TauCeti` declarations strictly `[propext, Classical.choice, Quot.sound]`, `unsafe=0`, `implemented_by=0`), and Gate (b) (0 forbidden tokens across `FormalChemPDE`, `Vendor/`, and all imported `.lake/packages/TauCeti` sources).
3. Independent code review completes with all blocking issues resolved.
4. Provenance and license audit confirms [THIRD_PARTY.md](../THIRD_PARTY.md) and [NOTICE](../NOTICE) accurately log all upstream dependencies and selective Apache-2.0 ports.

---

## 5. Known Risks & Design Mitigations

| # | Concrete Technical Risk (Lean 4.36 / Mathlib `fc4f59e5` / `TauCeti`) | Pre-Implementation Design Mitigation |
|---|---|---|
| **1** | **Mathlib's `AnalyticAt.analyticAt_localInverse` is 1D-only (`𝕜 → 𝕜`)**: Attempting to invoke `InverseFunctionTheorem/Analytic.lean` directly on Banach spaces `Lp0Torus3 p` and `PeriodicW2p0 p` will fail to typecheck. | Compose `HasFPowerSeriesAt.hasStrictFDerivAt`, `HasStrictFDerivAt.toOpenPartialHomeomorph`, and `OpenPartialHomeomorph.hasFPowerSeriesAt_symm` (`Mathlib/Analysis/Analytic/Inverse.lean:656`) in a dedicated ~25-line helper `analyticAt_localInverse_banach` / `analyticOnNhd_globalInverse_banach` in `ThermalAnalyticity.lean`, working on `centeredGibbsDensityMap : Lp0Torus3 p → PeriodicW2p0 p` into the open subset `centeredDensityConeWPlus`. |
| **2** | **Infinite-dimensional Banach holomorphy boilerplate & `.toReal` HS pitfall**: Proving real-analyticity via Banach complexification is heavy, complex contour rays cannot use `norm_resolvent_le_of_spectrum_gap`, and `hilbertSchmidtNorm` (`.toReal`) maps `∞ ↦ 0`. | Use `IsSelfAdjoint.norm_resolvent_le` (`Resolvent.lean:83`) + eigenbasis resolvent bounds along $\Gamma_{\mathrm{sect}}$; integrate the Neumann series term-by-term into an explicit `FormalMultilinearSeries ℝ`; promote via $(m+1)$-fold Cauchy product directly into `TauCeti`'s finite-energy Hilbert–Schmidt Banach ideal carrier (`OperatorIdeal/Family/HilbertSchmidt.lean:94`, certifying `hilbertSchmidtEnergy < ⊤`). |
| **3** | **Infinite-multiplicity fiber operator at $\beta < \infty$ & real vs. complex eigenbasis**: When $\beta < \infty$, $\mathcal{A}_+$ is infinite so replicating $A_0 = H_{v,\lambda}^{(n)} + s$ across $\mathcal{A}_+ \times \mathrm{Fin}\,q$ has infinite-multiplicity eigenvalues (ruling out `ofCompactResolvent` on the replicated space); meanwhile `TauCeti.Variational.Spectrum` is over `ℝ`. | Diagonalize $A_0$ once on `L2AsTorusReal n q` via `Variational.Spectrum` (automatically giving real-valued eigenfunctions with zero Berry phase!), complexify to get the single-copy eigenbasis $\{(\Phi_j, \mu_j)\}_{j \in J}$, and instantiate Milestone 1's `NonnegSelfAdjointWithSqrt.ofDiagonal` (`FiberOperatorSquare8A9.lean:879`, arbitrary multiplicity!) on `ι := (𝒜_+ × Fin q) × J` transported back via `NonnegSelfAdjointWithSqrt.conjEquiv` (`fiberOp_of_nonneg`). |
| **4** | **Factor-of-$2\pi$ and measure-scaling drift** between `UnitAddTorus (Fin 3)` (period $1$, vol $1$), M1's `haarTorus3` (period $2\pi$, vol $1$), and physical `lebesgueTorus3` (period $2\pi$, vol $(2\pi)^3$). | Freeze `unitToTorus3` (from `AddCircle.equivAddCircle` + `AddCircle.homeomorphAddCircle` with nonzero-period proofs), prove `fourierCoeff3L1_eq_fourierCoeff3`, norm `Lp0Torus3`/`PeriodicW2p`/`PeriodicW2p0` directly on `lebesgueTorus3`, keep `parsevalEquivTorus3N` unitary on `haarTorus3N` with a separate `torusVol^(N/2)` scaling lemma, and note $L^p$ multiplier bounds are scaling-invariant. |
| **5** | **Fractional Sobolev $H^s \hookrightarrow L^q$ and 6D Sobolev $H^2(\mathbb{T}^6) \hookrightarrow L^6(\mathbb{T}^6)$ overhead**: Building general Besov/complex-interpolation machinery for fractional $H^s$ on $\mathbb{T}^3$ would bloat `SobolevTorus3.lean`. | Prove 3D $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ directly by smooth cutoff + M1's 3D Euclidean Sobolev; deduce 6D $H^2(\mathbb{T}^6) \hookrightarrow L^6(\mathbb{T}^6)$ in 4 lines by applying 3D $H^1 \hookrightarrow L^6$ iteratively in $x_1$ and $x_2$; and prove Lemma 1.2(3) compactness into $L^q_{x_1}(\mathbb{T}^3; H^\theta_{x_j}(\mathbb{T}^3; L^2_{X''_j}))$ via the diagonal Fourier multiplier $J_{x_j}^\theta$ + outer $L^2$–$L^6$ interpolation in $x_1$ ($s = 2 - 3/p$, decay $(1 + R^2)^{-3/(4p)}$). |
| **6** | **Weak derivative of $A^{1/2} u$ and $\sqrt{Q}$ when $Q$ vanishes on a positive-measure set**: Differentiating $\sqrt{Q}$ directly fails at $Q = 0$, and applying the Leibniz rule to $H_c = \|A^{1/2} u\|^2$ requires first proving `HasWeakPeriodicDeriv sqrtA_u (sqrtA_d1 i) i`. | Prove `hasWeakPeriodicDeriv_sqrtA_apply` first via M1's `fourierCoeff3_closedOp_comm` (`:492`), `ae_graph_of_fourierCoeff3_closedOp` (`:522`), and `fourierCoeff3_hasWeakPeriodicDeriv` (`:1321`), then apply the $H^1$ inner-product Leibniz rule into $W^{1, 3/2}$, differentiate $Q_\delta = \sqrt{Q + \delta^2} \in H^1$ for $\delta > 0$, and pass $\delta \downarrow 0$ via weak $H^1$-compactness using M1's Eq. (8A.9). |
| **7** | **Edge cases $N = 1$ ($N - 1 = 0$), spin `q = 2`, and `EReal` `sInf ∅`**: Nat subtraction `N - 1`, omitting fixed-particle spin `Fin q` in `ActiveFiberH` (breaking $N = 1, q = 2$), or using `Real.sInf_empty = 0` in `liebFunctional` can silently break identities. | Parameterize `PeriodicSpectralDecomp` by `m : ℕ` directly; include `Fin q` in `ActiveFiberH := lp (fun _ : 𝒜_+ × Fin q => L2AsTorus n q) 2` via `spinSpaceSplit 0` (exact `‖u(x)‖² = 1` for all $N \ge 1, q \in \{1, 2\}$); define `periodicPairDensity` for all `N : ℕ` (`0` for `N ≤ 1`); and give `gibbsFreeEnergy`/`liebFunctional` codomain `EReal` (`⊤` on empty set). |
| **8** | **Vendor port warnings & `TauCeti` R2 trust verification under strict `lakefile.toml` options**: `FormalChemPDE` enforces `autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`, and `maxSynthPendingDepth = 3`. | Both `PaperLib` files (`TorusGaussianWindow.lean`, `VectorTorusTransference.lean`) are compiled and axiom-audited first in Stage 0 (re-verifying the Step 2.0 isolated probe metrics on this checkout before Stage 1 begins), and the final audit stage checks both compiled declarations and plain `.lean` sources of every imported `TauCeti` module under `.lake/packages/TauCeti`. |
| **9** | **Implicit `TauCeti` rebuilds without R2 cache env vars**: Running bare `lake build` without `LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true` could trigger expensive local `TauCeti` compilation. | Document the exact `LAKE_CONFIG=scripts/lake-cache.toml LAKE_ARTIFACT_CACHE=true LEAN_NUM_THREADS=4` invocation in `MILESTONE2_ARCHITECTURE.md`, `DECISIONS.md`, and `README.md`, and verify cached zero-source-compile behavior in Stage 0 before starting Stage 1. |
