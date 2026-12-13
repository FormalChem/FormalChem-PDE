# FormalChemPDE Architecture & Milestone 1 Design Specification

This document specifies the build baseline, upstream audit dispositions, five-pillar mathematical architecture, Milestone 1 module interfaces, modular component decomposition, and verification gates for `FormalChemPDE`. It serves as the pre-implementation technical specification incorporating all reconciled findings from the dual independent pre-implementation design review ([DECISIONS.md](DECISIONS.md)).

Verified repository facts are explicitly separated from planned design specifications throughout this document.

---

## 1. Verified Toolchain & Build Reality

The following baseline facts were verified on the initial repository scaffold (2026-12-12):

| Item | Verified State |
|---|---|
| **Lean toolchain** (`lean-toolchain`) | `leanprover/lean4:v4.36.0` |
| **Mathlib pin** (`lakefile.toml`, `lake-manifest.json`) | `leanprover-community/mathlib4`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (exact `v4.36.0` tag) |
| **Lake compiler options** (`lakefile.toml`) | `pp.unicode.fun = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`, `warn.sorry = true`, `warningAsError = true`, `platformIndependent = true` |
| **Lean 4.36 module system** | Active in all library files (`module`, `public import`, `public section`), verified on `FormalChemPDE.lean` and `FormalChemPDE/Basic.lean` |
| **Prebuilt cache state** | `lake exe cache get` unpacked 9,117 prebuilt `.olean` files locally without building Mathlib from source; `lake build` succeeded with 0 warnings |
| **Direct dependencies** | `mathlib` only during Milestone 1 (zero external non-Mathlib packages) |
| **Build environment** | Standard CPU/RAM workstation build (no GPU required) |

### Verified Mathlib `fc4f59e5` API Facts Relevant to Milestone 1

Direct inspection of `.lake/packages/mathlib` confirmed the following API details that constrain Milestone 1 design:

1. **Smooth vs. real-analytic test functions (`ContDiff ℝ ∞` vs. `⊤ = ω`)**: In Mathlib `fc4f59e5`, `ContDiff ℝ ⊤ φ` means **real-analytic** (`⊤ = ω : WithTop ℕ∞`), which forces any compactly supported `φ` on $\mathbb{R}^{3N}$ ($N \ge 1$) to vanish identically (`φ = 0`). Smooth ($C^\infty$) test functions MUST use **`ContDiff ℝ ∞ φ`** everywhere. Distributional uniqueness and pushing dual annihilation to a.e. vanishing are directly supported by `ae_eq_zero_of_integral_contDiff_smul_eq_zero` in `Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean`.
2. **Inner-product linearity convention**: Mathlib's `inner ℂ x y` (`⟪x, y⟫_ℂ`) is conjugate-linear in the first argument and $\mathbb{C}$-linear in the second argument. This matches the standard quantum-mechanics bra-ket convention $\langle \Phi, \Psi \rangle = \int \overline{\Phi}\Psi$. Consequently, for fixed $\Psi \in V$, the dual pairing $\Phi \mapsto \langle (\widehat{h} - c)\Psi, \Phi \rangle$ is $\mathbb{C}$-linear in $\Phi$ and lands directly in `StrongDual ℂ V` without conjugate-dual wrappers.
3. **Unbounded self-adjoint operators**: `Mathlib/Analysis/InnerProductSpace/LinearPMap.lean` provides `E →ₗ.[𝕜] F`, `LinearPMap.IsFormalAdjoint`, `LinearPMap.adjoint` (`T†`), `IsSelfAdjoint A ↔ A† = A`, `IsSelfAdjoint.dense_domain`, `IsSelfAdjoint.isClosed`, `mem_adjoint_domain_of_exists`, and `adjoint_apply_eq` over `RCLike 𝕜` (including `ℂ`).
4. **Lax–Milgram scalar restriction**: `Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean` is specialized to `ℝ` (`V ≃L[ℝ] V`). For complex Hermitian coercive sesquilinear forms on a complex Hilbert space $V$, Milestone 1 proves the complex Friedrichs / Riesz representation theorem directly using `InnerProductSpace.toDual ℂ V` (re-endowing $V$ with the equivalent shifted form inner product $q_\gamma$, or proving complex Riesz / Lax–Milgram directly in ~40 lines via `toDual ℂ V`, `AntilipschitzWith`, and closed range).
5. **Measure-preserving splits, IBP, Sobolev $L^6$, and multi-dimensional torus Fourier primitives**:
   - Coordinate splits: `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp` (`Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean:124`) and `MeasureTheory.volume_preserving_piFinSuccAbove` (`Mathlib/MeasureTheory/Constructions/Pi.lean:821`).
   - Integration by parts & mollification: `Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean:195`, `Mathlib/Analysis/Calculus/BumpFunction/Convolution.lean`, and `Lp.dense_hasCompactSupport_contDiff` (`Mathlib/Analysis/Normed/Lp/SmoothApprox.lean:101`).
   - 3D Sobolev inequality: `eLpNorm_le_eLpNorm_fderiv_of_eq` (`Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean:602`).
   - Torus Fourier basis: `mFourierCoeff` (`Mathlib/Analysis/Fourier/AddCircleMulti.lean:251`) and `UnitAddTorus.mFourierBasis` (`AddCircleMulti.lean:270`), together with `Lp.simpleFunc.denseRange` (`SimpleFuncDenseLp.lean:705`), `integral_inner`, `Mathlib/Analysis/Normed/Lp/lpSpace.lean` (`lp`), and `Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean`.

---

## 2. External Practice Disposition (Upstream Audit)

Six Apache-2.0 Lean 4 repositories were audited for reuse, selective porting, or architectural reference. Full provenance metadata is maintained in [THIRD_PARTY.md](THIRD_PARTY.md).

| Upstream Repository | Verified Tag / Commit | Upstream Toolchain | Audited Modules | Disposition | Rationale & Risk Control |
|---|---|---|---|---|---|
| `TauCetiProject/TauCeti` | `v4.36.0` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`) | Lean `v4.36.0`, Mathlib `fc4f59e5` | `LinearPMap/KatoRellich.lean`, `HessianMultiplier.lean`, `MihlinHormander.lean`, `Sobolev/RellichKondrachov.lean`, `Fredholm/*`, `LaplacianH2Space` | **`pilot-verify-M2`** | Exact toolchain match. Milestone 1 stays pure Mathlib to preserve fast incremental builds and zero external dependency overhead; Milestone 2 will pilot adding `TauCeti v4.36.0` (subject to R2 `.olean` cache verification and axiom audit) or selectively port needed modules. |
| `google-deepmind/formal-papers` (`PaperLib`) | `main` (`6fbdced1be1cb1154052f19f5ca64052e32dc819`); tag `v4.36.0` (`73c76b4ba5589d4214cc55baeacc7d3984d29c86`) | Lean `v4.36.0`, Mathlib `fc4f59e5` | `PeriodicSobolev/*`, `UniformTorusMihlin.lean`, `ClosedFormSemigroup.lean`, `WholeSpaceSchrodinger/RellichPotential.lean` | **`selective-port` (M2+)** | **Verified risk**: `PaperLib`'s own audit script permits `@[megatheorem]` (`*.megatheoremAx`). Policy: never add `PaperLib` as a blanket dependency; selectively port and independently axiom-audit only zero-`megatheorem` modules in Milestone 2+. |
| `scottnarmstrong/EllipticRegularityLean` | `main` (`1e29da02bcc6e3c2359a5b8e0559e76d02ec4002`) | Lean `v4.35.0-rc2` | `CZStatements/*`, `PDEFoundation/*` | **`reference-only` / `selective-port` (M2–M3)** | Different Lean toolchain (`v4.35.0-rc2`). Use as proof reference or selectively port Calderón–Zygmund / PDE utilities to `v4.36.0`. |
| `scottnarmstrong/EscauriazaSereginSverak` | `main` (`ae1a0e46086b9b16179dea76b41da10b01845151`) | Lean `v4.35.0-rc2` | `ESS/Linear/BU*`, `ESS/Endpoint/*` | **`reference-only` / `selective-port` (M3–M4)** | Different Lean toolchain (`v4.35.0-rc2`). Reference for Carleman / backward-uniqueness weight bookkeeping (extended to $3N$-dim Garrigue UCP in M3) and Gaussian heat-kernel bounds (M4). |
| `openai/math` | `231fff3d84657fd4e36282e32c099d048bbe6b68` (PRs `#275`, `#263`) | Lean `v4.34.1` | `OAI/Analysis/CoulombRadii/FormDomain/{RegularizedHardyField,HardyMollifier,...}.lean`; `CoulombIonization/FormDomain/{Forms,SobolevVector,...}.lean` | **`clean-room adaptation` (M1)** | Different Lean toolchain (`v4.34.1` -> `v4.36.0` `module` system requires clean-room implementation from source, not drop-in `.olean` reuse). Attributed clean-room adaptation of the regularized vector-field divergence 3D Hardy inequality and Coulomb form-domain architecture in Milestone 1. |
| `scatterer/lieb-oxford-lean-archive` | Tag `v1.1` (tag object `965230d0a0d5d3b6534408272d8e0878a110944f`, dereferenced commit `c44dd4d51b3d2249c03f167463e917bb937f8d40`; Pálsson `arXiv:2612.12980`) | Lean `v4.36.0`, Mathlib `fc4f59e5` | `LO1486_Quantum.lean`, `LO1486_Coulomb.lean`, `LO1486_CoulombPot.lean` | **`reference-only` / `selective-port` (M1+)** | Exact toolchain match. Reference and selective adaptation of `ℝ≥0∞`-valued singular pair Coulomb repulsion integrals, spinor indexing, and marginal density conventions. |
| `leanprover-community/mathlib4` | `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) | Lean `v4.36.0` | Core analysis, measure theory, Hilbert spaces, `LinearPMap`, `lp`, Sobolev, Fourier | **`adopted`** | Sole direct Lake dependency in Milestone 1. |

---

## 3. Five-Pillar Architecture & Dependency DAG

`FormalChemPDE` is structured as five vertically integrated pillars spanning $\mathbb{R}^{3N}$ and $\mathbb{T}^{3N}$ many-body quantum PDE theory:

- **Pillar A (Milestone 1)**: $\mathbb{R}^{3N}$ antisymmetric Sobolev space $H^1_{\mathrm{as}}$, coordinatewise 3D Sobolev $L^6_{x_j} L^2_{X'_j}$ inequality for the full potential space $\mathcal{V} = L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$, continuous 3D nuclear & pair Hardy form bounds, multi-center continuous Coulomb self-adjoint Hamiltonians via closed semibounded quadratic forms (Friedrichs–KLMN), and continuous Theorem 4E(1) two-state quotient Hilbert HK stability over full $L^{3/2} + L^\infty$ with $N \ge 1$ and explicit `IsGroundState` (carrying only `HasUniqueContinuation` as the explicit deferred hypothesis later discharged by Pillar C). The physical-space and all-mode Fourier $\mathbb{T}^3$ fiber-operator square identity (8A.9) is also built in Milestone 1 to establish the periodic Fourier Hilbert layer early.
- **Pillar B (Milestone 2)**: Periodic $\mathbb{T}^3$ Sobolev spaces, Rellich–Kondrachov compactness, periodic $L^p$ Mihlin–Calderón–Zygmund isomorphism ($-\frac{1}{2}\Delta : W^{2,p}_0(\mathbb{T}^3) \xrightarrow{\sim} L^p_0(\mathbb{T}^3)$), general unbounded spectral square-root construction $A \mapsto A^{1/2}$ (feeding directly into `NonnegSelfAdjointWithSqrt`), and full continuous Theorem 8A (global $L^p_0$ and $H^2(\mathbb{T}^{3N})$ a priori bounds) and Theorem 8B(1)–(2),(4) (global finite-temperature real-analytic diffeomorphism, complete global ensemble $v$-representability $\mathcal{V}_{\mathrm{ens}}^+(\lambda) = \mathcal{W}_+$, and primal $L^2$ Moreau–Yosida $L^p_0$ convergence).
- **Pillar C (Milestone 3)**: Garrigue's 3D many-body ($3N$-dim) coordinatewise $L^p_{\mathrm{loc}}$ ($p > 2$) Carleman unique continuation theorem, discharging the `HasUniqueContinuation` hypotheses carried by Pillar A (Theorem 4E(1)) and Pillar B (Theorems 8B(2)–(4)).
- **Pillar D (Milestone 4)**: Singular 3D Coulomb periodic torus Brownian-bridge Feynman–Kac strict positivity ($\min_{\mathbb{T}^3}\rho_v > 0$, positivity-improving semigroup $e^{-H_v^\lambda}$), closing the interacting $N = 2$ spin-singlet global real-analytic pure-state diffeomorphism in Theorem 8B(3).
- **Pillar E (Milestone 5)**: Fermionic antisymmetry-preserving many-body Agmon exponential decay, Simon C.1.2 $3N$-dim Kato-class subsolution bounds, Goto radial virial log-convexity, and Theorems 4F / 8C spectral-degeneracy geometry.

```mermaid
flowchart TD
    M0["Step 0: Lean v4.36.0 + Mathlib fc4f59e5 Scaffold"]
    PA["Pillar A (M1): R^3N H1_as, L6/L3_2+Linf, 3D Hardy, Friedrichs-KLMN Coulomb H, Thm 4E(1) under UCP"]
    F8A9["M1 Early Periodic Core: Physical-Space & All-Mode T^3 Parseval Square Identity (8A.9)"]
    PB["Pillar B (M2): T^3 Sobolev, Rellich-Kondrachov, Periodic L^p CZ, Thm 8A & 8B(1,2,4)"]
    PC["Pillar C (M3): Garrigue 3N-dim Coordinatewise L^p_loc (p>2) Carleman UCP"]
    PD["Pillar D (M4): Singular 3D Coulomb T^3 Brownian-Bridge Feynman-Kac Positivity"]
    PE["Pillar E (M5): Fermionic Agmon Decay, Simon C.1.2, Goto Virial, Thm 4F & 8C"]

    U4E["Unconditional Thm 4E(1) on R^3"]
    U8AB["Unconditional Thm 8A & 8B(1,2,4) on T^3"]
    U8B3["Unconditional N=2 Singlet Diffeomorphism Thm 8B(3)"]
    U4F8C["Unconditional Thm 4F & 8C"]

    M0 --> PA
    M0 --> F8A9
    PA --> PB
    F8A9 --> PB
    PA --> PC
    PB --> PC
    PA --> PD
    PB --> PD
    PA --> PE
    PB --> PE
    PC --> PE

    PA --> U4E
    PC --> U4E
    PB --> U8AB
    PC --> U8AB
    PB --> U8B3
    PC --> U8B3
    PD --> U8B3
    PE --> U4F8C
```

---

## 4. Milestone 1 Detailed Mathematical & Module Specification

Milestone 1 targets complete, zero-`sorry`, zero-custom-axiom formalization of Pillar A plus physical-space Eq. (8A.9) using only Mathlib `fc4f59e5`. Every `.lean` file uses Lean 4.36's `module` header (`module`, `public import`, `public section`).

### 4.1 Configuration Space & Many-Body $H^1(\mathbb{R}^{3N})$ (`FormalChemPDE/ManyBody/Config.lean`, `SobolevH1.lean`)

**Mathematical Objects & Lean Types**:
- **Single-particle and $N$-particle configuration spaces**:
  ```lean
  abbrev Pos3 := EuclideanSpace ℝ (Fin 3)
  abbrev Config (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin 3)
  ```
  Equipped with Lebesgue volume measure `MeasureTheory.volume`.
- **Measure-preserving coordinate splits & singular null sets (`Config.lean`)**:
  - Coordinate projection `particlePos (i : Fin N) (X : Config N) : Pos3` extracts $x_i \in \mathbb{R}^3$.
  - For `N = n + 1`, explicitly construct the coordinate split equivalence `Config.equivSplit (i : Fin (n + 1)) : Config (n + 1) ≃ᵐ (Pos3 × Config n)` by composing `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp` (`Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean:124`) with `MeasureTheory.volume_preserving_piFinSuccAbove` (`Mathlib/MeasureTheory/Measure/Constructions/Pi.lean:821`), and export its `MeasurePreserving` theorem (`Config.volume_preserving_equivSplit`).
  - Export Tonelli / Fubini marginal-density well-definedness on $L^2$ equivalence classes: if $f =^{\text{a.e.}} g$ on `Config (n + 1)`, then for a.e. $x \in \mathrm{Pos3}$, $\int_{\mathrm{Config}\,n} \|f(x, Y)\|^2\,dY = \int_{\mathrm{Config}\,n} \|g(x, Y)\|^2\,dY$.
  - Export explicit **measure-zero proofs** for nuclear centers $\{X : \mathrm{Config}\,N \mid \mathrm{particlePos}\,i\,X = R_a\}$ and pair diagonals $\{X : \mathrm{Config}\,N \mid \mathrm{particlePos}\,i\,X = \mathrm{particlePos}\,j\,X\}$ ($i \neq j$), formally justifying Lean's `0⁻¹ = 0` division convention in singular Coulomb / Hardy integrals.
- **Spin fiber**:
  ```lean
  abbrev SpinSpace (N q : ℕ) := EuclideanSpace ℂ (Fin N → Fin q)
  ```
  Choosing `Fin N → Fin q` as the index type avoids `Fin (q ^ N)` encoding/decoding when defining particle permutations.
- **Ambient $L^2$ Hilbert space**:
  ```lean
  abbrev L2ManyBody (N q : ℕ) := MeasureTheory.Lp (SpinSpace N q) 2 (volume : Measure (Config N))
  ```
- **Weak partial derivatives (using $C^\infty$, NOT real-analytic `⊤`)**: For $u \in L^2(\mathbb{R}^{3N}; E)$ and index $k = (i, b) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,3$, `HasWeakPartialDeriv u k g` holds for $g \in L^2(\mathbb{R}^{3N}; E)$ iff for every real **smooth** compactly supported test function $\varphi : \mathrm{Config}\,N \to \mathbb{R}$ satisfying **`ContDiff ℝ ∞ φ ∧ HasCompactSupport φ`** (CRITICAL: `∞`, NEVER `⊤ = ω` which is real-analytic in Mathlib `fc4f59e5` and forces compactly supported `φ = 0` for $N \ge 1$!):
  $$\int_{\mathbb{R}^{3N}} (\partial_k \varphi)(X) \cdot u(X)\,dX = -\int_{\mathbb{R}^{3N}} \varphi(X) \cdot g(X)\,dX,$$
  where $\partial_k \varphi(X) = \mathrm{fderiv}\,\mathbb{R}\,\varphi\,X\,(e_k)$.
- **Uniqueness of weak derivatives**: Proved directly via Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero` (`Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean`), applied componentwise to `g₁ - g₂`.
- **Sobolev space $H^1(\mathbb{R}^{3N}; E)$ & Hilbert direct-sum graph norm**:
  Define `SobolevH1 N q` as the bundled subtype of `L2ManyBody N q` equipped with weak partial derivatives `grad u : Fin N × Fin 3 → L2ManyBody N q` satisfying `HasWeakPartialDeriv u k (grad u k)`.
  - **Hilbert direct-sum graph norm (`WithLp 2` / `PiLp 2`)**: Embed `SobolevH1 N q` into the genuine Hilbert direct sum
    ```lean
    abbrev H1GraphAmbient (N q : ℕ) :=
      WithLp 2 (L2ManyBody N q × PiLp 2 (fun _ : Fin N × Fin 3 => L2ManyBody N q))
    ```
    (explicitly NOT bare `Prod` with sup-norm!). The graph map $u \mapsto \mathrm{WithLp.toLp}\,2\,(u, \mathrm{WithLp.toLp}\,2\,(\mathrm{grad}\,u))$ induces the exact $H^1$ inner product
    $$\langle u, v \rangle_{H^1} := \langle u, v \rangle_{L^2} + \sum_{k : \mathrm{Fin}\,N \times \mathrm{Fin}\,3} \langle \partial_k u, \partial_k v \rangle_{L^2}$$
    and is an isometric linear embedding onto a closed subspace (closedness follows immediately from $L^2$-continuity of the $C_c^\infty$ test-function pairing), yielding `CompleteSpace (SobolevH1 N q)` and `InnerProductSpace ℂ (SobolevH1 N q)` directly.
- **Explicit Density & Regularization Deliverables**:
  1. **$L^2$ translation continuity**: For every $u \in L^2(\mathbb{R}^{3N}; E)$, $\|u(\cdot + h) - u\|_{L^2} \to 0$ as $h \to 0$ (proved via `Lp.dense_hasCompactSupport_contDiff` combined with uniform continuity of compactly supported continuous functions $C_c$).
  2. **Cutoff Leibniz rule for weak derivatives**: For any $\chi \in C_c^\infty(\mathbb{R}^{3N}; \mathbb{R})$ (`ContDiff ℝ ∞ χ ∧ HasCompactSupport χ`) and $u \in H^1$, $\chi u \in H^1$ with weak derivative $\partial_k(\chi u) = (\partial_k \chi) u + \chi (\partial_k u)$ (using `Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean:195` for smooth product differentiation and IBP).
  3. **Mollifier commutation & $L^2$ convergence**: For a standard Friedrichs mollifier $\eta_\delta$ (`ContDiffBump`) and $u \in H^1$, $\partial_k(\eta_\delta * u) = \eta_\delta * (\partial_k u)$ (using `IntegrationByParts.lean:195` + Fubini), and $\|\eta_\delta * w - w\|_{L^2} \to 0$ as $\delta \downarrow 0$ for all $w \in L^2$ (via $L^2$ translation continuity + Minkowski / Jensen).
  4. **Smooth compactly supported density (`dense_smoothCompactSupport_H1`)**: Combining radial smooth cutoffs $\chi_R u$ with Friedrichs mollification $\eta_\delta * (\chi_R u)$ yields a sequence in $C_c^\infty(\mathbb{R}^{3N}; E)$ (`ContDiff ℝ ∞ ∧ HasCompactSupport`) converging to $u$ in $H^1$ norm. Corollaries:
     - `dense_H1_in_L2 : Dense (Set.range (SobolevH1.toL2 : SobolevH1 N q → L2ManyBody N q))`.
     - Continuous estimates on $H^1$ (3D Hardy in `Hardy3D.lean` and coordinatewise 3D Sobolev $L^6$ in `SobolevL6.lean`) reduce cleanly to $C_c^\infty$ wavefunctions.

### 4.2 Antisymmetric Subspace & One-Body Marginal Density (`FormalChemPDE/ManyBody/Antisymmetric.lean`)

**Mathematical Objects & Lean Signatures**:
- **Simultaneous space-spin permutation action**: For $\pi \in \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,N)$, define the measure-preserving linear isometry `permConfig π : Config N ≃ₗᵢ[ℝ] Config N` permuting particle indices, and the unitary spin permutation `permSpin π : SpinSpace N q ≃ₗᵢ[ℂ] SpinSpace N q`. This induces a unitary representation `permL2 π : L2ManyBody N q ≃ₗᵢ[ℂ] L2ManyBody N q`:
  $$(U_\pi \Psi)(X; \sigma) = \Psi(\pi^{-1} X; \pi^{-1}\sigma),$$
  which commutes with the total gradient norm ($\partial_{(\pi i, b)} (U_\pi \Psi) = U_\pi (\partial_{(i, b)} \Psi)$) and hence lifts to a unitary representation `permH1 π : SobolevH1 N q ≃ₗᵢ[ℂ] SobolevH1 N q`.
- **Antisymmetrization projector**:
  $$P_{\mathrm{as}} := \frac{1}{N!} \sum_{\pi \in S_N} \mathrm{sign}(\pi)\, U_\pi$$
  proved to be a self-adjoint orthogonal projection (`P_as ∘ P_as = P_as`, `P_as† = P_as`, `‖P_as‖ ≤ 1`) on both `L2ManyBody N q` and `SobolevH1 N q`.
- **Antisymmetric Hilbert spaces, closedness, completeness, & density**:
  - Prove `IsClosed (Set.range P_as)` on both `L2ManyBody N q` and `SobolevH1 N q` by identifying `Set.range P_as = LinearMap.ker (ContinuousLinearMap.id ℂ _ - P_as)` (since $P_{\mathrm{as}}^2 = P_{\mathrm{as}}$ and $\mathrm{id} - P_{\mathrm{as}}$ is continuous).
  - Define `L2As N q` := closed subspace `Submodule.range P_as` (with exported `CompleteSpace (L2As N q)` and `InnerProductSpace ℂ (L2As N q)` instances).
  - Define `H1As N q` := closed subspace `{ Ψ : SobolevH1 N q // ∀ π, permH1 π Ψ = (Equiv.Perm.sign π : ℂ) • Ψ }` (proved equal to `Submodule.range P_as_H1`, with exported `CompleteSpace (H1As N q)` and `InnerProductSpace ℂ (H1As N q)` instances).
  - **Density (`dense_H1As_in_L2As`)**: Explicitly prove `Dense (Set.range (H1As.toL2As : H1As N q → L2As N q))` using the fact that `P_as` maps `SobolevH1 N q` continuously onto `H1As N q` and surjectively onto `L2As N q`, combined with `dense_H1_in_L2` (`P_as (toL2 u) = toL2As (P_as_H1 u)`).
- **One-body marginal density**: For $N \ge 1$ (`N = n + 1`) and $\Psi \in L^2_{\mathrm{as}}(\mathbb{R}^{3N}; \mathbb{C}^{q^N})$, using `Config.volume_preserving_equivSplit` and Tonelli well-definedness on $L^2$ equivalence classes from `Config.lean`, define the nonnegative measurable function $\rho_\Psi : \mathrm{Pos3} \to \mathbb{R}_{\ge 0}$ (and its `L¹` element `marginalDensity Ψ : Lp ℝ 1 volume`) by:
  $$\rho_\Psi(x) := N \int_{\mathbb{R}^{3(N-1)}} \|\Psi(x, Y)\|_{\mathrm{Spin}}^2\,dY.$$
  Key theorems:
  - `marginalDensity_nonneg : ∀ᵐ x, 0 ≤ ρ_Ψ x`
  - `marginalDensity_integral : ∫ x, ρ_Ψ x = (N : ℝ) * ‖Ψ‖_L2 ^ 2` (by Tonelli / Fubini)
  - `oneBodyPotential_pairing_eq_density_integral`: for any measurable $h : \mathrm{Pos3} \to \mathbb{R}$ with $h(x_j)\|\Psi(X)\|^2 \in L^1(\mathbb{R}^{3N})$ for all $j$ (or in `ℝ≥0∞` for $h \ge 0$), antisymmetry forces all $N$ coordinates to contribute equally:
    $$\sum_{j=1}^N \int_{\mathbb{R}^{3N}} h(x_j)\,\|\Psi(X)\|^2\,dX = \int_{\mathbb{R}^3} h(x)\,\rho_\Psi(x)\,dx.$$

### 4.3 Coordinatewise 3D Sobolev $L^6$ Bound & Full Potential Space $\mathcal{V} = L^{3/2} + L^\infty$ (`FormalChemPDE/ManyBody/SobolevL6.lean`)

To avoid deferring the full potential space $\mathcal{V} = L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$ of Theorem 4E(1) past Milestone 1, `SobolevL6.lean` sits in Layer 2 (directly atop `Config.lean` and `SobolevH1.lean`) and leverages Mathlib's `Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`.

**Core Theorems & Deliverables**:
1. **Coordinatewise 3D Sobolev inequality (`sobolev_L6_L2_coord`)**: For every $N \ge 1$, every $j \in \mathrm{Fin}\,N$, and every $\Phi \in H^1(\mathbb{R}^{3N}; \mathrm{SpinSpace}\,N\,q)$, there exists a universal 3D Sobolev constant $S > 0$ (obtained by instantiating `eLpNorm_le_eLpNorm_fderiv_of_eq` at $p = 2, n = 3, p' = 6$ in `Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean:602`, without relying on `@[no_expose]` internal constant names) such that the $x_j$-marginal slice norm $g_j(x_j) := \bigl(\int_{\mathbb{R}^{3(N-1)}} \|\Phi(x_j, X'_j)\|_{\mathrm{Spin}}^2\,dX'_j\bigr)^{1/2}$ satisfies $g_j \in L^6(\mathbb{R}^3)$ and:
   $$\|\Phi\|_{L^6_{x_j} L^2_{X'_j}} := \left(\int_{\mathbb{R}^3} \left(\int_{\mathbb{R}^{3(N-1)}} \|\Phi(x_j, X'_j)\|^2\,dX'_j\right)^3 dx_j\right)^{1/6} \le S\,\|\nabla_{x_j}\Phi\|_{L^2(\mathbb{R}^{3N})}.$$
   *Proof plan*: For $\Phi \in C_c^\infty(\mathbb{R}^{3N}; \mathrm{SpinSpace}\,N\,q)$, apply Mathlib's 3D Sobolev inequality (`SobolevInequality.lean`) on each fixed $X'_j$-slice to get $\|\Phi(\cdot, X'_j)\|_{L^6(\mathbb{R}^3)}^2 \le S^2 \|\nabla_{x_j}\Phi(\cdot, X'_j)\|_{L^2(\mathbb{R}^3)}^2$, integrate over $X'_j \in \mathbb{R}^{3(N-1)}$ using Minkowski's integral inequality for $L^3(\mathbb{R}^3)$ ($\bigl\|\int \|\Phi(\cdot, X'_j)\|^2\,dX'_j\bigr\|_{L^3_{x_j}} \le \int \|\Phi(\cdot, X'_j)\|_{L^6_{x_j}}^2\,dX'_j$), and extend to all $\Phi \in H^1(\mathbb{R}^{3N})$ via `dense_smoothCompactSupport_H1` and Fatou's lemma.
2. **Full potential space $\mathcal{V} = L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$ (modulo a.e. equality) & exact form bound**:
   Define `PotentialSpaceV` as the real vector space of **a.e.-equivalence classes** (`Pos3 →ₘ[volume] ℝ`, i.e., `AEEqFun` modulo a.e. equality, so null-supported functions such as $\mathbf{1}_{\{0\}}$ are $0$ in `PotentialSpaceV` before quotienting by constants!) admitting a decomposition $h =^{\text{a.e.}} b + d$ with $b \in L^{3/2}(\mathbb{R}^3; \mathbb{R})$ (`MemLp b (3/2) volume`) and $d \in L^\infty(\mathbb{R}^3; \mathbb{R})$ (`MemLp d ⊤ volume`). By Hölder's inequality with conjugate exponents $(3/2, 3)$ on $x_j$ applied to $|b(x_j)| \cdot g_j(x_j)^2$, derive for every $h = b + d \in \mathcal{V}$ and every $\Phi \in H^1(\mathbb{R}^{3N})$:
   - Integrability: $h(x_j)\|\Phi(X)\|^2 \in L^1(\mathbb{R}^{3N})$ for every $j \in \mathrm{Fin}\,N$;
   - Explicit form bound:
     $$\sum_{j=1}^N \int_{\mathbb{R}^{3N}} |h(x_j)|\,\|\Phi(X)\|^2\,dX \le S^2 \|b\|_{L^{3/2}}\|\nabla_X \Phi\|_{L^2}^2 + N \|d\|_{L^\infty}\|\Phi\|_{L^2}^2;$$
   - Infinitesimal ($\forall \eta > 0$) relative form-boundedness: splitting $b = b\mathbf{1}_{|b| > R} + b\mathbf{1}_{|b| \le R}$ with $\|b\mathbf{1}_{|b| > R}\|_{L^{3/2}} \to 0$ as $R \to \infty$ (by dominated convergence) proves that **every** $h \in L^{3/2} + L^\infty$ has KLMN relative form bound $0$ with respect to $-\frac{1}{2}\Delta_X$.
3. **Local integrability for Theorem 4E(1) separation (`potential_mul_H1_mem_L1loc`)**:
   For every $h = b + d \in L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$, $c \in \mathbb{R}$, and $\Psi \in H^1(\mathbb{R}^{3N})$, prove
   $$(\widehat{h} - c)\Psi \in L^{6/5}_{\mathrm{loc}}(\mathbb{R}^{3N}; \mathrm{SpinSpace}\,N\,q) \subset L^1_{\mathrm{loc}}(\mathbb{R}^{3N}; \mathrm{SpinSpace}\,N\,q),$$
   via Hölder $(3/2, 6) \to 6/5$ in $x_j$ (since $b \in L^{3/2}(\mathbb{R}^3)$ and $\Phi \in L^6_{x_j} L^2_{X'_j}$) combined with Cauchy–Schwarz on compact balls $B_R^{3(N-1)}$ in $X'_j$ (plus $d \in L^\infty$ and $\Psi \in L^2 \subset L^1_{\mathrm{loc}}$).
4. **Exact Theorem 4E(1) constant $M_k$**:
   Export the exact bound constant for $v_k = b_k + d_k \in L^{3/2} + L^\infty$, $\lambda \ge 0$, and energy $E_k \in \mathbb{R}$:
   $$M_k := \max\left\{\frac{1}{2} + S^2 \|b_k\|_{L^{3/2}} + \lambda (N - 1),\;\; N \|d_k\|_{L^\infty} + \lambda \binom{N}{2} + |E_k|\right\},$$
   matching the companion 3D Coulomb Hohenberg–Kohn stability manuscript verbatim.

### 4.4 Continuous 3D Nuclear & Inter-Electron Hardy Inequalities (`FormalChemPDE/Coulomb/Hardy3D.lean`)

*Proof technique implemented via clean-room, attributed adaptation from `openai/math` (`RegularizedHardyField.lean`, `HardyMollifier.lean`, Apache-2.0) to Lean `v4.36.0` `module` syntax and lifted to $N$-particle spinor $H^1(\mathbb{R}^{3N})$. Depends ONLY on `Config.lean` and `SobolevH1.lean` (no dependency on antisymmetry or marginal density).*

**Proof Architecture (Zero Singular Integrals Until Monotone Convergence)**:
1. **Regularized 3D vector field**: For $\varepsilon > 0$ and $r \in \mathbb{R}^3$, define
   $$F_\varepsilon(r) := \frac{r}{|r|^2 + \varepsilon} \in C^\infty(\mathbb{R}^3; \mathbb{R}^3).$$
   Direct differentiation gives the exact pointwise inequalities:
   $$\operatorname{div}_r F_\varepsilon(r) = \frac{|r|^2 + 3\varepsilon}{(|r|^2 + \varepsilon)^2} \ge \frac{1}{|r|^2 + \varepsilon}, \qquad |F_\varepsilon(r)|^2 = \frac{|r|^2}{(|r|^2 + \varepsilon)^2} \le \frac{1}{|r|^2 + \varepsilon}.$$
2. **Smooth compactly supported single-coordinate bound**: For $\Phi \in C_c^\infty(\mathbb{R}^{3N}; \mathrm{SpinSpace}\,N\,q)$ (`ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ`), any $i \in \mathrm{Fin}\,N$, any shift $c \in \mathbb{R}^3$, and any $\varepsilon > 0$, applying 1D FTC (`integral_deriv_eq_zero` on compact support) in each of the 3 components of $x_i$ yields $\int_{\mathbb{R}^3} \operatorname{div}_{x_i}(F_\varepsilon(x_i - c)\|\Phi(X)\|^2)\,dx_i = 0$. Expanding the divergence and applying Cauchy–Schwarz gives:
   $$\int_{\mathbb{R}^{3N}} \frac{\|\Phi(X)\|^2}{|x_i - c|^2 + \varepsilon}\,dX \le 2\left(\int_{\mathbb{R}^{3N}} \frac{\|\Phi(X)\|^2}{|x_i - c|^2 + \varepsilon}\,dX\right)^{1/2} \|\nabla_{x_i}\Phi\|_{L^2},$$
   hence the uniform-in-$\varepsilon$ bound:
   $$\int_{\mathbb{R}^{3N}} \frac{\|\Phi(X)\|^2}{|x_i - c|^2 + \varepsilon}\,dX \le 4\|\nabla_{x_i}\Phi\|_{L^2}^2.$$
3. **Extension to all $\Phi \in H^1(\mathbb{R}^{3N})$**: For fixed $\varepsilon > 0$, the weight $(|x_i - c|^2 + \varepsilon)^{-1} \le \varepsilon^{-1}$ is bounded, so the left-hand side is continuous in $L^2$; density of $C_c^\infty$ in $H^1$ (`dense_smoothCompactSupport_H1`) extends the $\varepsilon$-regularized inequality to all $\Phi \in H^1(\mathbb{R}^{3N})$ directly.
4. **Monotone convergence $\varepsilon \downarrow 0$**: Using the measure-zero proof for $\{x_i = c\}$ from `Config.lean` (justifying Lean's `0⁻¹ = 0` convention a.e.) and applying `MeasureTheory.lintegral_iSup` along $\varepsilon_n = (n + 1)^{-1} \downarrow 0$ yields the exact singular 3D Hardy inequality in `ℝ≥0∞` (and `Integrable` + `ℝ` integral):
   ```lean
   theorem hardy3D_shifted (Φ : SobolevH1 N q) (i : Fin N) (c : Pos3) :
       Integrable (fun X => ‖Φ X‖ ^ 2 / ‖particlePos i X - c‖ ^ 2) volume ∧
       ∫ X, ‖Φ X‖ ^ 2 / ‖particlePos i X - c‖ ^ 2 ≤ 4 * ‖gradParticle Φ i‖_L2 ^ 2
   ```
5. **Inter-electron pair Hardy ($i \neq j$)**: Fixing $x_j$ via Fubini (`Config.volume_preserving_equivSplit`) and setting $c = x_j$ in the $x_i$-fiber (applying step 2 on $C_c^\infty$ with $c = x_j$ before integrating over $x_j$, then extending by $H^1$-density, measure-zero of the diagonal $\{x_i = x_j\}$, and monotone convergence) gives:
   $$\int_{\mathbb{R}^{3N}} \frac{\|\Phi(X)\|^2}{|x_i - x_j|^2}\,dX \le 4\|\nabla_{x_i}\Phi\|_{L^2}^2, \qquad \int_{\mathbb{R}^{3N}} \frac{\|\Phi(X)\|^2}{|x_i - x_j|^2}\,dX \le 2\bigl(\|\nabla_{x_i}\Phi\|_{L^2}^2 + \|\nabla_{x_j}\Phi\|_{L^2}^2\bigr).$$
6. **$\varepsilon$-form bounds & exact summed repulsion bound**: Applying Cauchy–Schwarz and Young's inequality $2ab \le \varepsilon a^2 + \varepsilon^{-1} b^2$ yields:
   - Single-center $\varepsilon$-form bound ($\forall \varepsilon > 0$):
     $$\int_{\mathbb{R}^{3N}} \frac{\|\Phi(X)\|^2}{|x_i - c|}\,dX \le 2\|\nabla_{x_i}\Phi\|_{L^2}\|\Phi\|_{L^2} \le \varepsilon\|\nabla_{x_i}\Phi\|_{L^2}^2 + \varepsilon^{-1}\|\Phi\|_{L^2}^2.$$
   - Pair $\varepsilon$-form bound ($\forall i \neq j, \varepsilon > 0$):
     $$\int_{\mathbb{R}^{3N}} \frac{\|\Phi(X)\|^2}{|x_i - x_j|}\,dX \le \frac{\varepsilon}{2}\bigl(\|\nabla_{x_i}\Phi\|_{L^2}^2 + \|\nabla_{x_j}\Phi\|_{L^2}^2\bigr) + \varepsilon^{-1}\|\Phi\|_{L^2}^2.$$
   - Setting $\varepsilon = 1$ and summing over all $1 \le i < j \le N$ (each coordinate $k$ appears in exactly $N - 1$ pairs) yields the exact many-body repulsion form bound:
     $$\sum_{1 \le i < j \le N} \int_{\mathbb{R}^{3N}} \frac{\|\Phi(X)\|^2}{|x_i - x_j|}\,dX \le \frac{N - 1}{2}\|\nabla_X \Phi\|_{L^2}^2 + \binom{N}{2}\|\Phi\|_{L^2}^2 \le (N - 1)\|\nabla_X \Phi\|_{L^2}^2 + \binom{N}{2}\|\Phi\|_{L^2}^2.$$

### 4.5 Closed Semibounded Quadratic Forms & Self-Adjoint Multi-Center Coulomb Hamiltonian (`FormalChemPDE/Coulomb/ClosedFormSelfAdjoint.lean`, `ManyBodyHamiltonian.lean`)

**Part A: Abstract Complex Friedrichs Representation (`ClosedFormSelfAdjoint.lean`, pure Mathlib)**:
Let $\mathcal{H}$ be a complex Hilbert space and $V$ a dense complex Hilbert subspace continuously embedded via $\iota : V \hookrightarrow \mathcal{H}$ (`Dense (Set.range ι)`, `Continuous ι`, `Injective ι`). Let $q : V \to V \to \mathbb{C}$ be a continuous Hermitian sesquilinear form (conjugate-linear in the 1st argument, $\mathbb{C}$-linear in the 2nd) that is semibounded and coercive relative to $\mathcal{H}$: there exist $\gamma_0 \in \mathbb{R}$, $c > 0$, $M > 0$ such that for all $u, v \in V$,
$$q(u, v) = \overline{q(v, u)}, \qquad c\|u\|_V^2 \le \operatorname{Re} q(u, u) + \gamma_0 \|\iota u\|_{\mathcal{H}}^2, \qquad |q(u, v)| \le M \|u\|_V \|v\|_V.$$
Define the shifted positive-definite inner product $q_\gamma(u, v) := q(u, v) + \gamma \langle \iota u, \iota v \rangle_{\mathcal{H}}$ for any $\gamma \ge \gamma_0$. Because $c\|u\|_V^2 \le q_\gamma(u, u) \le (M + |\gamma|\|\iota\|^2)\|u\|_V^2$, $(V, q_\gamma)$ is a complete complex Hilbert space with norm equivalent to $\|\cdot\|_V$.
- **Explicit ~40-line Complex Riesz / Lax–Milgram Deliverable**: Because Mathlib's `LaxMilgram.lean` is specialized to `ℝ`, `ClosedFormSelfAdjoint.lean` explicitly delivers the ~40-line complex Riesz / Lax–Milgram construction via `InnerProductSpace.toDual ℂ V` (constructing the continuous linear resolvent $R_\gamma \in \mathcal{B}(\mathcal{H}, V)$ directly from the Riesz isomorphism on $(V, q_\gamma)$, or via `AntilipschitzWith` + closed range on $V$): for each $f \in \mathcal{H}$ there is a unique $R_\gamma f \in V$ satisfying:
  $$q_\gamma(u, R_\gamma f) = \langle \iota u, f \rangle_{\mathcal{H}} \qquad \forall u \in V.$$
  Then $R_\gamma \in \mathcal{B}(\mathcal{H}, V)$, $\iota \circ R_\gamma \in \mathcal{B}(\mathcal{H}, \mathcal{H})$ is injective, bounded, and symmetric (hence self-adjoint on $\mathcal{H}$), and $\mathcal{D}(A) := \operatorname{ran}(\iota \circ R_\gamma)$ is dense in $\mathcal{H}$ (if $f \perp \operatorname{ran}(\iota \circ R_\gamma)$, then $q_\gamma(R_\gamma f, R_\gamma f) = \langle \iota(R_\gamma f), f\rangle = 0 \implies R_\gamma f = 0 \implies \forall u \in V,\; \langle \iota u, f \rangle = 0 \implies f = 0$ by density of $\iota(V)$).
- **Associated unbounded operator $A : \mathcal{H} \to_{\ell.[\mathbb{C}]} \mathcal{H}$**:
  - Domain: $\mathcal{D}(A) := \{\iota(R_\gamma f) : f \in \mathcal{H}\}$ (proved independent of $\gamma \ge \gamma_0$, and characterized intrinsically as $\{x = \iota(u) : u \in V,\; \exists f \in \mathcal{H},\; \forall w \in V,\; q(w, u) = \langle \iota w, f \rangle_{\mathcal{H}}\}$).
  - Action: $A(\iota(R_\gamma f)) := f - \gamma\,\iota(R_\gamma f)$, so $(A + \gamma I)(\iota(R_\gamma f)) = f$ is **surjective** onto $\mathcal{H}$.
  - **Non-circular 2-line reverse domain inclusion ($\mathcal{D}(A^\dagger) \subseteq \mathcal{D}(A)$)**: Because $\mathcal{D}(A)$ is dense in $\mathcal{H}$ (proved directly above, without ever invoking `IsSelfAdjoint.dense_domain` circularly!), $A^\dagger$ is well-defined and symmetric inclusion $A \subseteq A^\dagger$ follows immediately from symmetry of $q$. For the reverse inclusion $\mathcal{D}(A^\dagger) \subseteq \mathcal{D}(A)$: given $y \in \mathcal{D}(A^\dagger)$ with $A^\dagger y = z$, by surjectivity of $A + \gamma I$ onto $\mathcal{H}$ choose $x \in \mathcal{D}(A)$ such that $(A + \gamma I)x = z + \gamma y$; then for every $w \in \mathcal{D}(A)$,
    $$\langle (A + \gamma I)w, y - x \rangle_{\mathcal{H}} = \langle w, z + \gamma y \rangle_{\mathcal{H}} - \langle w, (A + \gamma I)x \rangle_{\mathcal{H}} = 0,$$
    and surjectivity of $A + \gamma I$ onto $\mathcal{H}$ forces $y - x = 0$, hence $y = x \in \mathcal{D}(A)$ and $A^\dagger y = Ay$.
  - **Main Theorems**:
    1. `associatedOp_isSelfAdjoint : IsSelfAdjoint A` (in Mathlib's exact `LinearPMap` sense `A† = A`).
    2. `associatedOp_form_eq`: $\forall \Phi \in V,\; \forall \Psi \in \mathcal{D}(A),\; \langle \iota \Phi, A \Psi \rangle_{\mathcal{H}} = q(\Phi, \Psi_V)$.
    3. `associatedOp_semibounded`: $\forall \Psi \in \mathcal{D}(A),\; \operatorname{Re}\langle \Psi, A \Psi \rangle_{\mathcal{H}} \ge -\gamma_0 \|\Psi\|_{\mathcal{H}}^2$.
    4. `associatedOp_domain_subset_formDomain`: $\mathcal{D}(A) \subseteq \iota(V)$ and $(A + \gamma I)^{-1} = \iota \circ R_\gamma$ with $R_\gamma \in \mathcal{B}(\mathcal{H}, V)$.
    5. `variational_minimizer_is_eigenstate`: If $\Psi \in V$ satisfies $q(\Phi, \Phi) \ge E\|\iota \Phi\|_{\mathcal{H}}^2$ for all $\Phi \in V$ and $q(\Psi, \Psi) = E\|\iota \Psi\|_{\mathcal{H}}^2$, then $\iota\Psi \in \mathcal{D}(A)$ and $A(\iota\Psi) = E\,\iota\Psi$.

**Part B: Multi-Center Continuous Coulomb & $L^{3/2} + L^\infty$ Hamiltonian (`ManyBodyHamiltonian.lean`)**:
- **Form-bounded one-body potentials**: Define `FormBoundedOneBodyPotential (N q : ℕ)` bundling a real measurable function $v : \mathrm{Pos3} \to \mathbb{R}$ with KLMN relative form-boundedness: $\forall \eta > 0, \exists C_\eta \ge 0$, for all $\Phi \in H^1_{\mathrm{as}}$, $v(x_j)\|\Phi(X)\|^2 \in L^1$ and $\sum_{j=1}^N \int |v(x_j)|\|\Phi\|^2 \le \eta \|\nabla_X\Phi\|_2^2 + C_\eta \|\Phi\|_2^2$ (plus a weaker fixed-$a < 1/2$ version for general perturbations).
- **Unconditional concrete instances in Milestone 1**:
  1. **Full $L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$ potentials** (via `SobolevL6.lean`): every $v = b + d \in \mathcal{V}$ satisfies $\forall \eta > 0$ relative form-boundedness (splitting $b$ into large/small truncation parts) as well as the explicit un-split bound $S^2\|b\|_{L^{3/2}}\|\nabla_X\Phi\|_2^2 + N\|d\|_{L^\infty}\|\Phi\|_2^2$.
  2. **Multi-center nuclear Coulomb potential** $V_{\mathrm{nuc}}(x) := -\sum_{a=1}^M \frac{Z_a}{|x - R_a|}$ (arbitrary $M \in \mathbb{N}$, $Z_a \in \mathbb{R}$, $R_a \in \mathbb{R}^3$, via `Hardy3D.lean`): with $Z_{\mathrm{tot}} := \sum_{a=1}^M |Z_a|$, choosing $\varepsilon = \eta / Z_{\mathrm{tot}}$ per electron (for $Z_{\mathrm{tot}} > 0$) gives relative form bound $\eta$ for **every** $\eta > 0$ with explicit constant $C_\eta = N Z_{\mathrm{tot}}^2 / \eta$! (Note also that $V_{\mathrm{nuc}} \in L^{3/2} + L^\infty$, since $1/|r| = (1/|r|)\mathbf{1}_{|r| \le 1} + (1/|r|)\mathbf{1}_{|r| > 1} \in L^{3/2} + L^\infty$.)
  3. **Bounded measurable potentials** $d \in L^\infty(\mathbb{R}^3; \mathbb{R})$ (relative bound $0$, $C_\eta = N\|d\|_\infty$), and real linear combinations of form-bounded potentials.
- **Many-body quadratic form $q_{v, \lambda}$ on $H^1_{\mathrm{as}}$** ($\lambda \ge 0$):
  $$q_{v, \lambda}(\Phi, \Psi) := \frac{1}{2}\sum_{i,b} \langle \partial_{i,b}\Phi, \partial_{i,b}\Psi \rangle_{L^2} + \sum_{j=1}^N \int_{\mathbb{R}^{3N}} v(x_j)\,\langle \Phi(X), \Psi(X)\rangle_{\mathrm{Spin}}\,dX + \lambda \sum_{1 \le i < j \le N} \int_{\mathbb{R}^{3N}} \frac{\langle \Phi(X), \Psi(X)\rangle_{\mathrm{Spin}}}{|x_i - x_j|}\,dX.$$
- **Separate, Honest Lower vs. Upper Form Bounds**:
  - **Lower Bound (Coercivity for repulsive $\lambda \ge 0$)**: Because $\lambda \ge 0$ and $W_{\mathrm{ee}}(X) = \sum_{1 \le i < j \le N} |x_i - x_j|^{-1} \ge 0$ pointwise a.e., the repulsive interaction term is **dropped from below** ($\lambda \langle \Phi, W_{\mathrm{ee}}\Phi \rangle \ge 0$). Using $\eta$-relative form boundedness of $V_{\mathrm{ext}}$ with $\eta = \frac{1}{4}$ yields:
    $$q_{v,\lambda}(\Phi, \Phi) \ge \frac{1}{4}\|\nabla_X \Phi\|_{L^2}^2 - C_{1/4}\|\Phi\|_{L^2}^2,$$
    and more generally for any relative bound $a < \frac{1}{2}$,
    $$q_{v,\lambda}(\Phi, \Phi) \ge \left(\frac{1}{2} - a\right)\|\nabla_X \Phi\|_{L^2}^2 - C_a\|\Phi\|_{L^2}^2.$$
    Specifically, for multi-center nuclear potentials $V_{\mathrm{nuc}}$ with $Z_{\mathrm{tot}} = \sum_a |Z_a|$, choosing $\varepsilon = \frac{1}{4 Z_{\mathrm{tot}}}$ per electron gives the explicit $\lambda$-independent coercivity constant $C_{1/4} = 4 N Z_{\mathrm{tot}}^2$.
  - **Upper Bound (Form Continuity on $H^1_{\mathrm{as}}$)**: Using the averaged pair Hardy bound from `Hardy3D.lean`, $\sum_{i < j} \int \|\Phi\|^2/|x_i - x_j| \le \frac{N - 1}{2}\|\nabla_X \Phi\|_2^2 + \binom{N}{2}\|\Phi\|_2^2$, together with the $\eta$-form bound (or the $L^{3/2} + L^\infty$ bound) for $v$, gives:
    $$q_{v,\lambda}(\Phi, \Phi) \le \left(\frac{1}{2} + \eta + \lambda\frac{N - 1}{2}\right)\|\nabla_X\Phi\|_{L^2}^2 + \left(C_\eta + \lambda\binom{N}{2}\right)\|\Phi\|_{L^2}^2,$$
    and for $v = b + d \in L^{3/2} + L^\infty$:
    $$q_{v,\lambda}(\Phi, \Phi) \le \left(\frac{1}{2} + S^2\|b\|_{L^{3/2}} + \lambda\frac{N - 1}{2}\right)\|\nabla_X\Phi\|_{L^2}^2 + \left(N\|d\|_{L^\infty} + \lambda\binom{N}{2}\right)\|\Phi\|_{L^2}^2.$$
    *(Distinction from Theorem 4E(1)'s $M_k$: the upper bound above bounds $q_{v,\lambda}(\Phi, \Phi)$ itself; in Theorem 4E(1), $M_k := \max\{\frac{1}{2} + S^2\|b_k\|_{3/2} + \lambda(N - 1),\; N\|d_k\|_\infty + \lambda\binom{N}{2} + |E_k|\}$ bounds the shifted nonnegative form $a_k[\Phi] = q_{v_k, \lambda}[\Phi] - E_k\|\Phi\|_2^2$ and therefore includes $+|E_k|$ and uses the $\lambda(N-1)$ bound matching the companion manuscript.)*
- Applying `ClosedFormSelfAdjoint` produces the unique self-adjoint Hamiltonian `coulombHamiltonian v λ : L2As N q →ₗ.[ℂ] L2As N q` with `IsSelfAdjoint (coulombHamiltonian v λ)`, $\mathcal{D}(H_v^\lambda) \subseteq H^1_{\mathrm{as}}$, and exact form identity $\langle \Phi, H_v^\lambda \Psi \rangle = q_{v,\lambda}(\Phi, \Psi)$.

### 4.6 Continuous Theorem 4E(1) (`FormalChemPDE/DFT/AbstractTwoStateHK.lean`, `Theorem4E1.lean`)

Splitting Theorem 4E(1) into an abstract Hilbert-form core (`AbstractTwoStateHK.lean`, Layer 1) and the continuum $\mathbb{R}^{3N}$ instantiation (`Theorem4E1.lean`, Layer 3) decouples proof engineering cleanly across dependency layers.

**Part A: Abstract Two-State Hilbert HK Core (`AbstractTwoStateHK.lean`, pure Mathlib)**:
- Parameterized by:
  - A complex Hilbert space $V$ (representing $H^1_{\mathrm{as}}$), a continuous linear map $\iota : V \to \mathcal{H}$ (representing embedding into $L^2_{\mathrm{as}}$),
  - Two normalized ground states $\Psi_1, \Psi_2 \in V$ ($\|\iota \Psi_k\|_{\mathcal{H}} = 1$),
  - Two continuous nonnegative Hermitian forms $a_1, a_2$ on $V$ satisfying $a_k[\Phi] \ge 0$, $a_k[\Psi_k] = 0$, $a_k[\Phi] \le M_k \|\Phi\|_V^2$ ($M_k > 0$), $M := \max(M_1, M_2)$,
  - A real vector space of perturbations $\mathcal{V}$ equipped with a linear symmetric form-pairing $\mathrm{pair}(h, \Phi, \Xi) \in \mathbb{C}$ (representing $\langle \widehat{h}\Phi, \Xi \rangle$) producing continuous dual functionals $\ell_k(h) \in V^*$ (`StrongDual ℂ V`) and a density-difference functional $\Delta\rho(h) := \operatorname{Re}(\mathrm{pair}(h, \Psi_1, \Psi_1) - \mathrm{pair}(h, \Psi_2, \Psi_2))$,
  - The difference assumption for $w = v_1 - v_2 \in \mathcal{V}$ and $e = E_1 - E_2 \in \mathbb{R}$:
    $$a_1(\Psi_2, \Phi) = \mathrm{pair}(w, \Psi_2, \Phi) - e\langle \iota\Psi_2, \iota\Phi \rangle_{\mathcal{H}}, \qquad -a_2(\Psi_1, \Phi) = \mathrm{pair}(w, \Psi_1, \Phi) - e\langle \iota\Psi_1, \iota\Phi \rangle_{\mathcal{H}}.$$
- **Definitions & Theorems**:
  1. **Two-state quotient Hilbert seminorm (using `WithLp 2 (V × V)` Hilbert direct sum)**:
     $$\|h\|_{X_{12}} := \inf_{c \in \mathbb{R}} \Bigl(\|\ell_1(h) - c\,\iota^*\iota\Psi_1\|_{V^*}^2 + \|\ell_2(h) - c\,\iota^*\iota\Psi_2\|_{V^*}^2\Bigr)^{1/2}.$$
     Transfer each pair $(\phi_1, \phi_2) \in V^* \times V^*$ via `(InnerProductSpace.toDual ℂ V).symm` into the genuine Hilbert direct sum **`WithLp 2 (V × V)`** (explicitly NOT bare `Prod` with sup-norm!). Restricting scalars to $\mathbb{R}$ makes `WithLp 2 (V × V)` a real Hilbert space, in which $\|h\|_{X_{12}}$ is the exact Hilbert distance from the Riesz representer of $(\ell_1(h), \ell_2(h))$ to the closed 1D real line $\mathbb{R}(u_1, u_2)$ (where $u_k = \mathrm{toDual.symm}(\iota^*\iota\Psi_k)$). This proves the triangle inequality, absolute homogeneity, parallelogram law, and attainment of the infimum at a unique $c_* \in \mathbb{R}$ (orthogonal projection in `WithLp 2 (V × V)`).
     *(Note: If a complete Hilbert space is exported for $X_{12}$, take the completion / closure of the quotient image in `WithLp 2 (V × V) / ℝ(u_1, u_2)`.)*
  2. Dual norm $\|\Delta\rho\|_{X_{12}^*} := \sup \{ |\Delta\rho(h)| : h \in \mathcal{V},\; \|h\|_{X_{12}} \le 1 \}$ (well-defined and finite via item 4 below).
  3. Exact Bregman identity: $a_1[\Psi_2] + a_2[\Psi_1] = D_{\mathrm{HK}} := -\Delta\rho(w) = \operatorname{Re}(\mathrm{pair}(w, \Psi_2, \Psi_2) - \mathrm{pair}(w, \Psi_1, \Psi_1))$.
  4. Exact polarization identity (for every $h \in \mathcal{V}$ and $c \in \mathbb{R}$):
     $$\Delta\rho(h) = \operatorname{Re}\bigl((\ell_1(h) - c\,\iota^*\iota\Psi_1 + \ell_2(h) - c\,\iota^*\iota\Psi_2)(\Psi_1 - \Psi_2)\bigr).$$
  5. Three inequalities of (4E.2):
     $$\|w\|_{X_{12}}^2 \le M\, D_{\mathrm{HK}}, \qquad \|w\|_{X_{12}} \le M\,\|\Delta\rho\|_{X_{12}^*}, \qquad \|\Delta\rho\|_{X_{12}^*} \le \sqrt{2}\,\|\Psi_1 - \Psi_2\|_V.$$

**Part B: Continuous $\mathbb{R}^{3N}$ Instantiation over Full $L^{3/2} + L^\infty$ & Separation (`Theorem4E1.lean`)**:
- **Explicit electron-count hypothesis `hN : 1 ≤ N`**: Required everywhere in Theorem 4E(1) (note the $N = 0$ counterexample: for $N = 0$, $\widehat{h} = \sum_{j \in \mathrm{Fin}\,0} h(x_j) = 0$, so $\|h\|_{X_{12}} = 0$ for every $h$, falsifying separation!).
- **Explicit `IsGroundState` predicate**:
  ```lean
  def IsGroundState {N qSpin : ℕ}
      (form : H1As N qSpin → H1As N qSpin → ℂ) (Ψ : H1As N qSpin) (E : ℝ) : Prop :=
    ‖Ψ.toL2‖ = 1 ∧ (∀ Φ : H1As N qSpin, E * ‖Φ.toL2‖ ^ 2 ≤ (form Φ Φ).re) ∧ (form Ψ Ψ).re = E
  ```
  Milestone 1 takes normalized ground-state pairs `(Ψ_k, E_k)` satisfying `IsGroundState (q_{v_k, λ}) Ψ_k E_k` as hypotheses (matching Theorem 4E(1) verbatim: *"such that $H_k$ admits a normalized ground state $\Psi_k$ with energy $E_k$"*); Zhislin existence of ground states is a later milestone.
- **Full potential space $\mathcal{V} = L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$ (modulo a.e. equality)**: `theorem_4E1_stability` instantiates `AbstractTwoStateHK` with $V = H^1_{\mathrm{as}}(\mathbb{R}^{3N}; \mathbb{C}^{q^N})$, $\mathcal{H} = L^2_{\mathrm{as}}$, $\mathcal{V} = \mathrm{PotentialSpaceV}$ ($L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$ modulo a.e. equality via `SobolevL6.lean`), $q_k = q_{v_k, \lambda}$, $a_k = q_k - E_k\langle\cdot, \cdot\rangle_{L^2}$, exact constants
  $$M_k := \max\left\{\frac{1}{2} + S^2\|b_k\|_{L^{3/2}} + \lambda(N - 1),\;\; N\|d_k\|_{L^\infty} + \lambda\binom{N}{2} + |E_k|\right\},$$
  and $\Delta\rho(h) = \int_{\mathbb{R}^3} h(x)(\rho_{\Psi_1}(x) - \rho_{\Psi_2}(x))\,dx$ (via `oneBodyPotential_pairing_eq_density_integral`). This leaves **ONLY** Garrigue's UCP (`HasUniqueContinuation`) as the explicit deferred hypothesis.
- **Explicit UCP Separation Hypothesis** (cleanly isolated for Pillar C to discharge without changing any Theorem 4E(1) signature):
  ```lean
  def HasUniqueContinuation (Ψ : H1As N q) : Prop :=
    ∃ σ : Fin N → Fin q, ∀ᵐ X : Config N ∂volume, (Ψ.toL2 X) σ ≠ 0
  ```
  Export an explicit representative-independence lemma confirming `HasUniqueContinuation` is invariant under a.e.-equal `L2` representatives.
- **Separation Theorem (`X12_seminorm_eq_zero_iff_ae_const`)**: Assuming `hN : 1 ≤ N`, $h \in \mathrm{PotentialSpaceV}$, and `HasUniqueContinuation Ψ_1 ∨ HasUniqueContinuation Ψ_2`:
  $$\|h\|_{X_{12}} = 0 \iff \exists c_0 \in \mathbb{R},\; h =^{\text{a.e.}} c_0$$
  (i.e., `[h] = 0` in the quotient `PotentialSpaceV / ℝ`, where `PotentialSpaceV` is already taken modulo a.e. equality!).
  *Exact proof steps*:
  1. Attainment of the infimum in `WithLp 2 (V × V)` yields $c \in \mathbb{R}$ with $\ell_k(h) - c\,\iota^*\iota\Psi_k = 0$ in $V^*$ for $k = 1, 2$.
  2. Pick $k \in \{1, 2\}$ with `HasUniqueContinuation Ψ_k`. By `potential_mul_H1_mem_L1loc` (`SobolevL6.lean`), $F := (\widehat{h} - c)\Psi_k \in L^{6/5}_{\mathrm{loc}}(\mathbb{R}^{3N}) \subset L^1_{\mathrm{loc}}(\mathbb{R}^{3N})$.
  3. **Antisymmetric dual annihilation (direct finite permutation sum — no $F \in L^2$ assumption!)**: By permutation invariance of $\widehat{h}(X) = \sum_{j=1}^N h(x_j)$ and antisymmetry of $\Psi_k$, $F$ is a.e. antisymmetric ($U_\pi F =^{\text{a.e.}} \mathrm{sign}(\pi) F$). For any $\phi \in C_c^\infty(\mathbb{R}^{3N}; \mathrm{SpinSpace}\,N\,q)$ (`ContDiff ℝ ∞ φ ∧ HasCompactSupport φ`), $P_{\mathrm{as}}\phi = \frac{1}{N!}\sum_{\pi \in S_N} \mathrm{sign}(\pi)\,U_\pi \phi \in C_c^\infty \cap H^1_{\mathrm{as}}$. Expanding the finite permutation sum in $\int_{\mathbb{R}^{3N}} \langle F(X), (P_{\mathrm{as}}\phi)(X)\rangle\,dX$ (each term integrable because $F \in L^1_{\mathrm{loc}}$ and $U_\pi\phi$ has compact support), applying the measure-preserving change of variables $X \mapsto \pi X$ and a.e. antisymmetry of $F$ gives $\int \langle F, \phi\rangle = \int \langle F, P_{\mathrm{as}}\phi\rangle = (\ell_k(h) - c\,\iota^*\iota\Psi_k)(P_{\mathrm{as}}\phi) = 0$.
  4. Apply Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero` (`Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean`) componentwise (for each spin index $\sigma : \mathrm{Fin}\,N \to \mathrm{Fin}\,q$) to conclude $F = 0$ a.e.
  5. By `HasUniqueContinuation Ψ_k`, there is a spin index $\sigma$ with $(\Psi_k(X))_\sigma \neq 0$ a.e., forcing $\sum_{j=1}^N h(x_j) = c$ a.e. on $\mathbb{R}^{3N}$.
  6. **Single-slice Fubini constant lemma**: If $N = 1$, $h(x_1) = c$ a.e. immediately. If $N = n + 1 \ge 2$, apply `Config.volume_preserving_equivSplit` and Fubini to pick a single full-measure slice $Y \in \mathbb{R}^{3n}$ such that $h(x) + \sum_{m=1}^n h(Y_m) = c$ for a.e. $x \in \mathbb{R}^3$. Setting $a := c - \sum_{m=1}^n h(Y_m) \in \mathbb{R}$ gives $h(x) = a$ for a.e. $x \in \mathbb{R}^3$; substituting $h =^{\text{a.e.}} a$ back into $\sum_{j=1}^N h(x_j) = c$ a.e. on $\mathbb{R}^{3N}$ yields $N a = c$, hence $h = c / N$ a.e. Thus $\|\cdot\|_{X_{12}}$ is a genuine Hilbert norm on $\mathrm{PotentialSpaceV} / \mathbb{R}$.

### 4.7 Physical-Space & All-Mode Continuous $\mathbb{T}^3$ Fiber-Operator Square Identity (8A.9) (`FormalChemPDE/Periodic/FiberOperatorSquare8A9.lean`)

**Mathematical Specification (Physical-Space + All-Mode Fourier, Zero Truncation)**:
- **Periodic torus & elementary $H$-valued Parseval equivalence (valid for ANY complex Hilbert space $H$, without any missing Mathlib tensor-product Hilbert basis)**:
  1. **Torus & Haar normalization**: Define $\mathbb{T}^3 := \mathrm{Fin}\,3 \to \mathrm{AddCircle}\,(2\pi)$ with normalized Haar probability measure `haarTorus3` (reusing Mathlib's `mFourierCoeff` at `AddCircleMulti.lean:251` and `UnitAddTorus.mFourierBasis` at `AddCircleMulti.lean:270`, explicitly fixing the $2\pi$-torus scaling so spatial partial derivatives $\partial_j$ carry exact Fourier multiplier $i k_j$). Define `FourierL2 (H : Type*) := lp (fun _ : Fin 3 → ℤ => H) 2` and the Bochner Fourier coefficient $\hat{u}(k) := \int_{\mathbb{T}^3} e^{-i k \cdot x} u(x)\,d\mu(x) \in H$.
  2. **Exact finite-sum orthogonal Pythagorean identity**: For every finite set $S \subset \mathrm{Fin}\,3 \to \mathbb{Z}$ and $u \in L^2(\mathbb{T}^3; H)$, let $P_S u(x) := \sum_{k \in S} e^{i k \cdot x} \hat{u}(k)$. Prove directly via `integral_inner` and scalar character orthogonality:
     $$\|u - P_S u\|_{L^2(\mathbb{T}^3; H)}^2 = \|u\|_{L^2(\mathbb{T}^3; H)}^2 - \sum_{k \in S} \|\hat{u}(k)\|_H^2.$$
     This gives Bessel's inequality $\sum_{k \in \mathbb{Z}^3} \|\hat{u}(k)\|_H^2 \le \|u\|_{L^2(\mathbb{T}^3; H)}^2$ immediately.
  3. **Density of $H$-valued trigonometric polynomials**: Deduce density of $\operatorname{span}\{e^{i k \cdot (\cdot)} v \mid k \in \mathbb{Z}^3, v \in H\}$ in $L^2(\mathbb{T}^3; H)$ from `Lp.simpleFunc.denseRange` (`SimpleFuncDenseLp.lean:705`) combined with scalar `UnitAddTorus.mFourierBasis` $L^2$-approximation of indicator functions $\mathbf{1}_E \in L^2(\mathbb{T}^3; \mathbb{C})$.
  4. **Exact unitary Parseval equivalence**: Combining steps 2 and 3 yields the isometric linear equivalence
     ```lean
     noncomputable def parsevalEquivTorus3
         (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
         Lp H 2 haarTorus3 ≃ₗᵢ[ℂ] lp (fun _ : Fin 3 → ℤ => H) 2
     ```
     valid for an **arbitrary** complex Hilbert space $H$ (e.g., $H = \ell^2(\mathcal{A}_+; L^2(\mathbb{T}^{3(N-1)}))$ in Theorem 8A).
- **Closed-operator Bochner integral / Fourier commutation**:
  For any closed linear operator $A : H \to_{\ell.[\mathbb{C}]} H$ (`IsClosed A.graph`), prove `fourierCoeff_closedOp_comm`: if $u \in L^2(\mathbb{T}^3; H)$ satisfies $u(x) \in \mathcal{D}(A)$ for a.e. $x \in \mathbb{T}^3$ and $x \mapsto A(u(x)) \in L^2(\mathbb{T}^3; H)$, then for every $k \in \mathbb{Z}^3$:
  $$\hat{u}(k) \in \mathcal{D}(A) \qquad \text{and} \qquad \widehat{Au}(k) = A\bigl(\hat{u}(k)\bigr).$$
  *Proof*: The Bochner-integrable map $x \mapsto (e^{-ik\cdot x} u(x),\, e^{-ik\cdot x} A(u(x)))$ takes values a.e. in the closed linear subspace `A.graph` of $H \times H$; hence its Bochner integral $(\hat{u}(k), \widehat{Au}(k))$ belongs to `A.graph`.
- **Physical-space weak periodic derivatives & $H^2(\mathbb{T}^3; H)$**:
  Define smooth periodic test functions $\varphi : \mathbb{T}^3 \to \mathbb{C}$ by requiring `ContDiff ℝ ∞` on the $2\pi$-periodic lift $\widetilde{\varphi} := \varphi \circ \pi_{2\pi} : (\mathrm{Fin}\,3 \to \mathbb{R}) \to \mathbb{C}$ (since `Fin 3 → AddCircle (2π)` is not a real normed vector space, derivatives $\partial_j\varphi$ are defined via the periodic lift $\widetilde{\varphi}$ on `Fin 3 → ℝ`!). Define physical weak periodic derivatives $\partial_i u$, $\partial_{ij} u$, and $\Delta_x u$ in $L^2(\mathbb{T}^3; H)$ via $\int_{\mathbb{T}^3} (\partial_i \varphi)\,u = -\int_{\mathbb{T}^3} \varphi\,(\partial_i u)$ for all smooth periodic $\varphi$, and prove via testing against the smooth periodic characters $e^{-ik\cdot x}$:
  $$\widehat{\partial_i u}(k) = (i k_i : \mathbb{C})\,\hat{u}(k), \qquad \widehat{\partial_{ij} u}(k) = -(k_i k_j : \mathbb{C})\,\hat{u}(k), \qquad \widehat{(-\Delta_x u)}(k) = (|k|^2 : \mathbb{C})\,\hat{u}(k).$$
  Define `PeriodicH2 H` as the physical-space Sobolev space $H^2(\mathbb{T}^3; H)$ (elements $u \in L^2(\mathbb{T}^3; H)$ possessing weak first and second periodic derivatives in $L^2(\mathbb{T}^3; H)$), proved equivalent under `parsevalEquivTorus3` to `FourierH2 H := { û : FourierL2 H | Summable (fun k => (1 + |k|^2)^2 * ‖û k‖^2) }`.
- **Genuine self-adjoint nonnegative fiber operator with positive square root (`NonnegSelfAdjointWithSqrt`)**:
  Replace any weak inner-product-only bundle with the strengthened structure:
  ```lean
  structure NonnegSelfAdjointWithSqrt
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
    op : H →ₗ.[ℂ] H
    sqrtOp : H →ₗ.[ℂ] H
    op_selfAdjoint : IsSelfAdjoint op
    op_nonneg : ∀ x : op.domain, 0 ≤ (⟪(x : H), op x⟫_ℂ).re
    sqrt_selfAdjoint : IsSelfAdjoint sqrtOp
    sqrt_nonneg : ∀ x : sqrtOp.domain, 0 ≤ (⟪(x : H), sqrtOp x⟫_ℂ).re
    dom_le : op.domain ≤ sqrtOp.domain
    sqrt_sq : ∀ x : op.domain,
      ∃ h : sqrtOp ⟨x.1, dom_le x.2⟩ ∈ sqrtOp.domain,
        sqrtOp ⟨sqrtOp ⟨x.1, dom_le x.2⟩, h⟩ = op x
  ```
  - **Eliminates pathological counterexamples**: Requiring `op_selfAdjoint` (hence `IsClosed op.graph` and dense domain), `sqrt_selfAdjoint`, `sqrt_nonneg`, `dom_le`, and `sqrt_sq` rules out counterexamples such as $A = I, S = iI$, and derives the quadratic-form identity `⟪sqrtOp x, sqrtOp ⟨y.1, dom_le y.2⟩⟫_ℂ = ⟪(x : H), op y⟫_ℂ` as a theorem.
  - **Honest scope boundary & Milestone 1 concrete instance**: The general unbounded spectral-calculus construction of $A^{1/2}$ from an arbitrary self-adjoint $A \ge 0$ is a **Milestone 2/4 deliverable**. In **Milestone 1**, `FiberOperatorSquare8A9.lean` proves a concrete instance of `NonnegSelfAdjointWithSqrt` for discrete-spectrum / diagonal nonnegative self-adjoint fiber operators on $\ell^2(I; \mathbb{C})$ (with nonnegative eigenvalues $\mu_n \ge 0$ and $\sqrt{\mu_n} \ge 0$, matching $H_{v,\lambda}^{(N-1)} + s$ in its eigenbasis on $\mathbb{T}^{3(N-1)}$).
- **Main Milestone 1 Theorems (Physical-Space + Fourier-Space)**:
  1. **Automatic cross-term regularity**: Given `F : NonnegSelfAdjointWithSqrt H` and $u \in H^2(\mathbb{T}^3; H)$ with $u(x) \in \mathcal{D}(A)$ a.e. and $Au \in L^2(\mathbb{T}^3; H)$, closed-operator commutation gives $\hat{u}(k) \in \mathcal{D}(A) \subseteq \mathcal{D}(A^{1/2})$ and $\sum_k \|A\hat{u}(k)\|^2 = \|Au\|_{L^2}^2 < \infty$; the modewise bound $2|k|^2 \|A^{1/2}\hat{u}(k)\|^2 \le |k|^4\|\hat{u}(k)\|^2 + \|A\hat{u}(k)\|^2$ yields $\mathrm{Summable}\,(\lambda k \Rightarrow \|A^{1/2}(\widehat{\partial_i u}(k))\|_H^2)$ and defines $A^{1/2}\partial_i u \in L^2(\mathbb{T}^3; H)$ (via `parsevalEquivTorus3.symm`, matching the physical-space weak/closed-operator action).
  2. **Physical-space exact all-mode Identity (8A.9)** (`fiber_operator_square_identity_8A9_physical`):
     For $u \in H^2(\mathbb{T}^3; H)$ with $u(x) \in \mathcal{D}(A)$ a.e. and $Au \in L^2(\mathbb{T}^3; H)$:
     $$\|(-\Delta_x + 2A)u\|_{L^2(\mathbb{T}^3; H)}^2 = \sum_{i,j : \mathrm{Fin}\,3} \|\partial_i \partial_j u\|_{L^2(\mathbb{T}^3; H)}^2 + 4\sum_{i : \mathrm{Fin}\,3} \|A^{1/2}\partial_i u\|_{L^2(\mathbb{T}^3; H)}^2 + 4\|Au\|_{L^2(\mathbb{T}^3; H)}^2,$$
     paired with the underlying all-mode Fourier-side theorem `fiber_operator_square_identity_8A9_fourier`.
  3. **Exact $\frac{1}{4}$-Absorption Algebraic Identity**: For all $F, H_c \in \mathbb{R}$,
     $$\frac{F^2}{3} + 4 H_c^2 - \frac{(F + 2 H_c)^2}{4} = \frac{(F - 6 H_c)^2}{12} \ge 0.$$

---

## 5. Milestone 1 Modular Dependency Structure

To keep module boundaries clean and decoupled, Milestone 1 is organized into **10 modular components** across three dependency layers plus final integration and auditing, with disjoint file ownership across components.

```mermaid
flowchart TD
    L1_H1["Layer 1 - ManyBody/Config & SobolevH1"]
    L1_CF["Layer 1 - Coulomb/ClosedFormSelfAdjoint"]
    L1_AHK["Layer 1 - DFT/AbstractTwoStateHK"]
    L1_8A9["Layer 1 - Periodic/FiberOperatorSquare8A9"]

    L2_AS["Layer 2 - ManyBody/Antisymmetric"]
    L2_L6["Layer 2 - ManyBody/SobolevL6"]
    L2_H3D["Layer 2 - Coulomb/Hardy3D"]

    L3_HAM["Layer 3 - Coulomb/ManyBodyHamiltonian"]
    L3_4E1["Layer 3 - DFT/Theorem4E1"]
    L3_INT["Layer 3 - Root Exports, AxiomAudit & Provenance Sync"]

    L1_H1 --> L2_AS
    L1_H1 --> L2_L6
    L1_H1 --> L2_H3D

    L2_AS --> L3_HAM
    L2_L6 --> L3_HAM
    L2_H3D --> L3_HAM
    L1_CF --> L3_HAM

    L2_AS --> L3_4E1
    L2_L6 --> L3_4E1
    L3_HAM --> L3_4E1
    L1_AHK --> L3_4E1

    L3_HAM --> L3_INT
    L3_4E1 --> L3_INT
    L1_8A9 --> L3_INT
```

| Layer | Component | Owned Files | Dependencies | Core Deliverable & Acceptance Check |
|---|---|---|---|---|
| **Layer 1** | **Many-Body $H^1$ Core** *(foundational layer)* | `FormalChemPDE/ManyBody/Config.lean`, `FormalChemPDE/ManyBody/SobolevH1.lean` | Mathlib only | `MeasurePreserving` coordinate splits, measure-zero nuclear/diagonal sets, `ContDiff ℝ ∞` weak derivatives + `ae_eq_zero_of_integral_contDiff_smul_eq_zero` uniqueness, `WithLp 2` Hilbert graph norm & `CompleteSpace`, $L^2$ translation continuity, cutoff Leibniz rule, mollifier commutation, `dense_smoothCompactSupport_H1`, `dense_H1_in_L2` |
| **Layer 1** | **Closed Forms & Friedrichs** | `FormalChemPDE/Coulomb/ClosedFormSelfAdjoint.lean` | Mathlib only | ~40-line complex Riesz / Lax–Milgram resolvent, non-circular 2-line reverse domain inclusion $\mathcal{D}(A^\dagger) \subseteq \mathcal{D}(A)$, `associatedOp_isSelfAdjoint` (`A† = A`), form identity, semiboundedness, variational-minimizer eigenstate lemma |
| **Layer 1** | **Abstract Two-State HK Core** | `FormalChemPDE/DFT/AbstractTwoStateHK.lean` | Mathlib only | Abstract Hilbert-space Theorem 4E(1) via `WithLp 2 (V × V)` & `(InnerProductSpace.toDual ℂ V).symm`: quotient seminorm attainment & parallelogram law, Bregman identity, exact polarization identity, all three inequalities of (4E.2) |
| **Layer 1** | **Periodic 8A.9 Identity** | `FormalChemPDE/Periodic/FiberOperatorSquare8A9.lean` | Mathlib only | Elementary $H$-valued Parseval equivalence `parsevalEquivTorus3` (arbitrary Hilbert $H$), closed-operator Fourier commutation, physical weak periodic derivatives on $\mathbb{T}^3$, `NonnegSelfAdjointWithSqrt` + discrete-spectrum/diagonal concrete instance, physical-space & Fourier-space Eq. (8A.9) without truncation, $\frac{1}{4}$-absorption identity |
| **Layer 2** | **Antisymmetric Sector** | `FormalChemPDE/ManyBody/Antisymmetric.lean` | `Config`, `SobolevH1` | $P_{\mathrm{as}}$ self-adjoint projection, `IsClosed (Set.range P_as)` via `ker (id - P_as)`, `CompleteSpace` for `L2As` & `H1As`, `dense_H1As_in_L2As`, Tonelli marginal density $\rho_\Psi$ well-defined on $L^2$ equivalence classes, $\int \rho_\Psi = N\|\Psi\|_2^2$, one-body pairing identity |
| **Layer 2** | **Sobolev $L^6$ & Potential Space** | `FormalChemPDE/ManyBody/SobolevL6.lean` | `Config`, `SobolevH1` | Coordinatewise 3D Sobolev inequality $\|\Phi\|_{L^6_{x_j} L^2_{X'_j}} \le S\|\nabla_{x_j}\Phi\|_2$ (via `SobolevInequality.lean`), full $L^{3/2} + L^\infty$ form bound & $\eta$-relative form-boundedness, local integrability $(\widehat{h} - c)\Psi \in L^{6/5}_{\mathrm{loc}} \subset L^1_{\mathrm{loc}}$, exact $M_k$ bound |
| **Layer 2** | **3D Hardy Bounds** | `FormalChemPDE/Coulomb/Hardy3D.lean` | `Config`, `SobolevH1` | Clean-room attributed adaptation of regularized divergence field $F_\varepsilon(r) = r/(|r|^2 + \varepsilon)$ (header provenance comment only; does NOT edit `THIRD_PARTY.md`), shifted single-particle and inter-electron 3D Hardy inequalities on $H^1(\mathbb{R}^{3N})$, $\varepsilon$-form bounds, exact summed repulsion bound |
| **Layer 3** | **Coulomb Hamiltonian** | `FormalChemPDE/Coulomb/ManyBodyHamiltonian.lean` | `Config`, `SobolevH1`, `Antisymmetric`, `SobolevL6`, `Hardy3D`, `ClosedFormSelfAdjoint` | `FormBoundedOneBodyPotential` + unconditional $L^{3/2} + L^\infty$, multi-center nuclear Coulomb, and $L^\infty$ instances; separate lower (coercive, $\lambda \ge 0$ dropped) and upper (continuous) form bounds; self-adjoint `coulombHamiltonian v λ` on $L^2_{\mathrm{as}}$ |
| **Layer 3** | **Theorem 4E(1)** | `FormalChemPDE/DFT/Theorem4E1.lean` | `Antisymmetric`, `SobolevL6`, `ManyBodyHamiltonian`, `AbstractTwoStateHK` | Full continuous $\mathbb{R}^{3N}$ Theorem 4E(1) over $\mathcal{V} = L^{3/2} + L^\infty$ with `hN : 1 ≤ N`, explicit `IsGroundState`, exact $M_k$, representative-independent `HasUniqueContinuation`, antisymmetric dual annihilation + `ae_eq_zero_of_integral_contDiff_smul_eq_zero` + permutation-transposition Fubini separation |
| **Layer 3** | **Final Integration & Audit** | `FormalChemPDE.lean`, `lakefile.toml`, `scripts/AxiomAudit.lean`, `THIRD_PARTY.md`, `NOTICE` | All Layer 1–3 library modules | Root module re-exports + registers `[[lean_exe]] name = "audit"` in `lakefile.toml` + dual-gate audit (`lake exe audit` verifying required continuum types + transitive 3-axiom check across all theorems/defs/instances, plus syntax-aware source scan) + provenance ledger sync in `THIRD_PARTY.md` and `NOTICE` |

### Interface Freeze & Module Boundaries Across Layers
1. **Layer 1 (`Config`, `SobolevH1`) -> Layer 2 (`Antisymmetric`, `SobolevL6`, `Hardy3D`)**: The type signatures of `Pos3`, `Config N`, `particlePos`, `Config.equivSplit`, `Config.volume_preserving_equivSplit`, `SpinSpace N q`, `L2ManyBody N q`, `SobolevH1 N q`, `HasWeakPartialDeriv`, `dense_smoothCompactSupport_H1`, and `dense_H1_in_L2` form the stable core interface consumed by the three Layer 2 modules.
2. **Layer 1 independence**: `Config`/`SobolevH1`, `ClosedFormSelfAdjoint`, `AbstractTwoStateHK`, and `FiberOperatorSquare8A9` have zero inter-dependencies and build independently.
3. **Provenance ledger discipline**: `FormalChemPDE/Coulomb/Hardy3D.lean` carries a file-header provenance comment citing `openai/math` commit `231fff3d84657fd4e36282e32c099d048bbe6b68`, while `THIRD_PARTY.md` and `NOTICE` are synchronized centrally during final integration.

---

## 6. Verification, Dual-Gate Axiom Audit, & Milestone 1 Go/No-Go Criteria

Milestone 1 is **NO-GO** for closeout until **every** criterion below passes with machine-checked evidence:

1. **Zero-warning full build**: `lake build` succeeds cleanly on `leanprover/lean4:v4.36.0` with `warn.sorry = true`, `warningAsError = true`, `autoImplicit = false`, and `relaxedAutoImplicit = false`.
2. **Dual-Gate Audit**:
   - **Gate (a) — Metaprogramming environment verifier (`lake exe audit` / `scripts/AxiomAudit.lean`)**: Imports `FormalChemPDE` and programmatically verifies BOTH:
     1. Every required Milestone 1 declaration exists in the compiled environment with its expected **full continuum type** (catching any accidental weakening, missing `hN : 1 ≤ N`, restricted potential class, or finite-mode substitute);
     2. Every declaration across `FormalChemPDE` (**theorems, definitions, AND typeclass instances**) has transitive axiom dependencies strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ (explicitly rejecting `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms, and `*.megatheoremAx`).
   - **Gate (b) — Syntax-aware source scan**: Scans BOTH `FormalChemPDE.lean` AND `FormalChemPDE/**/*.lean` (skipping Lean comments and docstrings) and confirms zero occurrences of `sorry`, `admit`, `axiom`, `@[megatheorem]`, `native_decide`, `unsafe`, or `implemented_by`.
3. **No continuum shortcuts or vacuous placeholders**:
   - `SobolevH1.lean` uses smooth `ContDiff ℝ ∞` test functions (zero `ContDiff ℝ ⊤` analytic traps) and `WithLp 2` Hilbert graph norms.
   - `SobolevL6.lean` proves coordinatewise $L^6_{x_j} L^2_{X'_j}$ and full $L^{3/2} + L^\infty$ form bounds + $L^{6/5}_{\mathrm{loc}} \subset L^1_{\mathrm{loc}}$ integrability in Milestone 1.
   - `Hardy3D.lean` proves nuclear and pair 3D Hardy inequalities on the genuine infinite-dimensional continuum space $H^1(\mathbb{R}^{3N}; \mathbb{C}^{q^N})$, not on finite grids or finite-dimensional truncations.
   - `ManyBodyHamiltonian.lean` proves separate honest lower (coercive, $\lambda \ge 0$ dropped) and upper (continuous) form bounds and constructs an unbounded `LinearPMap` proving Mathlib's `IsSelfAdjoint (A† = A)` on $L^2_{\mathrm{as}}(\mathbb{R}^{3N}; \mathbb{C}^{q^N})$.
   - `Theorem4E1.lean` proves (4E.2) over the full space $\mathcal{V} = L^{3/2}(\mathbb{R}^3; \mathbb{R}) + L^\infty(\mathbb{R}^3; \mathbb{R})$ with `hN : 1 ≤ N`, explicit `IsGroundState`, exact $M_k$, genuine one-body density $\rho_\Psi \in L^1(\mathbb{R}^3)$, and explicitly parameterized `HasUniqueContinuation` (never hidden as an axiom).
   - `FiberOperatorSquare8A9.lean` proves the **physical-space** Eq. (8A.9) on $L^2(\mathbb{T}^3; H)$ (via $H$-valued Parseval `parsevalEquivTorus3`, closed-operator Fourier commutation, physical weak periodic derivatives, and `NonnegSelfAdjointWithSqrt` with concrete discrete-spectrum/diagonal instance), over all modes $k \in \mathbb{Z}^3$ with zero finite-mode cutoff truncation.
4. **Independent code review**: Completed Milestone 1 code passes independent code review with all blocking issues resolved ([DECISIONS.md](DECISIONS.md)).
5. **Provenance & license audit**: [THIRD_PARTY.md](THIRD_PARTY.md) and [NOTICE](NOTICE) accurately record all adapted upstream files and pinned commits under Apache-2.0.
