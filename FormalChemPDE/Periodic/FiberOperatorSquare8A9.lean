/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.Holder
/-!
# Physical-space and all-mode continuous `𝕋³` fiber-operator square identity (Eq. 8A.9)

This module formalises the continuous (no finite-mode truncation) three-torus
`𝕋³ = (ℝ / 2πℤ)³` Hilbert layer required by the fiber-operator square identity (8A.9):

* the normalised Haar probability measure on `𝕋³` and the characters `char3 k`;
* orthonormality of the characters and the `H`-valued Parseval equivalence
  `Lp H 2 haarTorus3 ≃ₗᵢ[ℂ] FourierL2 H` for an arbitrary complex Hilbert space `H`;
* commutation of Bochner Fourier coefficients with closed (unbounded) operators;
* weak periodic derivatives and the Fourier multiplier theorems;
* the nonnegative self-adjoint fiber operator together with a positive self-adjoint square root;
* the all-mode Fourier-side and physical-space identities of Eq. (8A.9) and the exact
  `1/4`-absorption identity.

## Main results

* `parsevalEquivTorus3` : the unitary Parseval equivalence for `H`-valued `L²` functions.
* `fourierCoeff3_closedOp_comm` : Fourier coefficients commute with closed operators.
* `fourierCoeff3_hasWeakPeriodicDeriv` : the Fourier multiplier theorem for weak derivatives.
* `NonnegSelfAdjointWithSqrt` and `NonnegSelfAdjointWithSqrt.ofDiagonal`.
* `fiber_operator_square_identity_8A9_fourier`,
  `fiber_operator_square_identity_8A9_physical`, `quarter_coeff_absorption_8A9`.
-/

@[expose] public section

namespace FormalChemPDE.Periodic

open MeasureTheory Submodule Topology
open scoped ENNReal Topology ComplexConjugate InnerProductSpace

/-! ### The three-torus, its Haar probability measure and its characters -/

instance instFactPiPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The three-torus `𝕋³ = (ℝ / 2πℤ)³`. -/
abbrev Torus3 : Type := Fin 3 → AddCircle (2 * Real.pi)

/-- The normalised Haar probability measure on `𝕋³`. -/
noncomputable def haarTorus3 : Measure Torus3 :=
  Measure.pi fun _ : Fin 3 => AddCircle.haarAddCircle (T := 2 * Real.pi)

instance instIsProbabilityMeasureHaarTorus3 : IsProbabilityMeasure haarTorus3 := by
  unfold haarTorus3
  infer_instance

/-- The character `x ↦ exp (i k · x)` of `𝕋³`, with the `2π`-periodic normalisation
`exp (i k · x) = ∏ j, fourier (k j) (x j)`. -/
noncomputable def char3 (k : Fin 3 → ℤ) (x : Torus3) : ℂ :=
  ∏ j, fourier (T := 2 * Real.pi) (k j) (x j)

theorem continuous_char3 (k : Fin 3 → ℤ) : Continuous (char3 k) := by
  unfold char3
  fun_prop

/-- The character `char3 k` as a bundled continuous map. -/
noncomputable def char3C (k : Fin 3 → ℤ) : C(Torus3, ℂ) :=
  ⟨char3 k, continuous_char3 k⟩

@[simp]
theorem char3C_apply (k : Fin 3 → ℤ) (x : Torus3) : char3C k x = char3 k x := rfl

theorem norm_char3 (k : Fin 3 → ℤ) (x : Torus3) : ‖char3 k x‖ = 1 := by
  unfold char3
  rw [norm_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [fourier_apply]
  exact Circle.norm_coe _

/-- The character `char3 k` as an element of `L²(𝕋³; ℂ)`. -/
noncomputable def char3Lp (k : Fin 3 → ℤ) : Lp ℂ 2 haarTorus3 :=
  ContinuousMap.toLp 2 haarTorus3 ℂ (char3C k)

@[simp]
theorem char3Lp_def (k : Fin 3 → ℤ) :
    char3Lp k = ContinuousMap.toLp 2 haarTorus3 ℂ (char3C k) := rfl

theorem coeFn_char3Lp (k : Fin 3 → ℤ) :
    (char3Lp k : Torus3 → ℂ) =ᵐ[haarTorus3] char3 k :=
  ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarTorus3) (𝕜 := ℂ) (char3C k)

/-- Orthonormality of the one-dimensional Fourier monomials, in integral form. -/
theorem integral_fourier_mul_conj_fourier (a b : ℤ) :
    ∫ t : AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) b t * (starRingEnd ℂ) (fourier (T := 2 * Real.pi) a t)
        ∂AddCircle.haarAddCircle = if a = b then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * Real.pi)) a b
  rwa [ContinuousMap.inner_toLp] at h

theorem char3_orthonormal (k m : Fin 3 → ℤ) :
    ⟪char3Lp k, char3Lp m⟫_ℂ = if k = m then 1 else 0 := by
  rw [char3Lp_def, char3Lp_def, ContinuousMap.inner_toLp]
  simp only [char3C_apply]
  have hfun : (fun x : Torus3 => char3 m x * (starRingEnd ℂ) (char3 k x)) =
      fun x : Torus3 =>
        ∏ j, fourier (T := 2 * Real.pi) (m j) (x j) *
          (starRingEnd ℂ) (fourier (T := 2 * Real.pi) (k j) (x j)) := by
    funext x
    simp only [char3, map_prod, Finset.prod_mul_distrib]
  rw [hfun]
  have hprod : (∫ x : Torus3,
        ∏ j, fourier (T := 2 * Real.pi) (m j) (x j) *
          (starRingEnd ℂ) (fourier (T := 2 * Real.pi) (k j) (x j)) ∂haarTorus3) =
      ∏ j, ∫ t : AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) (m j) t *
          (starRingEnd ℂ) (fourier (T := 2 * Real.pi) (k j) t) ∂AddCircle.haarAddCircle := by
    simp only [haarTorus3]
    exact integral_fintype_prod_eq_prod
      (fun j t => fourier (T := 2 * Real.pi) (m j) t *
        (starRingEnd ℂ) (fourier (T := 2 * Real.pi) (k j) t))
  rw [hprod]
  have key : ∀ j : Fin 3,
      (∫ t : AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) (m j) t *
          (starRingEnd ℂ) (fourier (T := 2 * Real.pi) (k j) t) ∂AddCircle.haarAddCircle) =
        if k j = m j then 1 else 0 := by
    intro j
    rw [integral_fourier_mul_conj_fourier]
  simp_rw [key]
  by_cases hkm : k = m
  · simp [hkm]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hkm
    rw [show (∏ j, (if k j = m j then (1 : ℂ) else 0)) = 0 from
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp [hkm]

theorem char3C_norm (k : Fin 3 → ℤ) : ‖char3C k‖ = 1 := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  simp [norm_char3]

theorem norm_char3Lp (k : Fin 3 → ℤ) : ‖char3Lp k‖ = 1 := by
  have h : ⟪char3Lp k, char3Lp k⟫_ℂ = 1 := by
    rw [char3_orthonormal]; simp
  have h2 : ‖char3Lp k‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (char3Lp k), h]; simp
  nlinarith [norm_nonneg (char3Lp k)]

/-- The characters form an orthonormal family of `L²(𝕋³; ℂ)`. -/
theorem orthonormal_char3Lp : Orthonormal ℂ char3Lp :=
  orthonormal_iff_ite.mpr char3_orthonormal

/-! ### Scalar completeness: the characters span a dense subspace of `L²(𝕋³; ℂ)` -/

theorem char3C_mul (k m : Fin 3 → ℤ) : char3C k * char3C m = char3C (k + m) := by
  ext x
  simp only [char3C, ContinuousMap.mul_apply, ContinuousMap.coe_mk, char3,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, fourier_add]

theorem char3C_zero : char3C (0 : Fin 3 → ℤ) = 1 := by
  ext x; simp [char3C, char3]

theorem char3C_star (k : Fin 3 → ℤ) : star (char3C k) = char3C (-k) := by
  ext x
  simp only [char3C, ContinuousMap.star_apply, ContinuousMap.coe_mk, char3, star_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.neg_apply, fourier_neg, RCLike.star_def]

/-- The `ℂ`-star-subalgebra of `C(𝕋³, ℂ)` generated by the characters. -/
noncomputable def trigSubalg : StarSubalgebra ℂ C(Torus3, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range char3C)
  star_mem' := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro - ⟨k, rfl⟩; rw [char3C_star]; exact Algebra.subset_adjoin ⟨-k, rfl⟩
    · intro r; rw [← algebraMap_star_comm]; exact Subalgebra.algebraMap_mem _ _
    · intro x y _ _ hx hy; rw [star_add]; exact Subalgebra.add_mem _ hx hy
    · intro x y _ _ hx hy; rw [star_mul]; exact Subalgebra.mul_mem _ hy hx

theorem trigSubalg_separatesPoints : (trigSubalg).SeparatesPoints := by
  intro x y hxy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
  refine ⟨char3 (Pi.single j 1),
    ⟨char3C (Pi.single j 1), Algebra.subset_adjoin ⟨Pi.single j 1, rfl⟩, rfl⟩, ?_⟩
  simp only [char3]
  rw [Finset.prod_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, fourier_zero])
        (fun hb => absurd (Finset.mem_univ j) hb),
      Finset.prod_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, fourier_zero])
        (fun hb => absurd (Finset.mem_univ j) hb)]
  simp only [Pi.single_eq_same, fourier_one]
  intro h
  exact hj (AddCircle.injective_toCircle (by positivity) (Circle.coe_inj.mp h))

theorem trigSubalg_coe :
    Subalgebra.toSubmodule (trigSubalg).toSubalgebra = Submodule.span ℂ (Set.range char3C) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ h => h) ⟨0, char3C_zero⟩ ?_ hx
  rintro - - - - ⟨m, rfl⟩ ⟨n, rfl⟩
  exact ⟨m + n, (char3C_mul m n).symm⟩

/-- The characters span a dense subspace of `C(𝕋³, ℂ)` (Stone–Weierstrass). -/
theorem span_char3C_closure_eq_top :
    (Submodule.span ℂ (Set.range char3C)).topologicalClosure = ⊤ := by
  rw [← trigSubalg_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      trigSubalg_separatesPoints)

/-- The characters span a dense subspace of `L²(𝕋³; ℂ)`. -/
theorem span_char3Lp_closure_eq_top :
    (Submodule.span ℂ (Set.range char3Lp)).topologicalClosure = ⊤ := by
  convert! (ContinuousMap.toLp_denseRange ℂ haarTorus3 ℂ
      (p := 2) (by norm_num)).topologicalClosure_map_submodule span_char3C_closure_eq_top
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- The characters form a Hilbert basis of `L²(𝕋³; ℂ)`. -/
noncomputable def char3HilbertBasis : HilbertBasis (Fin 3 → ℤ) ℂ (Lp ℂ 2 haarTorus3) :=
  HilbertBasis.mk orthonormal_char3Lp span_char3Lp_closure_eq_top.ge

/-! ### `H`-valued Fourier coefficients, characters as multipliers and projections -/

section HVec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The mode space `ℓ²(ℤ³; H)` of all Fourier modes of `𝕋³` with values in `H`. -/
abbrev FourierL2 (H : Type*) [NormedAddCommGroup H] :=
  lp (fun _ : Fin 3 → ℤ => H) 2

/-- The Bochner Fourier coefficient `û(k) = ∫ x, e^{-i k · x} • u(x) dμ(x) ∈ H`. -/
noncomputable def fourierCoeff3 (u : Lp H 2 haarTorus3) (k : Fin 3 → ℤ) : H :=
  ∫ x, (starRingEnd ℂ) (char3 k x) • (u : Torus3 → H) x ∂haarTorus3

omit [CompleteSpace H] in
lemma memLp_char3_smul (k : Fin 3 → ℤ) (v : H) :
    MemLp (fun x : Torus3 => char3 k x • v) 2 haarTorus3 :=
  MemLp.of_le (memLp_const (μ := haarTorus3) v)
    ((continuous_char3 k).measurable.aestronglyMeasurable.smul_const v)
    (Filter.Eventually.of_forall fun x => by rw [norm_smul, norm_char3, one_mul])

/-- The `H`-valued trigonometric monomial `x ↦ e^{i k · x} • v` as an element of `L²(𝕋³; H)`. -/
noncomputable def smulCharLp (k : Fin 3 → ℤ) (v : H) : Lp H 2 haarTorus3 :=
  (memLp_char3_smul k v).toLp (fun x => char3 k x • v)

omit [CompleteSpace H] in
lemma coeFn_smulCharLp (k : Fin 3 → ℤ) (v : H) :
    (smulCharLp k v : Torus3 → H) =ᵐ[haarTorus3] fun x => char3 k x • v :=
  MemLp.coeFn_toLp (memLp_char3_smul k v)

/-- The scalar integral evaluation `∫ x, conj (char3 k x) * char3 m x = δ_{km}`. -/
theorem integral_char3_conj_mul (k m : Fin 3 → ℤ) :
    ∫ x : Torus3, (starRingEnd ℂ) (char3 k x) * char3 m x ∂haarTorus3 =
      if k = m then 1 else 0 := by
  have h := char3_orthonormal k m
  rw [char3Lp_def, char3Lp_def, ContinuousMap.inner_toLp] at h
  simp only [char3C_apply] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

omit [CompleteSpace H] in
theorem integrable_conj_char3_smul (k : Fin 3 → ℤ) (u : Lp H 2 haarTorus3) :
    Integrable (fun x : Torus3 => (starRingEnd ℂ) (char3 k x) • (u : Torus3 → H) x)
      haarTorus3 := by
  refine MemLp.integrable (q := 2) (by norm_num) (MemLp.of_le (Lp.memLp u) ?_ ?_)
  · exact (continuous_star.comp (continuous_char3 k)).measurable.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u)
  · filter_upwards with x
    rw [norm_smul, RCLike.norm_conj, norm_char3, one_mul]

/-- Pairing an `H`-valued trigonometric monomial against `u` computes the Fourier coefficient. -/
theorem inner_smulCharLp (k : Fin 3 → ℤ) (v : H) (u : Lp H 2 haarTorus3) :
    ⟪smulCharLp k v, u⟫_ℂ = ⟪v, fourierCoeff3 u k⟫_ℂ := by
  rw [fourierCoeff3, ← integral_inner (integrable_conj_char3_smul k u)]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_smulCharLp k v] with x hx
  rw [hx, inner_smul_left, inner_smul_right]

/-- Conjugated form: the Fourier coefficient paired against `v` is the monomial paired against `u`. -/
theorem inner_fourierCoeff3 (k : Fin 3 → ℤ) (v : H) (u : Lp H 2 haarTorus3) :
    ⟪v, fourierCoeff3 u k⟫_ℂ = ⟪smulCharLp k v, u⟫_ℂ :=
  (inner_smulCharLp k v u).symm

omit [CompleteSpace H] in
/-- Inner products of trigonometric monomials are orthogonal across distinct modes. -/
theorem inner_smulCharLp_smulCharLp (k m : Fin 3 → ℤ) (v w : H) :
    ⟪smulCharLp k v, smulCharLp m w⟫_ℂ = if k = m then ⟪v, w⟫_ℂ else 0 := by
  rw [L2.inner_def]
  have hfun : (fun x : Torus3 => ⟪(smulCharLp k v : Torus3 → H) x,
      (smulCharLp m w : Torus3 → H) x⟫_ℂ) =ᵐ[haarTorus3]
      fun x => ((starRingEnd ℂ) (char3 k x) * char3 m x) * ⟪v, w⟫_ℂ := by
    filter_upwards [coeFn_smulCharLp k v, coeFn_smulCharLp m w] with x hx hx'
    rw [hx, hx', inner_smul_left, inner_smul_right, mul_assoc]
  rw [integral_congr_ae hfun, integral_mul_const, integral_char3_conj_mul]
  by_cases h : k = m
  · simp [h]
  · simp [h]

theorem fourierCoeff3_smulCharLp (k m : Fin 3 → ℤ) (v : H) :
    fourierCoeff3 (smulCharLp k v) m = if k = m then v else 0 := by
  refine ext_inner_left ℂ fun w => ?_
  rw [inner_fourierCoeff3, inner_smulCharLp_smulCharLp]
  by_cases h : k = m
  · subst h; simp
  · have h' : ¬ (m = k) := fun hh => h hh.symm
    simp [h, h']

/-- The `L²` orthogonal projection onto the modes in a finite set `S`. -/
noncomputable def trigProj (S : Finset (Fin 3 → ℤ)) (u : Lp H 2 haarTorus3) :
    Lp H 2 haarTorus3 :=
  ∑ k ∈ S, smulCharLp k (fourierCoeff3 u k)

theorem inner_trigProj_self (S : Finset (Fin 3 → ℤ)) (u : Lp H 2 haarTorus3) :
    ⟪trigProj S u, u⟫_ℂ = ((∑ k ∈ S, ‖fourierCoeff3 u k‖ ^ 2 : ℝ) : ℂ) := by
  rw [trigProj, sum_inner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smulCharLp, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-! ### The unitary Parseval equivalence `L²(𝕋³; H) ≃ₗᵢ FourierL2 H` -/

omit [CompleteSpace H] in
theorem smulCharLp_add (k : Fin 3 → ℤ) (v w : H) :
    smulCharLp k (v + w) = smulCharLp k v + smulCharLp k w := by
  apply Lp.ext
  filter_upwards [coeFn_smulCharLp k (v + w), coeFn_smulCharLp k v, coeFn_smulCharLp k w,
    Lp.coeFn_add (smulCharLp k v) (smulCharLp k w)] with x h0 h1 h2 h3
  rw [h0, h3, Pi.add_apply, h1, h2, smul_add]

omit [CompleteSpace H] in
theorem smulCharLp_smul (k : Fin 3 → ℤ) (c : ℂ) (v : H) :
    smulCharLp k (c • v) = c • smulCharLp k v := by
  apply Lp.ext
  filter_upwards [coeFn_smulCharLp k (c • v), coeFn_smulCharLp k v,
    Lp.coeFn_smul c (smulCharLp k v)] with x h0 h1 h2
  rw [h0, h2, Pi.smul_apply, h1, smul_comm]

/-- Mode `k` embedding `H ↪ L²(𝕋³; H)`, `v ↦ e^{i k · x} • v`, as a linear isometry. -/
noncomputable def modeIsometry (k : Fin 3 → ℤ) : H →ₗᵢ[ℂ] Lp H 2 haarTorus3 :=
  LinearMap.isometryOfInner
    { toFun := smulCharLp k
      map_add' := smulCharLp_add k
      map_smul' := fun c v => smulCharLp_smul k c v }
    (fun v w => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_smulCharLp_smulCharLp, ite_eq_left rfl])

omit [CompleteSpace H] in
@[simp]
theorem modeIsometry_apply (k : Fin 3 → ℤ) (v : H) : modeIsometry k v = smulCharLp k v := rfl

omit [CompleteSpace H] in
/-- The modewise embeddings form an orthogonal family. -/
theorem orthogonalFamily_modeIsometry :
    OrthogonalFamily ℂ (fun _ : Fin 3 → ℤ => H) modeIsometry := by
  intro k m hkm v w
  simp only [modeIsometry_apply, inner_smulCharLp_smulCharLp, ite_eq_right hkm]

/-- The modewise embeddings have dense total range, so `L²(𝕋³; H)` is a Hilbert sum. -/
theorem isHilbertSum_modeIsometry :
    IsHilbertSum ℂ (fun _ : Fin 3 → ℤ => H) modeIsometry := by
  refine IsHilbertSum.mk orthogonalFamily_modeIsometry ?_
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  have huortho : ∀ k : Fin 3 → ℤ, ∀ v : H, ⟪smulCharLp k v, u⟫_ℂ = 0 := by
    intro k v
    refine hu _ ?_
    refine Submodule.mem_iSup_of_mem k ?_
    exact ⟨v, rfl⟩
  have hcoeff : ∀ k : Fin 3 → ℤ, fourierCoeff3 u k = 0 := by
    intro k
    refine ext_inner_left ℂ fun v => ?_
    rw [inner_fourierCoeff3, huortho k v, inner_zero_right]
  -- Each mode's inner product with `u` vanishes, so pointwise `u = 0` a.e.
  have hae : (u : Torus3 → H) =ᵐ[haarTorus3] 0 := by
    obtain ⟨t, ht_sep, ht_mem⟩ := (Lp.aestronglyMeasurable u).isSeparable_ae_range
    obtain ⟨d, d_count, hd⟩ := ht_sep
    have : Encodable d := d_count.toEncodable
    -- vanishing of all Fourier modes against any fixed `c` gives `⟪c, u x⟫ = 0` a.e.
    have hzero : ∀ c : H, (fun x => ⟪c, (u : Torus3 → H) x⟫_ℂ) =ᵐ[haarTorus3] 0 := by
      intro c
      -- the function `x ↦ ⟪c, u x⟫` has all Fourier coefficients `0`
      have hL2 : MemLp (fun x => ⟪c, (u : Torus3 → H) x⟫_ℂ) 2 haarTorus3 :=
        (Lp.memLp u).const_inner c
      set g : Lp ℂ 2 haarTorus3 := hL2.toLp _ with hg
      have hgcoeff : ∀ k : Fin 3 → ℤ, ⟪char3Lp k, g⟫_ℂ = 0 := by
        intro k
        have hcint : ⟪c, fourierCoeff3 u k⟫_ℂ =
            ∫ x, (starRingEnd ℂ) (char3 k x) * ⟪c, (u : Torus3 → H) x⟫_ℂ ∂haarTorus3 := by
          rw [fourierCoeff3, ← integral_inner (integrable_conj_char3_smul k u)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [inner_smul_right]
        have hgint : ⟪char3Lp k, g⟫_ℂ =
            ∫ x, (starRingEnd ℂ) (char3 k x) * ⟪c, (u : Torus3 → H) x⟫_ℂ ∂haarTorus3 := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_char3Lp k, MemLp.coeFn_toLp hL2] with x hck hgx
          rw [hck, hgx, RCLike.inner_apply, mul_comm]
        rw [hgint, ← hcint, hcoeff k, inner_zero_right]
      have hgzero : g = 0 := by
        apply char3HilbertBasis.repr.injective
        ext k
        rw [map_zero]
        simp only [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
        show ⟪(char3HilbertBasis : (Fin 3 → ℤ) → Lp ℂ 2 haarTorus3) k, g⟫_ℂ = 0
        rw [char3HilbertBasis, HilbertBasis.coe_mk]
        exact hgcoeff k
      calc (fun x => ⟪c, (u : Torus3 → H) x⟫_ℂ)
          =ᵐ[haarTorus3] (g : Torus3 → ℂ) := (MemLp.coeFn_toLp hL2).symm
        _ =ᵐ[haarTorus3] 0 := by rw [hgzero]; exact Lp.coeFn_zero ℂ 2 haarTorus3
    -- combine via the vanishing lemma
    have hall : ∀ᵐ x ∂haarTorus3, ∀ c : d, ⟪(c : H), (u : Torus3 → H) x⟫_ℂ = 0 := by
      rw [ae_all_iff]; intro c; exact hzero (c : H)
    filter_upwards [hall, ht_mem] with x hx hxt
    rw [Pi.zero_apply, ← @inner_self_eq_zero ℂ]
    have h_closed : IsClosed {c : H | ⟪c, (u : Torus3 → H) x⟫_ℂ = 0} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact h_closed.closure_subset_iff.mpr (fun c hc => hx ⟨c, hc⟩) (hd hxt)
  refine Submodule.mem_bot ℂ |>.mpr (Lp.ext ?_)
  exact hae.trans (Lp.coeFn_zero H 2 haarTorus3).symm

/-- The exact unitary Parseval equivalence `L²(𝕋³; H) ≃ₗᵢ[ℂ] ℓ²(ℤ³; H)`, valid for an arbitrary
complex Hilbert space `H`. -/
noncomputable def parsevalEquivTorus3 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Lp H 2 haarTorus3 ≃ₗᵢ[ℂ] FourierL2 H :=
  isHilbertSum_modeIsometry.linearIsometryEquiv

theorem parsevalEquivTorus3_symm_single (k : Fin 3 → ℤ) (v : H) :
    (parsevalEquivTorus3 H).symm (lp.single 2 k v) = smulCharLp k v := by
  rw [parsevalEquivTorus3, IsHilbertSum.linearIsometryEquiv_symm_apply_single]
  rfl

/-- The Parseval equivalence sends `u` to its Fourier-coefficient sequence. -/
theorem parsevalEquivTorus3_apply (u : Lp H 2 haarTorus3) (k : Fin 3 → ℤ) :
    (parsevalEquivTorus3 H u : FourierL2 H) k = fourierCoeff3 u k := by
  refine ext_inner_left ℂ fun c => ?_
  have h1 : ⟪c, (parsevalEquivTorus3 H u : FourierL2 H) k⟫_ℂ
      = ⟪(lp.single 2 k c : FourierL2 H), parsevalEquivTorus3 H u⟫_ℂ := by
    rw [lp.inner_single_left]
  rw [h1]
  have h2 : ⟪(lp.single 2 k c : FourierL2 H), parsevalEquivTorus3 H u⟫_ℂ
      = ⟪(parsevalEquivTorus3 H).symm (lp.single 2 k c), u⟫_ℂ := by
    rw [← (parsevalEquivTorus3 H).inner_map_map
      ((parsevalEquivTorus3 H).symm (lp.single 2 k c)) u]
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [h2, parsevalEquivTorus3_symm_single, inner_smulCharLp]

/-- Parseval's identity: `∑' k, ‖û(k)‖² = ‖u‖²`. -/
theorem tsum_norm_fourierCoeff3_sq (u : Lp H 2 haarTorus3) :
    ∑' k : Fin 3 → ℤ, ‖fourierCoeff3 u k‖ ^ 2 = ‖u‖ ^ 2 := by
  have hnorm : ‖parsevalEquivTorus3 H u‖ = ‖u‖ := (parsevalEquivTorus3 H).norm_map u
  have hsum := lp.norm_rpow_eq_tsum (p := 2)
    (by norm_num) (parsevalEquivTorus3 H u)
  simp only [ENNReal.toReal_ofNat] at hsum
  rw [hnorm] at hsum
  simp_rw [parsevalEquivTorus3_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
    Real.rpow_natCast] at hsum
  exact hsum.symm

/-- Bessel summability of the Fourier coefficients. -/
theorem summable_norm_fourierCoeff3_sq (u : Lp H 2 haarTorus3) :
    Summable (fun k : Fin 3 → ℤ => ‖fourierCoeff3 u k‖ ^ 2) := by
  have := lp.memℓp (parsevalEquivTorus3 H u)
  rw [memℓp_gen_iff (by norm_num)] at this
  simp only [ENNReal.toReal_ofNat] at this
  simp_rw [parsevalEquivTorus3_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
    Real.rpow_natCast] at this
  exact this

/-! ### Closed-operator Bochner Fourier commutation -/

/-- **Closed-operator Fourier commutation**: for a closed operator `A` (`IsClosed A.graph`), if
`u, v ∈ L²(𝕋³; H)` satisfy `u(x) ∈ 𝒟(A)` and `A(u(x)) = v(x)` for a.e. `x`, then for every mode
`k` the Fourier coefficient satisfies `û(k) ∈ 𝒟(A)` and `A(û(k)) = v̂(k)`. -/
theorem fourierCoeff3_closedOp_comm (A : H →ₗ.[ℂ] H)
    (hA : IsClosed (A.graph : Set (H × H))) (u v : Lp H 2 haarTorus3)
    (hpt : ∀ᵐ x ∂haarTorus3, ∃ hx : (u : Torus3 → H) x ∈ A.domain,
      A ⟨(u : Torus3 → H) x, hx⟩ = (v : Torus3 → H) x) (k : Fin 3 → ℤ) :
    ∃ hk : fourierCoeff3 u k ∈ A.domain, A ⟨fourierCoeff3 u k, hk⟩ = fourierCoeff3 v k := by
  set f : Torus3 → H := fun x => (starRingEnd ℂ) (char3 k x) • (u : Torus3 → H) x with hf
  set g : Torus3 → H := fun x => (starRingEnd ℂ) (char3 k x) • (v : Torus3 → H) x with hg
  have hfint : Integrable f haarTorus3 := integrable_conj_char3_smul k u
  have hgint : Integrable g haarTorus3 := integrable_conj_char3_smul k v
  have hmem : ∀ᵐ x ∂haarTorus3, (f x, g x) ∈ (A.graph : Set (H × H)) := by
    filter_upwards [hpt] with x hx
    obtain ⟨hxd, hxA⟩ := hx
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    refine ⟨(starRingEnd ℂ) (char3 k x) • (⟨(u : Torus3 → H) x, hxd⟩ : A.domain), rfl, ?_⟩
    rw [A.map_smul, hxA]
  have hconv : Convex ℝ (A.graph.restrictScalars ℝ : Set (H × H)) := Submodule.convex _
  have hintmem : (∫ x, f x ∂haarTorus3, ∫ x, g x ∂haarTorus3) ∈ (A.graph : Set (H × H)) := by
    have := Convex.integral_mem (μ := haarTorus3) hconv (hA) hmem (hfint.prodMk hgint)
    rwa [integral_pair hfint hgint] at this
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hintmem
  obtain ⟨y, hy1, hy2⟩ := hintmem
  have hy1' : (y : H) = fourierCoeff3 u k := hy1
  have hy2' : A y = fourierCoeff3 v k := hy2
  refine ⟨hy1' ▸ y.2, ?_⟩
  rw [← hy2']
  congr 1
  exact Subtype.ext hy1'.symm

/-- If every Fourier coefficient pair lies in a closed operator's graph, then the
functions themselves take values in the graph almost everywhere. -/
theorem ae_graph_of_fourierCoeff3_closedOp (A : H →ₗ.[ℂ] H)
    (hclosed : IsClosed (A.graph : Set (H × H))) (u v : Lp H 2 haarTorus3)
    (hmode : ∀ k, ∃ hk : fourierCoeff3 u k ∈ A.domain,
      A ⟨fourierCoeff3 u k, hk⟩ = fourierCoeff3 v k) :
    ∀ᵐ x ∂haarTorus3, ∃ hx : u x ∈ A.domain, A ⟨u x, hx⟩ = v x := by
  let P := WithLp 2 (H × H)
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let G : Submodule ℂ P := A.graph.comap e.toLinearEquiv.toLinearMap
  have hG : IsClosed (G : Set P) := hclosed.preimage e.continuous
  let : CompleteSpace G := hG.completeSpace_coe
  let Q : (H × H) →L[ℂ] P :=
    (G.starProjection - ContinuousLinearMap.id ℂ P).comp e.symm.toContinuousLinearMap
  have hQ (p : H × H) : Q p = 0 ↔ p ∈ A.graph := by
    change G.starProjection (e.symm p) - e.symm p = 0 ↔ p ∈ A.graph
    rw [sub_eq_zero, Submodule.starProjection_eq_self_iff]
    exact Iff.rfl
  have huv : MemLp (fun x => (u x, v x)) 2 haarTorus3 :=
    memLp_prod_iff.mpr ⟨Lp.memLp u, Lp.memLp v⟩
  let w := (Q.comp_memLp' huv).toLp _
  have hw := (Q.comp_memLp' huv).coeFn_toLp
  have hw0 : w = 0 := by
    apply (parsevalEquivTorus3 P).injective
    rw [map_zero]
    ext k
    rw [parsevalEquivTorus3_apply]
    obtain ⟨hk, heq⟩ := hmode k
    have hu := integrable_conj_char3_smul k u
    have hv := integrable_conj_char3_smul k v
    change (∫ x, (starRingEnd ℂ) (char3 k x) • w x ∂haarTorus3) = 0
    calc
      _ = ∫ x, Q ((starRingEnd ℂ) (char3 k x) • u x,
          (starRingEnd ℂ) (char3 k x) • v x) ∂haarTorus3 := by
        apply integral_congr_ae
        filter_upwards [hw] with x hx
        exact (congrArg (_ • ·) hx).trans (Q.map_smul _ (u x, v x)).symm
      _ = Q (fourierCoeff3 u k, fourierCoeff3 v k) := by
        rw [Q.integral_comp_comm (hu.prodMk hv), integral_pair hu hv]
        rfl
      _ = 0 := (hQ _).mpr ((A.image_iff hk).mp heq.symm)
  have hz : ⇑w =ᵐ[haarTorus3] 0 := hw0 ▸ Lp.coeFn_zero P 2 haarTorus3
  filter_upwards [hw, hz] with x hx hzero
  have hmem := (hQ (u x, v x)).mp (hx.symm.trans hzero)
  exact ⟨A.mem_domain_of_mem_graph hmem, ((A.image_iff _).mpr hmem).symm⟩

end HVec

/-! ### Nonnegative self-adjoint fiber operator with a positive self-adjoint square root -/

/-- A genuine nonnegative self-adjoint (unbounded) fiber operator `op` on a complex Hilbert space
`H` together with a nonnegative self-adjoint square root `sqrtOp` with `sqrtOp ∘ sqrtOp = op` on
`𝒟(op)`. This rules out pathological pairs such as `op = I, sqrtOp = iI`. -/
structure NonnegSelfAdjointWithSqrt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The nonnegative self-adjoint operator. -/
  op : H →ₗ.[ℂ] H
  /-- Its positive self-adjoint square root. -/
  sqrtOp : H →ₗ.[ℂ] H
  /-- `op` is self-adjoint. -/
  op_selfAdjoint : IsSelfAdjoint op
  /-- `op` is nonnegative. -/
  op_nonneg : ∀ x : op.domain, 0 ≤ (⟪(x : H), op x⟫_ℂ).re
  /-- `sqrtOp` is self-adjoint. -/
  sqrt_selfAdjoint : IsSelfAdjoint sqrtOp
  /-- `sqrtOp` is nonnegative. -/
  sqrt_nonneg : ∀ x : sqrtOp.domain, 0 ≤ (⟪(x : H), sqrtOp x⟫_ℂ).re
  /-- The domain of `op` is contained in that of `sqrtOp`. -/
  dom_le : op.domain ≤ sqrtOp.domain
  /-- `sqrtOp` squares to `op` on `𝒟(op)`. -/
  sqrt_sq : ∀ x : op.domain,
    ∃ h : sqrtOp ⟨x.1, dom_le x.2⟩ ∈ sqrtOp.domain,
      sqrtOp ⟨sqrtOp ⟨x.1, dom_le x.2⟩, h⟩ = op x

/-- A self-adjoint partially-defined operator is symmetric on its domain. -/
theorem selfAdjoint_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x y : A.domain) :
    ⟪A x, (y : H)⟫_ℂ = ⟪(x : H), A y⟫_ℂ := by
  have hdense := hA.dense_domain
  have hfa := LinearPMap.adjoint_isFormalAdjoint (T := A) hdense
  have hAeq : A.adjoint = A := hA
  have hx' : (x : H) ∈ A.adjoint.domain := by rw [hAeq]; exact x.2
  have key := hfa ⟨x.1, hx'⟩ y
  obtain ⟨_, hfeq⟩ := LinearPMap.dExt_iff.mp hAeq
  have hAx : A.adjoint ⟨x.1, hx'⟩ = A x := hfeq (x := ⟨x.1, hx'⟩) (y := x) rfl
  rw [hAx] at key; exact key

namespace NonnegSelfAdjointWithSqrt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `op` has closed graph (it is self-adjoint). -/
theorem op_isClosed (A : NonnegSelfAdjointWithSqrt H) :
    IsClosed (A.op.graph : Set (H × H)) :=
  A.op_selfAdjoint.isClosed

/-- The quadratic-form identity `⟪A^{1/2} x, A^{1/2} x⟫ = ⟪x, A x⟫` on `𝒟(op)`. -/
theorem sqrt_inner_eq (A : NonnegSelfAdjointWithSqrt H) (x : A.op.domain) :
    ⟪A.sqrtOp ⟨x.1, A.dom_le x.2⟩, A.sqrtOp ⟨x.1, A.dom_le x.2⟩⟫_ℂ = ⟪(x : H), A.op x⟫_ℂ := by
  obtain ⟨h, hsq⟩ := A.sqrt_sq x
  have hsymm := selfAdjoint_symm A.sqrtOp A.sqrt_selfAdjoint
    ⟨x.1, A.dom_le x.2⟩ ⟨A.sqrtOp ⟨x.1, A.dom_le x.2⟩, h⟩
  rw [hsq] at hsymm
  rw [← hsymm]

/-- The square-root norm identity `‖A^{1/2} x‖² = Re ⟪x, A x⟫` on `𝒟(op)`. -/
theorem sqrt_norm_sq_eq (A : NonnegSelfAdjointWithSqrt H) (x : A.op.domain) :
    ‖A.sqrtOp ⟨x.1, A.dom_le x.2⟩‖ ^ 2 = (⟪(x : H), A.op x⟫_ℂ).re := by
  rw [← A.sqrt_inner_eq x, inner_self_eq_norm_sq_to_K]
  norm_cast

end NonnegSelfAdjointWithSqrt

/-! ### Concrete Milestone 1 diagonal instance of `NonnegSelfAdjointWithSqrt` -/

namespace Diagonal

open LinearPMap
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι]

/-- The model Hilbert space `ℓ²(ι; ℂ)`. -/
noncomputable abbrev Hd (ι : Type*) := lp (fun _ : ι => ℂ) 2

omit [DecidableEq ι] in
lemma memℓp_mul_iff (w : ι → ℝ) (v : Hd ι) :
    Memℓp (fun n => (w n : ℂ) * (v : ι → ℂ) n) 2 ↔ Summable (fun n => (w n * ‖(v : ι → ℂ) n‖) ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  have hpt : ∀ n, ‖(w n : ℂ) * (v : ι → ℂ) n‖ ^ (2:ℝ≥0∞).toReal = (w n * ‖(v : ι → ℂ) n‖) ^ 2 := by
    intro n
    rw [show ((2:ℝ≥0∞).toReal) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [mul_pow]
  exact ⟨fun h => h.congr hpt, fun h => h.congr fun n => (hpt n).symm⟩

def diagDomain (w : ι → ℝ) : Submodule ℂ (Hd ι) where
  carrier := {v | Memℓp (fun n => (w n : ℂ) * (v : ι → ℂ) n) 2}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have hfun : (fun n => (w n : ℂ) * ((a + b : Hd ι) : ι → ℂ) n)
        = (fun n => (w n : ℂ) * (a : ι → ℂ) n) + (fun n => (w n : ℂ) * (b : ι → ℂ) n) := by
      funext n; rw [lp.coeFn_add]; simp [mul_add]
    rw [hfun]; exact ha.add hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    have hfun : (fun n => (w n : ℂ) * ((0 : Hd ι) : ι → ℂ) n) = 0 := by
      funext n; rw [lp.coeFn_zero]; simp
    rw [hfun]; exact zero_memℓp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    have hfun : (fun n => (w n : ℂ) * ((c • a : Hd ι) : ι → ℂ) n)
        = c • (fun n => (w n : ℂ) * (a : ι → ℂ) n) := by
      funext n; rw [lp.coeFn_smul]; simp [mul_left_comm]
    rw [hfun]; exact ha.const_smul c

omit [DecidableEq ι] in
lemma mem_diagDomain_iff (w : ι → ℝ) (v : Hd ι) :
    v ∈ diagDomain w ↔ Memℓp (fun n => (w n : ℂ) * (v : ι → ℂ) n) 2 := Iff.rfl

def diagOp (w : ι → ℝ) : Hd ι →ₗ.[ℂ] Hd ι where
  domain := diagDomain w
  toFun := {
    toFun := fun v => ⟨fun n => (w n : ℂ) * (v : ι → ℂ) n, (mem_diagDomain_iff w v).mp v.2⟩
    map_add' := by
      intro a b
      apply lp.ext; funext n
      simp only [lp.coeFn_add]
      show (w n : ℂ) * ((a : Hd ι) + (b : Hd ι) : Hd ι) n = _
      rw [lp.coeFn_add]; simp [mul_add]
    map_smul' := by
      intro c a
      apply lp.ext; funext n
      simp only [lp.coeFn_smul, RingHom.id_apply]
      show (w n : ℂ) * ((c • (a : Hd ι) : Hd ι)) n = _
      rw [lp.coeFn_smul]; simp [mul_left_comm] }

omit [DecidableEq ι] in
@[simp] lemma diagOp_apply (w : ι → ℝ) (v : (diagOp w).domain) (n : ι) :
    ((diagOp w v : Hd ι) : ι → ℂ) n = (w n : ℂ) * (v : ι → ℂ) n := rfl

-- domain dense (contains all singles -> dense)
lemma single_mem_diagDomain (w : ι → ℝ) (n : ι) :
    (lp.single 2 n (1:ℂ) : Hd ι) ∈ diagDomain w := by
  rw [mem_diagDomain_iff]
  have hfun : (fun m => (w m : ℂ) * ((lp.single 2 n (1:ℂ) : Hd ι) : ι → ℂ) m)
      = Pi.single n (w n : ℂ) := by
    funext m; rw [lp.single_apply]
    by_cases h : m = n
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
  rw [hfun]
  refine memℓp_gen (summable_of_hasFiniteSupport ?_)
  apply Set.Finite.subset (Set.finite_singleton n)
  intro m hm
  simp only [Function.mem_support, ne_eq] at hm
  by_contra hmn
  exact hm (by rw [Pi.single_eq_of_ne hmn]; simp)

-- formal adjoint of itself
omit [DecidableEq ι] in
lemma diagOp_symm (w : ι → ℝ) : (diagOp w).IsFormalAdjoint (diagOp w) := by
  intro v u
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; funext n
  rw [diagOp_apply]
  show ⟪(w n : ℂ) * (v:ι→ℂ) n, (u:ι→ℂ) n⟫_ℂ = ⟪(v:ι→ℂ) n, (w n:ℂ) * (u:ι→ℂ) n⟫_ℂ
  rw [RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, Complex.conj_ofReal]; ring

lemma vanish_of_single (x : Hd ι) (h : ∀ n : ι, ⟪x, lp.single 2 n (1:ℂ)⟫_ℂ = 0) : x = 0 := by
  classical
  apply lp.ext; funext n
  have h2 := h n
  rw [lp.inner_single_right, RCLike.inner_apply] at h2
  rw [lp.coeFn_zero, Pi.zero_apply]
  simp only [one_mul, map_eq_zero] at h2
  exact h2

lemma diagOp_dense (w : ι → ℝ) : Dense ((diagOp w).domain : Set (Hd ι)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  refine vanish_of_single x (fun n => ?_)
  have hv := hx _ (single_mem_diagDomain w n)
  rw [inner_eq_zero_symm] at hv
  exact hv

lemma adjoint_coeff (w : ι → ℝ) (y : ((diagOp w)†).domain) (n : ι) :
    (((diagOp w)† y : Hd ι) : ι → ℂ) n = (w n : ℂ) * (y : ι → ℂ) n := by
  have hdense := diagOp_dense w
  have hfa := LinearPMap.adjoint_isFormalAdjoint (T := diagOp w) hdense
  have key := hfa y ⟨lp.single 2 n (1:ℂ), single_mem_diagDomain w n⟩
  rw [lp.inner_single_right] at key
  have hAsingle : (((diagOp w) ⟨lp.single 2 n (1:ℂ), single_mem_diagDomain w n⟩ : Hd ι) : ι → ℂ)
      = Pi.single n (w n : ℂ) := by
    funext m
    rw [diagOp_apply, lp.single_apply]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [Pi.single_eq_of_ne hmn, Pi.single_eq_of_ne hmn, mul_zero]
  rw [lp.inner_eq_tsum] at key
  have hrhs : ∑' m, ⟪(y : ι → ℂ) m,
      (((diagOp w) ⟨lp.single 2 n (1:ℂ), single_mem_diagDomain w n⟩ : Hd ι) : ι → ℂ) m⟫_ℂ
      = ⟪(y : ι → ℂ) n, (w n : ℂ)⟫_ℂ := by
    rw [tsum_eq_single n]
    · rw [hAsingle, Pi.single_eq_same]
    · intro m hmn
      rw [hAsingle, Pi.single_eq_of_ne hmn, inner_zero_right]
  rw [hrhs, RCLike.inner_apply, RCLike.inner_apply] at key
  have hc := congrArg (starRingEnd ℂ) key
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, one_mul] at hc
  exact hc

lemma diagOp_le_adjoint (w : ι → ℝ) : diagOp w ≤ (diagOp w)† :=
  (diagOp_symm w).le_adjoint (diagOp_dense w)

lemma adjoint_le_diagOp (w : ι → ℝ) : (diagOp w)† ≤ diagOp w := by
  constructor
  · -- domain inclusion
    intro y hy
    show y ∈ diagDomain w
    rw [mem_diagDomain_iff]
    -- (w n) * y n = (A† y) n  which is in lp
    have hmem := ((diagOp w)† ⟨y, hy⟩ : Hd ι).2
    have hfun : (fun n => (w n : ℂ) * (y : ι → ℂ) n)
        = (((diagOp w)† ⟨y, hy⟩ : Hd ι) : ι → ℂ) := by
      funext n; rw [adjoint_coeff w ⟨y, hy⟩ n]
    rw [hfun]; exact hmem
  · intro x z hxz
    -- (A† x) = diagOp (z) ; both equal via coeff
    apply lp.ext; funext n
    have hax := adjoint_coeff w x n
    rw [hax]
    rw [diagOp_apply]
    rw [← hxz]

lemma diagOp_selfAdjoint (w : ι → ℝ) : IsSelfAdjoint (diagOp w) := by
  rw [LinearPMap.isSelfAdjoint_def]
  exact le_antisymm (adjoint_le_diagOp w) (diagOp_le_adjoint w)

omit [DecidableEq ι] in
lemma inner_diagOp_eq (w : ι → ℝ) (x : (diagOp w).domain) :
    ⟪(x : Hd ι), diagOp w x⟫_ℂ = ∑' n, ((w n : ℂ) * (‖(x : ι → ℂ) n‖ ^ 2 : ℝ)) := by
  rw [lp.inner_eq_tsum]
  congr 1; funext n
  rw [diagOp_apply, RCLike.inner_apply]
  have hconj : (x : ι → ℂ) n * (starRingEnd ℂ) ((x : ι → ℂ) n) = ((‖(x : ι → ℂ) n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; push_cast; ring
  rw [show (w n : ℂ) * (x : ι → ℂ) n * (starRingEnd ℂ) ((x : ι → ℂ) n)
        = (w n : ℂ) * ((x : ι → ℂ) n * (starRingEnd ℂ) ((x : ι → ℂ) n)) from by ring, hconj]

omit [DecidableEq ι] in
lemma diagOp_nonneg (w : ι → ℝ) (hw : ∀ n, 0 ≤ w n) (x : (diagOp w).domain) :
    0 ≤ (⟪(x : Hd ι), diagOp w x⟫_ℂ).re := by
  rw [inner_diagOp_eq]
  have hsum : (∑' n, ((w n : ℂ) * (‖(x : ι → ℂ) n‖ ^ 2 : ℝ)))
      = ((∑' n, (w n * ‖(x : ι → ℂ) n‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; funext n; push_cast; ring
  rw [hsum, Complex.ofReal_re]
  by_cases hsummable : Summable (fun n => w n * ‖(x : ι → ℂ) n‖ ^ 2)
  · exact tsum_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _))
  · rw [tsum_eq_zero_of_not_summable hsummable]

-- domain of op ≤ domain of sqrt (when lam ≥ 0): if lam•x in lp then √lam•x in lp
omit [DecidableEq ι] in
lemma diag_dom_le_sqrt (lam : ι → ℝ) (hlam : ∀ n, 0 ≤ lam n) :
    (diagOp lam).domain ≤ (diagOp (fun n => Real.sqrt (lam n))).domain := by
  intro x hx
  have hx' : Memℓp (fun n => (lam n : ℂ) * (x : ι → ℂ) n) 2 := hx
  show x ∈ diagDomain _
  rw [mem_diagDomain_iff, memℓp_mul_iff]
  rw [memℓp_mul_iff] at hx'
  -- hx : Summable (lam n * ‖x n‖)^2, want Summable (√lam n * ‖x n‖)^2
  have hxsum : Summable (fun n => ‖(x : ι → ℂ) n‖ ^ 2) := by
    have := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num)] at this
    simpa [show ((2:ℝ≥0∞).toReal) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast] using this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hxsum.add hx')
  -- (√lam n * ‖x n‖)^2 = lam n * ‖x n‖^2 ≤ ‖x n‖^2 + (lam n * ‖x n‖)^2
  rw [mul_pow, Real.sq_sqrt (hlam n)]
  nlinarith [sq_nonneg (‖(x : ι → ℂ) n‖), mul_nonneg (hlam n) (sq_nonneg (‖(x : ι → ℂ) n‖)),
    sq_nonneg (lam n * ‖(x : ι → ℂ) n‖), hlam n, norm_nonneg ((x : ι → ℂ) n)]

-- sqrt_sq core: applying √lam twice = lam
omit [DecidableEq ι] in
lemma diag_sqrt_sq (lam : ι → ℝ) (hlam : ∀ n, 0 ≤ lam n) (x : (diagOp lam).domain) :
    ∃ h : (diagOp (fun n => Real.sqrt (lam n))) ⟨x.1, diag_dom_le_sqrt lam hlam x.2⟩
          ∈ (diagOp (fun n => Real.sqrt (lam n))).domain,
      (diagOp (fun n => Real.sqrt (lam n)))
        ⟨(diagOp (fun n => Real.sqrt (lam n))) ⟨x.1, diag_dom_le_sqrt lam hlam x.2⟩, h⟩
        = diagOp lam x := by
  -- √lam • x is in domain of √lam-op (since √lam•(√lam•x) = lam•x in lp)
  have hmem : (diagOp (fun n => Real.sqrt (lam n))) ⟨x.1, diag_dom_le_sqrt lam hlam x.2⟩
      ∈ (diagOp (fun n => Real.sqrt (lam n))).domain := by
    show _ ∈ diagDomain _
    rw [mem_diagDomain_iff]
    have hfun : (fun n => (Real.sqrt (lam n) : ℂ) *
          (((diagOp (fun n => Real.sqrt (lam n))) ⟨x.1, diag_dom_le_sqrt lam hlam x.2⟩ : Hd ι) : ι → ℂ) n)
        = (fun n => (lam n : ℂ) * (x.1 : ι → ℂ) n) := by
      funext n
      rw [diagOp_apply]
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam n)]
    rw [hfun]
    exact (mem_diagDomain_iff lam x.1).mp x.2
  refine ⟨hmem, ?_⟩
  apply lp.ext; funext n
  rw [diagOp_apply, diagOp_apply, diagOp_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam n)]

end Diagonal

/-- **Concrete Milestone 1 instance**: a genuine nonnegative self-adjoint fiber operator with a
positive self-adjoint square root on `ℓ²(ι; ℂ)`, acting on mode `n` by the nonnegative eigenvalue
`lam n` (its square root acting by `√(lam n)`). This models `H_{v,λ}^{(N-1)} + s` in its
eigenbasis. -/
noncomputable def NonnegSelfAdjointWithSqrt.ofDiagonal {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (hlam : ∀ n, 0 ≤ lam n) :
    NonnegSelfAdjointWithSqrt (Diagonal.Hd ι) where
  op := Diagonal.diagOp lam
  sqrtOp := Diagonal.diagOp (fun n => Real.sqrt (lam n))
  op_selfAdjoint := Diagonal.diagOp_selfAdjoint lam
  op_nonneg := Diagonal.diagOp_nonneg lam hlam
  sqrt_selfAdjoint := Diagonal.diagOp_selfAdjoint _
  sqrt_nonneg := Diagonal.diagOp_nonneg _ (fun _ => Real.sqrt_nonneg _)
  dom_le := Diagonal.diag_dom_le_sqrt lam hlam
  sqrt_sq := Diagonal.diag_sqrt_sq lam hlam


/-! ### All-mode Fourier-space identity (Eq. 8A.9) -/

section FourierIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The integer squared frequency `|k|² = ∑ i (kᵢ)²`. -/
def freqSq (k : Fin 3 → ℤ) : ℝ := ∑ i, (k i : ℝ) ^ 2

theorem freqSq_nonneg (k : Fin 3 → ℤ) : 0 ≤ freqSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace H] in
/-- Modewise expansion of `‖a • x + 2 • y‖²`. -/
theorem norm_smul_add_two_smul_sq (a : ℝ) (x y : H) :
    ‖((a : ℂ)) • x + (2 : ℂ) • y‖ ^ 2
      = a ^ 2 * ‖x‖ ^ 2 + 4 * (a * (inner ℂ x y).re) + 4 * ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul]
  simp only [Complex.norm_real, RCLike.norm_ofNat]
  rw [inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal]
  rw [mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  have hre : (RCLike.re ((a : ℂ) * ((2 : ℂ) * inner ℂ x y))) = a * 2 * (inner ℂ x y).re := by
    rw [show (a : ℂ) * ((2 : ℂ) * inner ℂ x y) = ((a * 2 : ℝ) : ℂ) * inner ℂ x y from by
      push_cast; ring]
    rw [show RCLike.re (((a * 2 : ℝ) : ℂ) * inner ℂ x y)
          = Complex.re (((a * 2 : ℝ) : ℂ) * inner ℂ x y) from rfl, Complex.re_ofReal_mul]
  rw [hre]; ring

omit [CompleteSpace H] in
/-- Automatic cross-term summability via the Young/Cauchy–Schwarz bound. -/
theorem freqSq_snorm_summable (ksq : (Fin 3 → ℤ) → ℝ) (u Au : (Fin 3 → ℤ) → H)
    (snorm : (Fin 3 → ℤ) → ℝ) (hsnorm : ∀ k, snorm k = (inner ℂ (u k) (Au k)).re)
    (hksq0 : ∀ k, 0 ≤ ksq k) (hsn0 : ∀ k, 0 ≤ snorm k)
    (h1 : Summable (fun k => ksq k ^ 2 * ‖u k‖ ^ 2))
    (h2 : Summable (fun k => ‖Au k‖ ^ 2)) :
    Summable (fun k => ksq k * snorm k) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hksq0 k) (hsn0 k)) (fun k => ?_) (h1.add h2)
  have hcs : snorm k ≤ ‖u k‖ * ‖Au k‖ := by
    rw [hsnorm]
    calc (inner ℂ (u k) (Au k)).re ≤ ‖inner ℂ (u k) (Au k)‖ := Complex.re_le_norm _
      _ ≤ ‖u k‖ * ‖Au k‖ := norm_inner_le_norm _ _
  have hcs2 : ksq k * snorm k ≤ ksq k * (‖u k‖ * ‖Au k‖) :=
    mul_le_mul_of_nonneg_left hcs (hksq0 k)
  nlinarith [hcs2, sq_nonneg (ksq k * ‖u k‖ - ‖Au k‖),
    norm_nonneg (u k), norm_nonneg (Au k), hksq0 k]

omit [CompleteSpace H] in
/-- **Abstract all-mode Fourier identity** underlying Eq. (8A.9). -/
theorem fourier_square_tsum_identity (ksq : (Fin 3 → ℤ) → ℝ) (u Au : (Fin 3 → ℤ) → H)
    (snorm : (Fin 3 → ℤ) → ℝ) (hsnorm : ∀ k, snorm k = (inner ℂ (u k) (Au k)).re)
    (hksq0 : ∀ k, 0 ≤ ksq k) (hsn0 : ∀ k, 0 ≤ snorm k)
    (h1 : Summable (fun k => ksq k ^ 2 * ‖u k‖ ^ 2))
    (h2 : Summable (fun k => ‖Au k‖ ^ 2)) :
    ∑' k, ‖((ksq k : ℂ)) • u k + (2 : ℂ) • Au k‖ ^ 2
      = (∑' k, ksq k ^ 2 * ‖u k‖ ^ 2) + 4 * (∑' k, ksq k * snorm k)
        + 4 * (∑' k, ‖Au k‖ ^ 2) := by
  have hcross := freqSq_snorm_summable ksq u Au snorm hsnorm hksq0 hsn0 h1 h2
  have hfun : (fun k => ‖((ksq k : ℂ)) • u k + (2 : ℂ) • Au k‖ ^ 2)
      = fun k => ksq k ^ 2 * ‖u k‖ ^ 2 + 4 * (ksq k * snorm k) + 4 * ‖Au k‖ ^ 2 := by
    funext k; rw [norm_smul_add_two_smul_sq, hsnorm]
  rw [hfun, (h1.add (hcross.mul_left 4)).tsum_add (h2.mul_left 4),
    h1.tsum_add (hcross.mul_left 4), tsum_mul_left, tsum_mul_left]

/-- **All-mode Fourier-space fiber-operator square identity (Eq. 8A.9)**. For a nonnegative
self-adjoint fiber operator `A` with square root, and a mode sequence `û` lying modewise in the
operator domain with the two summability hypotheses, the squared norm of `(|k|² + 2A)û` splits
exactly into bending, square-root-gradient and operator terms. -/
theorem fiber_operator_square_identity_8A9_fourier (A : NonnegSelfAdjointWithSqrt H)
    (û : (Fin 3 → ℤ) → H) (hmem : ∀ k, û k ∈ A.op.domain)
    (h1 : Summable (fun k => freqSq k ^ 2 * ‖û k‖ ^ 2))
    (h2 : Summable (fun k => ‖A.op ⟨û k, hmem k⟩‖ ^ 2)) :
    Summable (fun k => freqSq k * ‖A.sqrtOp ⟨û k, A.dom_le (hmem k)⟩‖ ^ 2) ∧
    ∑' k, ‖((freqSq k : ℂ)) • û k + (2 : ℂ) • A.op ⟨û k, hmem k⟩‖ ^ 2
      = (∑' k, freqSq k ^ 2 * ‖û k‖ ^ 2)
        + 4 * (∑' k, freqSq k * ‖A.sqrtOp ⟨û k, A.dom_le (hmem k)⟩‖ ^ 2)
        + 4 * (∑' k, ‖A.op ⟨û k, hmem k⟩‖ ^ 2) := by
  set Au : (Fin 3 → ℤ) → H := fun k => A.op ⟨û k, hmem k⟩ with hAu
  set snorm : (Fin 3 → ℤ) → ℝ := fun k => ‖A.sqrtOp ⟨û k, A.dom_le (hmem k)⟩‖ ^ 2 with hsn
  have hsnorm : ∀ k, snorm k = (inner ℂ (û k) (Au k)).re := by
    intro k
    have := A.sqrt_norm_sq_eq ⟨û k, hmem k⟩
    simpa [hsn, hAu] using this
  have hsn0 : ∀ k, 0 ≤ snorm k := fun k => by positivity
  refine ⟨freqSq_snorm_summable freqSq û Au snorm hsnorm freqSq_nonneg hsn0 h1 h2, ?_⟩
  exact fourier_square_tsum_identity freqSq û Au snorm hsnorm freqSq_nonneg hsn0 h1 h2

end FourierIdentity


/-! ### Exact `1/4`-absorption identity -/

/-- The exact `1/4`-absorption identity and inequality: for all real `F, H_c`,
`F²/3 + 4 H_c² − (F + 2 H_c)²/4 = (F − 6 H_c)²/12 ≥ 0`. -/
theorem quarter_coeff_absorption_8A9 (F H_c : ℝ) :
    F ^ 2 / 3 + 4 * H_c ^ 2 - (F + 2 * H_c) ^ 2 / 4 = (F - 6 * H_c) ^ 2 / 12 ∧
      (F + 2 * H_c) ^ 2 / 4 ≤ F ^ 2 / 3 + 4 * H_c ^ 2 := by
  refine ⟨by ring, ?_⟩
  nlinarith [sq_nonneg (F - 6 * H_c)]

/-! ### Weak derivatives on the physical torus -/

noncomputable def torusLift (t : Fin 3 → ℝ) : Torus3 := fun j => (t j : AddCircle (2 * Real.pi))

private noncomputable def liftRep (x : Torus3) : Fin 3 → ℝ := fun j => (x j).out

private theorem torusLift_rep (x : Torus3) : torusLift (liftRep x) = x :=
  funext fun j => Quotient.out_eq (x j)

open scoped ContDiff

def IsSmoothPeriodic (φ : Torus3 → ℂ) : Prop := ContDiff ℝ ∞ (φ ∘ torusLift)

noncomputable def periodicPartial (j : Fin 3) (φ : Torus3 → ℂ) (x : Torus3) : ℂ :=
  fderiv ℝ (φ ∘ torusLift) (fun i => (x i).out) (Pi.single j 1)

private theorem torusLift_add (s t : Fin 3 → ℝ) : torusLift (s + t) = torusLift s + torusLift t :=
  rfl

theorem periodicPartial_torusLift (j : Fin 3) (φ : Torus3 → ℂ) (t : Fin 3 → ℝ) :
    periodicPartial j φ (torusLift t) = fderiv ℝ (φ ∘ torusLift) t (Pi.single j 1) := by
  let a := liftRep (torusLift t) - t
  have ha : torusLift a = 0 := by
    change torusLift (liftRep (torusLift t)) - torusLift t = 0
    rw [torusLift_rep, sub_self]
  have hf : (fun s => (φ ∘ torusLift) (s + a)) = φ ∘ torusLift := by
    funext s
    simp [torusLift_add, ha]
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := φ ∘ torusLift) (x := t) a
  rw [hf, show t + a = liftRep (torusLift t) by dsimp [a]; abel] at hd
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L (Pi.single j 1)) hd.symm

private noncomputable def charPhase (k : Fin 3 → ℤ) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  ∑ j, (-(Complex.I * (k j : ℂ))) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j))

private theorem star_char3_lift (k : Fin 3 → ℤ) :
    (fun x => star (char3 k x)) ∘ torusLift = fun t => Complex.exp (charPhase k t) := by
  funext t
  change (starRingEnd ℂ) (∏ j, fourier (k j) ((t j : ℝ) : AddCircle (2 * Real.pi))) = _
  rw [map_prod]
  simp only [charPhase, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fourier_coe_apply, ← Complex.exp_conj]
  congr 1
  push_cast
  simp [map_div₀, Complex.conj_I]
  field_simp [Real.pi_ne_zero]

theorem isSmoothPeriodic_star_char3 (k : Fin 3 → ℤ) :
    IsSmoothPeriodic (fun x => star (char3 k x)) := by
  unfold IsSmoothPeriodic
  rw [star_char3_lift]
  fun_prop

theorem periodicPartial_star_char3 (j : Fin 3) (k : Fin 3 → ℤ) (x : Torus3) :
    periodicPartial j (fun y => star (char3 k y)) x =
      (-(Complex.I * (k j : ℂ))) * star (char3 k x) := by
  obtain ⟨t, rfl⟩ : ∃ t, torusLift t = x := ⟨_, torusLift_rep x⟩
  rw [periodicPartial_torusLift, star_char3_lift, (charPhase k).hasFDerivAt.cexp.fderiv]
  rw [show star (char3 k (torusLift t)) = _ from congrFun (star_char3_lift k) t]
  simp [charPhase, Pi.single_apply, apply_ite, mul_comm]

section Physical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def HasWeakPeriodicDeriv (u g : Lp H 2 haarTorus3) (j : Fin 3) : Prop :=
  ∀ φ : Torus3 → ℂ, IsSmoothPeriodic φ →
    ∫ x, periodicPartial j φ x • u x ∂haarTorus3 = - ∫ x, φ x • g x ∂haarTorus3

omit [CompleteSpace H] in
theorem HasWeakPeriodicDeriv.fourierCoeff3 {u g : Lp H 2 haarTorus3} {j : Fin 3}
    (h : HasWeakPeriodicDeriv u g j) (k : Fin 3 → ℤ) :
    Periodic.fourierCoeff3 g k = (Complex.I * (k j : ℂ)) • Periodic.fourierCoeff3 u k := by
  have ht := h _ (isSmoothPeriodic_star_char3 k)
  simp_rw [periodicPartial_star_char3, mul_smul, integral_smul, neg_smul] at ht
  exact (neg_inj.mp ht).symm

structure PeriodicH2 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  toL2 : Lp H 2 haarTorus3
  d1 : Fin 3 → Lp H 2 haarTorus3
  d2 : Fin 3 → Fin 3 → Lp H 2 haarTorus3
  hasDeriv1 : ∀ i, HasWeakPeriodicDeriv toL2 (d1 i) i
  hasDeriv2 : ∀ i j, HasWeakPeriodicDeriv (d1 i) (d2 i j) j

noncomputable def PeriodicH2.negLaplacian (u : PeriodicH2 H) : Lp H 2 haarTorus3 :=
  - ∑ i, u.d2 i i

theorem PeriodicH2.fourierCoeff3_d1 (u : PeriodicH2 H) (i : Fin 3) (k : Fin 3 → ℤ) :
    fourierCoeff3 (u.d1 i) k = (Complex.I * (k i : ℂ)) • fourierCoeff3 u.toL2 k :=
  (u.hasDeriv1 i).fourierCoeff3 k

theorem PeriodicH2.fourierCoeff3_d2 (u : PeriodicH2 H) (i j : Fin 3) (k : Fin 3 → ℤ) :
    fourierCoeff3 (u.d2 i j) k = (-((k i : ℂ) * (k j : ℂ))) • fourierCoeff3 u.toL2 k := by
  rw [(u.hasDeriv2 i j).fourierCoeff3, u.fourierCoeff3_d1, smul_smul]
  congr 1
  linear_combination ((k i : ℂ) * k j) * Complex.I_mul_I

private noncomputable def coeffMap (k : Fin 3 → ℤ) : Lp H 2 haarTorus3 →L[ℂ] H :=
  (lp.evalCLM ℂ _ 2 k).comp (parsevalEquivTorus3 H).toContinuousLinearEquiv.toContinuousLinearMap

private theorem coeffMap_apply (u : Lp H 2 haarTorus3) (k : Fin 3 → ℤ) :
    coeffMap k u = fourierCoeff3 u k := parsevalEquivTorus3_apply u k

theorem PeriodicH2.fourierCoeff3_negLaplacian (u : PeriodicH2 H) (k : Fin 3 → ℤ) :
    fourierCoeff3 u.negLaplacian k = (freqSq k : ℂ) • fourierCoeff3 u.toL2 k := by
  rw [← coeffMap_apply, negLaplacian, map_neg, map_sum]
  simp only [coeffMap_apply, u.fourierCoeff3_d2, neg_smul, Finset.sum_neg_distrib, neg_neg,
    ← Finset.sum_smul, freqSq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, sq]

omit [CompleteSpace H] in
private theorem norm_freq_smul (a : ℝ) (v : H) : ‖(a : ℂ) • v‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem PeriodicH2.summable_freqSq_sq (u : PeriodicH2 H) :
    Summable (fun k => freqSq k ^ 2 * ‖fourierCoeff3 u.toL2 k‖ ^ 2) := by
  simpa only [u.fourierCoeff3_negLaplacian, norm_freq_smul] using
    summable_norm_fourierCoeff3_sq u.negLaplacian

private theorem norm_d2_coeff (u : PeriodicH2 H) (i j : Fin 3) (k : Fin 3 → ℤ) :
    ‖fourierCoeff3 (u.d2 i j) k‖ ^ 2 =
      (k i : ℝ)^2 * (k j : ℝ)^2 * ‖fourierCoeff3 u.toL2 k‖^2 := by
  rw [u.fourierCoeff3_d2, ← Complex.ofReal_intCast, ← Complex.ofReal_intCast (k j),
    ← Complex.ofReal_mul, ← Complex.ofReal_neg, norm_freq_smul, neg_sq, mul_pow]

theorem PeriodicH2.hessian_parseval (u : PeriodicH2 H) :
    ∑ i, ∑ j, ‖u.d2 i j‖ ^ 2 = ∑' k, freqSq k ^ 2 * ‖fourierCoeff3 u.toL2 k‖ ^ 2 := by
  have hs i j := summable_norm_fourierCoeff3_sq (u.d2 i j)
  simp_rw [← tsum_norm_fourierCoeff3_sq (u.d2 _ _)]
  simp_rw [← Summable.tsum_finsetSum (fun j _ => hs _ j)]
  rw [← Summable.tsum_finsetSum (fun i _ => summable_sum (s := Finset.univ) (fun j _ => hs i j))]
  apply tsum_congr
  intro k
  simp_rw [norm_d2_coeff]
  rw [sq (freqSq k), freqSq, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]

private theorem coord_le_freq (k : Fin 3 → ℤ) (i : Fin 3) : (k i : ℝ)^2 ≤ freqSq k :=
  Finset.single_le_sum (f := fun j => (k j : ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem split_freq (s : (Fin 3 → ℤ) → ℝ) (hs : ∀ k, 0 ≤ s k)
    (h : Summable (fun k => freqSq k * s k)) :
    (∀ i, Summable (fun k => (k i : ℝ)^2 * s k)) ∧
    (∑' k, freqSq k * s k) = ∑ i, ∑' k, (k i : ℝ)^2 * s k := by
  have hi (i : Fin 3) : Summable (fun k => (k i : ℝ)^2 * s k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (hs k))
      (fun k => mul_le_mul_of_nonneg_right (coord_le_freq k i) (hs k)) h
  refine ⟨hi, ?_⟩
  simp only [freqSq, Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun i _ => hi i)

theorem fiber_operator_square_identity_8A9_fourier_split (A : NonnegSelfAdjointWithSqrt H)
    (û : (Fin 3 → ℤ) → H) (hmem : ∀ k, û k ∈ A.op.domain)
    (h1 : Summable (fun k => freqSq k ^ 2 * ‖û k‖ ^ 2))
    (h2 : Summable (fun k => ‖A.op ⟨û k, hmem k⟩‖ ^ 2)) :
    (∀ i : Fin 3, Summable (fun k => (k i : ℝ)^2 * ‖A.sqrtOp ⟨û k, A.dom_le (hmem k)⟩‖^2)) ∧
    ∑' k, ‖(freqSq k : ℂ) • û k + (2 : ℂ) • A.op ⟨û k, hmem k⟩‖ ^ 2 =
      (∑' k, freqSq k ^ 2 * ‖û k‖ ^ 2) +
      4 * (∑ i, ∑' k, (k i : ℝ)^2 * ‖A.sqrtOp ⟨û k, A.dom_le (hmem k)⟩‖^2) +
      4 * (∑' k, ‖A.op ⟨û k, hmem k⟩‖ ^ 2) := by
  obtain ⟨hs, he⟩ := fiber_operator_square_identity_8A9_fourier A û hmem h1 h2
  obtain ⟨hi, hsplit⟩ := split_freq _ (fun _ => sq_nonneg _) hs
  exact ⟨hi, hsplit ▸ he⟩

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem mem_fourierL2 (v : (Fin 3 → ℤ) → H) (h : Summable (fun k => ‖v k‖^2)) :
    Memℓp v 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa only [ENNReal.toReal_ofNat, ← Real.rpow_two] using h

private theorem coeff_inverse (v : FourierL2 H) (k : Fin 3 → ℤ) :
    fourierCoeff3 ((parsevalEquivTorus3 H).symm v) k = v k := by
  rw [← parsevalEquivTorus3_apply, LinearIsometryEquiv.apply_symm_apply]

omit [CompleteSpace H] in
private theorem norm_ik_smul (a : ℤ) (v : H) :
    ‖(Complex.I * (a : ℂ)) • v‖^2 = (a : ℝ)^2 * ‖v‖^2 := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem fiber_operator_square_identity_8A9_physical (A : NonnegSelfAdjointWithSqrt H)
    (u : PeriodicH2 H) (Au : Lp H 2 haarTorus3)
    (hAu : ∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ A.op.domain, A.op ⟨u.toL2 x, h⟩ = Au x) :
    ∃ sqrtA_d1 : Fin 3 → Lp H 2 haarTorus3,
      (∀ i k, ∃ hd : fourierCoeff3 (u.d1 i) k ∈ A.sqrtOp.domain,
        fourierCoeff3 (sqrtA_d1 i) k = A.sqrtOp ⟨fourierCoeff3 (u.d1 i) k, hd⟩) ∧
      (∀ i, ∀ᵐ x ∂haarTorus3, ∃ hx : u.d1 i x ∈ A.sqrtOp.domain,
        A.sqrtOp ⟨u.d1 i x, hx⟩ = sqrtA_d1 i x) ∧
      ‖u.negLaplacian + (2 : ℂ) • Au‖ ^ 2 = (∑ i, ∑ j, ‖u.d2 i j‖ ^ 2) +
        4 * (∑ i, ‖sqrtA_d1 i‖ ^ 2) + 4 * ‖Au‖ ^ 2 := by
  choose hm hop using fourierCoeff3_closedOp_comm A.op A.op_isClosed u.toL2 Au hAu
  let v k := A.sqrtOp ⟨fourierCoeff3 u.toL2 k, A.dom_le (hm k)⟩
  obtain ⟨hs, he⟩ := fiber_operator_square_identity_8A9_fourier_split A _ hm u.summable_freqSq_sq
    (by simpa only [hop] using summable_norm_fourierCoeff3_sq Au)
  let w (i : Fin 3) : FourierL2 H := ⟨fun k => (Complex.I * (k i : ℂ)) • v k,
    mem_fourierL2 _ (by simpa only [norm_ik_smul] using hs i)⟩
  let g i := (parsevalEquivTorus3 H).symm (w i)
  have hg i k : fourierCoeff3 (g i) k = (Complex.I * (k i : ℂ)) • v k := coeff_inverse (w i) k
  have hmode i k : ∃ hd : fourierCoeff3 (u.d1 i) k ∈ A.sqrtOp.domain,
      fourierCoeff3 (g i) k = A.sqrtOp ⟨fourierCoeff3 (u.d1 i) k, hd⟩ := by
    rw [u.fourierCoeff3_d1]
    let z : A.sqrtOp.domain := ⟨_, A.dom_le (hm k)⟩
    refine ⟨A.sqrtOp.domain.smul_mem _ z.property, ?_⟩
    exact (hg i k).trans (A.sqrtOp.map_smul (Complex.I * (k i : ℂ)) z).symm
  refine ⟨g, hmode, ?_, ?_⟩
  · intro i
    apply ae_graph_of_fourierCoeff3_closedOp A.sqrtOp A.sqrt_selfAdjoint.isClosed
    intro k
    obtain ⟨hd, heq⟩ := hmode i k
    exact ⟨hd, heq.symm⟩
  · have hg2 i : ‖g i‖^2 = ∑' k, (k i : ℝ)^2 * ‖v k‖^2 := by
      simp only [← tsum_norm_fourierCoeff3_sq (g i), hg, norm_ik_smul]
    simp only [hop] at he
    rw [← tsum_norm_fourierCoeff3_sq (u.negLaplacian + _), u.hessian_parseval]
    have hcoeff k : fourierCoeff3 (u.negLaplacian + (2 : ℂ) • Au) k =
        (freqSq k : ℂ) • fourierCoeff3 u.toL2 k + (2 : ℂ) • fourierCoeff3 Au k := by
      rw [← coeffMap_apply, map_add, map_smul, coeffMap_apply, coeffMap_apply,
        u.fourierCoeff3_negLaplacian]
    simp only [hcoeff, hg2]
    rw [tsum_norm_fourierCoeff3_sq Au] at he
    exact he

private theorem lift_openQuotient : IsOpenQuotientMap torusLift :=
  IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

private theorem test_continuous {φ : Torus3 → ℂ} (h : IsSmoothPeriodic φ) : Continuous φ :=
  lift_openQuotient.continuous_comp_iff.mp h.continuous

private theorem partial_continuous {φ : Torus3 → ℂ} (h : IsSmoothPeriodic φ) (j : Fin 3) :
    Continuous (periodicPartial j φ) := by
  apply lift_openQuotient.continuous_comp_iff.mp
  change Continuous (fun t => periodicPartial j φ (torusLift t))
  simp_rw [periodicPartial_torusLift]
  exact (h.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

private theorem partial_along {φ : Torus3 → ℂ} (h : IsSmoothPeriodic φ) (j : Fin 3)
    (x : Torus3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => φ (x + torusLift (r • Pi.single j 1)))
      (periodicPartial j φ (x + torusLift (s • Pi.single j 1))) s := by
  obtain ⟨t, rfl⟩ : ∃ t, torusLift t = x := ⟨_, torusLift_rep x⟩
  simp_rw [← torusLift_add, periodicPartial_torusLift]
  have hd := (h.differentiable (by simp)).differentiableAt
    (x := t + s • Pi.single j 1)
  simpa only [one_smul, Function.comp_def] using
    hd.hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_id' s).smul_const (Pi.single j 1)).const_add t)

private theorem integral_partial_zero {φ : Torus3 → ℂ} (h : IsSmoothPeriodic φ) (j : Fin 3) :
    ∫ x, periodicPartial j φ x ∂haarTorus3 = 0 := by
  let T (r : ℝ) := torusLift (r • Pi.single j 1)
  let d : C(Torus3, ℂ) := ⟨_, partial_continuous h j⟩
  have hT (r : ℝ) : Continuous (fun x : Torus3 => x + T r) := continuous_id.add continuous_const
  have hF (r : ℝ) := (test_continuous h).comp (hT r)
  have hF' (r : ℝ) := d.continuous.comp (hT r)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := haarTorus3) (F := fun r x => φ (x + T r)) (F' := fun r x => d (x + T r))
    (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => ‖d‖) Filter.univ_mem
    (.of_forall fun r => (hF r).aestronglyMeasurable) ((hF 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hF' 0).aestronglyMeasurable
    (.of_forall fun x r _ => d.norm_coe_le_norm (x + T r)) (integrable_const _)
    (.of_forall fun x r _ => partial_along h j x r)
  have : haarTorus3.IsAddRightInvariant := by unfold haarTorus3; infer_instance
  simp only [integral_add_right_eq_self] at hd
  have he := hd.2.unique (hasDerivAt_const (0 : ℝ) (∫ x, φ x ∂haarTorus3))
  simpa [d, T, torusLift] using he

private theorem integral_parts {φ ψ : Torus3 → ℂ} (h : IsSmoothPeriodic φ)
    (g : IsSmoothPeriodic ψ) (j : Fin 3) :
    (∫ x, periodicPartial j φ x * ψ x ∂haarTorus3) =
      - ∫ x, φ x * periodicPartial j ψ x ∂haarTorus3 := by
  have hp : IsSmoothPeriodic (fun x => φ x * ψ x) := h.mul g
  have hd x : periodicPartial j (fun y => φ y * ψ y) x =
      periodicPartial j φ x * ψ x + φ x * periodicPartial j ψ x := by
    have he := ((partial_along h j x 0).mul (partial_along g j x 0)).unique
      (partial_along hp j x 0)
    simpa only [zero_smul, show torusLift 0 = 0 from rfl, add_zero] using he.symm
  have he := integral_partial_zero hp j
  simp_rw [hd] at he
  rw [integral_add (f := fun x => periodicPartial j φ x * ψ x)
    (g := fun x => φ x * periodicPartial j ψ x)
    (((partial_continuous h j).mul (test_continuous g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((test_continuous h).mul (partial_continuous g j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at he
  exact eq_neg_of_add_eq_zero_left he

private theorem integral_parts_char {φ : Torus3 → ℂ} (h : IsSmoothPeriodic φ)
    (j : Fin 3) (k : Fin 3 → ℤ) :
    (∫ x, periodicPartial j φ x * char3 k x ∂haarTorus3) =
      -((∫ x, φ x * char3 k x ∂haarTorus3) * (Complex.I * (k j : ℂ))) := by
  have hc (x : Torus3) : star (char3 (-k) x) = char3 k x := by
    simpa using congrArg (fun f : C(Torus3, ℂ) => f x) (char3C_star (-k))
  have he := integral_parts h (isSmoothPeriodic_star_char3 (-k)) j
  simp_rw [periodicPartial_star_char3, hc, Pi.neg_apply, Int.cast_neg, mul_neg, neg_neg,
    mul_comm (Complex.I * (k j : ℂ)), ← mul_assoc, integral_mul_const] at he
  simpa only [mul_assoc] using he

private noncomputable def testPair (φ : C(Torus3, ℂ)) : Lp H 2 haarTorus3 →L[ℂ] H :=
  (ContinuousLinearMap.lsmul ℂ ℂ).lpPairing haarTorus3 2 2 (ContinuousMap.toLp 2 haarTorus3 ℂ φ)

private theorem testPair_apply (φ : C(Torus3, ℂ)) (u : Lp H 2 haarTorus3) :
    testPair φ u = ∫ x, φ x • u x ∂haarTorus3 := by
  rw [testPair, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℂ) φ] with x hx
  rw [hx]
  rfl

private theorem hasSum_testPair (φ : C(Torus3, ℂ)) (u : Lp H 2 haarTorus3) :
    HasSum (fun k => (∫ x, φ x * char3 k x ∂haarTorus3) • fourierCoeff3 u k)
      (∫ x, φ x • u x ∂haarTorus3) := by
  have hu : HasSum (fun k => smulCharLp k (fourierCoeff3 u k)) u := by
    have hs := isHilbertSum_modeIsometry.hasSum_linearIsometryEquiv_symm (parsevalEquivTorus3 H u)
    change HasSum (fun k => modeIsometry k (parsevalEquivTorus3 H u k))
      ((parsevalEquivTorus3 H).symm (parsevalEquivTorus3 H u)) at hs
    simpa only [LinearIsometryEquiv.symm_apply_apply, parsevalEquivTorus3_apply, modeIsometry_apply]
      using hs
  rw [← testPair_apply]
  refine (hu.mapL (testPair φ)).congr_fun fun k => ?_
  rw [testPair_apply, ← integral_smul_const]
  apply integral_congr_ae
  filter_upwards [coeFn_smulCharLp k (fourierCoeff3 u k)] with x hx
  rw [hx, mul_smul]

/-- A weak periodic derivative is characterized by the Fourier multiplier on every mode. -/
theorem fourierCoeff3_hasWeakPeriodicDeriv {u g : Lp H 2 haarTorus3} {j : Fin 3} :
    HasWeakPeriodicDeriv u g j ↔
      ∀ k, fourierCoeff3 g k = (Complex.I * (k j : ℂ)) • fourierCoeff3 u k := by
  refine ⟨fun h => h.fourierCoeff3, ?_⟩
  intro hg φ hφ
  have hu := hasSum_testPair (⟨_, partial_continuous hφ j⟩ : C(Torus3, ℂ)) u
  have hv := (hasSum_testPair (⟨φ, test_continuous hφ⟩ : C(Torus3, ℂ)) g).neg
  apply hu.unique (hv.congr_fun fun k => ?_)
  change (∫ x, periodicPartial j φ x * char3 k x ∂haarTorus3) • fourierCoeff3 u k =
    -((∫ x, φ x * char3 k x ∂haarTorus3) • fourierCoeff3 g k)
  rw [integral_parts_char hφ j, hg, neg_smul, mul_smul]

/-- Fourier coefficients with the inhomogeneous periodic Sobolev weight of order two. -/
abbrev FourierH2 (H : Type*) [NormedAddCommGroup H] :=
  {v : FourierL2 H // Summable (fun k => (1 + freqSq k)^2 * ‖v k‖^2)}

/-- Recover both orders of weak derivatives by inverse Fourier transformation. -/
@[no_expose]
noncomputable def PeriodicH2.ofFourierH2 (v : FourierH2 H) : PeriodicH2 H := by
  let m (i : Fin 3) (k : Fin 3 → ℤ) := Complex.I * (k i : ℂ)
  have hbound (k : Fin 3 → ℤ) : ∀ i, (k i : ℝ)^2 ≤ 1 + freqSq k :=
    fun i => (coord_le_freq k i).trans (by linarith)
  have h1 (i : Fin 3) : Summable (fun k => ‖m i k • v.val k‖ ^ 2) := by
    simp only [m, norm_ik_smul]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) v.property
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (hbound k i).trans (by nlinarith [freqSq_nonneg k, sq_nonneg (freqSq k)])
  let d (i : Fin 3) : FourierL2 H := ⟨fun k => m i k • v.val k, mem_fourierL2 _ (h1 i)⟩
  have h2 (i j : Fin 3) : Summable (fun k => ‖m j k • d i k‖ ^ 2) := by
    change Summable (fun k => ‖m j k • m i k • v.val k‖ ^ 2)
    simp only [m, norm_ik_smul, ← mul_assoc]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) v.property
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sq (1 + freqSq k)]
    exact mul_le_mul (hbound k j) (hbound k i) (sq_nonneg _) (by linarith [freqSq_nonneg k])
  let e (i j : Fin 3) : FourierL2 H := ⟨fun k => m j k • d i k, mem_fourierL2 _ (h2 i j)⟩
  exact {
    toL2 := (parsevalEquivTorus3 H).symm v.val
    d1 := fun i => (parsevalEquivTorus3 H).symm (d i)
    d2 := fun i j => (parsevalEquivTorus3 H).symm (e i j)
    hasDeriv1 := fun i => fourierCoeff3_hasWeakPeriodicDeriv.mpr fun k => by
      rw [coeff_inverse, coeff_inverse]
    hasDeriv2 := fun i j => fourierCoeff3_hasWeakPeriodicDeriv.mpr fun k => by
      rw [coeff_inverse, coeff_inverse] }

@[simp] theorem PeriodicH2.ofFourierH2_toL2 (v : FourierH2 H) :
    (PeriodicH2.ofFourierH2 v).toL2 = (parsevalEquivTorus3 H).symm v.val := (rfl)

@[ext] theorem PeriodicH2.ext {u v : PeriodicH2 H} (h : u.toL2 = v.toL2) : u = v := by
  have hinj {a b : Lp H 2 haarTorus3} (he : ∀ k, fourierCoeff3 a k = fourierCoeff3 b k) :
      a = b := by
    apply (parsevalEquivTorus3 H).injective
    apply lp.ext
    funext k
    simpa only [parsevalEquivTorus3_apply] using he k
  have h1 : u.d1 = v.d1 := funext fun i => hinj fun k => by
    rw [u.fourierCoeff3_d1, v.fourierCoeff3_d1, h]
  have h2 : u.d2 = v.d2 := funext fun i => funext fun j => hinj fun k => by
    rw [u.fourierCoeff3_d2, v.fourierCoeff3_d2, h]
  cases u
  cases v
  congr

/-- Parseval identifies the physical weak-derivative space with the weighted Fourier space. -/
noncomputable def PeriodicH2.fourierEquiv : PeriodicH2 H ≃ FourierH2 H where
  toFun u := ⟨parsevalEquivTorus3 H u.toL2, by
    simp only [parsevalEquivTorus3_apply]
    have hs := ((summable_norm_fourierCoeff3_sq u.toL2).add u.summable_freqSq_sq).mul_left 2
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
    have hw : (1 + freqSq k)^2 ≤ 2 * (1 + freqSq k^2) := by nlinarith [sq_nonneg (freqSq k - 1)]
    exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_eq (by ring)⟩
  invFun := PeriodicH2.ofFourierH2
  left_inv u := PeriodicH2.ext (by simp)
  right_inv v := Subtype.ext (by simp)

end Physical

end FormalChemPDE.Periodic
