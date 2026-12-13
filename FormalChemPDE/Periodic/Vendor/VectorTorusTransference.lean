/-
Copyright Google LLC. SPDX-License-Identifier: Apache-2.0
Ported from google-deepmind/formal-papers at 73c76b4ba5589d4214cc55baeacc7d3984d29c86,
PaperLib/Analysis/Fourier/VectorTorusTransference.lean.
-/
module

public import FormalChemPDE.Periodic.Vendor.TorusGaussianWindow
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Hilbert-Valued Torus Transference, Mihlin--Hörmander, and Rectangular $L^p$ Convergence

This module extends Gaussian-windowed de Leeuw transference and the Mihlin--Hörmander multiplier
theorem on `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` to finite trigonometric polynomials taking values in
an arbitrary complex Hilbert space `H`, and deduces symmetric rectangular partial-sum $L^p$
boundedness and $L^p$ norm convergence for $1 < p < \infty$ under standard Lean axioms.

## Main declarations

* `UnitAddTorus.vectorTrigPoly`, `UnitAddTorus.mFourierCoeff_vectorTrigPoly`,
  `UnitAddTorus.integral_vectorTrigPoly_inner`, `UnitAddTorus.dense_vectorTrigPoly_lp`:
  Hilbert-space-valued finite trigonometric polynomials on `UnitAddTorus (Fin d)`, their Fourier
  coefficients, Parseval inner-product pairing, and $L^p$ density for $1 \le p < \infty$.
* `UnitAddTorus.eLpNorm_vectorTrigPoly_multiplier_le`: de Leeuw transference of $L^p(\mathbb{R}^d;
  H)$ Fourier multipliers with continuous bounded scalar symbols to $H$-valued trigonometric
  polynomials on $\mathbb{T}^d$.
* `UnitAddTorus.eLpNorm_vectorTrigPoly_mihlin_le`: the vector-valued torus Mihlin--Hörmander
  multiplier bound on `UnitAddTorus (Fin d)`.
* `UnitAddTorus.eLpNorm_circlePartialSum_fin_le`, `UnitAddTorus.eLpNorm_circlePartialSum_le`,
  `UnitAddTorus.rectBoxSum`, `UnitAddTorus.eLpNorm_rectBoxSum_le`,
  `UnitAddTorus.tendsto_eLpNorm_rectBoxSum`: symmetric $1$D partial-sum and $d$-dimensional
  rectangular partial-sum $L^p$ boundedness and $L^p$ norm convergence on `UnitAddTorus (Fin d)`
  for $1 < p < \infty$.
-/

public section
noncomputable section

open MeasureTheory Complex Filter
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal
  RealInnerProductSpace SchwartzMap Topology
namespace UnitAddTorus
/-! ### 1. Vector-Valued Trigonometric Polynomials and $L^p$ Density -/

section VectorTrigPoly

/-- **Vector-valued finite trigonometric polynomial** on `UnitAddTorus (Fin d)` with frequency
support `s` and coefficients `c : (Fin d → ℤ) → H`. -/
def vectorTrigPoly {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H) (x : UnitAddTorus (Fin d)) : H :=
  ∑ k ∈ s, mFourier k x • c k

/-- Definitional unfolding of `vectorTrigPoly`. -/
theorem vectorTrigPoly_def {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H) :
    vectorTrigPoly s c = fun x ↦ ∑ k ∈ s, mFourier k x • c k := by rfl

/-- Pointwise evaluation of `vectorTrigPoly`. -/
@[simp] theorem vectorTrigPoly_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H) (x : UnitAddTorus (Fin d)) :
    vectorTrigPoly s c x = ∑ k ∈ s, mFourier k x • c k := by rfl

/-- Every vector-valued finite trigonometric polynomial on `UnitAddTorus (Fin d)` is
continuous. -/
theorem continuous_vectorTrigPoly {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H) :
    Continuous (vectorTrigPoly s c) := by rw [vectorTrigPoly_def]; fun_prop

/-- The `k`-th Fourier coefficient of `vectorTrigPoly s c` is `c k` if `k ∈ s` and `0`
otherwise. -/
theorem mFourierCoeff_vectorTrigPoly {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H)
    (k : Fin d → ℤ) :
    mFourierCoeff (vectorTrigPoly s c) k = if k ∈ s then c k else 0 := by
  classical
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint (j : Fin d → ℤ) : Integrable (fun z : UnitAddTorus (Fin d) ↦
      (mFourier (-k) z * mFourier j z) • c j) volume :=
    (((mFourier (-k)).continuous.mul
      (mFourier j).continuous).smul continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [show (fun z : UnitAddTorus (Fin d) ↦ mFourier (-k) z • vectorTrigPoly s c z) =
      fun z ↦ ∑ j ∈ s, (mFourier (-k) z * mFourier j z) • c j by
        ext z; simp only [vectorTrigPoly_apply, Finset.smul_sum, smul_smul],
    integral_finsetSum s fun j _ ↦ hint j]
  have hterm (j : Fin d → ℤ) :
      (∫ z : UnitAddTorus (Fin d), (mFourier (-k) z * mFourier j z) • c j) =
        if j = k then c k else 0 := by
    rw [integral_smul_const, show (∫ z : UnitAddTorus (Fin d), mFourier (-k) z * mFourier j z) =
        (Pi.single j 1 : (Fin d → ℤ) → ℂ) k by
      simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul] using
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := Fin d) j k, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq']

/-- Parseval-type $L^2$ inner-product pairing formula for two vector-valued finite trigonometric
polynomials on `UnitAddTorus (Fin d)`. -/
theorem integral_vectorTrigPoly_inner {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s₁ s₂ : Finset (Fin d → ℤ)) (c₁ c₂ : (Fin d → ℤ) → H) :
    ∫ x : UnitAddTorus (Fin d), ⟪vectorTrigPoly s₂ c₂ x, vectorTrigPoly s₁ c₁ x⟫_ℂ =
      ∑ k ∈ s₁ ∩ s₂, ⟪c₂ k, c₁ k⟫_ℂ := by
  classical
  have hint (k ℓ : Fin d → ℤ) : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (mFourier (-ℓ) x * mFourier k x) * ⟪c₂ ℓ, c₁ k⟫_ℂ) volume :=
    (((mFourier (-ℓ)).continuous.mul
      (mFourier k).continuous).mul continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [show (fun x : UnitAddTorus (Fin d) ↦
        ⟪vectorTrigPoly s₂ c₂ x, vectorTrigPoly s₁ c₁ x⟫_ℂ) =
      fun x ↦ ∑ k ∈ s₁, ∑ ℓ ∈ s₂, (mFourier (-ℓ) x * mFourier k x) * ⟪c₂ ℓ, c₁ k⟫_ℂ by
        ext x
        simp only [vectorTrigPoly_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          ← mFourier_neg, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring,
    integral_finsetSum s₁ fun k _ ↦ integrable_finsetSum s₂ fun ℓ _ ↦ hint k ℓ]
  have hinner (k : Fin d → ℤ) :
      (∫ x : UnitAddTorus (Fin d),
        ∑ ℓ ∈ s₂, (mFourier (-ℓ) x * mFourier k x) * ⟪c₂ ℓ, c₁ k⟫_ℂ) =
        if k ∈ s₂ then ⟪c₂ k, c₁ k⟫_ℂ else 0 := by
    rw [integral_finsetSum s₂ fun ℓ _ ↦ hint k ℓ]
    have hterm (ℓ : Fin d → ℤ) :
        (∫ x : UnitAddTorus (Fin d), (mFourier (-ℓ) x * mFourier k x) * ⟪c₂ ℓ, c₁ k⟫_ℂ) =
          if k = ℓ then ⟪c₂ k, c₁ k⟫_ℂ else 0 := by
      rw [integral_mul_const, show (∫ x : UnitAddTorus (Fin d), mFourier (-ℓ) x * mFourier k x) =
          (Pi.single k 1 : (Fin d → ℤ) → ℂ) ℓ by
        simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul] using
          TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := Fin d) k ℓ, Pi.single_apply]
      by_cases hkl : k = ℓ <;> simp [hkl, eq_comm]
    simp_rw [hterm]; simp [Finset.sum_ite_eq]
  simp_rw [hinner, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext k; simp [Finset.mem_inter]) fun _ _ ↦ rfl

private lemma vectorTrigPoly_add {d : ℕ} {H : Type*} [NormedAddCommGroup H] [Module ℂ H]
    (s₁ s₂ : Finset (Fin d → ℤ)) (c₁ c₂ : (Fin d → ℤ) → H) :
    ∃ s c, ∀ x, vectorTrigPoly s₁ c₁ x + vectorTrigPoly s₂ c₂ x = vectorTrigPoly s c x := by
  classical
  refine ⟨s₁ ∪ s₂, fun k ↦ (if k ∈ s₁ then c₁ k else 0) + (if k ∈ s₂ then c₂ k else 0), fun x ↦ ?_⟩
  simp only [vectorTrigPoly_apply, smul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_subset_zero_on_sdiff Finset.subset_union_left
      (fun k hk ↦ by simp [(Finset.mem_sdiff.1 hk).2]) (fun k hk ↦ by simp [hk])
  · exact Finset.sum_subset_zero_on_sdiff Finset.subset_union_right
      (fun k hk ↦ by simp [(Finset.mem_sdiff.1 hk).2]) (fun k hk ↦ by simp [hk])

/-- **Density of vector-valued finite trigonometric polynomials in $L^p(\mathbb{T}^d; H)$** for
$1 \le p < \infty$. -/
theorem dense_vectorTrigPoly_lp {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) :
    Dense {f : Lp H p (volume : Measure (UnitAddTorus (Fin d))) |
      ∃ s c, f = ContinuousMap.toLp p volume ℂ
        ⟨vectorTrigPoly s c, continuous_vectorTrigPoly s c⟩} := by
  let V : Set (Lp H p (volume : Measure (UnitAddTorus (Fin d)))) :=
    {f | ∃ s c, f = ContinuousMap.toLp p volume ℂ
      ⟨vectorTrigPoly s c, continuous_vectorTrigPoly s c⟩}
  have hp_pos : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  have hsimple : (Lp.simpleFunc H p (volume : Measure (UnitAddTorus (Fin d))) : Set _) ⊆
      closure V := by
    intro f hf
    let g : Lp.simpleFunc H p (volume : Measure (UnitAddTorus (Fin d))) := ⟨f, hf⟩
    change (g : Lp H p volume) ∈ closure V
    induction g using Lp.simpleFunc.induction hp_pos hp with
    | @indicatorConst v s hs hμs =>
        let T : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
            Lp H p (volume : Measure (UnitAddTorus (Fin d))) :=
          (ContinuousLinearMap.toSpanSingleton ℂ v).compLpL p volume
        let φ : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) :=
          indicatorConstLp p hs hμs.ne (1 : ℂ)
        have hTφ : T φ = (Lp.simpleFunc.indicatorConst p hs hμs.ne v : Lp H p volume) := by
          apply Lp.ext; rw [Lp.simpleFunc.coe_indicatorConst]
          filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLpL φ,
            indicatorConstLp_coeFn (p := p) (μ := volume) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ)),
            indicatorConstLp_coeFn (p := p) (μ := volume) (hs := hs) (hμs := hμs.ne) (c := v)]
            with x hx1 hx2 hx3
          rw [hx1, hx2, hx3]; by_cases hx : x ∈ s <;> simp [hx]
        have hS_univ : φ ∈ closure {f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) |
            ∃ s c, f = ContinuousMap.toLp p volume ℂ
              ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩} :=
          (dense_torusTrigPoly_lp (d := d) hp).closure_eq ▸ Set.mem_univ φ
        have himg : T '' {f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) |
            ∃ s c, f = ContinuousMap.toLp p volume ℂ
              ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩} ⊆ V := by
          rintro _ ⟨_, ⟨s₀, c₀, rfl⟩, rfl⟩
          refine ⟨s₀, fun k ↦ c₀ k • v, Lp.ext ?_⟩
          let P₀ : C(UnitAddTorus (Fin d), ℂ) :=
            ⟨torusTrigPoly s₀ c₀, continuous_torusTrigPoly s₀ c₀⟩
          let Q₀ : C(UnitAddTorus (Fin d), H) :=
            ⟨vectorTrigPoly s₀ (fun k ↦ c₀ k • v),
              continuous_vectorTrigPoly s₀ (fun k ↦ c₀ k • v)⟩
          filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLpL
              (ContinuousMap.toLp p volume ℂ P₀),
            ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) volume P₀,
            ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) volume Q₀] with x hx1 hx2 hx3
          rw [hx1, hx2, hx3]
          simp only [P₀, Q₀, ContinuousLinearMap.toSpanSingleton_apply, ContinuousMap.coe_mk,
            torusTrigPoly_apply, vectorTrigPoly_apply, Finset.sum_smul, smul_smul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
        rw [← hTφ]
        exact (closure_mono himg) (image_closure_subset_closure_image T.continuous ⟨φ, hS_univ,
          rfl⟩)
    | @add f₁ f₂ hf₁ hf₂ _ ihf ihg =>
        change (f₁.toLp hf₁ : Lp H p volume) + (f₂.toLp hf₂ : Lp H p volume) ∈ closure V
        have hadd_mem : ∀ x ∈ V, ∀ y ∈ V, x + y ∈ V := by
          rintro _ ⟨s₁, c₁, rfl⟩ _ ⟨s₂, c₂, rfl⟩
          obtain ⟨s, c, hsc⟩ := vectorTrigPoly_add s₁ s₂ c₁ c₂
          exact ⟨s, c, by rw [← map_add]; congr 1; ext x; exact hsc x⟩
        have hprod : ((f₁.toLp hf₁ : Lp H p volume),
            (f₂.toLp hf₂ : Lp H p volume)) ∈ closure (V ×ˢ V) := by
          rw [closure_prod_eq]; exact ⟨ihf, ihg⟩
        have himg : (fun z : Lp H p volume × Lp H p volume ↦ z.1 + z.2) '' (V ×ˢ V) ⊆ V := by
          rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact hadd_mem x hx y hy
        exact (closure_mono himg) (image_closure_subset_closure_image continuous_add
          ⟨_, hprod, rfl⟩)
  rw [dense_iff_closure_eq]
  exact Set.eq_univ_of_univ_subset
    ((dense_iff_closure_eq.1 (Lp.simpleFunc.dense hp)).symm.trans_subset
      ((closure_mono hsimple).trans_eq closure_closure))

private lemma exists_torusTrigPoly_eLpNorm_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f p volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s c, eLpNorm (f - torusTrigPoly s c) p volume ≤ ENNReal.ofReal δ := by
  obtain ⟨_, ⟨s, c, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1
    ((dense_torusTrigPoly_lp (d := d) hp_top).closure_eq ▸ Set.mem_univ (hf.toLp f)) δ hδ
  refine ⟨s, c, ?_⟩
  let Pcont : C(UnitAddTorus (Fin d), ℂ) := ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩
  have hae : ((hf.toLp f - ContinuousMap.toLp p volume ℂ Pcont : Lp ℂ p volume) :
      UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f - torusTrigPoly s c := by
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (ContinuousMap.toLp p volume ℂ Pcont),
      hf.coeFn_toLp, ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) volume Pcont] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; rfl
  rw [← eLpNorm_congr_ae hae, ← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by simpa [Pcont, dist_eq_norm] using hdist.le)

private lemma mFourierCoeff_sub_eq {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : Fin d → ℤ) :
    mFourierCoeff f k - mFourierCoeff g k = mFourierCoeff (f - g) k := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul, Pi.sub_apply]
  have hbd (x : UnitAddTorus (Fin d)) : ‖mFourier (-k) x‖ ≤ 1 := by
    simp [mFourier, fourier_apply, Circle.norm_coe]
  rw [← integral_sub
    (hf.bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable (Eventually.of_forall hbd))
    (hg.bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable (Eventually.of_forall hbd))]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by ring)

end VectorTrigPoly

/-! ### 2. Vector-Valued Gaussian-Windowed de Leeuw Transference -/

section VectorDeLeeuwTransference

private lemma norm_le_of_continuous_ae_eq_lp_top {d : ℕ} {M : EuclideanSpace ℝ (Fin d) → ℂ}
    (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖M ξ‖ ≤ ‖M_lp‖ := by
  have hae : ∀ᵐ η : EuclideanSpace ℝ (Fin d), ‖M η‖ ≤ ‖M_lp‖ := by
    have hb : ∀ᵐ η : EuclideanSpace ℝ (Fin d), ‖M_lp η‖ₑ ≤ ‖M_lp‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable M_lp)]
      exact ae_le_eLpNormEssSup
    filter_upwards [hM_ae, hb] with η h1 h2
    rw [← h1]; simpa only [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using h2
  by_contra! hlt
  let U : Set (Fin d → ℝ) := {x | ‖M_lp‖ < ‖M (WithLp.toLp 2 x)‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (hM_cont.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous).norm
  have hU_null : (volume : Measure (Fin d → ℝ)) U = 0 := by
    rw [show U = WithLp.toLp 2 ⁻¹' {η : EuclideanSpace ℝ (Fin d) | ‖M_lp‖ < ‖M η‖} from rfl,
      (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
        (isOpen_lt continuous_const hM_cont.norm).measurableSet.nullMeasurableSet]
    rw [ae_iff] at hae; convert hae using 2; ext η; simp
  have hmem : ξ.ofLp ∈ U := by simpa [U] using hlt
  rw [(hU_open.measure_eq_zero_iff (μ := (volume : Measure (Fin d → ℝ)))).1 hU_null] at hmem
  exact hmem

private def gaussWindowVectorTerm {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {a : ℝ} (ha : 0 < a) (k : Fin d → ℤ) (v : H) :
    𝓢(EuclideanSpace ℝ (Fin d), H) :=
  SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight v) (gaussWindowTerm ha k)

private lemma gaussWindowVectorTerm_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {a : ℝ} (ha : 0 < a) (k : Fin d → ℤ) (v : H)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussWindowVectorTerm ha k v x =
      (mFourier k (fun i ↦ (x i : UnitAddCircle)) *
        (Real.exp (-Real.pi * a * ‖x‖ ^ 2) : ℂ)) • v := by
  simp [gaussWindowVectorTerm, SchwartzMap.postcompCLM_apply, gaussWindowTerm_apply]

private lemma fourier_gaussWindowVectorTerm {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {a : ℝ} (ha : 0 < a) (k : Fin d → ℤ) (v : H)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (gaussWindowVectorTerm ha k v) ξ = 𝓕 (gaussWindowTerm ha k) ξ • v := by
  simp [gaussWindowVectorTerm, SchwartzMap.fourier_postcompCLM_apply]

private def gaussWindowVectorTrigPoly {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H) :
    𝓢(EuclideanSpace ℝ (Fin d), H) :=
  ((ε ^ ((d : ℝ) / (2 * r)) : ℝ) : ℂ) •
    ∑ k ∈ s, gaussWindowVectorTerm (div_pos hε hr) k (c k)

private lemma fourier_gaussWindowVectorTrigPoly_apply {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (gaussWindowVectorTrigPoly hε hr s c) ξ =
      ∑ k ∈ s, (((ε ^ ((d : ℝ) / (2 * r)) : ℝ) : ℂ) *
        𝓕 (gaussWindowTerm (div_pos hε hr) k) ξ) • c k := by
  rw [gaussWindowVectorTrigPoly, FourierTransform.fourier_smul, FourierTransform.fourier_sum,
    smul_apply, sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourier_gaussWindowVectorTerm, smul_smul]

private lemma eLpNorm_gaussianWindow_vectorTrigPoly_le {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {ε r : ℝ} (hε : 0 < ε) (hr : 1 ≤ r)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H) :
    eLpNorm (gaussWindowVectorTrigPoly hε (zero_lt_one.trans_le hr) s c :
        EuclideanSpace ℝ (Fin d) → H) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / r)) *
        eLpNorm (vectorTrigPoly s c) (ENNReal.ofReal r) volume := by
  let U := gaussWindowVectorTrigPoly hε (zero_lt_one.trans_le hr) s c
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hU_apply (x : EuclideanSpace ℝ (Fin d)) :
      U x = ((ε ^ ((d : ℝ) / (2 * r)) * Real.exp (-Real.pi * (ε / r) * ‖x‖ ^ 2) : ℝ) : ℂ) •
        vectorTrigPoly s c (fun i ↦ (x i : UnitAddCircle)) := by
    dsimp only [U, gaussWindowVectorTrigPoly]
    rw [smul_apply, sum_apply, Complex.ofReal_mul, Finset.smul_sum, vectorTrigPoly_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gaussWindowVectorTerm_apply, smul_smul, smul_smul]; congr 1; ring
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ‖U x‖ₑ ^ r = ENNReal.ofReal (ε ^ ((d : ℝ) / 2)) *
        (ENNReal.ofReal (Real.exp (-Real.pi * ε * ‖x‖ ^ 2)) *
          ‖vectorTrigPoly s c (fun i ↦ (x i : UnitAddCircle))‖ₑ ^ r) := by
    rw [hU_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul hε.le, ← Real.exp_mul, ENNReal.ofReal_mul (by positivity)]
    rw [show (d : ℝ) / (2 * r) * r = (d : ℝ) / 2 by field_simp [hr_pos.ne'],
      show -Real.pi * (ε / r) * ‖x‖ ^ 2 * r = -Real.pi * ε * ‖x‖ ^ 2 by field_simp [hr_pos.ne'],
      mul_assoc]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr_pos).ne'
      ENNReal.ofReal_ne_top U.continuous.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr_pos).ne'
      ENNReal.ofReal_ne_top (continuous_vectorTrigPoly s c).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr_pos.le, one_div]
  have hcoe_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      (fun i ↦ (x i : UnitAddCircle)) :=
    (continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).measurable
  have hlin : (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖U x‖ₑ ^ r) ≤
      ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d) *
        ∫⁻ y : UnitAddTorus (Fin d), ‖vectorTrigPoly s c y‖ₑ ^ r := by
    simp_rw [hpt]
    have hmul_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-Real.pi * ε * ‖x‖ ^ 2)) *
          ‖vectorTrigPoly s c fun i ↦ (x i : UnitAddCircle)‖ₑ ^ r :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.mul
        (((continuous_eNorm.comp (continuous_vectorTrigPoly s c)).measurable.comp
          hcoe_meas).pow_const r)
    rw [lintegral_const_mul _ hmul_meas]
    have hper := lintegral_gaussianWindow_mul_periodic_le (d := d) hε
      (F := fun y ↦ ‖vectorTrigPoly s c y‖ₑ ^ r)
      ((continuous_eNorm.comp (continuous_vectorTrigPoly s c)).measurable.pow_const r)
    have hprod_eq : ENNReal.ofReal (ε ^ ((d : ℝ) / 2)) *
        ENNReal.ofReal ((ε ^ (-(1 / 2 : ℝ)) + 2) ^ d) =
        ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      have hpow : ε ^ ((d : ℝ) / 2) = (ε ^ (1 / 2 : ℝ)) ^ d := by
        rw [← Real.rpow_mul_natCast hε.le]; congr 1; ring
      have hmul1 : ε ^ (1 / 2 : ℝ) * ε ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hε]; simp
      calc ε ^ ((d : ℝ) / 2) * (ε ^ (-(1 / 2 : ℝ)) + 2) ^ d
          = (ε ^ (1 / 2 : ℝ) * (ε ^ (-(1 / 2 : ℝ)) + 2)) ^ d := by rw [hpow, ← mul_pow]
        _ = (1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d := by congr 1; rw [mul_add, hmul1]; ring
    exact (mul_le_mul_right hper _).trans_eq (by rw [← mul_assoc, hprod_eq])
  calc (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖U x‖ₑ ^ r) ^ r⁻¹
      ≤ (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ d) *
          ∫⁻ y : UnitAddTorus (Fin d), ‖vectorTrigPoly s c y‖ₑ ^ r) ^ r⁻¹ :=
        ENNReal.rpow_le_rpow hlin (by positivity)
    _ = ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / r)) *
          (∫⁻ y : UnitAddTorus (Fin d), ‖vectorTrigPoly s c y‖ₑ ^ r) ^ r⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        congr 2; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← div_eq_mul_inv]

private lemma integral_vectorTrigPoly_multiplier_inner_le {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM H M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume)
    (s₁ s₂ : Finset (Fin d → ℤ)) (c₁ c₂ : (Fin d → ℤ) → H) :
    ‖∫ x : UnitAddTorus (Fin d),
        ⟪vectorTrigPoly s₁ (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c₁ k) x,
          vectorTrigPoly s₂ c₂ x⟫_ℂ‖ₑ ≤
      ENNReal.ofReal C_M * eLpNorm (vectorTrigPoly s₁ c₁) p volume *
        eLpNorm (vectorTrigPoly s₂ c₂) (ENNReal.conjExponent p) volume := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hpq_e : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hq_top : q ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 (ne_of_gt hp)
  have hpq_r : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp1_r : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top hp.le
  have hq1_r : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hq_top (ENNReal.HolderConjugate.one_le q p)
  have hM_bd : ∀ ξ, ‖M ξ‖ ≤ ‖M_lp‖ := norm_le_of_continuous_ae_eq_lp_top hM_cont M_lp hM_ae
  have hε_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let U : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), H) :=
    fun n ↦ gaussWindowVectorTrigPoly (hε_pos n) hpq_r.pos s₁ c₁
  let V : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), H) :=
    fun n ↦ gaussWindowVectorTrigPoly (hε_pos n) hpq_r.symm.pos s₂ c₂
  let lhs : ℕ → ℂ := fun n ↦ inner ℂ ((V n).toLp 2) (Lp.fourierMultiplierCLM H M_lp ((U n).toLp 2))
  have hlhs_eq (n : ℕ) :
      lhs n = ∑ k ∈ s₁, ∑ ℓ ∈ s₂, ⟪c₂ ℓ, c₁ k⟫_ℂ *
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          M ξ * ((((1 / ((n : ℝ) + 1)) ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos (hε_pos n) hpq_r.pos) k) ξ) *
            conj ((((1 / ((n : ℝ) + 1)) ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos (hε_pos n) hpq_r.symm.pos) ℓ) ξ) := by
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := hε_pos n
    dsimp only [lhs]; rw [Lp.inner_fourierMultiplierCLM_apply]
    have hae_int : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ M_lp ξ * inner ℂ
          ((𝓕 ((V n).toLp 2) : Lp H 2 volume) ξ)
          ((𝓕 ((U n).toLp 2) : Lp H 2 volume) ξ)) =ᵐ[volume]
        fun ξ ↦ M ξ * ⟪𝓕 (V n) ξ, 𝓕 (U n) ξ⟫_ℂ := by
      rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
      filter_upwards [hM_ae, (𝓕 (U n)).coeFn_toLp 2 volume, (𝓕 (V n)).coeFn_toLp 2 volume]
        with ξ h1 h2 h3
      rw [h1, h2, h3]
    rw [integral_congr_ae hae_int]
    have hint_kl (k ℓ : Fin d → ℤ) :
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ⟪c₂ ℓ, c₁ k⟫_ℂ * (M ξ * (((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos hε hpq_r.pos) k) ξ) *
            conj (((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos hε hpq_r.symm.pos) ℓ) ξ))) volume := by
      let f₁ := 𝓕 (gaussWindowTerm (div_pos hε hpq_r.pos) k)
      let f₂ := 𝓕 (gaussWindowTerm (div_pos hε hpq_r.symm.pos) ℓ)
      have hmul_int : Integrable (fun ξ ↦ f₁ ξ * conj (f₂ ξ)) volume := by
        rw [show (fun ξ ↦ f₁ ξ * conj (f₂ ξ)) = (f₁ : _ → ℂ) * (fun ξ ↦ conj (f₂ ξ)) from rfl]
        exact (f₁.memLp 2).integrable_mul
          (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (f₂.memLp 2))
      have hprod_int : Integrable (fun ξ ↦ M ξ * (f₁ ξ * conj (f₂ ξ))) volume :=
        Integrable.bdd_mul hmul_int hM_cont.aestronglyMeasurable (Eventually.of_forall hM_bd)
      rw [show (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            ⟪c₂ ℓ, c₁ k⟫_ℂ * (M ξ * (((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) * f₁ ξ) *
              conj (((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) * f₂ ξ))) =
          fun ξ ↦ (⟪c₂ ℓ, c₁ k⟫_ℂ * ((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
            conj ((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ)) *
            (M ξ * (f₁ ξ * conj (f₂ ξ))) by ext ξ; rw [map_mul]; ring]
      exact hprod_int.const_mul _
    have hexp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ M ξ * ⟪𝓕 (V n) ξ, 𝓕 (U n) ξ⟫_ℂ) =
        fun ξ ↦ ∑ k ∈ s₁, ∑ ℓ ∈ s₂, ⟪c₂ ℓ, c₁ k⟫_ℂ *
          (M ξ * (((ε ^ ((d : ℝ) / (2 * p.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos hε hpq_r.pos) k) ξ) *
            conj (((ε ^ ((d : ℝ) / (2 * q.toReal)) : ℝ) : ℂ) *
              𝓕 (gaussWindowTerm (div_pos hε hpq_r.symm.pos) ℓ) ξ)) := by
      ext ξ; rw [fourier_gaussWindowVectorTrigPoly_apply, fourier_gaussWindowVectorTrigPoly_apply]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hexp, integral_finsetSum s₁ fun k _ ↦ integrable_finsetSum s₂ fun ℓ _ ↦ hint_kl k ℓ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum s₂ fun ℓ _ ↦ hint_kl k ℓ]
    exact Finset.sum_congr rfl fun ℓ _ ↦ integral_const_mul _ _
  have hlhs_tendsto : Tendsto lhs atTop
      (𝓝 (∫ x : UnitAddTorus (Fin d),
        ⟪vectorTrigPoly s₂ c₂ x,
          vectorTrigPoly s₁ (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c₁ k) x⟫_ℂ)) := by
    rw [integral_vectorTrigPoly_inner]
    have heq_lim :
        (∑ k ∈ s₁, ∑ ℓ ∈ s₂, ⟪c₂ ℓ, c₁ k⟫_ℂ *
          (if k = ℓ then M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) else 0)) =
        ∑ k ∈ s₁ ∩ s₂, ⟪c₂ k, M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c₁ k⟫_ℂ := by
      have hinner (k : Fin d → ℤ) :
          (∑ ℓ ∈ s₂, ⟪c₂ ℓ, c₁ k⟫_ℂ *
            (if k = ℓ then M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) else 0)) =
            if k ∈ s₂ then ⟪c₂ k, M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c₁ k⟫_ℂ else 0 := by
        rw [show (fun ℓ ↦ ⟪c₂ ℓ, c₁ k⟫_ℂ *
            (if k = ℓ then M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) else 0)) =
            fun ℓ ↦ if k = ℓ then ⟪c₂ k, M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c₁ k⟫_ℂ else 0 by
              ext ℓ; by_cases hkl : k = ℓ <;> simp [hkl, inner_smul_right, mul_comm]]
        simp [Finset.sum_ite_eq]
      simp_rw [hinner, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp [Finset.mem_inter]) fun _ _ ↦ rfl
    rw [← heq_lim, funext hlhs_eq]
    exact tendsto_finsetSum s₁ fun k _ ↦ tendsto_finsetSum s₂ fun ℓ _ ↦
      tendsto_const_nhds.mul (tendsto_gaussian_window_pairing hpq_r hM_cont hM_bd k ℓ)
  let EP : ℝ≥0∞ := eLpNorm (vectorTrigPoly s₁ c₁) p volume
  let EQ : ℝ≥0∞ := eLpNorm (vectorTrigPoly s₂ c₂) q volume
  have hEP_ne : EP ≠ (∞ : ℝ≥0∞) :=
    ((continuous_vectorTrigPoly s₁ c₁).memLp_of_hasCompactSupport
      (.of_compactSpace _)).eLpNorm_ne_top
  have hEQ_ne : EQ ≠ (∞ : ℝ≥0∞) :=
    ((continuous_vectorTrigPoly s₂ c₂).memLp_of_hasCompactSupport
      (.of_compactSpace _)).eLpNorm_ne_top
  have hlhs_bd (n : ℕ) : let ε : ℝ := 1 / ((n : ℝ) + 1)
      ‖lhs n‖ ≤ C_M * ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal) * EP.toReal) *
        ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal) * EQ.toReal) := by
    intro ε
    have he_bd : ‖lhs n‖ₑ ≤ ENNReal.ofReal C_M *
        (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal)) * EP) *
        (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal)) * EQ) := by
      have hpair : ‖lhs n‖ₑ ≤ eLpNorm ((V n).toLp 2) q volume *
          eLpNorm (Lp.fourierMultiplierCLM H M_lp ((U n).toLp 2)) p volume := by
        dsimp only [lhs]; rw [L2.inner_def]
        have : q.HolderConjugate p := hpq_e.symm
        exact TauCeti.enorm_integral_inner_le (p := q) (q := p)
      have hU_le : eLpNorm ((U n).toLp 2) p volume ≤
          ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal)) * EP := by
        rw [eLpNorm_congr_ae ((U n).coeFn_toLp 2 volume)]
        have h := eLpNorm_gaussianWindow_vectorTrigPoly_le (hε_pos n) hp1_r s₁ c₁
        rwa [ENNReal.ofReal_toReal hp_top] at h
      have hV_le : eLpNorm ((V n).toLp 2) q volume ≤
          ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal)) * EQ := by
        rw [eLpNorm_congr_ae ((V n).coeFn_toLp 2 volume)]
        have h := eLpNorm_gaussianWindow_vectorTrigPoly_le (hε_pos n) hq1_r s₂ c₂
        rwa [ENNReal.ofReal_toReal hq_top] at h
      have hTU_le := (hT ((U n).toLp 2 volume)).trans (mul_le_mul_right hU_le (ENNReal.ofReal C_M))
      exact (hpair.trans (mul_le_mul' hV_le hTU_le)).trans_eq (mul_comm _ _)
    rw [← ofReal_norm] at he_bd
    have hrhs_ne : ENNReal.ofReal C_M *
          (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal)) * EP) *
          (ENNReal.ofReal ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal)) * EQ) =
        ENNReal.ofReal (C_M * ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal) * EP.toReal) *
          ((1 + 2 * ε ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal) * EQ.toReal)) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hEP_ne, ← ENNReal.ofReal_toReal hEQ_ne]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_M,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [hrhs_ne] at he_bd
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he_bd
  have hε0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).congr fun _ ↦ by simp [one_div]
  have hfac_tendsto (a : ℝ) :
      Tendsto (fun n : ℕ ↦ (1 + 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) ^ a)
        atTop (𝓝 1) := by
    have hrp := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hε0
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hrp
    simpa [Real.one_rpow] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hrp)).rpow_const (Or.inl (by norm_num))
  have hrhs_tendsto : Tendsto (fun n : ℕ ↦ C_M *
      ((1 + 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / p.toReal) * EP.toReal) *
      ((1 + 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) ^ ((d : ℝ) / q.toReal) * EQ.toReal))
      atTop (𝓝 (C_M * EP.toReal * EQ.toReal)) := by
    simpa using (tendsto_const_nhds.mul ((hfac_tendsto ((d : ℝ) / p.toReal)).mul_const
      EP.toReal)).mul ((hfac_tendsto ((d : ℝ) / q.toReal)).mul_const EQ.toReal)
  have hnorm_lim := le_of_tendsto_of_tendsto hlhs_tendsto.norm hrhs_tendsto
    (Eventually.of_forall hlhs_bd)
  rw [TauCeti.enorm_integral_inner_comm (𝕜 := ℂ), ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hnorm_lim).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC_M,
    ENNReal.ofReal_toReal hEP_ne, ENNReal.ofReal_toReal hEQ_ne]

/-- **Vector-valued de Leeuw transference on finite trigonometric polynomials**: an
$L^p(\mathbb{R}^d; H)$ Fourier multiplier with continuous bounded scalar symbol $M$ transfers to
$H$-valued trigonometric polynomials on $\mathbb{T}^d$ with the same $L^p$ operator norm bound. -/
theorem eLpNorm_vectorTrigPoly_multiplier_le {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    (M_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_ae : M_lp =ᵐ[volume] M) {C_M : ℝ} (hC_M : 0 ≤ C_M)
    (hT : ∀ f : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM H M_lp f) p volume ≤
        ENNReal.ofReal C_M * eLpNorm f p volume)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H) :
    eLpNorm (vectorTrigPoly s (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c k)) p volume ≤
      ENNReal.ofReal C_M * eLpNorm (vectorTrigPoly s c) p volume := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hq_top : q ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 (ne_of_gt hp)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let h := vectorTrigPoly s (fun k ↦ M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c k)
  have hh_memLp : MemLp h p volume :=
    (continuous_vectorTrigPoly _ _).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine hh_memLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top (𝕜 := ℂ) (q' := q)
    hp_top fun g _ ↦ ?_
  have hg : MemLp g q volume := (g.memLp_top volume).mono_exponent le_top
  let glp : Lp H q volume := hg.toLp g
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      ‖∫ x : UnitAddTorus (Fin d), ⟪h x, g x⟫_ℂ‖ₑ ≤
        (ENNReal.ofReal C_M * eLpNorm (vectorTrigPoly s c) p volume) *
          (eLpNorm g q volume + ENNReal.ofReal δ) +
          eLpNorm h p volume * ENNReal.ofReal δ := by
    obtain ⟨_, ⟨s₂, c₂, rfl⟩, hQ_dist⟩ := Metric.mem_closure_iff.1
      ((dense_vectorTrigPoly_lp (d := d) (H := H) hq_top).closure_eq ▸ Set.mem_univ glp) δ hδ
    let Q₀ := vectorTrigPoly s₂ c₂
    let Qcont : C(UnitAddTorus (Fin d), H) := ⟨Q₀, continuous_vectorTrigPoly s₂ c₂⟩
    have hQ_trig : ‖∫ x : UnitAddTorus (Fin d), ⟪h x, Q₀ x⟫_ℂ‖ₑ ≤
        ENNReal.ofReal C_M * eLpNorm (vectorTrigPoly s c) p volume * eLpNorm Q₀ q volume :=
      integral_vectorTrigPoly_multiplier_inner_le hp hp_top hM_cont M_lp hM_ae hC_M hT s s₂ c c₂
    have hdiff_ae : ((glp - ContinuousMap.toLp q volume ℂ Qcont : Lp H q volume) :
        UnitAddTorus (Fin d) → H) =ᵐ[volume] fun x ↦ g x - Q₀ x := by
      filter_upwards [Lp.coeFn_sub glp (ContinuousMap.toLp q volume ℂ Qcont), hg.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℂ) volume Qcont] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    have hdiff_eLp : eLpNorm (fun x ↦ g x - Q₀ x) q volume ≤ ENNReal.ofReal δ := by
      rw [← eLpNorm_congr_ae hdiff_ae, ← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa [Qcont, dist_eq_norm] using hQ_dist.le)
    have hQ_eLp : eLpNorm Q₀ q volume ≤ eLpNorm g q volume + ENNReal.ofReal δ := by
      calc eLpNorm Q₀ q volume
          = eLpNorm ((g : UnitAddTorus (Fin d) → H) + fun x ↦ Q₀ x - g x) q volume := by
              congr 1; ext x; simp
        _ ≤ eLpNorm (g : UnitAddTorus (Fin d) → H) q volume +
              eLpNorm (fun x ↦ Q₀ x - g x) q volume := eLpNorm_add_le (Fact.out : 1 ≤ q)
        _ = eLpNorm g q volume + eLpNorm (fun x ↦ g x - Q₀ x) q volume := by
              rw [show (fun x ↦ Q₀ x - g x) = -(fun x ↦ g x - Q₀ x) by ext x; simp, eLpNorm_neg]
        _ ≤ eLpNorm g q volume + ENNReal.ofReal δ := add_le_add le_rfl hdiff_eLp
    have hQ₀_memLp : MemLp Q₀ q volume :=
      (continuous_vectorTrigPoly s₂ c₂).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hint1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ ⟪h x, Q₀ x⟫_ℂ) volume :=
      (hh_memLp.norm.integrable_mul hQ₀_memLp.norm).mono'
        (hh_memLp.aestronglyMeasurable.inner hQ₀_memLp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ norm_inner_le_norm _ _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ ⟪h x, g x - Q₀ x⟫_ℂ) volume :=
      (hh_memLp.norm.integrable_mul (hg.sub hQ₀_memLp).norm).mono'
        (hh_memLp.aestronglyMeasurable.inner (hg.sub hQ₀_memLp).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ norm_inner_le_norm _ _)
    have hsplit : ∫ x : UnitAddTorus (Fin d), ⟪h x, g x⟫_ℂ =
        (∫ x : UnitAddTorus (Fin d), ⟪h x, Q₀ x⟫_ℂ) +
          ∫ x : UnitAddTorus (Fin d), ⟪h x, g x - Q₀ x⟫_ℂ := by
      rw [← integral_add hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [inner_sub_right])
    have hrem : ‖∫ x : UnitAddTorus (Fin d), ⟪h x, g x - Q₀ x⟫_ℂ‖ₑ ≤
        eLpNorm h p volume * ENNReal.ofReal δ :=
      (TauCeti.enorm_integral_inner_le (p := p) (q := q)).trans (mul_le_mul_right hdiff_eLp _)
    calc ‖∫ x : UnitAddTorus (Fin d), ⟪h x, g x⟫_ℂ‖ₑ
        ≤ ‖∫ x : UnitAddTorus (Fin d), ⟪h x, Q₀ x⟫_ℂ‖ₑ +
            ‖∫ x : UnitAddTorus (Fin d), ⟪h x, g x - Q₀ x⟫_ℂ‖ₑ := by
              rw [hsplit]; exact eNorm_add_le _ _
      _ ≤ (ENNReal.ofReal C_M * eLpNorm (vectorTrigPoly s c) p volume) * eLpNorm Q₀ q volume +
            eLpNorm h p volume * ENNReal.ofReal δ := add_le_add hQ_trig hrem
      _ ≤ (ENNReal.ofReal C_M * eLpNorm (vectorTrigPoly s c) p volume) *
            (eLpNorm g q volume + ENNReal.ofReal δ) +
            eLpNorm h p volume * ENNReal.ofReal δ := by gcongr
  have hδ0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRHS_tendsto : Tendsto (fun δ : ℝ ↦
      (ENNReal.ofReal C_M * eLpNorm (vectorTrigPoly s c) p volume) *
        (eLpNorm g q volume + ENNReal.ofReal δ) +
        eLpNorm h p volume * ENNReal.ofReal δ) (𝓝[>] 0)
      (𝓝 ((ENNReal.ofReal C_M * eLpNorm (vectorTrigPoly s c) p volume) * eLpNorm g q volume)) := by
    have hadd := (tendsto_const_nhds (x := eLpNorm g q volume)).add hδ0
    have h2 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal C_M *
      eLpNorm (vectorTrigPoly s c) p volume)) (Or.inr (by simpa using hg.eLpNorm_ne_top))
      (by simpa using hadd) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((continuous_vectorTrigPoly s c).memLp_of_hasCompactSupport
          (.of_compactSpace _)).eLpNorm_ne_top))
    have h3 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := eLpNorm h p volume))
      (Or.inr ENNReal.zero_ne_top) hδ0 (Or.inr hh_memLp.eLpNorm_ne_top)
    simpa using h2.add h3
  exact ge_of_tendsto hRHS_tendsto (eventually_nhdsWithin_of_forall hbound)

end VectorDeLeeuwTransference

/-! ### 3. Vector-Valued Torus Mihlin--Hörmander Multiplier Bound -/

section VectorTorusMihlin

private def mihlinBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

private def mihlinCutoffSymbol (d : ℕ) (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((1 - mihlinBump d ξ : ℝ) : ℂ) * (if ξ = 0 then 0 else m ξ)

private lemma mihlinCutoffSymbol_eq_zero_of_norm_lt {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ < 1 / 4) :
    mihlinCutoffSymbol d m ξ = 0 := by
  have h1 : mihlinBump d ξ = 1 :=
    (mihlinBump d).one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      simpa [mihlinBump] using hξ.le))
  simp [mihlinCutoffSymbol, h1]

private lemma mihlinCutoffSymbol_eq_self_of_norm_gt {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 3 / 4 < ‖ξ‖) : mihlinCutoffSymbol d m ξ = m ξ := by
  have h0 : mihlinBump d ξ = 0 :=
    (mihlinBump d).zero_of_le_dist (by simpa [mihlinBump, dist_zero_right] using hξ.le)
  have hne : ξ ≠ 0 := fun h ↦ by simp [h] at hξ; linarith
  simp [mihlinCutoffSymbol, h0, hne]

private lemma mihlinCutoffSymbol_lattice {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) :
    mihlinCutoffSymbol d m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) =
      if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Pi.zero_apply, ↓reduceIte]
    rw [show (WithLp.toLp 2 fun _ : Fin d ↦ ((0 : ℤ) : ℝ)) = 0 by ext; simp]
    simp [mihlinCutoffSymbol]
  · simp only [hk, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
    have hge1 : (1 : ℝ) ≤ ‖WithLp.toLp 2 fun j ↦ (k j : ℝ)‖ :=
      (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 fun j ↦ (k j : ℝ)) i)
    exact mihlinCutoffSymbol_eq_self_of_norm_gt m (by linarith)

private lemma contDiff_mihlinCutoffSymbol {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) : ContDiff ℝ ∞ (mihlinCutoffSymbol d m) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) fun η hη ↦
        mihlinCutoffSymbol_eq_zero_of_norm_lt m
          (by simpa [Metric.mem_ball, dist_zero_right] using hη))
  · have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 ξ] fun η ↦ ((1 - mihlinBump d η : ℝ) : ℂ) * m η :=
      eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun η (hη : η ≠ 0) ↦ by
        simp [mihlinCutoffSymbol, hη]
    have hsmooth_bump : ContDiffAt ℝ ∞ (fun η ↦ ((1 - mihlinBump d η : ℝ) : ℂ)) ξ :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (mihlinBump d).contDiff)).contDiffAt
    exact (hsmooth_bump.mul (hm.contDiffAt
      (isOpen_compl_singleton.mem_nhds hξ))).congr_of_eventuallyEq hev

private lemma norm_mihlinCutoffSymbol_le {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖mihlinCutoffSymbol d m ξ‖ ≤ A := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa [mihlinCutoffSymbol] using hA
  · simp only [mihlinCutoffSymbol, hξ, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 := (mihlinBump d).nonneg (x := ξ)
    have h1 := (mihlinBump d).le_one (x := ξ)
    exact (mul_le_mul (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) (hm0 ξ hξ) (norm_nonneg _)
      zero_le_one).trans (one_mul A).le

private lemma exists_mihlinCutoffSymbol_const (d N : ℕ) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
        ∀ k ≤ N, ∀ ξ ≠ 0,
          ‖iteratedFDeriv ℝ k (mihlinCutoffSymbol d m) ξ‖ ≤ ((K * A : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun η ↦ ((1 - mihlinBump d η : ℝ) : ℂ)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (mihlinBump d).contDiff)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (3 / 4)
  have hM (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ η ∈ B, ‖iteratedFDeriv ℝ i ψ η‖ ≤ M := by
    have hcont : Continuous fun η ↦ ‖iteratedFDeriv ℝ i ψ η‖ :=
      (hψ_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨η₀, -, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (3 / 4)).exists_isMaxOn ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
    exact ⟨‖iteratedFDeriv ℝ i ψ η₀‖, norm_nonneg _, fun η hη ↦ hmax hη⟩
  choose M hM_nn hM_bd using hM
  let K₀ : ℝ := 1 + ∑ j ∈ Finset.range (N + 1),
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M i
  have hK₀_ge : 1 ≤ K₀ := by
    have hs : 0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * M i :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hM_nn i)
    linarith
  let K : ℝ≥0 := ⟨K₀, zero_le_one.trans hK₀_ge⟩
  refine ⟨K, hK₀_ge, fun {m} hm {A} hmA k hk ξ hξ ↦ ?_⟩
  rcases lt_or_ge ‖ξ‖ (1 / 4) with hlt | hge
  · have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) :=
      eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun η hη ↦
        mihlinCutoffSymbol_eq_zero_of_norm_lt m hη
    have hzero : iteratedFDeriv ℝ k (mihlinCutoffSymbol d m) ξ = 0 := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      rcases k with rfl | k
      · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℂ)]; rfl
    rw [hzero, norm_zero]; positivity
  · rcases lt_or_ge (3 / 4) ‖ξ‖ with hgt | hle
    · have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 ξ] m :=
        eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun η hη ↦
          mihlinCutoffSymbol_eq_self_of_norm_gt m hη
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      refine (hmA k hk ξ hξ).trans ?_
      rw [NNReal.coe_mul, mul_div_assoc]
      exact le_mul_of_one_le_left (div_nonneg A.coe_nonneg (pow_nonneg (norm_nonneg _) _)) hK₀_ge
    · have hmem : ξ ∈ B := mem_closedBall_zero_iff.2 hle
      have hev : mihlinCutoffSymbol d m =ᶠ[𝓝 ξ] fun η ↦ ψ η * m η :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ) fun η (hη : η ≠ 0) ↦ by
          simp [mihlinCutoffSymbol, ψ, hη]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
      have hleib : ‖iteratedFDeriv ℝ k (fun y ↦ ψ y * m y) ξ‖ ≤
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖ := by
        have hξ_in : ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
          Set.mem_compl_singleton_iff.2 hξ
        have hw := norm_iteratedFDerivWithin_mul_le hψ_smooth.contDiffOn hm
          isOpen_compl_singleton.uniqueDiffOn hξ_in (n := k) (mod_cast le_top)
        rw [iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton hξ_in] at hw
        refine hw.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton hξ_in,
          iteratedFDerivWithin_of_isOpen (k - i) isOpen_compl_singleton hξ_in]
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hξ_le1 : ‖ξ‖ ≤ 1 := hle.trans (by norm_num)
      have hterm (i : ℕ) (_ : i ∈ Finset.range (k + 1)) :
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖ ≤
            ((k.choose i : ℝ) * M i) * ((A : ℝ) / ‖ξ‖ ^ k) := by
        have hpow_le : (A : ℝ) / ‖ξ‖ ^ (k - i) ≤ (A : ℝ) / ‖ξ‖ ^ k :=
          div_le_div_of_nonneg_left A.coe_nonneg (pow_pos hξ_pos k)
            (pow_le_pow_of_le_one hξ_pos.le hξ_le1 (Nat.sub_le k i))
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖
            ≤ (k.choose i : ℝ) * M i * ((A : ℝ) / ‖ξ‖ ^ (k - i)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM_bd i ξ hmem) (Nat.cast_nonneg _))
                (hmA (k - i) ((Nat.sub_le k i).trans hk) ξ hξ) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (hM_nn i))
          _ ≤ (k.choose i : ℝ) * M i * ((A : ℝ) / ‖ξ‖ ^ k) :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg _) (hM_nn i))
      calc ‖iteratedFDeriv ℝ k (fun y ↦ ψ y * m y) ξ‖
          ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i) * ((A : ℝ) / ‖ξ‖ ^ k) := by
              rw [Finset.sum_mul]; exact hleib.trans (Finset.sum_le_sum hterm)
        _ ≤ K₀ * ((A : ℝ) / ‖ξ‖ ^ k) := by
              gcongr
              have hsub := Finset.single_le_sum (f := fun j ↦ ∑ i ∈ Finset.range (j + 1),
                  (j.choose i : ℝ) * M i)
                (fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_nn i))
                (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
              linarith
        _ = ((K * A : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by rw [NNReal.coe_mul, mul_div_assoc']; rfl

/-- **Vector-valued torus Mihlin--Hörmander bound on finite trigonometric polynomials**: for
$d \ge 1$, $2N > d$, $1 < p < \infty$, and any complex Hilbert space `H`, there exists
$C = C(d, N, p, H) \ge 0$ such that any symbol `m` satisfying Mihlin's condition of order $N$ with
constant $A$ gives an $L^p(\mathbb{T}^d; H)$ trigonometric-polynomial multiplier bound with
constant $C A$ (setting mode $0$ to $0$). -/
theorem eLpNorm_vectorTrigPoly_mihlin_le {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : d < 2 * N)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H),
        eLpNorm (vectorTrigPoly s (fun k ↦
            (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k)) p volume ≤
          (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm (vectorTrigPoly s c) p volume := by
  have : NeZero d := ⟨by omega⟩
  have hN' : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) < 2 * N := by
    simpa [finrank_euclideanSpace_fin] using hN
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := EuclideanSpace ℝ (Fin d)) (F := H) hN' hp hp_top
  obtain ⟨K, -, hK⟩ := exists_mihlinCutoffSymbol_const d N
  refine ⟨C₀ * K, fun {m} hm {A} hmA s c ↦ ?_⟩
  let mCut := mihlinCutoffSymbol d m
  have hmCut_cont : Continuous mCut := (contDiff_mihlinCutoffSymbol hm).continuous
  have hm0 : ∀ ξ ≠ 0, ‖m ξ‖ ≤ A := fun ξ hξ ↦ by simpa using hmA 0 (Nat.zero_le N) ξ hξ
  have hmCut_mem : MemLp mCut (∞ : ℝ≥0∞) volume :=
    memLp_top_of_bound hmCut_cont.aestronglyMeasurable A
      (Eventually.of_forall (norm_mihlinCutoffSymbol_le A.coe_nonneg hm0))
  let mCut_lp : Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hmCut_mem.toLp mCut
  have hmCut_ae : mCut_lp =ᵐ[volume] mCut := hmCut_mem.coeFn_toLp
  have hT : ∀ f : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (Lp.fourierMultiplierCLM H mCut_lp f) p volume ≤
        ENNReal.ofReal ((C₀ * K * A : ℝ≥0) : ℝ) * eLpNorm f p volume := fun f ↦ by
    simpa [ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, mul_assoc] using
      hC₀ (contDiff_mihlinCutoffSymbol hm).contDiffOn (hK hm hmA) mCut_lp hmCut_ae f
  have htrans := eLpNorm_vectorTrigPoly_multiplier_le hp hp_top hmCut_cont mCut_lp hmCut_ae
    (C₀ * K * A).coe_nonneg hT s c
  have hcoeff : (fun k : Fin d → ℤ ↦ mCut (WithLp.toLp 2 fun i ↦ (k i : ℝ)) • c k) =
      fun k ↦ (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k := by
    ext k; dsimp only [mCut]; rw [mihlinCutoffSymbol_lattice]
  rw [hcoeff] at htrans
  simpa [ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, mul_assoc] using htrans

end VectorTorusMihlin

/-! ### 4. Symmetric Partial Sums and Rectangular $L^p$ Convergence -/

section RectPartialSums

private lemma norm_mFourier_apply_one {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier k x‖ = 1 := by
  simp [mFourier, fourier_apply, Circle.norm_coe]

private lemma eNorm_mFourier_apply {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier k x‖ₑ = 1 := by
  rw [← ofReal_norm, norm_mFourier_apply_one, ENNReal.ofReal_one]

private lemma eLpNorm_mFourier_mul {d : ℕ} {p : ℝ≥0∞} (k : Fin d → ℤ)
    {g : UnitAddTorus (Fin d) → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x ↦ mFourier k x * g x) p volume = eLpNorm g p volume := by
  rw [← eLpNorm_eNorm (fun x ↦ mFourier k x * g x)
    ((mFourier k).continuous.aestronglyMeasurable.mul hg)]
  have heq : (fun x ↦ ‖mFourier k x * g x‖ₑ) = fun x ↦ ‖g x‖ₑ :=
    funext fun x ↦ by rw [eNorm_mul, eNorm_mFourier_apply, one_mul]
  rw [heq, eLpNorm_eNorm g hg]

private def heavisideSymbol (ξ : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  if 0 < ξ 0 then 1 else 0

private lemma heavisideSymbol_eventually_const {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ≠ 0) :
    heavisideSymbol =ᶠ[𝓝 ξ] fun _ ↦ heavisideSymbol ξ := by
  have hξ0 : ξ 0 ≠ 0 := by intro h0; apply hξ; ext i; fin_cases i; exact h0
  rcases lt_or_gt_of_ne hξ0 with hneg | hpos
  · refine eventually_of_mem ((isOpen_lt (PiLp.continuous_apply 2
        (fun _ : Fin 1 ↦ ℝ) 0) continuous_const).mem_nhds hneg) fun η (hη : η 0 < 0) ↦ ?_
    simp [heavisideSymbol, not_lt.2 hneg.le, not_lt.2 hη.le]
  · refine eventually_of_mem ((isOpen_lt continuous_const (PiLp.continuous_apply 2
        (fun _ : Fin 1 ↦ ℝ) 0)).mem_nhds hpos) fun η (hη : 0 < η 0) ↦ ?_
    simp [heavisideSymbol, hpos, hη]

private lemma contDiffOn_heavisideSymbol : ContDiffOn ℝ ∞ heavisideSymbol {0}ᶜ := fun _ hξ ↦
  (contDiffAt_const.congr_of_eventuallyEq (heavisideSymbol_eventually_const hξ)).contDiffWithinAt

private lemma mihlin_heavisideSymbol : ∀ k ≤ 1, ∀ ξ ≠ 0,
    ‖iteratedFDeriv ℝ k heavisideSymbol ξ‖ ≤ ((1 : ℝ≥0) : ℝ) / ‖ξ‖ ^ k := by
  intro k _ ξ hξ
  rcases k with rfl | k
  · rw [norm_iteratedFDeriv_zero, pow_zero, div_one, NNReal.coe_one]
    dsimp only [heavisideSymbol]; split_ifs <;> norm_num
  · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (heavisideSymbol_eventually_const hξ)
        (k + 1)).eq_of_nhds, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp only [Pi.zero_apply, norm_zero]; positivity

private lemma vectorTrigPoly_complex_eq_torusTrigPoly {d : ℕ} (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) : vectorTrigPoly s c = torusTrigPoly s c := by
  ext x; simp [vectorTrigPoly_apply, torusTrigPoly_apply, mul_comm]

/-- **1D symmetric partial-sum $L^p$ bound on trigonometric polynomials** for $1 < p < \infty$,
obtained by applying `eLpNorm_vectorTrigPoly_mihlin_le` to shifted Heaviside symbols. -/
theorem eLpNorm_circlePartialSum_fin_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ),
      eLpNorm (torusTrigPoly (s.filter fun k ↦ (k 0).natAbs ≤ M) c) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (torusTrigPoly s c) p volume := by
  obtain ⟨C₀, hC₀⟩ := eLpNorm_vectorTrigPoly_mihlin_le (d := 1) le_rfl (N := 1) (by omega)
    (H := ℂ) hp hp_top
  have hshift : ∀ (mShift : Fin 1 → ℤ) (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ),
      eLpNorm (torusTrigPoly s (fun k ↦ (if 0 < (k + mShift) 0 then (1 : ℂ) else 0) * c k))
        p volume ≤ (C₀ : ℝ≥0∞) * eLpNorm (torusTrigPoly s c) p volume := by
    intro mShift s c
    let s' : Finset (Fin 1 → ℤ) := s.image (· + mShift)
    let c' : (Fin 1 → ℤ) → ℂ := fun k' ↦ c (k' - mShift)
    have hs'_eq : torusTrigPoly s' c' = fun x ↦ mFourier mShift x * torusTrigPoly s c x := by
      ext x
      simp only [torusTrigPoly_apply, s', Finset.sum_image
        (fun a _ b _ h ↦ (add_left_injective mShift) h), c', add_sub_cancel_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm k mShift, mFourier_add]; ring
    have hmih := hC₀ contDiffOn_heavisideSymbol mihlin_heavisideSymbol s' c'
    rw [vectorTrigPoly_complex_eq_torusTrigPoly, vectorTrigPoly_complex_eq_torusTrigPoly] at hmih
    have hsym : (fun k' : Fin 1 → ℤ ↦
        (if k' = 0 then (0 : ℂ) else heavisideSymbol (WithLp.toLp 2 fun i ↦ (k' i : ℝ))) •
          c' k') = fun k' ↦ (if 0 < k' 0 then (1 : ℂ) else 0) * c' k' := by
      ext k'; rw [smul_eq_mul]; by_cases hk' : k' = 0 <;> simp [hk', heavisideSymbol]
    rw [hsym] at hmih
    have hmul_eq : torusTrigPoly s (fun k ↦ (if 0 < (k + mShift) 0 then (1 : ℂ) else 0) * c k) =
        fun x ↦ mFourier (-mShift) x *
          torusTrigPoly s' (fun k' ↦ (if 0 < k' 0 then (1 : ℂ) else 0) * c' k') x := by
      ext x
      simp only [torusTrigPoly_apply, s', Finset.sum_image
        (fun a _ b _ h ↦ (add_left_injective mShift) h), c', add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hunit : mFourier (-mShift) x * mFourier mShift x = 1 := by
        rw [← mFourier_add, neg_add_cancel, mFourier_zero, ContinuousMap.one_apply]
      rw [mFourier_add, show (if 0 < (k + mShift) 0 then (1 : ℂ) else 0) * c k * mFourier k x =
          mFourier (-mShift) x * ((if 0 < (k + mShift) 0 then (1 : ℂ) else 0) * c k *
            (mFourier k x * mFourier mShift x)) by
          rw [mul_left_comm, mul_left_comm (mFourier (-mShift) x), hunit, mul_one]]
    rw [ENNReal.coe_one] at hmih
    rw [hmul_eq, eLpNorm_mFourier_mul (-mShift) (continuous_torusTrigPoly _ _).aestronglyMeasurable]
    exact hmih.trans_eq (by rw [mul_one, hs'_eq,
      eLpNorm_mFourier_mul mShift (continuous_torusTrigPoly _ _).aestronglyMeasurable])
  refine ⟨C₀ + C₀, fun M s c ↦ ?_⟩
  let m₀ : Fin 1 → ℤ := fun _ ↦ (M : ℤ) + 1
  let m₁ : Fin 1 → ℤ := fun _ ↦ -(M : ℤ)
  have hdiff : torusTrigPoly (s.filter fun k ↦ (k 0).natAbs ≤ M) c =
      torusTrigPoly s (fun k ↦ (if 0 < (k + m₀) 0 then (1 : ℂ) else 0) * c k) -
        torusTrigPoly s (fun k ↦ (if 0 < (k + m₁) 0 then (1 : ℂ) else 0) * c k) := by
    ext x
    simp only [Pi.sub_apply, torusTrigPoly_apply, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (k 0).natAbs ≤ M
    · simp only [hk, ↓reduceIte, Pi.add_apply, show 0 < k 0 + m₀ 0 by dsimp [m₀]; omega,
        show ¬ 0 < k 0 + m₁ 0 by dsimp [m₁]; omega, one_mul, zero_mul, sub_zero]
    · rcases (by omega : k 0 < -(M : ℤ) ∨ (M : ℤ) < k 0) with hlt | hgt
      · simp only [hk, ↓reduceIte, Pi.add_apply, show ¬ 0 < k 0 + m₀ 0 by dsimp [m₀]; omega,
          show ¬ 0 < k 0 + m₁ 0 by dsimp [m₁]; omega, zero_mul, sub_self]
      · simp only [hk, ↓reduceIte, Pi.add_apply, show 0 < k 0 + m₀ 0 by dsimp [m₀]; omega,
          show 0 < k 0 + m₁ 0 by dsimp [m₁]; omega, one_mul, sub_self]
  rw [hdiff]
  refine (eLpNorm_sub_le hp.le).trans ((add_le_add (hshift m₀ s c) (hshift m₁ s c)).trans_eq ?_)
  push_cast; ring

private lemma eNorm_mFourierCoeff_le_eLpNorm {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {g : UnitAddTorus (Fin d) → ℂ} (hg : MemLp g p volume) (k : Fin d → ℤ) :
    ‖mFourierCoeff g k‖ₑ ≤ eLpNorm g p volume := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have h1 := eNorm_integral_le_lintegral_eNorm (μ := volume) fun z : UnitAddTorus (Fin d) ↦
    mFourier (-k) z • g z
  have h2 : (∫⁻ z : UnitAddTorus (Fin d), ‖mFourier (-k) z • g z‖ₑ) = eLpNorm g 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    exact lintegral_congr fun z ↦ by rw [smul_eq_mul, eNorm_mul, eNorm_mFourier_apply, one_mul]
  have hu := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hg.aestronglyMeasurable (μ := volume)
  exact h1.trans (h2.trans_le (by simpa [MeasureTheory.measure_univ] using hu))

/-- **1D symmetric partial-sum $L^p$ bound on $L^p(\mathbb{T}^1)$** for $1 < p < \infty$. -/
theorem eLpNorm_circlePartialSum_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) (f : UnitAddTorus (Fin 1) → ℂ), MemLp f p volume →
      eLpNorm (fun x ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          mFourierCoeff f (fun _ : Fin 1 ↦ k) * mFourier (fun _ : Fin 1 ↦ k) x) p volume ≤
        (C : ℝ≥0∞) * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := eLpNorm_circlePartialSum_fin_le hp hp_top
  refine ⟨C, fun M f hf ↦ ?_⟩
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hp)
  let S : (UnitAddTorus (Fin 1) → ℂ) → UnitAddTorus (Fin 1) → ℂ := fun g x ↦
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      mFourierCoeff g (fun _ : Fin 1 ↦ k) * mFourier (fun _ : Fin 1 ↦ k) x
  have hS_cont (g : UnitAddTorus (Fin 1) → ℂ) : Continuous (S g) := by dsimp only [S]; fun_prop
  have hS_trig (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ) :
      S (torusTrigPoly s c) = torusTrigPoly (s.filter fun k ↦ (k 0).natAbs ≤ M) c := by
    ext x; dsimp only [S]
    simp_rw [mFourierCoeff_torusTrigPoly, torusTrigPoly_apply, ite_mul, zero_mul,
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ fun _ ↦ k) ?_ (fun _ _ _ _ h ↦ congrFun h 0) ?_
      (fun _ _ ↦ rfl)
    · intro k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      refine Finset.mem_filter.2 ⟨hk2, ?_⟩; dsimp only; rw [Finset.mem_Icc] at hk1; omega
    · intro j hj; obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      have hj_eq : (fun _ : Fin 1 ↦ j 0) = j := by ext i; fin_cases i; rfl
      exact ⟨j 0, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (by omega), hj_eq.symm ▸ hj1⟩, hj_eq⟩
  have hS_sub (P : UnitAddTorus (Fin 1) → ℂ) (hP : MemLp P p volume) : S f - S P = S (f - P) := by
    ext x; simp only [Pi.sub_apply, S, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← sub_mul, mFourierCoeff_sub_eq (hf.integrable hp.le) (hP.integrable hp.le)]
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      eLpNorm (S f) p volume ≤ ((2 * M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ +
        (C : ℝ≥0∞) * (eLpNorm f p volume + ENNReal.ofReal δ) := by
    obtain ⟨s, c, hdiff_le⟩ := exists_torusTrigPoly_eLpNorm_sub_le hp_top hf hδ
    let P := torusTrigPoly s c
    have hP_mem : MemLp P p volume :=
      (continuous_torusTrigPoly s c).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hP_le : eLpNorm P p volume ≤ eLpNorm f p volume + ENNReal.ofReal δ := by
      conv_lhs => rw [show P = f + (P - f) by ext x; simp]
      refine (eLpNorm_add_le hp.le).trans (add_le_add le_rfl ?_)
      rw [← neg_sub f P, eLpNorm_neg]; exact hdiff_le
    have hSdiff_le : eLpNorm (S f - S P) p volume ≤
        ((2 * M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
      rw [hS_sub P hP_mem]
      have hpt (x : UnitAddTorus (Fin 1)) :
          ‖S (f - P) x‖ₑ ≤ ((2 * M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
        calc ‖S (f - P) x‖ₑ
            ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
                ‖mFourierCoeff (f - P) (fun _ : Fin 1 ↦ k) * mFourier (fun _ : Fin 1 ↦ k) x‖ₑ :=
              eNorm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc (-(M : ℤ)) M, ENNReal.ofReal δ := Finset.sum_le_sum fun k _ ↦ by
              rw [eNorm_mul, eNorm_mFourier_apply, mul_one]
              exact (eNorm_mFourierCoeff_le_eLpNorm hp.le (hf.sub hP_mem) _).trans hdiff_le
          _ = ((2 * M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
              rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]; congr 2; omega
      have hconst : eLpNorm (fun _ : UnitAddTorus (Fin 1) ↦ (((2 * M + 1 : ℕ) : ℝ) * δ : ℝ)) p
          volume = ((2 * M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
        rw [eLpNorm_const' ((((2 * M + 1 : ℕ) : ℝ) * δ : ℝ)) hp0 hp_top,
          MeasureTheory.measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
          Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
      refine (eLpNorm_mono_eNorm (hS_cont (f - P)).aestronglyMeasurable fun x ↦
        (hpt x).trans_eq (by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast])).trans_eq hconst
    have hSP_le : eLpNorm (S P) p volume ≤
        (C : ℝ≥0∞) * (eLpNorm f p volume + ENNReal.ofReal δ) := by
      rw [hS_trig s c]; exact (hC M s c).trans (mul_le_mul_right hP_le _)
    rw [show S f = (S f - S P) + S P by ext x; simp]
    exact (eLpNorm_add_le hp.le).trans (add_le_add hSdiff_le hSP_le)
  have hδ0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRHS_tendsto : Tendsto (fun δ : ℝ ↦ ((2 * M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ +
      (C : ℝ≥0∞) * (eLpNorm f p volume + ENNReal.ofReal δ)) (𝓝[>] 0)
      (𝓝 ((C : ℝ≥0∞) * eLpNorm f p volume)) := by
    have h1 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ((2 * M + 1 : ℕ) : ℝ≥0∞)))
      (Or.inr ENNReal.zero_ne_top) hδ0 (Or.inr (ENNReal.natCast_ne_top _))
    have hadd : Tendsto (fun δ : ℝ ↦ eLpNorm f p volume + ENNReal.ofReal δ) (𝓝[>] 0)
        (𝓝 (eLpNorm f p volume)) := by
      simpa using (tendsto_const_nhds (x := eLpNorm f p volume)).add hδ0
    have h2 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (C : ℝ≥0∞)))
      (Or.inr hf.eLpNorm_ne_top) hadd (Or.inr ENNReal.coe_ne_top)
    simpa using h1.add h2
  exact ge_of_tendsto hRHS_tendsto (eventually_nhdsWithin_of_forall hbound)

/-- **Symmetric rectangular partial sum** `rectBoxSum n f` on `UnitAddTorus (Fin d)`, summing
the Fourier modes `k` with `|k i| ≤ n i` for every coordinate `i : Fin d`. -/
def rectBoxSum {d : ℕ} (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(n i : ℤ)) (n i)),
    mFourierCoeff f k * mFourier k x

/-- Definitional unfolding of `rectBoxSum`. -/
theorem rectBoxSum_def {d : ℕ} (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    rectBoxSum n f = fun x ↦
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(n i : ℤ)) (n i)),
        mFourierCoeff f k * mFourier k x := by rfl

/-- Pointwise evaluation of `rectBoxSum`. -/
@[simp] theorem rectBoxSum_apply {d : ℕ} (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    rectBoxSum n f x =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (-(n i : ℤ)) (n i)),
        mFourierCoeff f k * mFourier k x := by rfl

/-- Every rectangular Fourier partial sum `rectBoxSum n f` is continuous on
`UnitAddTorus (Fin d)`. -/
theorem continuous_rectBoxSum {d : ℕ} (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    Continuous (rectBoxSum n f) := by rw [rectBoxSum_def]; fun_prop

private noncomputable def circlePartialSum₁ (M : ℕ) (g : UnitAddCircle → ℂ)
    (z : UnitAddCircle) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (∫ u : UnitAddCircle, fourier (-k) u * g u) * fourier k z

private lemma continuous_circlePartialSum₁ (M : ℕ) (g : UnitAddCircle → ℂ) :
    Continuous (circlePartialSum₁ M g) := by unfold circlePartialSum₁; fun_prop

private lemma eLpNorm_circlePartialSum₁_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C₁ : ℝ≥0, ∀ (M : ℕ) (g : UnitAddCircle → ℂ), MemLp g p volume →
      eLpNorm (circlePartialSum₁ M g) p volume ≤ (C₁ : ℝ≥0∞) * eLpNorm g p volume := by
  obtain ⟨C₁, hC₁⟩ := eLpNorm_circlePartialSum_le hp hp_top
  refine ⟨C₁, fun M g hg ↦ ?_⟩
  let e₁ : UnitAddTorus (Fin 1) ≃ᵐ UnitAddCircle :=
    MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have he₁ : MeasurePreserving e₁ volume volume := volume_preserving_funUnique (Fin 1) UnitAddCircle
  let g₁ : UnitAddTorus (Fin 1) → ℂ := g ∘ e₁
  have hcoeff (k : ℤ) :
      mFourierCoeff g₁ (fun _ ↦ k) = ∫ u : UnitAddCircle, fourier (-k) u * g u := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← he₁.integral_comp']
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mFourier, e₁, smul_eq_mul, g₁])
  have hcomp : (fun x : UnitAddTorus (Fin 1) ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      mFourierCoeff g₁ (fun _ ↦ k) * mFourier (fun _ ↦ k) x) = (circlePartialSum₁ M g) ∘ e₁ := by
    ext x; exact Finset.sum_congr rfl fun k _ ↦ by simp [mFourier, e₁, hcoeff k]
  rw [← eLpNorm_comp_measurePreserving (continuous_circlePartialSum₁ M g).aestronglyMeasurable he₁,
    ← hcomp, ← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable he₁]
  exact hC₁ M g₁ (hg.comp_measurePreserving he₁)

private lemma integrable_prod_fourier_mul {d : ℕ}
    {f : UnitAddTorus (Fin (d + 1)) → ℂ} (hf_prod : Integrable (fun p : UnitAddCircle ×
      UnitAddTorus (Fin d) ↦ f (Fin.cons p.1 p.2)) (volume.prod volume))
    (k₀ : ℤ) (k' : Fin d → ℤ) (c : ℂ) :
    Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      (fourier (-k₀) p.1 * c) * (mFourier (-k') p.2 * f (Fin.cons p.1 p.2)))
      (volume.prod volume) := by
  have hcont : Continuous fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      (fourier (-k₀) p.1 * c) * mFourier (-k') p.2 := by fun_prop
  rw [show (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
        (fourier (-k₀) p.1 * c) * (mFourier (-k') p.2 * f (Fin.cons p.1 p.2))) =
      fun p ↦ ((fourier (-k₀) p.1 * c) * mFourier (-k') p.2) • f (Fin.cons p.1 p.2) by
        ext p; simp [smul_eq_mul]; ring]
  refine hf_prod.bdd_smul ‖c‖ hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_mFourier_apply_one, mul_one]

private lemma rectBoxSum_succ_eq {d : ℕ} (n : Fin (d + 1) → ℕ)
    {f : UnitAddTorus (Fin (d + 1)) → ℂ} (hf : Integrable f volume)
    (z : UnitAddCircle) (y : UnitAddTorus (Fin d)) :
    rectBoxSum n f (Fin.cons z y) =
      circlePartialSum₁ (n 0)
        (fun u ↦ rectBoxSum (Fin.tail n) (fun v ↦ f (Fin.cons u v)) y) z := by
  let e0 : UnitAddTorus (Fin (d + 1)) ≃ᵐ UnitAddCircle × UnitAddTorus (Fin d) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have he0 : MeasurePreserving e0 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have he0_symm (u : UnitAddCircle) (v : UnitAddTorus (Fin d)) : e0.symm (u, v) = Fin.cons u v := by
    simp [e0]
  have hf_prod : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
      f (Fin.cons p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [Function.comp_def, he0_symm] using
      memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hf).comp_measurePreserving he0.symm)
  let s₀ : Finset ℤ := Finset.Icc (-(n 0 : ℤ)) (n 0)
  let s' : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun j : Fin d ↦ Finset.Icc (-(Fin.tail n j : ℤ)) (Fin.tail n j))
  let s : Finset (Fin (d + 1) → ℤ) :=
    Fintype.piFinset (fun i : Fin (d + 1) ↦ Finset.Icc (-(n i : ℤ)) (n i))
  have hbij : (∑ k ∈ s, mFourierCoeff f k * mFourier k (Fin.cons z y)) =
      ∑ p ∈ s₀ ×ˢ s', mFourierCoeff f (Fin.cons p.1 p.2) * mFourier (Fin.cons p.1 p.2)
        (Fin.cons z y) := by
    symm; refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨k₀, k'⟩ hp; rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]
      exact Fin.cases hp.1 (fun j ↦ Fintype.mem_piFinset.1 hp.2 j)
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      ext1
      · exact congrFun h 0
      · ext j; exact congrFun h j.succ
    · intro k hk; rw [Fintype.mem_piFinset] at hk
      refine ⟨(k 0, Fin.tail k), Finset.mem_product.2 ⟨hk 0, Fintype.mem_piFinset.2 fun j ↦
        hk j.succ⟩, by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i⟩
  have hm_prod (k₀ : ℤ) (k' : Fin d → ℤ) (u : UnitAddCircle) (v : UnitAddTorus (Fin d)) :
      mFourier (Fin.cons (α := fun _ ↦ ℤ) k₀ k') (Fin.cons u v) =
        fourier k₀ u * mFourier k' v := by simp [mFourier, Fin.prod_univ_succ]
  have hm_neg_prod (k₀ : ℤ) (k' : Fin d → ℤ) (u : UnitAddCircle) (v : UnitAddTorus (Fin d)) :
      mFourier (-(Fin.cons (α := fun _ ↦ ℤ) k₀ k')) (Fin.cons u v) =
        fourier (-k₀) u * mFourier (-k') v := by
    rw [show -(Fin.cons (α := fun _ ↦ ℤ) k₀ k') = Fin.cons (α := fun _ ↦ ℤ) (-k₀) (-k') by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i, hm_prod]
  have hcoeff_eq (k₀ : ℤ) (k' : Fin d → ℤ) :
      mFourierCoeff f (Fin.cons k₀ k') =
        ∫ u : UnitAddCircle, fourier (-k₀) u * mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← he0.symm.integral_comp',
      Measure.volume_eq_prod]
    have hprod_int := integrable_prod_fourier_mul hf_prod k₀ k' 1; simp only [mul_one] at hprod_int
    rw [show (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
          mFourier (-(Fin.cons k₀ k')) (e0.symm p) • f (e0.symm p)) =
        fun p ↦ fourier (-k₀) p.1 * (mFourier (-k') p.2 * f (Fin.cons p.1 p.2)) by
          ext ⟨u, v⟩; rw [he0_symm, smul_eq_mul, hm_neg_prod, mul_assoc],
      integral_prod _ hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [integral_const_mul]
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]
  have hint_slice (k₀ : ℤ) (k' : Fin d → ℤ) :
      Integrable (fun u : UnitAddCircle ↦
        fourier (-k₀) u * (mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' *
          mFourier k' y)) volume := by
    refine (integrable_prod_fourier_mul hf_prod k₀ k' (mFourier k' y)).integral_prod_left.congr
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [integral_const_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp only [smul_eq_mul]; ring
  rw [rectBoxSum_apply]
  change (∑ k ∈ s, mFourierCoeff f k * mFourier k (Fin.cons z y)) = _
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  have hrhs : (∫ u : UnitAddCircle, fourier (-k₀) u *
        rectBoxSum (Fin.tail n) (fun v ↦ f (Fin.cons u v)) y) * fourier k₀ z =
      ∑ k' ∈ s', (∫ u : UnitAddCircle, fourier (-k₀) u *
          mFourierCoeff (fun v ↦ f (Fin.cons u v)) k') * (fourier k₀ z * mFourier k' y) := by
    rw [show (fun u : UnitAddCircle ↦
          fourier (-k₀) u * rectBoxSum (Fin.tail n) (fun v ↦ f (Fin.cons u v)) y) =
        fun u ↦ ∑ k' ∈ s',
          fourier (-k₀) u * (mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' * mFourier k' y) by
            ext u; simp only [rectBoxSum_apply, Finset.mul_sum, s'],
      integral_finsetSum s' fun k' _ ↦ hint_slice k₀ k', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [show (fun u : UnitAddCircle ↦
          fourier (-k₀) u * (mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' * mFourier k' y)) =
        fun u ↦ (fourier (-k₀) u * mFourierCoeff (fun v ↦ f (Fin.cons u v)) k') *
          mFourier k' y by ext u; ring, integral_mul_const]
    ring
  rw [hrhs]; exact Finset.sum_congr rfl fun k' _ ↦ by rw [hcoeff_eq k₀ k', hm_prod]

/-- **Symmetric rectangular partial-sum $L^p$ bound on $\mathbb{T}^d$** for every dimension
`d : ℕ` and $1 < p < \infty$, proved by induction on `d` via iterated $L^p$ norms and the 1D
partial-sum bound. -/
theorem eLpNorm_rectBoxSum_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ (n : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ), MemLp f p volume →
      eLpNorm (rectBoxSum n f) p volume ≤ (C : ℝ≥0∞) * eLpNorm f p volume := by
  induction d with
  | zero =>
      refine ⟨1, fun n f _ ↦ ?_⟩
      rw [show rectBoxSum n f = f by
        ext x; rw [rectBoxSum_apply, show Fintype.piFinset (fun i : Fin 0 ↦
            Finset.Icc (-(n i : ℤ)) (n i)) = Finset.univ by ext k; simp,
          Finset.sum_eq_single (0 : Fin 0 → ℤ) (fun k _ hk ↦ absurd (Subsingleton.elim k 0) hk)
            (fun h ↦ absurd (Finset.mem_univ 0) h), mFourier_zero, ContinuousMap.one_apply,
          mul_one, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, smul_eq_mul, one_mul]
        conv_lhs => rw [show f = fun _ ↦ f x from funext fun y ↦ congrArg f (Subsingleton.elim y x)]
        rw [integral_const, MeasureTheory.probReal_univ, one_smul]]
      simp
  | succ d ih =>
      obtain ⟨C₁, hC₁⟩ := eLpNorm_circlePartialSum₁_le hp hp_top
      obtain ⟨Cd, hCd⟩ := ih
      refine ⟨C₁ * Cd, fun n f hf ↦ ?_⟩
      let e0 : UnitAddTorus (Fin (d + 1)) ≃ᵐ UnitAddCircle × UnitAddTorus (Fin d) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
      have he0 : MeasurePreserving e0 volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
      have he0_symm (u : UnitAddCircle) (v : UnitAddTorus (Fin d)) :
        e0.symm (u, v) = Fin.cons u v := by simp [e0]
      have hf_prod : MemLp (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
          f (Fin.cons p.1 p.2)) p (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        simpa only [Function.comp_def, he0_symm] using hf.comp_measurePreserving he0.symm
      have hf_prod_eq : eLpNorm (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
            f (Fin.cons p.1 p.2)) p (volume.prod volume) = eLpNorm f p volume := by
        rw [← Measure.volume_eq_prod]
        simpa only [Function.comp_def, he0_symm] using
          eLpNorm_comp_measurePreserving (p := p) hf.aestronglyMeasurable he0.symm
      let s' : Finset (Fin d → ℤ) :=
        Fintype.piFinset (fun j : Fin d ↦ Finset.Icc (-(Fin.tail n j : ℤ)) (Fin.tail n j))
      let G : UnitAddCircle → UnitAddTorus (Fin d) → ℂ :=
        fun u y ↦ rectBoxSum (Fin.tail n) (fun v ↦ f (Fin.cons u v)) y
      have hG_coeff_meas (k' : Fin d → ℤ) :
          AEStronglyMeasurable (fun u : UnitAddCircle ↦
            mFourierCoeff (fun v ↦ f (Fin.cons u v)) k') volume := by
        have hinner : AEStronglyMeasurable (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
            mFourier (-k') p.2 * f (Fin.cons p.1 p.2)) (volume.prod volume) :=
          (mFourier (-k')).continuous.aestronglyMeasurable.comp_snd.mul hf_prod.aestronglyMeasurable
        simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul] using
          hinner.integral_prod_right'
      have hG_meas : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
        rw [show Function.uncurry G = fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
            ∑ k' ∈ s', mFourierCoeff (fun v ↦ f (Fin.cons p.1 v)) k' * mFourier k' p.2 by
              ext ⟨u, y⟩; simp [G, rectBoxSum_apply, s']]
        exact Finset.aestronglyMeasurable_fun_sum s' fun k' _ ↦
          (hG_coeff_meas k').comp_fst.mul (mFourier k').continuous.aestronglyMeasurable.comp_snd
      have hG_mem_u (y : UnitAddTorus (Fin d)) : MemLp (fun u ↦ G u y) p volume := by
        rw [show (fun u ↦ G u y) = fun u ↦ ∑ k' ∈ s',
            mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' * mFourier k' y by
              ext u; simp [G, rectBoxSum_apply, s']]
        have hterm_mem (k' : Fin d → ℤ) : MemLp (fun u : UnitAddCircle ↦
            mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' * mFourier k' y) p volume := by
          have hterm_meas : AEStronglyMeasurable (fun u : UnitAddCircle ↦
              mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' * mFourier k' y) volume :=
            (hG_coeff_meas k').mul aestronglyMeasurable_const
          rw [memLp_iff]
          have hnorm_ae : ∀ᵐ u : UnitAddCircle,
              ‖mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' * mFourier k' y‖ₑ ≤
                ‖eLpNorm (fun v ↦ f (Fin.cons u v)) p volume‖ₑ := by
            filter_upwards [hf_prod.ae_memLp_prod_right] with u hu
            rw [eNorm_mul, eNorm_mFourier_apply, mul_one, eNorm_eq_self]
            exact eNorm_mFourierCoeff_le_eLpNorm hp.le hu k'
          exact (eLpNorm_mono_eNorm_ae hterm_meas hnorm_ae).trans_lt (by
            rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf_prod.aestronglyMeasurable, hf_prod_eq]
            exact hf.eLpNorm_lt_top)
        classical
        induction s' using Finset.induction_on with
        | empty => simp
        | insert a t ha ih_t =>
            rw [show (fun u : UnitAddCircle ↦ ∑ k' ∈ insert a t,
                  mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' * mFourier k' y) =
                (fun u ↦ mFourierCoeff (fun v ↦ f (Fin.cons u v)) a * mFourier a y) +
                  fun u ↦ ∑ k' ∈ t, mFourierCoeff (fun v ↦ f (Fin.cons u v)) k' * mFourier k' y by
                    ext u; rw [Finset.sum_insert ha]; rfl]
            exact (hterm_mem a).add ih_t
      have hmeas_lhs : AEStronglyMeasurable (fun q : UnitAddTorus (Fin d) × UnitAddCircle ↦
          circlePartialSum₁ (n 0) (fun u ↦ G u q.1) q.2) (volume.prod volume) := by
        rw [show (fun q : UnitAddTorus (Fin d) × UnitAddCircle ↦
              circlePartialSum₁ (n 0) (fun u ↦ G u q.1) q.2) =
            fun q ↦ rectBoxSum n f (Fin.cons q.2 q.1) by
              ext ⟨y, z⟩; exact (rectBoxSum_succ_eq n (hf.integrable hp.le) z y).symm]
        have hcons : Continuous (fun q : UnitAddTorus (Fin d) × UnitAddCircle ↦
            Fin.cons (α := fun _ : Fin (d + 1) ↦ UnitAddCircle) q.2 q.1) :=
          continuous_pi fun i ↦ Fin.cases continuous_snd
            (fun j ↦ (continuous_apply j).comp continuous_fst) i
        exact ((continuous_rectBoxSum n f).comp hcons).aestronglyMeasurable
      have hmeas_Gswap : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × UnitAddCircle ↦ G q.2 q.1) (volume.prod volume) :=
        hG_meas.comp_measurePreserving
          (Measure.measurePreserving_swap (μ := volume) (ν := volume))
      have hstep1 : eLpNorm (rectBoxSum n f) p volume ≤
          (C₁ : ℝ≥0∞) * eLpNorm (fun y : UnitAddTorus (Fin d) ↦
            eLpNorm (fun u : UnitAddCircle ↦ G u y) p volume) p volume := by
        have h0 : eLpNorm (rectBoxSum n f) p volume =
            eLpNorm (fun q : UnitAddTorus (Fin d) × UnitAddCircle ↦
              circlePartialSum₁ (n 0) (fun u ↦ G u q.1) q.2) p (volume.prod volume) := by
          have h1 : eLpNorm (rectBoxSum n f) p volume =
              eLpNorm (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
                rectBoxSum n f (Fin.cons p.1 p.2)) p (volume.prod volume) := by
            have h := eLpNorm_comp_measurePreserving (p := p)
              (continuous_rectBoxSum n f).aestronglyMeasurable he0.symm
            rw [Measure.volume_eq_prod] at h; simp only [Function.comp_def] at h
            rw [show (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
                rectBoxSum n f (e0.symm p)) = fun p ↦ rectBoxSum n f (Fin.cons p.1 p.2) by
                  ext ⟨u, v⟩; rw [he0_symm]] at h
            exact h.symm
          have hcongr : eLpNorm (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
                rectBoxSum n f (Fin.cons p.1 p.2)) p (volume.prod volume) =
              eLpNorm (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
                circlePartialSum₁ (n 0) (fun u ↦ G u p.2) p.1) p (volume.prod volume) :=
            eLpNorm_congr_ae (Eventually.of_forall fun p ↦
              rectBoxSum_succ_eq n (hf.integrable hp.le) p.1 p.2)
          have h2 : eLpNorm (fun p : UnitAddCircle × UnitAddTorus (Fin d) ↦
                circlePartialSum₁ (n 0) (fun u ↦ G u p.2) p.1) p (volume.prod volume) =
              eLpNorm (fun q : UnitAddTorus (Fin d) × UnitAddCircle ↦
                circlePartialSum₁ (n 0) (fun u ↦ G u q.1) q.2) p (volume.prod volume) := by
            simpa only [Function.comp_def, Prod.swap] using
              eLpNorm_comp_measurePreserving (p := p) hmeas_lhs
                (Measure.measurePreserving_swap (μ := volume) (ν := volume))
          exact h1.trans (hcongr.trans h2)
        have hmeas_int : AEStronglyMeasurable (fun y : UnitAddTorus (Fin d) ↦ eLpNorm
            (fun z : UnitAddCircle ↦ circlePartialSum₁ (n 0) (fun u ↦ G u y) z) p volume)
            volume := by
          have h := hmeas_lhs.eLpNorm_prod_right (p := p); dsimp only at h; exact h
        have hmeas_G_int : AEStronglyMeasurable (fun y : UnitAddTorus (Fin d) ↦
            eLpNorm (fun u : UnitAddCircle ↦ G u y) p volume) volume := by
          have h := hmeas_Gswap.eLpNorm_prod_right (p := p); dsimp only at h; exact h
        rw [h0, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hmeas_lhs]
        calc eLpNorm (fun y : UnitAddTorus (Fin d) ↦
                eLpNorm (fun z : UnitAddCircle ↦ circlePartialSum₁ (n 0) (fun u ↦ G u y) z)
                  p volume) p volume
            ≤ eLpNorm (fun y : UnitAddTorus (Fin d) ↦
                (C₁ : ℝ≥0∞) * eLpNorm (fun u : UnitAddCircle ↦ G u y) p volume) p volume :=
              eLpNorm_mono_eNorm hmeas_int fun y ↦ by
                rw [eNorm_eq_self, eNorm_eq_self]; exact hC₁ (n 0) (fun u ↦ G u y) (hG_mem_u y)
          _ = (C₁ : ℝ≥0∞) * eLpNorm (fun y : UnitAddTorus (Fin d) ↦
                eLpNorm (fun u : UnitAddCircle ↦ G u y) p volume) p volume :=
              eLpNorm_const_mul_ennreal hmeas_G_int
      have hstep2 : eLpNorm (fun y : UnitAddTorus (Fin d) ↦
            eLpNorm (fun u : UnitAddCircle ↦ G u y) p volume) p volume ≤
          (Cd : ℝ≥0∞) * eLpNorm f p volume := by
        have hswap : eLpNorm (fun q : UnitAddTorus (Fin d) × UnitAddCircle ↦ G q.2 q.1)
              p (volume.prod volume) =
            eLpNorm (Function.uncurry G) p (volume.prod volume) :=
          eLpNorm_comp_measurePreserving (p := p) hG_meas
            (Measure.measurePreserving_swap (μ := volume) (ν := volume))
        have hG_u_int : AEStronglyMeasurable (fun u : UnitAddCircle ↦
            eLpNorm (fun y : UnitAddTorus (Fin d) ↦ G u y) p volume) volume :=
          hG_meas.eLpNorm_prod_right (p := p)
        have hf_u_int : AEStronglyMeasurable (fun u : UnitAddCircle ↦ eLpNorm
            (fun v : UnitAddTorus (Fin d) ↦ f (Fin.cons u v)) p volume) volume := by
          have h := hf_prod.aestronglyMeasurable.eLpNorm_prod_right (p := p)
          dsimp only at h; exact h
        rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hmeas_Gswap, hswap,
          TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hG_meas]
        calc eLpNorm (fun u : UnitAddCircle ↦
                eLpNorm (fun y : UnitAddTorus (Fin d) ↦ G u y) p volume) p volume
            ≤ eLpNorm (fun u : UnitAddCircle ↦ (Cd : ℝ≥0∞) *
                eLpNorm (fun v : UnitAddTorus (Fin d) ↦ f (Fin.cons u v)) p volume) p volume := by
              refine eLpNorm_mono_eNorm_ae hG_u_int ?_
              filter_upwards [hf_prod.ae_memLp_prod_right] with u hu
              rw [eNorm_eq_self, eNorm_eq_self]
              exact hCd (Fin.tail n) (fun v ↦ f (Fin.cons u v)) hu
          _ = (Cd : ℝ≥0∞) * eLpNorm f p volume := by
              rw [eLpNorm_const_mul_ennreal hf_u_int,
                ← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf_prod.aestronglyMeasurable, hf_prod_eq]
      refine hstep1.trans ((mul_le_mul_right hstep2 _).trans_eq ?_)
      push_cast; ring

/-- **$L^p(\mathbb{T}^d)$ convergence of symmetric cubic partial sums** for $1 < p < \infty$:
for every `f` with `MemLp f p volume`, `rectBoxSum (fun _ ↦ N) f` converges to `f` in
$L^p(\mathbb{T}^d)$. -/
theorem tendsto_eLpNorm_rectBoxSum {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f p volume) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ rectBoxSum (fun _ ↦ N) f x - f x) p volume)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := eLpNorm_rectBoxSum_le (d := d) hp hp_top
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ((C : ℝ≥0∞) + 1) * ENNReal.ofReal δ ≤ ε := by
    let M : ℝ := ((C : ℝ≥0∞) + 1).toReal
    have hM : 0 < M := by
      dsimp only [M]; rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top,
        ENNReal.toReal_one]; positivity
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, zero_lt_one, le_top⟩
    · refine ⟨ε.toReal / (2 * M), div_pos (ENNReal.toReal_pos hε.ne' hε_top) (by positivity), ?_⟩
      rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩),
        show ((C : ℝ≥0∞) + 1).toReal = M from rfl, ← ENNReal.ofReal_mul hM.le,
        show M * (ε.toReal / (2 * M)) = ε.toReal / 2 by field_simp [hM.ne']]
      exact (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
        (ENNReal.ofReal_toReal hε_top)
  obtain ⟨s, c, hdiff_le⟩ := exists_torusTrigPoly_eLpNorm_sub_le hp_top hf hδ0
  let P := torusTrigPoly s c
  have hP_mem : MemLp P p volume :=
    (continuous_torusTrigPoly s c).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨s.sup fun k ↦ Finset.univ.sup fun i ↦ (k i).natAbs, fun N hN ↦ ?_⟩
  have hP_fixed : rectBoxSum (fun _ ↦ N) P = P := by
    ext x; dsimp only [P]; rw [rectBoxSum_apply]; simp_rw [mFourierCoeff_torusTrigPoly, ite_mul,
      zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (fun k hk ↦ Fintype.mem_piFinset.2 fun i ↦
      Finset.mem_Icc.2 (by
        have h1 := Finset.le_sup (f := fun j ↦ (k j).natAbs) (Finset.mem_univ i)
        have h2 := Finset.le_sup (f := fun k' ↦ Finset.univ.sup fun j ↦ (k' j).natAbs) hk
        omega)), torusTrigPoly_apply]
  have hrect_sub : rectBoxSum (fun _ ↦ N) f - P = rectBoxSum (fun _ ↦ N) (f - P) := by
    conv_lhs => rw [← hP_fixed]
    ext x; simp only [Pi.sub_apply, rectBoxSum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← sub_mul, mFourierCoeff_sub_eq (hf.integrable hp.le) (hP_mem.integrable hp.le)]
  calc eLpNorm (fun x ↦ rectBoxSum (fun _ ↦ N) f x - f x) p volume
      = eLpNorm ((rectBoxSum (fun _ ↦ N) f - P) + (P - f)) p volume := by congr 1; ext x; simp
    _ ≤ eLpNorm (rectBoxSum (fun _ ↦ N) f - P) p volume + eLpNorm (P - f) p volume :=
        eLpNorm_add_le hp.le
    _ = eLpNorm (rectBoxSum (fun _ ↦ N) (f - P)) p volume + eLpNorm (f - P) p volume := by
        rw [hrect_sub, ← neg_sub f P, eLpNorm_neg]
    _ ≤ ((C : ℝ≥0∞) + 1) * ENNReal.ofReal δ :=
        ((add_le_add (hC (fun _ ↦ N) (f - P) (hf.sub hP_mem)) le_rfl).trans_eq
          (by ring)).trans (mul_le_mul_right hdiff_le _)
    _ ≤ ε := hδε

end RectPartialSums

end UnitAddTorus
