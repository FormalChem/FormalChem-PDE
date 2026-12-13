/-
Copyright Google LLC. SPDX-License-Identifier: Apache-2.0
Ported from google-deepmind/formal-papers at 73c76b4ba5589d4214cc55baeacc7d3984d29c86,
PaperLib/Analysis/Fourier/TorusGaussianWindow.lean.
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Fourier.Monomial

/-!
# Trigonometric Polynomials and Gaussian-Windowed Pairings on $\mathbb{T}^d$

This module develops finite trigonometric polynomials on `UnitAddTorus (Fin d) = (ℝ / ℤ)^d`,
their $L^p(\mathbb{T}^d)$ density for $1 \le p < \infty$, $1$D and $d$-dimensional Gaussian
periodization bounds, and Gaussian-windowed Schwartz characters with their exact Fourier transforms
and $L^p/L^q$ pairing convergence.

## Main declarations

* `UnitAddTorus.torusTrigPoly`, `UnitAddTorus.dense_torusTrigPoly_lp`: finite trigonometric
  polynomials on `UnitAddTorus (Fin d)` and their $L^p$ density for $1 \le p < \infty$.
* `UnitAddTorus.tsum_gaussian_shift_le`,
  `UnitAddTorus.lintegral_gaussianWindow_mul_periodic_le`: 1D and $d$-dimensional Gaussian
  periodization bounds.
* `UnitAddTorus.gaussWindowTerm`, `UnitAddTorus.fourier_gaussWindowTerm`,
  `UnitAddTorus.tendsto_gaussian_window_pairing`: Gaussian-windowed Schwartz functions on
  `EuclideanSpace ℝ (Fin d)`, their exact Fourier transforms, and pairing convergence.
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped ComplexConjugate ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace
  SchwartzMap Topology

namespace UnitAddTorus

/-! ### 1. Trigonometric Polynomials on `UnitAddTorus (Fin d)` and $L^p$ Density -/

section TrigPoly

variable {d : ℕ}

/-- **Finite trigonometric polynomial** on `UnitAddTorus (Fin d)` with frequency support `s` and
coefficients `c`. -/
def torusTrigPoly (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ s, c k * mFourier k x

/-- Definitional unfolding of `torusTrigPoly`. -/
theorem torusTrigPoly_def (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    torusTrigPoly s c = fun x ↦ ∑ k ∈ s, c k * mFourier k x := by
  rfl

/-- Pointwise evaluation of `torusTrigPoly`. -/
@[simp] theorem torusTrigPoly_apply (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    torusTrigPoly s c x = ∑ k ∈ s, c k * mFourier k x := by
  rfl

/-- Empty-support trigonometric polynomial vanishes. -/
theorem torusTrigPoly_empty (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    torusTrigPoly (∅ : Finset (Fin d → ℤ)) c x = 0 := by
  simp [torusTrigPoly_apply]

/-- Zero-coefficient trigonometric polynomial vanishes. -/
theorem torusTrigPoly_zero (s : Finset (Fin d → ℤ)) (x : UnitAddTorus (Fin d)) :
    torusTrigPoly s 0 x = 0 := by
  simp [torusTrigPoly_apply]

/-- Every finite trigonometric polynomial on `UnitAddTorus (Fin d)` is continuous. -/
theorem continuous_torusTrigPoly (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    Continuous (torusTrigPoly s c) := by
  rw [torusTrigPoly_def]; fun_prop

/-- Every finite trigonometric polynomial lies in `TauCeti.UnitAddTorus.smoothFunctions (Fin d)`. -/
theorem mem_smoothFunctions_torusTrigPoly (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    torusTrigPoly s c ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
  have heq : torusTrigPoly s c = ∑ k ∈ s, c k • ⇑(mFourier k) := by
    ext x
    simp [torusTrigPoly_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ (c k) (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k)

/-- The `k`-th Fourier coefficient of `torusTrigPoly s c` is `c k` if `k ∈ s` and `0` otherwise. -/
theorem mFourierCoeff_torusTrigPoly (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    mFourierCoeff (torusTrigPoly s c) k = if k ∈ s then c k else 0 := by
  classical
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have heq : (fun z : UnitAddTorus (Fin d) ↦ mFourier (-k) z • torusTrigPoly s c z) =
      fun z ↦ ∑ j ∈ s, c j * (mFourier (-k) z * mFourier j z) := by
    ext z
    simp only [torusTrigPoly_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_finsetSum s fun j _ ↦ by
    exact (continuous_const.mul ((mFourier (-k)).continuous.mul
      (mFourier j).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)]
  have hterm (j : Fin d → ℤ) :
      (∫ z : UnitAddTorus (Fin d), c j * (mFourier (-k) z * mFourier j z)) =
        if j = k then c k else 0 := by
    rw [integral_const_mul]
    have hcoeff : (∫ z : UnitAddTorus (Fin d), mFourier (-k) z * mFourier j z) =
        (Pi.single j 1 : (Fin d → ℤ) → ℂ) k := by
      simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul] using
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := Fin d) j k
    rw [hcoeff, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq']

/-- Parseval-type $L^2$ pairing formula for two finite trigonometric polynomials on
`UnitAddTorus (Fin d)`. -/
theorem integral_torusTrigPoly_mul_conj (s₁ s₂ : Finset (Fin d → ℤ))
    (c₁ c₂ : (Fin d → ℤ) → ℂ) :
    ∫ x : UnitAddTorus (Fin d), torusTrigPoly s₁ c₁ x * conj (torusTrigPoly s₂ c₂ x) =
      ∑ k ∈ s₁ ∩ s₂, c₁ k * conj (c₂ k) := by
  classical
  have heq : (fun x : UnitAddTorus (Fin d) ↦ torusTrigPoly s₁ c₁ x * conj (torusTrigPoly s₂ c₂ x)) =
      fun x ↦ ∑ k ∈ s₁, ∑ ℓ ∈ s₂, (c₁ k * conj (c₂ ℓ)) * (mFourier (-ℓ) x * mFourier k x) := by
    ext x
    simp only [torusTrigPoly_apply, map_sum, map_mul, ← mFourier_neg]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hint (k ℓ : Fin d → ℤ) : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (c₁ k * conj (c₂ ℓ)) * (mFourier (-ℓ) x * mFourier k x)) volume :=
    (continuous_const.mul ((mFourier (-ℓ)).continuous.mul
      (mFourier k).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [heq, integral_finsetSum s₁ fun k _ ↦ integrable_finsetSum s₂ fun ℓ _ ↦ hint k ℓ]
  have hinner (k : Fin d → ℤ) :
      (∫ x : UnitAddTorus (Fin d),
        ∑ ℓ ∈ s₂, (c₁ k * conj (c₂ ℓ)) * (mFourier (-ℓ) x * mFourier k x)) =
        if k ∈ s₂ then c₁ k * conj (c₂ k) else 0 := by
    rw [integral_finsetSum s₂ fun ℓ _ ↦ hint k ℓ]
    have hterm (ℓ : Fin d → ℤ) :
        (∫ x : UnitAddTorus (Fin d),
          (c₁ k * conj (c₂ ℓ)) * (mFourier (-ℓ) x * mFourier k x)) =
          if k = ℓ then c₁ k * conj (c₂ k) else 0 := by
      rw [integral_const_mul]
      have hcoeff : (∫ x : UnitAddTorus (Fin d), mFourier (-ℓ) x * mFourier k x) =
          (Pi.single k 1 : (Fin d → ℤ) → ℂ) ℓ := by
        simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul] using
          TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := Fin d) k ℓ
      rw [hcoeff, Pi.single_apply]
      by_cases hkl : k = ℓ <;> simp [hkl, eq_comm]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq]
  simp_rw [hinner, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp [Finset.mem_inter]) fun _ _ ↦ rfl

/-- Complex conjugation preserves finite trigonometric polynomials on `UnitAddTorus (Fin d)`. -/
theorem conj_torusTrigPoly (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    conj (torusTrigPoly s c x) =
      torusTrigPoly (s.image Neg.neg) (fun k ↦ conj (c (-k))) x := by
  rw [torusTrigPoly_apply, map_sum, torusTrigPoly_apply,
    Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.1 h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← mFourier_neg, neg_neg]

/-- **Density of finite trigonometric polynomials in $L^p(\mathbb{T}^d)$** for
$1 \le p < \infty$. -/
theorem dense_torusTrigPoly_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) :
    Dense {f : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) |
      ∃ s c, f = ContinuousMap.toLp p volume ℂ
        ⟨torusTrigPoly s c, continuous_torusTrigPoly s c⟩} := by
  let S : Submodule ℂ (Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))) :=
    (Submodule.span ℂ (Set.range (mFourier (d := Fin d)))).map
      (ContinuousMap.toLp p (volume : Measure (UnitAddTorus (Fin d))) ℂ).toLinearMap
  have htop : S.topologicalClosure = ⊤ :=
    (ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus (Fin d)))
      ℂ hp).topologicalClosure_map_submodule span_mFourier_closure_eq_top
  have hS_dense : Dense (S : Set (Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))))) := by
    intro f
    have hf : f ∈ (S.topologicalClosure : Set _) := by rw [htop]; trivial
    exact hf
  refine hS_dense.mono ?_
  rintro f ⟨g, hg, rfl⟩
  have hg' : g ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin d))) := hg
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg'
  refine ⟨c.support, c, ?_⟩
  change ((ContinuousMap.toLp p volume ℂ) (c.sum fun k a ↦ a • mFourier k)) = _
  congr 1
  ext x
  simp [Finsupp.sum, ContinuousMap.coe_sum]

end TrigPoly

/-! ### 2. 1D and $d$-Dimensional Gaussian Periodization -/

section GaussianPeriodization

private lemma tsum_nat_zero_add_ennreal (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

private lemma tsum_succ_gaussian_le {a τ : ℝ} (ha : 0 < a) (hτ0 : 0 ≤ τ) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-Real.pi * a * (((n + 1 : ℕ) : ℝ) + τ) ^ 2))) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-Real.pi * a * t ^ 2)) := by
  let P : ℕ → Set ℝ := fun n ↦ Set.Ioc (n : ℝ) ((n : ℝ) + 1)
  have hP_meas : ∀ n : ℕ, MeasurableSet (P n) := fun _ ↦ measurableSet_Ioc
  have hP_disj : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hti.2, htj.1]
  have hP_cover : (⋃ n : ℕ, P n) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioi, P, Set.mem_Ioc]
    constructor
    · rintro ⟨n, h1, _⟩; linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro ht
      have hpos_ceil : 1 ≤ ⌈t⌉ := Int.one_le_ceil_iff.2 ht
      refine ⟨(⌈t⌉ - 1).toNat, ?_, ?_⟩
      · have hcast : ((⌈t⌉ - 1).toNat : ℝ) = (⌈t⌉ : ℝ) - 1 := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hcast]; linarith [Int.ceil_lt_add_one t]
      · have hcast : ((⌈t⌉ - 1).toNat : ℝ) = (⌈t⌉ : ℝ) - 1 := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hcast]; linarith [Int.le_ceil t]
  rw [← hP_cover, lintegral_iUnion hP_meas hP_disj]
  refine tsum_le_tsum fun n ↦ ?_
  have hle : ∀ t ∈ P n, ENNReal.ofReal (Real.exp (-Real.pi * a * (((n + 1 : ℕ) : ℝ) + τ) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-Real.pi * a * t ^ 2)) := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht.1.le
    have h1 : t ≤ ((n + 1 : ℕ) : ℝ) + τ := by push_cast; linarith [ht.2]
    have hsq : t ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + τ) ^ 2 := by nlinarith
    have hpa : 0 ≤ Real.pi * a := by positivity
    nlinarith
  calc ENNReal.ofReal (Real.exp (-Real.pi * a * (((n + 1 : ℕ) : ℝ) + τ) ^ 2))
      = ∫⁻ _t in P n,
          ENNReal.ofReal (Real.exp (-Real.pi * a * (((n + 1 : ℕ) : ℝ) + τ) ^ 2)) := by
          rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
    _ ≤ ∫⁻ t in P n, ENNReal.ofReal (Real.exp (-Real.pi * a * t ^ 2)) :=
          setLIntegral_mono_ae' (hP_meas n) (Eventually.of_forall hle)

/-- **1D Gaussian periodization bound**: for any $a > 0$ and $\tau \in [0, 1]$, the shifted lattice
sum satisfies $\sum_{m \in \mathbb{Z}} e^{-\pi a (m + \tau)^2} \le a^{-1/2} + 2$. -/
theorem tsum_gaussian_shift_le {a τ : ℝ} (ha : 0 < a) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∑' m : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * a * ((m : ℝ) + τ) ^ 2))) ≤
      ENNReal.ofReal (a ^ (-(1 / 2 : ℝ)) + 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-Real.pi * a * u ^ 2)
  have hg_le_one (u : ℝ) : ENNReal.ofReal (g u) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by
      have : 0 ≤ Real.pi * a * u ^ 2 := by positivity
      linarith))
  have hsplit : (∑' m : ℤ, ENNReal.ofReal (g ((m : ℝ) + τ))) =
      (ENNReal.ofReal (g τ) + ENNReal.ofReal (g (1 - τ))) +
        ((∑' n : ℕ, ENNReal.ofReal (g (((n + 1 : ℕ) : ℝ) + τ))) +
          (∑' n : ℕ, ENNReal.ofReal (g (((n + 1 : ℕ) : ℝ) + (1 - τ))))) := by
    have h1 := tsum_of_nat_of_neg_add_one
      (f := fun m : ℤ ↦ ENNReal.ofReal (g ((m : ℝ) + τ)))
      CompleteLattice.summable CompleteLattice.summable
    have hpos : (∑' n : ℕ, ENNReal.ofReal (g (((n : ℤ) : ℝ) + τ))) =
        ENNReal.ofReal (g τ) + ∑' n : ℕ, ENNReal.ofReal (g (((n + 1 : ℕ) : ℝ) + τ)) := by
      simp_rw [Int.cast_natCast]
      rw [tsum_nat_zero_add_ennreal (fun n : ℕ ↦ ENNReal.ofReal (g ((n : ℝ) + τ)))]
      simp
    have hneg : (∑' n : ℕ, ENNReal.ofReal (g ((↑(-(↑n + 1 : ℤ)) : ℝ) + τ))) =
        ENNReal.ofReal (g (1 - τ)) +
          ∑' n : ℕ, ENNReal.ofReal (g (((n + 1 : ℕ) : ℝ) + (1 - τ))) := by
      have hev (n : ℕ) : ENNReal.ofReal (g ((↑(-(↑n + 1 : ℤ)) : ℝ) + τ)) =
          ENNReal.ofReal (g ((n : ℝ) + (1 - τ))) := by
        dsimp only [g]; congr 3; push_cast; ring
      simp_rw [hev]
      rw [tsum_nat_zero_add_ennreal (fun n : ℕ ↦ ENNReal.ofReal (g ((n : ℝ) + (1 - τ))))]
      simp
    rw [h1, hpos, hneg]
    ring
  have hIoi : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) +
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) = ENNReal.ofReal (a ^ (-(1 / 2 : ℝ))) := by
    have hIio : (∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (g t)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t) := by
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
      have hmp := (Measure.measurePreserving_neg
          (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun t ↦ ENNReal.ofReal (g t)) (Set.Ioi 0)
      rw [hpre] at hmp
      rw [← hmp]
      refine setLIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
      dsimp only [g]; simp
    have hunion : (∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (g t)) +
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) = ∫⁻ t : ℝ, ENNReal.ofReal (g t) := by
      rw [← lintegral_union measurableSet_Ioi (Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1 h2),
        Set.Iio_union_Ioi]
      refine (setLIntegral_congr (ae_eq_univ.2 ?_)).trans (setLIntegral_univ _)
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
      simpa [Set.mem_compl_singleton_iff] using ht
    have hint : Integrable g volume := by
      have : g = fun t : ℝ ↦ Real.exp (-(Real.pi * a) * t ^ 2) := funext fun t ↦ by
        simp only [g]; congr 1; ring
      rw [this]
      exact integrable_exp_neg_mul_sq (by positivity)
    have hgauss : ∫⁻ t : ℝ, ENNReal.ofReal (g t) = ENNReal.ofReal (a ^ (-(1 / 2 : ℝ))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun t ↦ (Real.exp_pos _).le)]
      congr 1
      have : ∫ t : ℝ, g t = ∫ t : ℝ, Real.exp (-(Real.pi * a) * t ^ 2) :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [g]; congr 1; ring)
      rw [this, integral_gaussian (Real.pi * a), div_mul_eq_div_div, div_self Real.pi_ne_zero,
        one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg ha.le]
    rw [hIio] at hunion
    rw [hunion, hgauss]
  rw [hsplit]
  calc (ENNReal.ofReal (g τ) + ENNReal.ofReal (g (1 - τ))) +
        ((∑' n : ℕ, ENNReal.ofReal (g (((n + 1 : ℕ) : ℝ) + τ))) +
          (∑' n : ℕ, ENNReal.ofReal (g (((n + 1 : ℕ) : ℝ) + (1 - τ)))))
      ≤ (1 + 1) + ((∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) +
          (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t))) :=
        add_le_add (add_le_add (hg_le_one _) (hg_le_one _))
          (add_le_add (tsum_succ_gaussian_le ha hτ0)
            (tsum_succ_gaussian_le ha (sub_nonneg.2 hτ1)))
    _ = (1 + 1) + ENNReal.ofReal (a ^ (-(1 / 2 : ℝ))) := by rw [hIoi]
    _ = ENNReal.ofReal (a ^ (-(1 / 2 : ℝ)) + 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), add_comm,
          show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add zero_le_one zero_le_one,
          ENNReal.ofReal_one]

private lemma tsum_pi_fin_prod :
    ∀ {d : ℕ} (f : Fin d → ℤ → ℝ≥0∞),
      (∑' m : Fin d → ℤ, ∏ i : Fin d, f i (m i)) = ∏ i : Fin d, ∑' k : ℤ, f i k
  | 0, _ => by simp
  | d + 1, f => by
      let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)
      rw [← e.tsum_eq]
      have heq : (fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), f i (e p i)) =
          fun p : ℤ × (Fin d → ℤ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
        ext ⟨k, m⟩
        rw [Fin.prod_univ_succ]
        simp [e]
      rw [heq, tsum_prod', Fin.prod_univ_succ]
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_pi_fin_prod]

/-- **$d$-dimensional Gaussian periodization bound**: for $a > 0$ and any measurable
$F : \mathbb{T}^d \to [0, \infty]$,
$$\int_{\mathbb{R}^d} e^{-\pi a \|x\|^2} F(x \bmod \mathbb{Z}^d)\,dx
  \le (a^{-1/2} + 2)^d \int_{\mathbb{T}^d} F(y)\,dy.$$ -/
theorem lintegral_gaussianWindow_mul_periodic_le {d : ℕ} {a : ℝ} (ha : 0 < a)
    {F : UnitAddTorus (Fin d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (Real.exp (-Real.pi * a * ‖x‖ ^ 2)) *
          F (fun i ↦ (x i : UnitAddCircle)) ≤
      ENNReal.ofReal ((a ^ (-(1 / 2 : ℝ)) + 2) ^ d) * ∫⁻ y : UnitAddTorus (Fin d), F y := by
  have hpi_eq :
      (∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Real.exp (-Real.pi * a * ‖x‖ ^ 2)) *
            F (fun i ↦ (x i : UnitAddCircle))) =
        ∫⁻ x : Fin d → ℝ,
          (∏ i : Fin d, ENNReal.ofReal (Real.exp (-Real.pi * a * (x i) ^ 2))) *
            F (fun i ↦ (x i : UnitAddCircle)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    have hexp : ENNReal.ofReal (Real.exp (-Real.pi * a * ‖WithLp.toLp 2 x‖ ^ 2)) =
        ∏ i : Fin d, ENNReal.ofReal (Real.exp (-Real.pi * a * (x i) ^ 2)) := by
      rw [hnorm, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
        fun i _ ↦ (Real.exp_pos _).le]
    dsimp only
    rw [← hexp]
  rw [hpi_eq]
  let Q : (Fin d → ℤ) → Set (Fin d → ℝ) :=
    fun m ↦ Set.univ.pi fun i ↦ Set.Ioc (m i : ℝ) ((m i : ℝ) + 1)
  let Q₀ : Set (Fin d → ℝ) := Q 0
  have hQ_meas (m : Fin d → ℤ) : MeasurableSet (Q m) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hQ_disj : Pairwise (Function.onFun Disjoint Q) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hmn
    have h1 := hxm i (Set.mem_univ i)
    have h2 := hxn i (Set.mem_univ i)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have : (m i : ℝ) + 1 ≤ (n i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
      linarith [h1.2, h2.1]
    · have : (n i : ℝ) + 1 ≤ (m i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
      linarith [h2.2, h1.1]
  have hQ_cover : (⋃ m : Fin d → ℤ, Q m) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, Set.mem_pi, Set.mem_Ioc,
      true_implies]
    refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i ↦ ⟨?_, ?_⟩⟩
    · push_cast; linarith [Int.ceil_lt_add_one (x i)]
    · push_cast; linarith [Int.le_ceil (x i)]
  have hcoe_meas : Measurable fun y : Fin d → ℝ ↦ (fun i ↦ (y i : UnitAddCircle)) :=
    measurable_pi_iff.2 fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have hF_meas : Measurable fun y : Fin d → ℝ ↦ F (fun i ↦ (y i : UnitAddCircle)) :=
    hF.comp hcoe_meas
  have hshift (m : Fin d → ℤ) :
      (∫⁻ x in Q m,
          (∏ i : Fin d, ENNReal.ofReal (Real.exp (-Real.pi * a * (x i) ^ 2))) *
            F (fun i ↦ (x i : UnitAddCircle))) =
        ∫⁻ y in Q₀,
          (∏ i : Fin d, ENNReal.ofReal (Real.exp (-Real.pi * a * ((m i : ℝ) + y i) ^ 2))) *
            F (fun i ↦ (y i : UnitAddCircle)) := by
    let shift : Fin d → ℝ := fun i ↦ (m i : ℝ)
    have hpre : (fun y : Fin d → ℝ ↦ shift + y) ⁻¹' Q m = Q₀ := by
      ext y; simp [Q, Q₀, shift, Set.mem_Ioc]
    have hmp := (measurePreserving_add_left (volume : Measure (Fin d → ℝ)) shift)
      |>.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft shift)
      (fun x ↦ (∏ i : Fin d, ENNReal.ofReal (Real.exp (-Real.pi * a * (x i) ^ 2))) *
        F (fun i ↦ (x i : UnitAddCircle)))
      (Q m)
    rw [hpre] at hmp
    rw [← hmp]
    refine setLIntegral_congr_fun (hQ_meas 0) fun y _ ↦ ?_
    have hper : (fun i ↦ ((shift i + y i : ℝ) : UnitAddCircle)) =
        fun i ↦ (y i : UnitAddCircle) := by
      ext i
      rw [QuotientAddGroup.mk_add]
      have hm0 : ((m i : ℝ) : UnitAddCircle) = 0 :=
        (QuotientAddGroup.eq_zero_iff (m i : ℝ)).2 ⟨m i, by simp⟩
      simp [shift, hm0]
    simp only [Pi.add_apply, hper, shift]
  have hterm_meas (m : Fin d → ℤ) : Measurable fun y : Fin d → ℝ ↦
      (∏ i : Fin d, ENNReal.ofReal (Real.exp (-Real.pi * a * ((m i : ℝ) + y i) ^ 2))) *
        F (fun i ↦ (y i : UnitAddCircle)) := by
    refine (Finset.measurable_prod Finset.univ fun i _ ↦ ?_).mul hF_meas
    exact (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.add (continuous_apply i)).pow 2))).measurable.ennreal_ofReal
  have hsum_eq :
      (∫⁻ x : Fin d → ℝ,
          (∏ i : Fin d, ENNReal.ofReal (Real.exp (-Real.pi * a * (x i) ^ 2))) *
            F (fun i ↦ (x i : UnitAddCircle))) =
        ∫⁻ y in Q₀,
          (∏ i : Fin d, ∑' k : ℤ,
            ENNReal.ofReal (Real.exp (-Real.pi * a * ((k : ℝ) + y i) ^ 2))) *
            F (fun i ↦ (y i : UnitAddCircle)) := by
    rw [← setLIntegral_univ, ← hQ_cover, lintegral_iUnion hQ_meas hQ_disj]
    simp_rw [hshift, ← lintegral_tsum fun m ↦ (hterm_meas m).aemeasurable]
    refine setLIntegral_congr_fun (hQ_meas 0) fun y _ ↦ ?_
    rw [ENNReal.tsum_mul_right,
      tsum_pi_fin_prod (fun i k ↦ ENNReal.ofReal (Real.exp (-Real.pi * a * ((k : ℝ) + y i) ^ 2)))]
  rw [hsum_eq]
  have hpt : ∀ y ∈ Q₀,
      (∏ i : Fin d, ∑' k : ℤ,
          ENNReal.ofReal (Real.exp (-Real.pi * a * ((k : ℝ) + y i) ^ 2))) *
          F (fun i ↦ (y i : UnitAddCircle)) ≤
        ENNReal.ofReal ((a ^ (-(1 / 2 : ℝ)) + 2) ^ d) * F (fun i ↦ (y i : UnitAddCircle)) := by
    intro y hy
    have hprod_le :
        (∏ i : Fin d, ∑' k : ℤ,
          ENNReal.ofReal (Real.exp (-Real.pi * a * ((k : ℝ) + y i) ^ 2))) ≤
          ENNReal.ofReal ((a ^ (-(1 / 2 : ℝ)) + 2) ^ d) := by
      have hfac (i : Fin d) :
          (∑' k : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * a * ((k : ℝ) + y i) ^ 2))) ≤
            ENNReal.ofReal (a ^ (-(1 / 2 : ℝ)) + 2) :=
        tsum_gaussian_shift_le ha
          (by simpa using (hy i (Set.mem_univ i)).1.le)
          (by simpa using (hy i (Set.mem_univ i)).2)
      calc (∏ i : Fin d, ∑' k : ℤ,
              ENNReal.ofReal (Real.exp (-Real.pi * a * ((k : ℝ) + y i) ^ 2)))
          ≤ ∏ _i : Fin d, ENNReal.ofReal (a ^ (-(1 / 2 : ℝ)) + 2) :=
              Finset.prod_le_prod fun i _ ↦ hfac i
        _ = (ENNReal.ofReal (a ^ (-(1 / 2 : ℝ)) + 2)) ^ d := by simp
        _ = ENNReal.ofReal ((a ^ (-(1 / 2 : ℝ)) + 2) ^ d) := by
              rw [ENNReal.ofReal_pow (by positivity)]
    gcongr
  calc ∫⁻ y in Q₀, _
      ≤ ∫⁻ y in Q₀, ENNReal.ofReal ((a ^ (-(1 / 2 : ℝ)) + 2) ^ d) *
          F (fun i ↦ (y i : UnitAddCircle)) :=
        setLIntegral_mono_ae' (hQ_meas 0) (Eventually.of_forall hpt)
    _ = ENNReal.ofReal ((a ^ (-(1 / 2 : ℝ)) + 2) ^ d) *
          ∫⁻ y in Q₀, F (fun i ↦ (y i : UnitAddCircle)) :=
        lintegral_const_mul _ hF_meas
    _ = ENNReal.ofReal ((a ^ (-(1 / 2 : ℝ)) + 2) ^ d) * ∫⁻ y : UnitAddTorus (Fin d), F y := by
        congr 1
        have hq_set : Q₀ = {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i)
            ((0 : Fin d → ℝ) i + 1)} := by
          ext x; simp [Q₀, Q]
        rw [hq_set, ← UnitAddTorus.lintegral_preimage F 0,
          TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
        congr 1

end GaussianPeriodization

/-! ### 3. Gaussian-Windowed Schwartz Terms and Pairing Convergence -/

section GaussianWindow

/-- **Gaussian-windowed Schwartz character** $x \mapsto e^{2\pi i \langle k, x \rangle}
e^{-\pi a \|x\|^2}$ on $\mathbb{R}^d$ for $a > 0$ and $k \in \mathbb{Z}^d$. -/
def gaussWindowTerm {d : ℕ} {a : ℝ} (ha : 0 < a) (k : Fin d → ℤ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d))
    (b := ((Real.pi * a : ℝ) : ℂ)) (by simpa using mul_pos Real.pi_pos ha)).cutoffExponential
    1 ((2 * Real.pi) • WithLp.toLp 2 fun i ↦ (k i : ℝ)) 1

/-- Definitional unfolding of `gaussWindowTerm`. -/
theorem gaussWindowTerm_def {d : ℕ} {a : ℝ} (ha : 0 < a) (k : Fin d → ℤ) :
    gaussWindowTerm ha k =
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d))
        (b := ((Real.pi * a : ℝ) : ℂ))
        (by simpa using mul_pos Real.pi_pos ha)).cutoffExponential
        1 ((2 * Real.pi) • WithLp.toLp 2 fun i ↦ (k i : ℝ)) 1 := by
  rfl

/-- Pointwise evaluation formula for `gaussWindowTerm`. -/
@[simp] theorem gaussWindowTerm_apply {d : ℕ} {a : ℝ} (ha : 0 < a) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussWindowTerm ha k x =
      mFourier k (fun i ↦ (x i : UnitAddCircle)) *
        (Real.exp (-Real.pi * a * ‖x‖ ^ 2) : ℂ) := by
  rw [gaussWindowTerm_def, SchwartzMap.cutoffExponential_apply _ one_ne_zero]
  simp only [one_smul, smul_eq_mul, mul_one, SchwartzMap.gaussian_apply]
  have hinner : ⟪x, (2 * Real.pi) • WithLp.toLp 2 fun i ↦ (k i : ℝ)⟫ * Complex.I =
      2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * x i := by
    rw [real_inner_smul_right, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hexp : cexp (-((Real.pi * a : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) =
      (Real.exp (-Real.pi * a * ‖x‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hinner, ← TauCeti.UnitAddTorus.mFourier_coe_apply, hexp]

/-- **Exact Fourier transform** of `gaussWindowTerm ha k`:
$\widehat{w_{a, k}}(\xi) = a^{-d/2} e^{-(\pi / a) \|\xi - k\|^2}$. -/
theorem fourier_gaussWindowTerm {d : ℕ} {a : ℝ} (ha : 0 < a) (k : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (gaussWindowTerm ha k) ξ =
      ((a ^ (-(d : ℝ) / 2) *
        Real.exp (-Real.pi / a * ‖ξ - WithLp.toLp 2 fun i ↦ (k i : ℝ)‖ ^ 2) : ℝ) : ℂ) := by
  let kv : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.gaussian
    (V := EuclideanSpace ℝ (Fin d)) (b := ((Real.pi * a : ℝ) : ℂ))
    (by simpa using mul_pos Real.pi_pos ha)
  change 𝓕 (g.cutoffExponential 1 ((2 * Real.pi) • kv) 1) ξ = _
  rw [SchwartzMap.fourier_cutoffExponential g one_ne_zero]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [one_pow, abs_one, inv_one, one_smul, smul_eq_mul, mul_one,
    smul_smul, inv_mul_cancel₀ h2pi]
  rw [SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian]
  have hf := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d))
    (b := ((Real.pi * a : ℝ) : ℂ)) (by simpa using mul_pos Real.pi_pos ha) (ξ - kv)
  rw [hf, finrank_euclideanSpace_fin]
  have hdiv : ((Real.pi : ℂ) / ((Real.pi * a : ℝ) : ℂ)) = ((a⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp [Real.pi_ne_zero, ha.ne']
  have hcpow : ((a⁻¹ : ℝ) : ℂ) ^ ((d : ℂ) / 2) = ((a ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (inv_nonneg.2 ha.le), Real.inv_rpow ha.le,
      ← Real.rpow_neg ha.le, neg_div]
  have hexp : -Real.pi ^ 2 * (‖ξ - kv‖ : ℂ) ^ 2 / ((Real.pi * a : ℝ) : ℂ) =
      ((-Real.pi / a * ‖ξ - kv‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [Real.pi_ne_zero, ha.ne']
  rw [hdiv, hcpow, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma real_inner_complete_square {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p q : ℝ} (hpq : p.HolderConjugate q) (ξ α β : V) :
    let c : V := (p * q)⁻¹ • (p • α + q • β)
    p * ‖ξ - α‖ ^ 2 + q * ‖ξ - β‖ ^ 2 = (p * q) * ‖ξ - c‖ ^ 2 + ‖α - β‖ ^ 2 := by
  intro c
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hpq_sum : p + q = p * q := hpq.mul_eq_add.symm
  have hpq_ne : p * q ≠ 0 := (mul_pos hp_pos hq_pos).ne'
  simp only [norm_sub_sq_real]
  have hc_norm : ‖c‖ ^ 2 = (p * q)⁻¹ ^ 2 *
      (p ^ 2 * ‖α‖ ^ 2 + 2 * p * q * ⟪α, β⟫ + q ^ 2 * ‖β‖ ^ 2) := by
    dsimp only [c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos hp_pos hq_pos)), mul_pow,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm β α]
    ring
  have hc_inner : ⟪ξ, c⟫ = (p * q)⁻¹ * (p * ⟪ξ, α⟫ + q * ⟪ξ, β⟫) := by
    dsimp only [c]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hc_norm, hc_inner]
  field_simp [hpq_ne]
  linear_combination (p * q * ‖ξ‖ ^ 2 - p * ‖α‖ ^ 2 - q * ‖β‖ ^ 2) * hpq_sum

/-- **Gaussian-windowed pairing convergence on $\mathbb{R}^d$**: for Hölder conjugates $p, q$,
continuous bounded symbol $M : \mathbb{R}^d \to \mathbb{C}$, and lattice frequencies $k, \ell$,
the normalized $L^p/L^q$ windowed Fourier pairing converges to $M(k)$ if $k = \ell$ and to $0$
otherwise. -/
theorem tendsto_gaussian_window_pairing {d : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {M : EuclideanSpace ℝ (Fin d) → ℂ} (hM_cont : Continuous M)
    {B : ℝ} (hM_bd : ∀ ξ, ‖M ξ‖ ≤ B) (k ℓ : Fin d → ℤ) :
    Tendsto (fun n : ℕ ↦
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      let hε : 0 < ε := by positivity
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        M ξ * (((ε ^ ((d : ℝ) / (2 * p)) : ℝ) : ℂ) *
            𝓕 (gaussWindowTerm (div_pos hε hpq.pos) k) ξ) *
          conj (((ε ^ ((d : ℝ) / (2 * q)) : ℝ) : ℂ) *
            𝓕 (gaussWindowTerm (div_pos hε hpq.symm.pos) ℓ) ξ))
      atTop
      (𝓝 (if k = ℓ then M (WithLp.toLp 2 fun i ↦ (k i : ℝ)) else 0)) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hpq_pos : 0 < p * q := mul_pos hp_pos hq_pos
  have hB_nn : 0 ≤ B := (norm_nonneg (M 0)).trans (hM_bd 0)
  let α : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (k i : ℝ)
  let β : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (ℓ i : ℝ)
  let c : EuclideanSpace ℝ (Fin d) := (p * q)⁻¹ • (p • α + q • β)
  have hrew (n : ℕ) :
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      let hε : 0 < ε := by positivity
      let σ : ℝ := (ε / (p * q)) ^ (1 / 2 : ℝ)
      (∫ ξ : EuclideanSpace ℝ (Fin d),
        M ξ * (((ε ^ ((d : ℝ) / (2 * p)) : ℝ) : ℂ) *
            𝓕 (gaussWindowTerm (div_pos hε hp_pos) k) ξ) *
          conj (((ε ^ ((d : ℝ) / (2 * q)) : ℝ) : ℂ) *
            𝓕 (gaussWindowTerm (div_pos hε hq_pos) ℓ) ξ)) =
      ((Real.exp (-Real.pi * ‖α - β‖ ^ 2 / ε) : ℝ) : ℂ) *
        ∫ η : EuclideanSpace ℝ (Fin d),
          ((Real.exp (-Real.pi * ‖η‖ ^ 2) : ℝ) : ℂ) * M (c + σ • η) := by
    intro ε hε σ
    have hσ_pos : 0 < σ := Real.rpow_pos_of_pos (div_pos hε hpq_pos) _
    have hσ_sq : σ ^ 2 = ε / (p * q) := by
      dsimp only [σ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hpq_pos).le]
      norm_num
    have hpref : ε ^ ((d : ℝ) / (2 * p)) * (ε / p) ^ (-(d : ℝ) / 2) *
        (ε ^ ((d : ℝ) / (2 * q)) * (ε / q) ^ (-(d : ℝ) / 2)) = (σ ^ d)⁻¹ := by
      have h1 : ε ^ ((d : ℝ) / (2 * p)) * ε ^ ((d : ℝ) / (2 * q)) = ε ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_add hε]
        congr 1
        calc (d : ℝ) / (2 * p) + (d : ℝ) / (2 * q)
            = (d : ℝ) / 2 * (p⁻¹ + q⁻¹) := by ring
          _ = (d : ℝ) / 2 := by rw [hpq.inv_add_inv_eq_one, mul_one]
      have h2 : (ε / p) ^ (-(d : ℝ) / 2) * (ε / q) ^ (-(d : ℝ) / 2) =
          ε ^ (-(d : ℝ)) * (p * q) ^ ((d : ℝ) / 2) := by
        have hneg_half : -(d : ℝ) / 2 = -((d : ℝ) / 2) := neg_div 2 (d : ℝ)
        rw [Real.div_rpow hε.le hp_pos.le, Real.div_rpow hε.le hq_pos.le, hneg_half,
          Real.rpow_neg hε.le, Real.rpow_neg hp_pos.le, Real.rpow_neg hq_pos.le,
          div_inv_eq_mul, div_inv_eq_mul]
        have he : (ε ^ ((d : ℝ) / 2))⁻¹ * (ε ^ ((d : ℝ) / 2))⁻¹ = ε ^ (-(d : ℝ)) := by
          rw [← mul_inv, ← Real.rpow_add hε, add_halves, Real.rpow_neg hε.le]
        calc (ε ^ ((d : ℝ) / 2))⁻¹ * p ^ ((d : ℝ) / 2) *
              ((ε ^ ((d : ℝ) / 2))⁻¹ * q ^ ((d : ℝ) / 2))
            = ((ε ^ ((d : ℝ) / 2))⁻¹ * (ε ^ ((d : ℝ) / 2))⁻¹) *
                (p ^ ((d : ℝ) / 2) * q ^ ((d : ℝ) / 2)) := by ring
          _ = ε ^ (-(d : ℝ)) * (p * q) ^ ((d : ℝ) / 2) := by
                rw [he, ← Real.mul_rpow hp_pos.le hq_pos.le]
      have h3 : ε ^ ((d : ℝ) / 2) * ε ^ (-(d : ℝ)) = ε ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add hε]; congr 1; ring
      have h4 : (σ ^ d)⁻¹ = ε ^ (-(d : ℝ) / 2) * (p * q) ^ ((d : ℝ) / 2) := by
        dsimp only [σ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hε hpq_pos).le,
          ← Real.rpow_neg (div_pos hε hpq_pos).le, Real.div_rpow hε.le hpq_pos.le]
        have heq_e : -(1 / 2 * (d : ℝ)) = -((d : ℝ) / 2) := by ring
        rw [heq_e, Real.rpow_neg hε.le, Real.rpow_neg hpq_pos.le, div_inv_eq_mul,
          ← Real.rpow_neg hε.le, neg_div]
      calc ε ^ ((d : ℝ) / (2 * p)) * (ε / p) ^ (-(d : ℝ) / 2) *
            (ε ^ ((d : ℝ) / (2 * q)) * (ε / q) ^ (-(d : ℝ) / 2))
          = (ε ^ ((d : ℝ) / (2 * p)) * ε ^ ((d : ℝ) / (2 * q))) *
              ((ε / p) ^ (-(d : ℝ) / 2) * (ε / q) ^ (-(d : ℝ) / 2)) := by ring
        _ = ε ^ ((d : ℝ) / 2) * (ε ^ (-(d : ℝ)) * (p * q) ^ ((d : ℝ) / 2)) := by rw [h1, h2]
        _ = (ε ^ ((d : ℝ) / 2) * ε ^ (-(d : ℝ))) * (p * q) ^ ((d : ℝ) / 2) := by ring
        _ = ε ^ (-(d : ℝ) / 2) * (p * q) ^ ((d : ℝ) / 2) := by rw [h3]
        _ = (σ ^ d)⁻¹ := h4.symm
    have hpt (ξ : EuclideanSpace ℝ (Fin d)) :
        M ξ * (((ε ^ ((d : ℝ) / (2 * p)) : ℝ) : ℂ) *
            𝓕 (gaussWindowTerm (div_pos hε hp_pos) k) ξ) *
          conj (((ε ^ ((d : ℝ) / (2 * q)) : ℝ) : ℂ) *
            𝓕 (gaussWindowTerm (div_pos hε hq_pos) ℓ) ξ) =
        ((Real.exp (-Real.pi * ‖α - β‖ ^ 2 / ε) : ℝ) : ℂ) *
          (((σ ^ d : ℝ)⁻¹ : ℂ) *
            (((Real.exp (-Real.pi * ‖σ⁻¹ • (ξ - c)‖ ^ 2) : ℝ) : ℂ) * M ξ)) := by
      rw [fourier_gaussWindowTerm, fourier_gaussWindowTerm, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal]
      have hexp : Real.exp (-Real.pi / (ε / p) * ‖ξ - α‖ ^ 2) *
          Real.exp (-Real.pi / (ε / q) * ‖ξ - β‖ ^ 2) =
          Real.exp (-Real.pi * ‖α - β‖ ^ 2 / ε) *
            Real.exp (-Real.pi * ‖σ⁻¹ • (ξ - c)‖ ^ 2) := by
        have hsq_eq : p * ‖ξ - α‖ ^ 2 + q * ‖ξ - β‖ ^ 2 =
            (p * q) * ‖ξ - c‖ ^ 2 + ‖α - β‖ ^ 2 :=
          real_inner_complete_square hpq ξ α β
        have hnorm_sc : ‖σ⁻¹ • (ξ - c)‖ ^ 2 = (p * q / ε) * ‖ξ - c‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ_pos), mul_pow, inv_pow, hσ_sq,
            inv_div]
        have hcomb : -Real.pi / (ε / p) * ‖ξ - α‖ ^ 2 + -Real.pi / (ε / q) * ‖ξ - β‖ ^ 2 =
            -Real.pi * ‖α - β‖ ^ 2 / ε + -Real.pi * ‖σ⁻¹ • (ξ - c)‖ ^ 2 := by
          rw [hnorm_sc]
          calc -Real.pi / (ε / p) * ‖ξ - α‖ ^ 2 + -Real.pi / (ε / q) * ‖ξ - β‖ ^ 2
              = -(Real.pi / ε) * (p * ‖ξ - α‖ ^ 2 + q * ‖ξ - β‖ ^ 2) := by
                  field_simp [hε.ne']; ring
            _ = -(Real.pi / ε) * ((p * q) * ‖ξ - c‖ ^ 2 + ‖α - β‖ ^ 2) := by rw [hsq_eq]
            _ = -Real.pi * ‖α - β‖ ^ 2 / ε + -Real.pi * ((p * q / ε) * ‖ξ - c‖ ^ 2) := by
                  field_simp [hε.ne']; ring
        rw [← Real.exp_add, ← Real.exp_add, hcomb]
      have hreal :
          (ε ^ ((d : ℝ) / (2 * p)) * ((ε / p) ^ (-(d : ℝ) / 2) *
              Real.exp (-Real.pi / (ε / p) * ‖ξ - α‖ ^ 2))) *
            (ε ^ ((d : ℝ) / (2 * q)) * ((ε / q) ^ (-(d : ℝ) / 2) *
              Real.exp (-Real.pi / (ε / q) * ‖ξ - β‖ ^ 2))) =
          Real.exp (-Real.pi * ‖α - β‖ ^ 2 / ε) *
            ((σ ^ d)⁻¹ * Real.exp (-Real.pi * ‖σ⁻¹ • (ξ - c)‖ ^ 2)) := by
        calc _ = (ε ^ ((d : ℝ) / (2 * p)) * (ε / p) ^ (-(d : ℝ) / 2) *
                  (ε ^ ((d : ℝ) / (2 * q)) * (ε / q) ^ (-(d : ℝ) / 2))) *
                (Real.exp (-Real.pi / (ε / p) * ‖ξ - α‖ ^ 2) *
                  Real.exp (-Real.pi / (ε / q) * ‖ξ - β‖ ^ 2)) := by ring
          _ = (σ ^ d)⁻¹ * (Real.exp (-Real.pi * ‖α - β‖ ^ 2 / ε) *
                Real.exp (-Real.pi * ‖σ⁻¹ • (ξ - c)‖ ^ 2)) := by rw [hpref, hexp]
          _ = _ := by ring
      have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
      push_cast at hC ⊢
      linear_combination M ξ * hC
    simp_rw [hpt, integral_const_mul]
    congr 1
    have hshift :
        (∫ ξ : EuclideanSpace ℝ (Fin d),
            ((Real.exp (-Real.pi * ‖σ⁻¹ • (ξ - c)‖ ^ 2) : ℝ) : ℂ) * M ξ) =
          ∫ w : EuclideanSpace ℝ (Fin d),
            ((Real.exp (-Real.pi * ‖σ⁻¹ • w‖ ^ 2) : ℝ) : ℂ) * M (c + w) := by
      rw [← integral_add_left_eq_self _ c]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp
    have hcov := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((Real.exp (-Real.pi * ‖σ⁻¹ • w‖ ^ 2) : ℝ) : ℂ) * M (c + w)) σ (hR := hσ_pos.le)
    rw [finrank_euclideanSpace_fin, Complex.real_smul] at hcov
    have hlhs : (∫ η : EuclideanSpace ℝ (Fin d),
        ((Real.exp (-Real.pi * ‖σ⁻¹ • (σ • η)‖ ^ 2) : ℝ) : ℂ) * M (c + σ • η)) =
        ∫ η : EuclideanSpace ℝ (Fin d),
          ((Real.exp (-Real.pi * ‖η‖ ^ 2) : ℝ) : ℂ) * M (c + σ • η) := by
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
    rw [hlhs] at hcov
    rw [hshift, hcov, Complex.ofReal_inv, Complex.ofReal_pow]
  simp_rw [hrew]
  have hε0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun _ ↦ by simp [one_div]
  have hσ0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) / (p * q)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hcomp := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      (by simpa using hε0.div_const (p * q))
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hcomp
    simpa [Function.comp_def] using hcomp
  have hgauss_int : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-Real.pi * ‖η‖ ^ 2))
      volume := by
    have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 0).norm
    refine hg.congr (Eventually.of_forall fun η ↦ ?_)
    dsimp only
    have harg : (-↑Real.pi * (↑‖η‖ : ℂ) ^ 2 + 0 * ↑⟪(0 : EuclideanSpace ℝ (Fin d)), η⟫) =
        ((-Real.pi * ‖η‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp, Complex.ofReal_re]
  have hdct : Tendsto (fun n : ℕ ↦
      ∫ η : EuclideanSpace ℝ (Fin d),
        ((Real.exp (-Real.pi * ‖η‖ ^ 2) : ℝ) : ℂ) *
          M (c + (((1 / ((n : ℝ) + 1)) / (p * q)) ^ (1 / 2 : ℝ)) • η))
      atTop
      (𝓝 (∫ η : EuclideanSpace ℝ (Fin d),
        ((Real.exp (-Real.pi * ‖η‖ ^ 2) : ℝ) : ℂ) * M c)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun η : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-Real.pi * ‖η‖ ^ 2) * B)
      (fun n ↦ ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).mul
        (hM_cont.comp (continuous_const.add (continuous_const_smul _)))).aestronglyMeasurable)
      (hgauss_int.mul_const B)
      (fun n ↦ Eventually.of_forall fun η ↦ ?_)
      (Eventually.of_forall fun η ↦ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM_bd _) (Real.exp_pos _).le
    · have harg : Tendsto (fun n : ℕ ↦
          c + (((1 / ((n : ℝ) + 1)) / (p * q)) ^ (1 / 2 : ℝ)) • η) atTop (𝓝 c) := by
        simpa using tendsto_const_nhds.add (hσ0.smul_const η)
      exact tendsto_const_nhds.mul ((hM_cont.tendsto c).comp harg)
  have hlim_val : (∫ η : EuclideanSpace ℝ (Fin d),
      ((Real.exp (-Real.pi * ‖η‖ ^ 2) : ℝ) : ℂ) * M c) = M c := by
    rw [integral_mul_const, integral_complex_ofReal]
    have hg1 : ∫ η : EuclideanSpace ℝ (Fin d), Real.exp (-Real.pi * ‖η‖ ^ 2) = 1 := by
      simpa [finrank_euclideanSpace_fin, Real.pi_ne_zero] using
        GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) Real.pi_pos
    rw [hg1, Complex.ofReal_one, one_mul]
  rw [hlim_val] at hdct
  by_cases hkl : k = ℓ
  · subst hkl
    have hc_eq : c = α := by
      dsimp only [c, α, β]
      rw [← add_smul, ← hpq.mul_eq_add, inv_smul_smul₀ hpq_pos.ne']
    have hfn (n : ℕ) :
        ((Real.exp (-Real.pi * ‖α - β‖ ^ 2 / (1 / ((n : ℝ) + 1))) : ℝ) : ℂ) = 1 := by
      simp [α, β]
    simp only [hfn, one_mul, ↓reduceIte]
    simpa only [hc_eq] using hdct
  · simp only [hkl, ↓reduceIte]
    have hne : α ≠ β := by
      intro h; apply hkl; ext i
      exact Int.cast_injective (congrFun (congrArg WithLp.ofLp h) i)
    have hpos : 0 < Real.pi * ‖α - β‖ ^ 2 :=
      mul_pos Real.pi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
    have hexp0 : Tendsto (fun n : ℕ ↦
        ((Real.exp (-Real.pi * ‖α - β‖ ^ 2 / (1 / ((n : ℝ) + 1))) : ℝ) : ℂ))
        atTop (𝓝 (0 : ℂ)) := by
      have harg : Tendsto (fun n : ℕ ↦ -Real.pi * ‖α - β‖ ^ 2 / (1 / ((n : ℝ) + 1)))
          atTop atBot := by
        have heq : (fun n : ℕ ↦ -Real.pi * ‖α - β‖ ^ 2 / (1 / ((n : ℝ) + 1))) =
            fun n : ℕ ↦ (-(Real.pi * ‖α - β‖ ^ 2)) * ((n : ℝ) + 1) := by
          ext n; field_simp
        rw [heq]
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hpos)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp harg)
    simpa only [zero_mul] using hexp0.mul hdct

end GaussianWindow

end UnitAddTorus
