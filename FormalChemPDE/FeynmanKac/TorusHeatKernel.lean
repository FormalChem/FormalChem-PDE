module

public import FormalChemPDE.Periodic.PeriodicManyBody
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace FormalChemPDE.FeynmanKac

open FormalChemPDE.Periodic MeasureTheory Filter
open scoped ENNReal ComplexConjugate Topology ContDiff

local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "π" => Real.pi

abbrev lebesgueTorus1 : Measure 𝕋 := volume

/-! ## Fourier and Gaussian representations on the circle -/

def circleHeatWeight (t : ℝ) (m : ℤ) := Real.exp (-(t / 2) * (m : ℝ) ^ 2)

private theorem gaussian_anti {b : ℝ} (hb : 0 < b) :
    AntitoneOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Set.Ici 0) := by
  intro x hx y _ hxy
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2)
    (neg_nonpos.mpr hb.le))

private theorem summable_circleHeatWeight {t : ℝ} (ht : 0 < t) : Summable (circleHeatWeight t) := by
  have hp : 0 < t / 2 := by positivity
  have h := (gaussian_anti hp).summable_of_integrableOn_Ioi_zero
    (integrable_exp_neg_mul_sq hp).integrableOn (fun _ _ => (Real.exp_pos _).le)
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [circleHeatWeight, Int.cast_natCast, Int.cast_neg, neg_sq] using And.intro h h

private theorem norm_fourier (m : ℤ) (x : 𝕋) : ‖fourier m x‖ = 1 := Circle.norm_coe _

private theorem summable_spectral {t : ℝ} (ht : 0 < t) (x : 𝕋) :
    Summable fun m : ℤ => (circleHeatWeight t m : ℂ) * fourier m x := by
  apply (summable_circleHeatWeight ht).of_norm_bounded
  intro m
  rw [norm_mul, norm_fourier, mul_one, Complex.norm_real, Real.norm_eq_abs,
    circleHeatWeight, abs_of_pos (Real.exp_pos _)]

private theorem fourier_real (m : ℤ) (x : ℝ) :
    fourier m (x : 𝕋) = Complex.exp (((m : ℝ) * x : ℝ) * Complex.I) := by
  rw [fourier_coe_apply]
  push_cast
  congr 1
  field_simp [Real.pi_ne_zero]

/-- The density with respect to length, for generator Δ/2. -/
def torusHeatKernel1 (t : ℝ) (x : 𝕋) : ℝ :=
  (2 * π)⁻¹ * (∑' m : ℤ, (circleHeatWeight t m : ℂ) * fourier m x).re

theorem torusHeatKernel1_spectral {t : ℝ} (ht : 0 < t) (x : ℝ) :
    torusHeatKernel1 t (x : 𝕋) =
      (2 * π)⁻¹ * ∑' m : ℤ, Real.exp (-(t / 2) * (m : ℝ) ^ 2) * Real.cos (m * x) := by
  unfold torusHeatKernel1
  rw [Complex.re_tsum (summable_spectral ht _)]
  simp only [fourier_real, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, circleHeatWeight]

theorem torusHeatKernel1_continuous {t : ℝ} (ht : 0 < t) : Continuous (torusHeatKernel1 t) := by
  refine continuous_const.mul (Complex.continuous_re.comp
    (continuous_tsum (f := fun m (x : 𝕋) => (circleHeatWeight t m : ℂ) * fourier m x)
      (fun m => continuous_const.mul (fourier m).continuous) (summable_circleHeatWeight ht) ?_))
  intro m x
  rw [norm_mul, norm_fourier, mul_one, Complex.norm_real, Real.norm_eq_abs,
    circleHeatWeight, abs_of_pos (Real.exp_pos _)]

theorem torusHeatKernel1_even (t : ℝ) (x : 𝕋) :
    torusHeatKernel1 t (-x) = torusHeatKernel1 t x := by
  unfold torusHeatKernel1
  congr 2
  rw [← (Equiv.neg ℤ).tsum_eq (fun m => (circleHeatWeight t m : ℂ) * fourier m x)]
  simp [circleHeatWeight, fourier_apply]

/-- Smoothness in the periodic real coordinate. -/
theorem torusHeatKernel1_smooth {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x : ℝ => torusHeatKernel1 t x) := by
  let τ := Complex.I * ↑(t / (2 * π))
  have hτ : 0 < τ.im := by
    simpa only [τ, Complex.I_mul_im, Complex.ofReal_re] using (show 0 < t / (2 * π) by positivity)
  have hd : Differentiable ℂ (fun z => jacobiTheta₂ z τ) :=
    fun z => differentiableAt_jacobiTheta₂_fst z hτ
  have he : (fun x : ℝ => torusHeatKernel1 t x) =
      fun x : ℝ => (2 * π)⁻¹ * Complex.reCLM (jacobiTheta₂ (↑x / (2 * π)) τ) := by
    funext x
    unfold torusHeatKernel1 jacobiTheta₂
    congr 2
    apply tsum_congr
    intro m
    rw [fourier_real, circleHeatWeight, Complex.ofReal_exp, ← Complex.exp_add, jacobiTheta₂_term]
    congr 1
    dsimp [τ]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp
    ((hd.contDiff.restrict_scalars ℝ).comp (Complex.ofRealCLM.contDiff.div_const _)))

private theorem poisson {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∑' m : ℤ, (circleHeatWeight t m : ℂ) * fourier m (x : 𝕋)) =
      ↑((1 / (t / (2 * π)) ^ (1 / 2 : ℝ)) *
        ∑' n : ℤ, Real.exp (-((x + 2 * π * n) ^ 2) / (2 * t)) : ℝ) := by
  have ha : 0 < t / (2 * π) := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ↑(t / (2 * π)))
    (by rwa [Complex.ofReal_re]) (Complex.I * x / (2 * π))
  refine Eq.trans ?_ (h.trans ?_)
  · apply tsum_congr
    intro m
    rw [fourier_real, circleHeatWeight, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  · rw [Complex.ofReal_mul, Complex.ofReal_div (1 : ℝ), Complex.ofReal_cpow ha.le, Complex.ofReal_one,
      Complex.ofReal_div (1 : ℝ), Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_tsum]
    congr 1
    rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ =>
      (Real.exp (-((x + 2 * π * n) ^ 2) / (2 * t)) : ℂ))]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_exp, Equiv.neg_apply]
    congr 1
    push_cast
    rw [← mul_div_assoc, ← mul_assoc Complex.I, Complex.I_mul_I]
    field_simp [Real.pi_ne_zero, ht.ne']
    ring

theorem torusHeatKernel1_gaussian {t : ℝ} (ht : 0 < t) (x : ℝ) :
    torusHeatKernel1 t (x : 𝕋) = (2 * π * t) ^ (-(1/2 : ℝ)) *
      ∑' n : ℤ, Real.exp (-((x + 2 * π * n) ^ 2) / (2 * t)) := by
  rw [torusHeatKernel1, poisson ht, Complex.ofReal_re, ← mul_assoc,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_div ht.le, Real.sqrt_mul (show 0 ≤ 2 * π by positivity)]
  have h : 0 < 2 * π := by positivity
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt h.le]

theorem torusHeatKernel1_complex {t : ℝ} (ht : 0 < t) (x : 𝕋) :
    (torusHeatKernel1 t x : ℂ) = (↑(2 * π : ℝ) : ℂ)⁻¹ *
      ∑' m : ℤ, (circleHeatWeight t m : ℂ) * fourier m x := by
  obtain ⟨r, rfl⟩ := (AddCircle.equivIco (2 * π) 0).symm.surjective x
  change (torusHeatKernel1 t (r.val : 𝕋) : ℂ) = _ * ∑' m : ℤ,
    (circleHeatWeight t m : ℂ) * fourier m (r.val : 𝕋)
  rw [torusHeatKernel1, poisson ht, Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_inv]

private theorem summable_gaussian {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable fun n : ℤ => Real.exp (-((x + 2 * π * n) ^ 2) / (2 * t)) := by
  refine ((summable_circleHeatWeight (t := 2 * π ^ 2 / t) (by positivity)).mul_left
    (Real.exp (x ^ 2 / (2 * t)))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
  intro n
  rw [circleHeatWeight, ← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (x + π * n)]

theorem torusHeatKernel1_lower {t : ℝ} (ht : 0 < t) (x : 𝕋) :
    (2 * π * t) ^ (-(1/2 : ℝ)) * Real.exp (-(π ^ 2) / (2 * t)) ≤ torusHeatKernel1 t x := by
  let r := AddCircle.equivIco (2 * π) (-π) x
  have hr : r.val ^ 2 ≤ π ^ 2 := by
    have hh := r.property
    rw [Set.mem_Ico] at hh
    nlinarith [mul_nonneg (show 0 ≤ π + r.val by linarith) (show 0 ≤ π - r.val by linarith)]
  rw [← show (r.val : 𝕋) = x from AddCircle.coe_equivIco, torusHeatKernel1_gaussian ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ ((summable_gaussian ht r.val).le_tsum 0 (fun _ _ => (Real.exp_pos _).le))
  simp only [Int.cast_zero, mul_zero, add_zero, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg hr) (by positivity)

theorem torusHeatKernel1_pos {t : ℝ} (ht : 0 < t) (x : 𝕋) : 0 < torusHeatKernel1 t x :=
  lt_of_lt_of_le (by positivity) (torusHeatKernel1_lower ht x)

private theorem spectral_bound {t : ℝ} (ht : 0 < t) :
    (∑' m : ℤ, circleHeatWeight t m) ≤ 1 + Real.sqrt (π / (t / 2)) := by
  obtain ⟨hp, hn⟩ := summable_int_iff_summable_nat_and_neg.mp (summable_circleHeatWeight ht)
  rw [Summable.tsum_of_nat_of_neg hp hn]
  have h := (gaussian_anti (half_pos ht)).tsum_le_integral
    (integrable_exp_neg_mul_sq (half_pos ht)).integrableOn (fun _ _ => (Real.exp_pos _).le)
  rw [integral_gaussian_Ioi] at h
  simp only [circleHeatWeight, Int.cast_natCast, Int.cast_neg, neg_sq, Int.cast_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero] at *
  linarith

theorem torusHeatKernel1_upper {t : ℝ} (ht : 0 < t) (x : 𝕋) :
    torusHeatKernel1 t x ≤ (2 * π * t) ^ (-(1/2 : ℝ)) + π⁻¹ := by
  have hs := (Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm (summable_spectral ht x).norm)
  simp only [norm_mul, norm_fourier, mul_one, Complex.norm_real, Real.norm_eq_abs,
    circleHeatWeight, abs_of_pos (Real.exp_pos _)] at hs
  apply le_trans (mul_le_mul_of_nonneg_left (hs.trans (spectral_bound ht))
    (show 0 ≤ (2 * π)⁻¹ by positivity))
  have he : Real.sqrt (π / (t / 2)) = 2 * π / Real.sqrt (2 * π * t) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [he, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  field_simp
  linarith [Real.sqrt_nonneg (2 * π * t)]

private theorem integrate_series {t : ℝ} (ht : 0 < t) (u : ℤ → 𝕋 → ℂ)
    (hu : ∀ m, Continuous (u m)) (g : 𝕋 → ℝ) (hg : ∀ m y, ‖u m y‖ = g y) :
    (∫ y, ∑' m, (circleHeatWeight t m : ℂ) * u m y ∂lebesgueTorus1) =
      ∑' m, (circleHeatWeight t m : ℂ) * ∫ y, u m y ∂lebesgueTorus1 := by
  simp_rw [← integral_const_mul]
  refine (hasSum_integral_of_summable_integral_norm
    (F := fun m y => (circleHeatWeight t m : ℂ) * u m y)
    (fun m => (continuous_const.mul (hu m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_).tsum_eq.symm
  simp only [norm_mul, hg, Complex.norm_real, Real.norm_eq_abs, circleHeatWeight,
    abs_of_pos (Real.exp_pos _), integral_const_mul]
  exact (summable_circleHeatWeight ht).mul_right _

theorem torusHeatKernel1_fourier {t : ℝ} (ht : 0 < t) (k : ℤ) :
    (∫ x, conj (fourier k x) * (torusHeatKernel1 t x : ℂ) ∂lebesgueTorus1) =
      ↑(circleHeatWeight t k) := by
  let u (m : ℤ) (x : 𝕋) := conj (fourier k x) * fourier m x
  have h (m : ℤ) : (∫ x, u m x ∂lebesgueTorus1) =
      ↑(2 * π : ℝ) * (if m = k then (1 : ℂ) else 0) := by
    rw [lebesgueTorus1, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    have hh := congrFun (fourierCoeff_fourier (T := 2 * π) m) k
    simp only [fourierCoeff, fourier_neg, smul_eq_mul, Pi.single_apply, eq_comm (a := k)] at hh
    exact congrArg ((↑(2 * π : ℝ) : ℂ) * ·) hh
  have he (x : 𝕋) : conj (fourier k x) * (torusHeatKernel1 t x : ℂ) =
      (↑(2 * π : ℝ) : ℂ)⁻¹ * ∑' m, (circleHeatWeight t m : ℂ) * u m x := by
    rw [torusHeatKernel1_complex ht, mul_left_comm, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun m => mul_left_comm _ _ _
  simp_rw [he, integral_const_mul, integrate_series ht u (by intro m; unfold u; fun_prop)
    (fun _ => 1) (by intro m x; simp only [u, norm_mul, RCLike.norm_conj, norm_fourier, one_mul]), h]
  rw [tsum_eq_single k]
  · rw [ite_eq_left rfl, mul_one]
    field_simp [Real.pi_ne_zero]
  · intro m hm
    rw [ite_eq_right hm, mul_zero, mul_zero]

theorem torusHeatKernel1_mass {t : ℝ} (ht : 0 < t) :
    (∫ x, torusHeatKernel1 t x ∂lebesgueTorus1) = 1 := by
  simpa [fourier_zero, -fourier_apply, integral_complex_ofReal, circleHeatWeight] using
    torusHeatKernel1_fourier ht 0

private theorem fourier_sub (m : ℤ) (x y : 𝕋) :
    fourier m (x - y) = fourier m x * conj (fourier m y) := by
  rw [← fourier_neg, fourier_apply, fourier_apply, fourier_apply, sub_eq_add_neg,
    smul_add, smul_neg, neg_smul, AddCircle.toCircle_add, Circle.coe_mul]

theorem torusHeatKernel1_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : 𝕋) :
    (∫ y, torusHeatKernel1 s (x - y) * torusHeatKernel1 t y ∂lebesgueTorus1) =
      torusHeatKernel1 (s+t) x := by
  let u (m : ℤ) (y : 𝕋) := fourier m (x-y) * (torusHeatKernel1 t y : ℂ)
  have hu (m : ℤ) : Continuous (u m) :=
    ((fourier m).continuous.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_ofReal.comp (torusHeatKernel1_continuous ht))
  have hn (m : ℤ) (y : 𝕋) : ‖u m y‖ = torusHeatKernel1 t y := by
    unfold u
    rw [norm_mul, norm_fourier, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (torusHeatKernel1_pos ht y)]
  have hi (m : ℤ) : (∫ y, u m y ∂lebesgueTorus1) = fourier m x * ↑(circleHeatWeight t m) := by
    simp only [u, fourier_sub, mul_assoc, integral_const_mul, torusHeatKernel1_fourier ht]
  have he (y : 𝕋) : (↑(torusHeatKernel1 s (x-y) * torusHeatKernel1 t y) : ℂ) =
      (↑(2 * π : ℝ) : ℂ)⁻¹ * ∑' m, (circleHeatWeight s m : ℂ) * u m y := by
    rw [Complex.ofReal_mul, torusHeatKernel1_complex hs, mul_assoc, ← tsum_mul_right]
    congr 1
    exact tsum_congr fun m => mul_assoc _ _ _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, torusHeatKernel1_complex (add_pos hs ht)]
  simp_rw [he, integral_const_mul, integrate_series hs u hu _ hn, hi]
  congr 1
  apply tsum_congr
  intro m
  rw [circleHeatWeight, circleHeatWeight, circleHeatWeight,
    show -((s+t)/2) * (m:ℝ)^2 = -(s/2) * (m:ℝ)^2 + -(t/2) * (m:ℝ)^2 by ring,
    Real.exp_add, Complex.ofReal_mul]
  ring

/-! ## Product kernels for the physical Lebesgue measures -/

def torusHeatKernel3 (t : ℝ) (x : Torus3) : ℝ :=
  ∏ j : Fin 3, torusHeatKernel1 t (x j)

def torusHeatKernel6 (t : ℝ) (X : Torus3N 2) : ℝ :=
  torusHeatKernel3 t (X 0) * torusHeatKernel3 t (X 1)

theorem torusHeatKernel3_continuous {t : ℝ} (ht : 0 < t) : Continuous (torusHeatKernel3 t) :=
  continuous_finsetProd _ fun j _ => (torusHeatKernel1_continuous ht).comp (continuous_apply j)

theorem torusHeatKernel6_continuous {t : ℝ} (ht : 0 < t) : Continuous (torusHeatKernel6 t) :=
  ((torusHeatKernel3_continuous ht).comp (continuous_apply 0)).mul
    ((torusHeatKernel3_continuous ht).comp (continuous_apply 1))

theorem torusHeatKernel3_measurable {t : ℝ} (ht : 0 < t) : Measurable (torusHeatKernel3 t) :=
  (torusHeatKernel3_continuous ht).measurable

theorem torusHeatKernel6_measurable {t : ℝ} (ht : 0 < t) : Measurable (torusHeatKernel6 t) :=
  (torusHeatKernel6_continuous ht).measurable

theorem torusHeatKernel3_even (t : ℝ) (x : Torus3) :
    torusHeatKernel3 t (-x) = torusHeatKernel3 t x := by
  simp only [torusHeatKernel3, Pi.neg_apply, torusHeatKernel1_even]

theorem torusHeatKernel6_even (t : ℝ) (X : Torus3N 2) :
    torusHeatKernel6 t (-X) = torusHeatKernel6 t X := by
  simp only [torusHeatKernel6, Pi.neg_apply, torusHeatKernel3_even]

theorem torusHeatKernel3_pos {t : ℝ} (ht : 0 < t) (x : Torus3) : 0 < torusHeatKernel3 t x :=
  Finset.prod_pos fun _ _ => torusHeatKernel1_pos ht _

theorem torusHeatKernel6_pos {t : ℝ} (ht : 0 < t) (X : Torus3N 2) : 0 < torusHeatKernel6 t X :=
  mul_pos (torusHeatKernel3_pos ht _) (torusHeatKernel3_pos ht _)

private theorem physical3 :
    lebesgueTorus3 = Measure.pi (fun _ : Fin 3 => lebesgueTorus1) :=
  volume_eq_lebesgueTorus3CZ.symm.trans volume_pi

private theorem integral_two {𝕜 : Type} [RCLike 𝕜] (F : Torus3 → Torus3 → 𝕜) :
    (∫ Y : Torus3N 2, F (Y 0) (Y 1) ∂lebesgueTorus3N 2) =
      ∫ p, F p.1 p.2 ∂lebesgueTorus3.prod lebesgueTorus3 :=
  (measurePreserving_finTwoArrow lebesgueTorus3).integral_comp'
    (fun p => F p.1 p.2)

private theorem integral_two_mul {𝕜 : Type} [RCLike 𝕜] (f g : Torus3 → 𝕜) :
    (∫ Y : Torus3N 2, f (Y 0) * g (Y 1) ∂lebesgueTorus3N 2) =
      (∫ y, f y ∂lebesgueTorus3) * ∫ y, g y ∂lebesgueTorus3 :=
  (integral_two (fun a b => f a * g b)).trans (integral_prod_mul f g)

theorem torusHeatKernel3_mass {t : ℝ} (ht : 0 < t) :
    (∫ x, torusHeatKernel3 t x ∂lebesgueTorus3) = 1 := by
  rw [physical3]
  unfold torusHeatKernel3
  rw [integral_fintype_prod_eq_prod (fun _ : Fin 3 => torusHeatKernel1 t)]
  simp [torusHeatKernel1_mass ht]

theorem torusHeatKernel6_mass {t : ℝ} (ht : 0 < t) :
    (∫ X, torusHeatKernel6 t X ∂lebesgueTorus3N 2) = 1 := by
  unfold torusHeatKernel6
  rw [integral_two_mul (torusHeatKernel3 t) (torusHeatKernel3 t), torusHeatKernel3_mass ht, one_mul]

theorem torusHeatKernel3_fourier {t : ℝ} (ht : 0 < t) (k : Fin 3 → ℤ) :
    (∫ x, conj (char3 k x) * (torusHeatKernel3 t x : ℂ) ∂lebesgueTorus3) =
      ↑(Real.exp (-(t / 2) * freqSq k)) := by
  simp only [physical3, char3, torusHeatKernel3, Complex.ofReal_prod, map_prod,
    ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (fun j (y : 𝕋) => conj (fourier (k j) y) * (torusHeatKernel1 t y : ℂ))]
  simp only [torusHeatKernel1_fourier ht, circleHeatWeight, freqSq, Finset.mul_sum,
    Real.exp_sum, Complex.ofReal_prod]

theorem torusHeatKernel6_fourier {t : ℝ} (ht : 0 < t) (k : TorusMode 2) :
    (∫ X, conj (characterN k X) * (torusHeatKernel6 t X : ℂ) ∂lebesgueTorus3N 2) =
      ↑(Real.exp (-(t / 2) * torusFreqSq k)) := by
  simp only [characterN, Fin.prod_univ_two, torusHeatKernel6, map_mul, Complex.ofReal_mul]
  simp_rw [mul_mul_mul_comm (conj _) (conj _) (↑(torusHeatKernel3 t _) : ℂ)]
  rw [integral_two_mul (fun x => conj (char3 (k 0) x) * (torusHeatKernel3 t x : ℂ))
    (fun x => conj (char3 (k 1) x) * (torusHeatKernel3 t x : ℂ))]
  simp only [torusHeatKernel3_fourier ht, torusFreqSq, Fin.sum_univ_two, mul_add, Real.exp_add,
    Complex.ofReal_mul]

theorem torusHeatKernel3_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Torus3) :
    (∫ y, torusHeatKernel3 s (x-y) * torusHeatKernel3 t y ∂lebesgueTorus3) =
      torusHeatKernel3 (s+t) x := by
  simp only [torusHeatKernel3, physical3, Pi.sub_apply, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (fun j y => torusHeatKernel1 s (x j - y) * torusHeatKernel1 t y)]
  simp only [torusHeatKernel1_conv hs ht]

theorem torusHeatKernel6_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X : Torus3N 2) :
    (∫ Y, torusHeatKernel6 s (X-Y) * torusHeatKernel6 t Y ∂lebesgueTorus3N 2) =
      torusHeatKernel6 (s+t) X := by
  simp only [torusHeatKernel6, Pi.sub_apply]
  simp_rw [mul_mul_mul_comm (torusHeatKernel3 s _) (torusHeatKernel3 s _) (torusHeatKernel3 t _)]
  rw [integral_two_mul (fun x => torusHeatKernel3 s (X 0-x) * torusHeatKernel3 t x)
    (fun x => torusHeatKernel3 s (X 1-x) * torusHeatKernel3 t x)]
  simp only [torusHeatKernel3_conv hs ht]

/-! ## Uniform and integral bounds -/

private theorem cube_half {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1/2 : ℝ))) ^ 3 = x ^ (-(3/2 : ℝ)) := by
  rw [← Real.rpow_mul_natCast hx.le]
  norm_num

private theorem cube_upper {t : ℝ} (ht : 0 < t) :
    ((2 * π * t) ^ (-(1/2 : ℝ)) + π⁻¹) ^ 3 ≤
      4 * (2 * π) ^ (-(3/2 : ℝ)) * (1 + t ^ (-(3/2 : ℝ))) := by
  have hπ : π⁻¹ ≤ (2 * π) ^ (-(1/2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (by positivity)
      (Real.sqrt_le_iff.mpr ⟨Real.pi_pos.le, by nlinarith [Real.two_le_pi]⟩)
  have hc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a+b)^3 ≤ 4 * (a^3+b^3) := by
    nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
  apply le_trans (pow_le_pow_left₀ (by positivity) (add_le_add_right hπ _) 3)
  apply le_trans (hc _ _ (by positivity) (by positivity))
  rw [cube_half (by positivity), cube_half (by positivity),
    Real.mul_rpow (by positivity) ht.le]
  exact le_of_eq (by ring)

theorem torusHeatKernel3_bounds {t : ℝ} (ht : 0 < t) (x : Torus3) :
    (2 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(3 * Real.pi ^ 2) / (2 * t)) ≤ torusHeatKernel3 t x ∧
    torusHeatKernel3 t x ≤ 4 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (1 + t ^ (-(3 / 2 : ℝ))) := by
  constructor
  · refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun j _ => torusHeatKernel1_lower ht (x j)))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
      cube_half (by positivity), ← Real.exp_nat_mul]
    exact le_of_eq (by push_cast; ring_nf)
  · refine le_trans (Finset.prod_le_prod₀ (fun j _ => (torusHeatKernel1_pos ht (x j)).le)
      (fun j _ => torusHeatKernel1_upper ht (x j))) ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact cube_upper ht

theorem torusHeatKernel6_bounds {t : ℝ} (ht : 0 < t) (X : Torus3N 2) :
    ((2 * π * t) ^ (-(3/2 : ℝ)) * Real.exp (-(3 * π ^ 2) / (2 * t))) ^ 2 ≤ torusHeatKernel6 t X ∧
    torusHeatKernel6 t X ≤ (4 * (2 * π) ^ (-(3/2 : ℝ)) * (1 + t ^ (-(3/2 : ℝ)))) ^ 2 := by
  rw [sq (_ * Real.exp _), sq (4 * _ * _), torusHeatKernel6]
  exact ⟨mul_le_mul (torusHeatKernel3_bounds ht _).1 (torusHeatKernel3_bounds ht _).1
    (by positivity) (torusHeatKernel3_pos ht _).le,
    mul_le_mul (torusHeatKernel3_bounds ht _).2 (torusHeatKernel3_bounds ht _).2
      (torusHeatKernel3_pos ht _).le (by positivity)⟩

theorem torusHeatKernel3_eLpNorm_le {t q p : ℝ} (ht : 0 < t) (h : q.HolderConjugate p) :
    eLpNorm (torusHeatKernel3 t) (ENNReal.ofReal p) lebesgueTorus3 ≤
      ENNReal.ofReal ((4 * (2 * π) ^ (-(3/2 : ℝ))) ^ (1/q) * (1 + t ^ (-(3 / (2*q))))) := by
  let B := 4 * (2 * π) ^ (-(3/2 : ℝ)) * (1 + t ^ (-(3/2 : ℝ)))
  have hB : 0 < B := by unfold B; positivity
  have hp : 0 < p := h.symm.pos
  have hq : 0 < q := h.pos
  have hc := torusHeatKernel3_continuous ht
  have hm : MemLp (torusHeatKernel3 t) (ENNReal.ofReal p) lebesgueTorus3 :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hm.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have hi : (∫ x, ‖torusHeatKernel3 t x‖ ^ p ∂lebesgueTorus3) ≤ B ^ (p-1) := by
    have hb : Integrable (torusHeatKernel3 t) lebesgueTorus3 :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ x, B ^ (p-1) * torusHeatKernel3 t x ∂lebesgueTorus3 := by
        refine integral_mono ((hc.norm.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (hb.const_mul _) (fun x => ?_)
        have hx := torusHeatKernel3_pos ht x
        rw [Real.norm_eq_abs, abs_of_pos hx,
          show torusHeatKernel3 t x ^ p = torusHeatKernel3 t x ^ (p-1) * torusHeatKernel3 t x by
            rw [← Real.rpow_add_one hx.ne', sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le
          (torusHeatKernel3_bounds ht x).2 h.symm.sub_one_pos.le) hx.le
      _ = _ := by rw [integral_const_mul, torusHeatKernel3_mass ht, mul_one]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hi (by positivity)).trans ?_
  rw [← Real.rpow_mul hB.le, show (p-1)*p⁻¹ = 1/q by
    rw [sub_mul, mul_inv_cancel₀ hp.ne', one_mul, h.symm.one_sub_inv, one_div]]
  unfold B
  rw [Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by positivity)
    (one_div_le_one_div_of_le zero_lt_one h.lt.le |>.trans_eq (one_div_one))).trans ?_
  rw [Real.one_rpow, ← Real.rpow_mul ht.le]
  exact le_of_eq (by ring_nf)

/-! ## Marginal densities -/

private theorem shifted_mass {t : ℝ} (ht : 0 < t) (x : Torus3) :
    (∫ y, torusHeatKernel3 t (x-y) ∂lebesgueTorus3) = 1 := by
  rw [← show volume = lebesgueTorus3 from volume_eq_lebesgueTorus3CZ,
    integral_sub_left_eq_self, show volume = lebesgueTorus3 from volume_eq_lebesgueTorus3CZ,
    torusHeatKernel3_mass ht]

theorem torusHeatKernel6_fst_marginal {t : ℝ} (ht : 0 < t)
    {f : Torus3 → ℝ} (_hf : Integrable f lebesgueTorus3) (X : Torus3N 2) :
    ∫ Y : Torus3N 2, torusHeatKernel6 t (X - Y) * f (Y 0) ∂lebesgueTorus3N 2 =
      ∫ z : Torus3, torusHeatKernel3 t (X 0 - z) * f z ∂lebesgueTorus3 := by
  simp only [torusHeatKernel6, Pi.sub_apply, mul_right_comm _ (torusHeatKernel3 t (X 1 - _))]
  rw [integral_two_mul (fun z => torusHeatKernel3 t (X 0 - z) * f z)
    (fun z => torusHeatKernel3 t (X 1 - z)), shifted_mass ht, mul_one]

theorem torusHeatKernel6_snd_marginal {t : ℝ} (ht : 0 < t)
    {f : Torus3 → ℝ} (_hf : Integrable f lebesgueTorus3) (X : Torus3N 2) :
    ∫ Y : Torus3N 2, torusHeatKernel6 t (X - Y) * f (Y 1) ∂lebesgueTorus3N 2 =
      ∫ z : Torus3, torusHeatKernel3 t (X 1 - z) * f z ∂lebesgueTorus3 := by
  simp only [torusHeatKernel6, Pi.sub_apply, mul_assoc]
  rw [integral_two_mul (fun z => torusHeatKernel3 t (X 0 - z))
    (fun z => torusHeatKernel3 t (X 1 - z) * f z), shifted_mass ht, one_mul]

private theorem integrable_continuous_mul {A 𝕜 : Type} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] [RCLike 𝕜] {μ : Measure A}
    {g f : A → 𝕜} (hg : Continuous g) (hf : Integrable f μ) :
    Integrable (fun a => g a * f a) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall fun a => hC a (Set.mem_univ _))

theorem torusHeatKernel6_pair_marginal {t : ℝ} (ht : 0 < t)
    {f : Torus3 → ℝ} (hf : Integrable f lebesgueTorus3) (X : Torus3N 2) :
    ∫ Y : Torus3N 2, torusHeatKernel6 t (X - Y) * f (Y 0 - Y 1) ∂lebesgueTorus3N 2 =
      ∫ z : Torus3, torusHeatKernel3 (2 * t) ((X 0 - X 1) - z) * f z ∂lebesgueTorus3 := by
  let μ := lebesgueTorus3
  have : μ.IsAddRightInvariant := by
    rw [show μ = volume from volume_eq_lebesgueTorus3CZ.symm]
    infer_instance
  let G (p : Torus3 × Torus3) :=
    torusHeatKernel3 t (X 0 - (p.1 + p.2)) * torusHeatKernel3 t (X 1 - p.2) * f p.1
  have hG : Integrable G (μ.prod μ) := by
    refine integrable_continuous_mul ?_ (hf.comp_fst μ)
    exact ((torusHeatKernel3_continuous ht).comp
      (continuous_const.sub (continuous_fst.add continuous_snd))).mul
      ((torusHeatKernel3_continuous ht).comp (continuous_const.sub continuous_snd))
  have hsh := measurePreserving_sub_prod μ μ
  have he : (∫ p, G (p.1-p.2, p.2) ∂μ.prod μ) = ∫ p, G p ∂μ.prod μ := by
    exact (integral_map hsh.measurable.aemeasurable
      (hsh.map_eq.symm ▸ hG.aestronglyMeasurable)).symm.trans (by rw [hsh.map_eq])
  refine (integral_two (fun a b =>
    torusHeatKernel3 t (X 0-a) * torusHeatKernel3 t (X 1-b) * f (a-b))).trans ?_
  simp only [G, sub_add_cancel] at he
  refine he.trans ((integral_prod G hG).trans ?_)
  apply integral_congr_ae
  filter_upwards with z
  dsimp [G]
  rw [integral_mul_const, two_mul t, ← torusHeatKernel3_conv ht ht]
  congr 1
  let g (y : Torus3) := torusHeatKernel3 t (((X 0-X 1)-z)-y) * torusHeatKernel3 t y
  refine Eq.trans ?_ (integral_sub_right_eq_self (μ := μ) g (X 1))
  apply integral_congr_ae
  filter_upwards with y
  unfold g
  rw [show X 1 - y = -(y-X 1) by abel, torusHeatKernel3_even,
    show X 0 - (z+y) = X 0-X 1-z-(y-X 1) by abel]

/-! ## Free heat evolution in scalar Fourier coordinates -/

private theorem multiplier_le (t : ℝ) (k : TorusMode 2) :
    ‖(Real.exp (-(max t 0 / 2) * torusFreqSq k) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (torusFreqSq_nonneg k)

/-- The multiplier is extended constantly to negative time. -/
def heatMultiplier (t : ℝ) : lp (fun _ : TorusMode 2 => ℂ) ⊤ :=
  ⟨fun k => ↑(Real.exp (-(max t 0 / 2) * torusFreqSq k)), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact multiplier_le t k⟩⟩

def freeHeatSemigroup (t : ℝ) : L2ScalarTorus2 →L[ℂ] L2ScalarTorus2 :=
  scalarFourierTorus2.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) (heatMultiplier t)).comp
      scalarFourierTorus2.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem heat_coeff (t : ℝ) (f : L2ScalarTorus2) (k : TorusMode 2) :
    scalarFourierTorus2 (freeHeatSemigroup t f) k =
      heatMultiplier t k * scalarFourierTorus2 f k := by
  change scalarFourierTorus2 (scalarFourierTorus2.symm
    (lp.diagonalCLM (heatMultiplier t) (scalarFourierTorus2 f))) k = _
  rw [scalarFourierTorus2.apply_symm_apply, lp.diagonalCLM_apply]

theorem freeHeatSemigroup_fourier {t : ℝ} (ht : 0 ≤ t) (f : L2ScalarTorus2) (k : TorusMode 2) :
    scalarFourierTorus2 (freeHeatSemigroup t f) k =
      ↑(Real.exp (-(t / 2) * torusFreqSq k)) * scalarFourierTorus2 f k := by
  rw [heat_coeff]
  simp only [heatMultiplier, max_eq_left ht]

theorem freeHeatSemigroup_zero : freeHeatSemigroup 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply scalarFourierTorus2.injective
  apply Subtype.ext
  funext k
  simp [freeHeatSemigroup_fourier le_rfl]

theorem freeHeatSemigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    freeHeatSemigroup (s+t) = (freeHeatSemigroup s).comp (freeHeatSemigroup t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply scalarFourierTorus2.injective
  apply Subtype.ext
  funext k
  simp only [ContinuousLinearMap.comp_apply, freeHeatSemigroup_fourier (add_nonneg hs ht),
    freeHeatSemigroup_fourier hs, freeHeatSemigroup_fourier ht,
    show -((s+t)/2) * torusFreqSq k =
      -(s/2) * torusFreqSq k + -(t/2) * torusFreqSq k by ring,
    Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem freeHeatSemigroup_contraction (t : ℝ) : ‖freeHeatSemigroup t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖scalarFourierTorus2.symm
    (lp.diagonalCLM (heatMultiplier t) (scalarFourierTorus2 f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine ((lp.diagonalCLM (heatMultiplier t)).le_opNorm _).trans ?_
  rw [lp.norm_diagonalCLM, LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (lp.norm_le_of_forall_le zero_le_one
    (multiplier_le t)) (norm_nonneg _)

theorem freeHeatSemigroup_selfAdjoint (t : ℝ) : IsSelfAdjoint (freeHeatSemigroup t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  rw [← scalarFourierTorus2.inner_map_map, ← scalarFourierTorus2.inner_map_map f,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  simp only [ContinuousLinearMap.coe_coe, heat_coeff, RCLike.inner_apply, map_mul,
    heatMultiplier, Complex.conj_ofReal]
  ring

theorem freeHeatSemigroup_strongContinuous (f : L2ScalarTorus2) :
    Continuous fun t : ℝ => freeHeatSemigroup t f := by
  let c := scalarFourierTorus2 f
  have hle (u : ℝ) (k : TorusMode 2) : ‖heatMultiplier u k * c k‖ ≤ ‖c k‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (multiplier_le u k)
  rw [continuous_iff_continuousAt]
  intro s
  let F (k : TorusMode 2) (t : ℝ) := ‖heatMultiplier t k * c k - heatMultiplier s k * c k‖ ^ 2
  have hF : Continuous fun t => ∑' k, F k t := by
    refine continuous_tsum (f := F) (fun k => ?_)
      (((mem_l2_iff_sq _).mp c.property).mul_left 4) ?_
    · unfold F heatMultiplier
      fun_prop
    · intro k t
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F k t from sq_nonneg _)]
      apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hle t k) (hle s k))) 2).trans
      exact le_of_eq (by ring)
  have he (t : ℝ) : Real.sqrt (∑' k, F k t) = ‖freeHeatSemigroup t f - freeHeatSemigroup s f‖ := by
    rw [← scalarFourierTorus2.norm_map, map_sub, ← Real.sqrt_sq (norm_nonneg _), ← sum_sq_l2]
    simp only [F, c, lp.coeFn_sub, Pi.sub_apply, heat_coeff]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.comp hF).tendsto s
  simpa only [Function.comp_def, he, sub_self, norm_zero] using h

/-- The weighted Fourier representation of the evolution on H². -/
def freeHeatSemigroupH2 (t : ℝ) : H2ScalarTorus2 →L[ℂ] H2ScalarTorus2 :=
  lp.diagonalCLM (heatMultiplier t)

theorem freeHeatSemigroup_H2 (t : ℝ) (u : H2ScalarTorus2) :
    freeHeatSemigroup t (H2ScalarTorus2.toL2 u) =
      H2ScalarTorus2.toL2 (freeHeatSemigroupH2 t u) := by
  apply scalarFourierTorus2.injective
  apply Subtype.ext
  funext k
  simp only [heat_coeff, H2ScalarTorus2.toL2_fourier, freeHeatSemigroupH2, lp.diagonalCLM_apply]
  ring

/-! ## Identification of the Fourier evolution with convolution -/

theorem scalarFourierTorus2_integral (f : L2ScalarTorus2) (k : TorusMode 2) :
    (torusVol : ℂ) * scalarFourierTorus2 f k =
      ∫ X, conj (characterN k X) * f X ∂lebesgueTorus3N 2 := by
  have hν : lebesgueTorus3N 2 =
      (haarTorus3N 2).withDensity (fun _ => ENNReal.ofReal (torusVol ^ 2)) := by
    rw [lebesgueTorus3N_eq_smul_haarTorus3N, withDensity_const, ENNReal.ofReal_pow torusVol_pos.le]
  let e := physicalHaarTransport (H := ℂ) (haarTorus3N 2) (torusVol^2)
    (pow_pos torusVol_pos 2) (lebesgueTorus3N 2) hν
  let B : HilbertBasis (TorusMode 2) ℂ (Lp ℂ 2 (haarTorus3N 2)) :=
    TauCeti.piHilbertBasis (fun _ : Fin 2 => char3HilbertBasis)
  have he : ⇑(e f) =ᵐ[haarTorus3N 2] fun X => Real.sqrt (torusVol ^ 2) • f X :=
    physicalHaarTransport_ae _ _ _ _ hν f
  have hb : ⇑(B k) =ᵐ[haarTorus3N 2] characterN k := basisCharacterN_ae k
  change (torusVol : ℂ) * B.repr (e f) k = _
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, ← integral_const_mul]
  have hscale (g : Torus3N 2 → ℂ) : (∫ X, g X ∂lebesgueTorus3N 2) =
      ∫ X, ((torusVol ^ 2 : ℝ) : ℂ) * g X ∂haarTorus3N 2 := by
    rw [lebesgueTorus3N_eq_smul_haarTorus3N, integral_smul_measure, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal torusVol_pos.le, Complex.real_smul, integral_const_mul]
  rw [hscale]
  apply integral_congr_ae
  filter_upwards [he, hb] with X hX hB
  rw [RCLike.inner_apply, hX, hB, Real.sqrt_sq torusVol_pos.le, Complex.real_smul,
    Complex.ofReal_pow torusVol 2]
  ring

private theorem character_add (k : TorusMode 2) (X Y : Torus3N 2) :
    characterN k (X + Y) = characterN k X * characterN k Y := by
  simp only [characterN, char3, Pi.add_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul, Finset.prod_mul_distrib]

private theorem shifted_fourier {t : ℝ} (ht : 0 < t) (k : TorusMode 2) (Y : Torus3N 2) :
    (∫ X, conj (characterN k X) * (torusHeatKernel6 t (X - Y) : ℂ) ∂lebesgueTorus3N 2) =
      ↑(Real.exp (-(t / 2) * torusFreqSq k)) * conj (characterN k Y) := by
  have : (lebesgueTorus3N 2).IsAddRightInvariant := by
    have : lebesgueTorus3.IsAddRightInvariant := by
      rw [← show volume = lebesgueTorus3 from volume_eq_lebesgueTorus3CZ]
      infer_instance
    unfold lebesgueTorus3N
    infer_instance
  rw [← integral_add_right_eq_self (fun X =>
    conj (characterN k X) * (torusHeatKernel6 t (X - Y) : ℂ)) Y]
  simp only [add_sub_cancel_right, character_add, map_mul, mul_right_comm _ (conj (characterN k Y)),
    integral_mul_const, torusHeatKernel6_fourier ht]

theorem torusHeatKernel6_conv_continuous {t : ℝ} (ht : 0 < t) (f : L2ScalarTorus2) :
    Continuous fun X => ∫ Y, (torusHeatKernel6 t (X-Y) : ℂ) * f Y ∂lebesgueTorus3N 2 := by
  have hc := Complex.continuous_ofReal.comp (torusHeatKernel6_continuous ht)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine continuous_of_dominated (fun X =>
    ((hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (Lp.memLp f).aestronglyMeasurable)) ?_
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul C) ?_
  · intro X
    filter_upwards with Y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (X-Y) (Set.mem_univ _)) (norm_nonneg _)
  · exact Eventually.of_forall fun Y =>
      (hc.comp (continuous_id.sub continuous_const)).mul continuous_const

private theorem convolution_fourier {t : ℝ} (ht : 0 < t) (f : L2ScalarTorus2)
    (k : TorusMode 2) :
    (∫ X, conj (characterN k X) *
      (∫ Y, (torusHeatKernel6 t (X-Y) : ℂ) * f Y ∂lebesgueTorus3N 2) ∂lebesgueTorus3N 2) =
      ↑(Real.exp (-(t / 2) * torusFreqSq k)) *
        ∫ Y, conj (characterN k Y) * f Y ∂lebesgueTorus3N 2 := by
  let μ := lebesgueTorus3N 2
  let F (X Y : Torus3N 2) := conj (characterN k X) * (torusHeatKernel6 t (X-Y) : ℂ) * f Y
  have : OpensMeasurableSpace (Torus3N 2 × Torus3N 2) := Prod.opensMeasurableSpace
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine integrable_continuous_mul ?_ (((Lp.memLp f).integrable (by norm_num)).comp_snd μ)
    exact ((continuous_characterN k).comp continuous_fst).star.mul
      (Complex.continuous_ofReal.comp ((torusHeatKernel6_continuous ht).comp
        (continuous_fst.sub continuous_snd)))
  have hswap := integral_integral_swap hF
  unfold F at hswap
  simp only [μ, integral_mul_const, shifted_fourier ht] at hswap
  simp only [mul_assoc, integral_const_mul] at hswap
  exact hswap

theorem freeHeatSemigroup_eq_conv {t : ℝ} (ht : 0 < t) (f : L2ScalarTorus2) :
    ∀ᵐ X ∂lebesgueTorus3N 2,
      (freeHeatSemigroup t f : Torus3N 2 → ℂ) X =
        ∫ Y : Torus3N 2, (torusHeatKernel6 t (X - Y) : ℂ) * (f : Torus3N 2 → ℂ) Y ∂lebesgueTorus3N 2 := by
  let g (X : Torus3N 2) := ∫ Y, (torusHeatKernel6 t (X-Y) : ℂ) * f Y ∂lebesgueTorus3N 2
  have hm : MemLp g 2 (lebesgueTorus3N 2) :=
    (torusHeatKernel6_conv_continuous ht f).memLp_of_hasCompactSupport (.of_compactSpace _)
  have he : freeHeatSemigroup t f = hm.toLp g := by
    apply scalarFourierTorus2.injective
    apply Subtype.ext
    funext k
    apply mul_left_cancel₀ (show (torusVol : ℂ) ≠ 0 by exact_mod_cast torusVol_pos.ne')
    change (torusVol : ℂ) * scalarFourierTorus2 (freeHeatSemigroup t f) k =
      (torusVol : ℂ) * scalarFourierTorus2 (hm.toLp g) k
    rw [freeHeatSemigroup_fourier ht.le, mul_left_comm, scalarFourierTorus2_integral,
      scalarFourierTorus2_integral, ← convolution_fourier ht]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with X hX
    rw [hX]
  rw [he]
  exact hm.coeFn_toLp

theorem freeHeatSemigroup_conj {t : ℝ} (ht : 0 ≤ t) (f : L2ScalarTorus2) :
    freeHeatSemigroup t (star f) = star (freeHeatSemigroup t f) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [freeHeatSemigroup_zero]
  apply Lp.ext
  filter_upwards [freeHeatSemigroup_eq_conv h (star f), Lp.coeFn_star (freeHeatSemigroup t f),
    freeHeatSemigroup_eq_conv h f] with X hX hstar hf
  rw [hX, hstar]
  change _ = conj (freeHeatSemigroup t f X)
  rw [hf, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f] with Y hY
  change star f Y = conj (f Y) at hY
  rw [hY, map_mul, Complex.conj_ofReal]

end FormalChemPDE.FeynmanKac

