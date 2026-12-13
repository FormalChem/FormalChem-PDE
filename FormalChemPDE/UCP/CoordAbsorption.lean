module

public import FormalChemPDE.UCP.EuclideanSobolev
public import FormalChemPDE.ManyBody.SobolevL6
import all FormalChemPDE.ManyBody.SobolevL6
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.MeasureTheory.Covering.Besicovitch
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import all TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Three-dimensional interpolation and absorption in particle coordinates -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff FourierTransform SchwartzMap Laplacian Real

namespace FormalChemPDE.UCP

variable {d N : ℕ}

section Radial

def effectiveExponent (p : ℝ≥0∞) : ℝ := (min p (ENNReal.ofReal (5 / 2))).toReal

theorem effectiveExponent_spec {p : ℝ≥0∞} (hp : 2 < p) :
    2 < effectiveExponent p ∧ ENNReal.ofReal (effectiveExponent p) ≤ p := by
  have hn : min p (ENNReal.ofReal (5 / 2)) ≠ ⊤ :=
    ne_of_lt ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top)
  unfold effectiveExponent
  rw [← ENNReal.ofReal_lt_iff_lt_toReal (by norm_num : (0:ℝ) ≤ 2) hn,
    ENNReal.ofReal_toReal hn]
  exact ⟨lt_min (by simpa using hp) (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
    (by norm_num)), min_le_left _ _⟩

theorem exists_radial_exponents {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ q ε : ℝ, q = (2 + effectiveExponent p) / 2 ∧ 2 < q ∧ q < effectiveExponent p ∧
      0 < ε ∧ ε < min (1 / 2) (6 * (1 / q - 1 / effectiveExponent p)) := by
  have ha := (effectiveExponent_spec hp).1
  let q := (2 + effectiveExponent p) / 2
  have hq : 2 < q := by unfold q; linarith
  have hqa : q < effectiveExponent p := by unfold q; linarith
  have h : 0 < min (1 / 2) (6 * (1 / q - 1 / effectiveExponent p)) :=
    lt_min (by norm_num) (mul_pos (by norm_num)
      (sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hqa)))
  exact ⟨q, _, rfl, hq, hqa, half_pos h, half_lt_self h⟩

theorem norm_particlePos_le (i : Fin N) (X : Config N) : ‖particlePos i X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, particlePos_apply]
  exact Finset.single_le_sum (f := fun j : Fin N => ∑ b : Fin 3, ‖X (j,b)‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i)

theorem norm_particlePos_sub_le {i j : Fin N} (hij : i ≠ j) (X : Config N) :
    ‖particlePos i X - particlePos j X‖ ≤ √2 * ‖X‖ := by
  have h : ‖particlePos i X‖ ^ 2 + ‖particlePos j X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, particlePos_apply]
    simpa only [Finset.sum_insert (by simp [hij] : i ∉ ({j} : Finset _)), Finset.sum_singleton] using Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : Fin N => ∑ b : Fin 3, ‖X (k,b)‖ ^ 2)
      (Finset.subset_univ ({i,j} : Finset _)) (fun _ _ _ => by positivity)
  refine (norm_sub_le _ _).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [sq_nonneg (‖particlePos i X‖ - ‖particlePos j X‖)]

def shiftedRadial (a : Pos3) (ε : ℝ) (v : Pos3 → ℝ) (x : Pos3) : ℝ :=
  ‖x - a‖ ^ (-ε / 2) * |v x|

variable {p : ℝ≥0∞} {q ε R : ℝ} {v : Pos3 → ℝ}

theorem shiftedRadial_memLp (hp : 2 < p) (hv : LocallyMemLp v p volume)
    (hq : 2 < q) (hqa : q < effectiveExponent p)
    (he : ε < 6 * (1 / q - 1 / effectiveExponent p))
    (a : Pos3) (hR : 0 < R) :
    MemLp (shiftedRadial a ε v) (ENNReal.ofReal q) (volume.restrict (Metric.ball a R)) := by
  let b := effectiveExponent p
  have hq0 : 0 < q := by linarith
  have hb : 0 < b := hq0.trans hqa
  let s := (1 / q - 1 / b)⁻¹
  have ht := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 hqa)
  have hs : 0 < s := inv_pos.mpr ht
  have hse : ε / 2 * s < 3 := by
    unfold s b
    rw [← div_eq_mul_inv, div_lt_iff₀ ht]
    linarith
  have hw : MemLp (fun x : Pos3 => ‖x‖ ^ (-ε / 2)) (ENNReal.ofReal s)
      (volume.restrict (Metric.ball 0 R)) := by
    rw [← integrable_norm_rpow_iff (by apply Measurable.aestronglyMeasurable; fun_prop) (by positivity) ENNReal.ofReal_ne_top]
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := ε / 2 * s)
      (by simp) (by simpa using hse) _ (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards with x
    rw [ENNReal.toReal_ofReal hs.le, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg x),
      show -ε / 2 * s = -(ε / 2 * s) by ring, one_mul]
  have hm := (measurePreserving_sub_right (volume : Measure Pos3) a).restrict_preimage
    (s := Metric.ball 0 R) measurableSet_ball
  rw [show (fun x => x - a) ⁻¹' Metric.ball 0 R = Metric.ball a R by
    ext x; simp [Metric.mem_ball, dist_eq_norm]] at hm
  have : ENNReal.HolderTriple (ENNReal.ofReal s) (ENNReal.ofReal b) (ENNReal.ofReal q) := by
    apply ENNReal.HolderTriple.of_toReal
    rw [ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofReal hq0.le]
    exact ⟨by simp [s, one_div], hs, hb⟩
  exact (hw.comp_measurePreserving hm).mul
    ((hv.mono_exponent (effectiveExponent_spec hp).2 a R hR).norm)


theorem shifted_coord_radial_memLp (hp : 2 < p) (hv : LocallyMemLp v p volume)
    (hq : 2 < q) (hqa : q < effectiveExponent p) (he0 : 0 < ε)
    (he : ε < 6 * (1 / q - 1 / effectiveExponent p))
    (X₀ : Config N) (i : Fin N) (hR : 0 < R) :
    MemLp (shiftedRadial (particlePos i X₀) ε v) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (particlePos i X₀) (2 * R))) ∧
    ∀ᵐ X ∂volume, ‖X - X₀‖ ^ (-ε / 2) * |v (particlePos i X)| ≤
      shiftedRadial (particlePos i X₀) ε v (particlePos i X) := by
  refine ⟨shiftedRadial_memLp hp hv hq hqa he _ (by positivity), ?_⟩
  have hn : ∀ᵐ X ∂volume, particlePos i X ≠ particlePos i X₀ := by
    simpa only [ae_iff, not_not] using volume_particlePos_eq_const i (particlePos i X₀)
  filter_upwards [hn] with X hX
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hX)) (by simpa using norm_particlePos_le i (X-X₀))
    (by linarith)) (abs_nonneg _)

theorem shifted_pair_radial_memLp (hp : 2 < p) (hv : LocallyMemLp v p volume)
    (hq : 2 < q) (hqa : q < effectiveExponent p) (he0 : 0 < ε)
    (he : ε < 6 * (1 / q - 1 / effectiveExponent p))
    (X₀ : Config N) {i j : Fin N} (hij : i ≠ j) (hR : 0 < R) :
    let a := particlePos i X₀ - particlePos j X₀
    MemLp (fun x => 2 ^ (ε / 4) * shiftedRadial a ε v x) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball a (2 * √2 * R))) ∧
    ∀ᵐ X ∂volume, ‖X - X₀‖ ^ (-ε / 2) * |v (particlePos i X - particlePos j X)| ≤
      2 ^ (ε / 4) * shiftedRadial a ε v (particlePos i X - particlePos j X) := by
  intro a
  refine ⟨(shiftedRadial_memLp hp hv hq hqa he _ (by positivity)).const_mul _, ?_⟩
  have hn : ∀ᵐ X ∂volume, particlePos i X ≠ particlePos j X := by
    simpa only [ae_iff, not_not] using volume_particlePos_eq_particlePos hij
  filter_upwards [(measurePreserving_sub_right volume X₀).quasiMeasurePreserving.ae hn] with X hX
  unfold shiftedRadial
  rw [← mul_assoc, show particlePos i X - particlePos j X - a =
      particlePos i (X-X₀) - particlePos j (X-X₀) by unfold a; simp only [map_sub]; abel]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hX))
    (norm_particlePos_sub_le hij (X-X₀)) (show -ε / 2 ≤ 0 by linarith)
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    show (1:ℝ) / 2 * (-ε / 2) = -(ε / 4) by ring, Real.rpow_neg (by norm_num)] at h
  exact (inv_mul_le_iff₀ (by positivity)).mp h

theorem shifted_const_radial_memLp (hp : 2 < p)
    (hq : 2 < q) (hqa : q < effectiveExponent p) (he0 : 0 < ε)
    (he : ε < 6 * (1 / q - 1 / effectiveExponent p))
    (X₀ : Config N) (i : Fin N) (hR : 0 < R) (E : ℝ) :
    MemLp (shiftedRadial (particlePos i X₀) ε (fun _ => E)) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (particlePos i X₀) (2 * R))) ∧
    ∀ᵐ X ∂volume, ‖X - X₀‖ ^ (-ε / 2) * |E| ≤
      shiftedRadial (particlePos i X₀) ε (fun _ => E) (particlePos i X) := by
  refine shifted_coord_radial_memLp hp ?_ hq hqa he0 he X₀ i hR
  intro x r _
  have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact memLp_const _

end Radial


section Fourier

private theorem lp_two_sq {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {μ : Measure α} {f : α → H} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) hf,
    ENNReal.toReal_ofNat]
  simp only [Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

private theorem pl_norm (f : 𝓢(Pos3, ℂ)) :
    lpNorm ⇑(𝓕 f : 𝓢(Pos3, ℂ)) 2 volume = lpNorm f 2 volume := by
  apply (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
  rw [lp_two_sq (𝓕 f).continuous.aestronglyMeasurable,
    lp_two_sq f.continuous.aestronglyMeasurable, SchwartzMap.integral_norm_sq_fourier]

def agmonKernel (x : Pos3) := (1 + ‖x‖ ^ 2)⁻¹

private theorem agmonKernel_integrable : Integrable (fun x => ‖agmonKernel x‖ ^ 2) volume := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Pos3))
    (r := 4) (by norm_num)
  refine h.congr (.of_forall fun x => ?_)
  simp only [agmonKernel, Real.norm_eq_abs, sq_abs, show -(4:ℝ) / 2 = -2 by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2), Real.rpow_two, inv_pow]

private theorem agmonKernel_scale {t : ℝ} (ht : 0 < t) :
    lpNorm (fun x => agmonKernel (t ^ 2 • x)) 2 volume = (t ^ 3)⁻¹ * lpNorm agmonKernel 2 volume := by
  have hc : Continuous agmonKernel := by unfold agmonKernel; fun_prop (disch := intro; positivity)
  apply (sq_eq_sq₀ lpNorm_nonneg (mul_nonneg (by positivity) lpNorm_nonneg)).mp
  have hc' : Continuous (fun x => agmonKernel (t ^ 2 • x)) := hc.comp (show Continuous (fun x : Pos3 => t ^ 2 • x) by fun_prop)
  rw [lp_two_sq hc'.aestronglyMeasurable,
    mul_pow, lp_two_sq hc.aestronglyMeasurable]
  have h := Measure.integral_comp_smul_of_nonneg volume (fun x => ‖agmonKernel x‖ ^ 2)
    (t ^ 2) (hR := sq_nonneg _)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at h
  simpa only [Function.comp_apply, id_eq, inv_pow, ← pow_mul, Nat.reduceMul] using h

private theorem weighted_plancherel (f : 𝓢(Pos3, ℂ)) (x : Pos3) {t : ℝ} (ht : 0 < t) :
    ‖f x‖ ≤ (t ^ 3)⁻¹ * lpNorm agmonKernel 2 volume *
      (lpNorm f 2 volume + t ^ 4 * lpNorm ⇑(Δ f : 𝓢(Pos3, ℂ)) 2 volume) := by
  let k := fun y => agmonKernel (t ^ 2 • y)
  let g := (fun y => ‖𝓕 f y‖) + t ^ 4 • (fun y => ‖𝓕 (Δ f) y‖)
  have hk : MemLp k 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (by
      unfold k agmonKernel; apply Measurable.aestronglyMeasurable; fun_prop)).mpr
    exact agmonKernel_integrable.comp_smul (by positivity)
  have ha := ((𝓕 f).memLp 2 volume).norm
  have hb := ((𝓕 (Δ f)).memLp 2 volume).norm
  have hg : MemLp g 2 volume := ha.add (hb.const_smul _)
  have hm : MemLp (fun y => k y * g y) 1 volume := hk.mul hg
  have hkg (y : Pos3) : ‖𝓕 f y‖ ≤ k y * g y := by
    simp only [k, agmonKernel, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      SchwartzMap.fourier_laplacian_apply, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_pow, abs_norm, abs_of_pos ht, Real.abs_pi, abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [le_inv_mul_iff₀ (by positivity)]
    have hπ : 1 ≤ (2 * π) ^ 2 := by nlinarith [Real.one_le_pi_div_two]
    nlinarith only [mul_le_mul_of_nonneg_right hπ (show 0 ≤ t^4 * ‖y‖^2 * ‖𝓕 f y‖ by positivity)]
  calc
    _ ≤ ∫ y, ‖𝓕 f y‖ := by
      have h := Real.norm_fourier_le_integral_norm (⇑(𝓕 f : 𝓢(Pos3, ℂ))) (-x)
      rwa [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq] at h
    _ ≤ ∫ y, k y * g y := integral_mono (𝓕 f).integrable.norm (memLp_one_iff_integrable.mp hm) hkg
    _ ≤ lpNorm (fun y => k y * g y) 1 volume := by
      rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable]
      exact (le_abs_self _).trans (norm_integral_le_integral_norm (fun y => k y * g y))
    _ ≤ lpNorm k 2 volume * lpNorm g 2 volume := by
      simp only [lpNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top hg.eLpNorm_ne_top)
        (eLpNorm_smul_le_mul_eLpNorm hk.aestronglyMeasurable hg.aestronglyMeasurable)
    _ ≤ _ := by
      rw [← agmonKernel_scale ht]
      apply mul_le_mul_of_nonneg_left _ lpNorm_nonneg
      exact (lpNorm_add_le (g := t ^ 4 • (fun y => ‖𝓕 (Δ f) y‖)) ha one_le_two).trans_eq
        (by rw [lpNorm_const_smul, lpNorm_norm (𝓕 f).continuous.aestronglyMeasurable, lpNorm_norm
                (𝓕 (Δ f)).continuous.aestronglyMeasurable, pl_norm, pl_norm,
                coe_nnNorm, Real.norm_of_nonneg (by positivity)])


private theorem optimize_scale {z A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → z ≤ (t ^ 3)⁻¹ * K * (A + t ^ 4 * B)) :
    z ≤ 2 * K * A ^ (1 / 4 : ℝ) * B ^ (3 / 4 : ℝ) := by
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h₁ : A ≤ a) (h₂ : B ≤ b) :
      z ≤ 2 * K * a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := by
    let t := (a / b) ^ (1 / 4 : ℝ)
    have ht : 0 < t := by unfold t; positivity
    have ht4 : t ^ 4 = a / b := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have ht3 : t ^ 3 = a ^ (3 / 4 : ℝ) / b ^ (3 / 4 : ℝ) := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity), Real.div_rpow ha.le hb.le]
      norm_num
    calc
      z ≤ _ := h t ht
      _ ≤ (t ^ 3)⁻¹ * K * (a + t ^ 4 * b) := by gcongr
      _ = _ := by
        rw [ht3, ht4, div_mul_cancel₀ _ hb.ne', show (1:ℝ)/4 = 1 - 3/4 by norm_num,
          Real.rpow_sub ha, Real.rpow_one]
        field_simp
        ring
  have hc : Continuous (fun x : ℝ =>
      2 * K * (A + x) ^ (1 / 4 : ℝ) * (B + x) ^ (3 / 4 : ℝ)) := by fun_prop
  have hl := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  simp only [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  exact aux _ _ (by positivity) (by positivity) (by linarith) (by linarith)

private theorem schwartz_lap (f : 𝓢(Euclid d, ℂ)) :
    ⇑(Δ f : 𝓢(Euclid d, ℂ)) = classicalLaplacian f := by
  funext x
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ), sum_apply]
  simp only [EuclideanSpace.basisFun_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    classicalLaplacian, coordDeriv]
  rfl

def agmonConst := 2 * lpNorm agmonKernel 2 volume + 1

private theorem agmonConst_pos : 0 < agmonConst := by
  unfold agmonConst
  have h : 0 ≤ lpNorm agmonKernel 2 volume := lpNorm_nonneg
  positivity

private theorem agmon_smooth {f : Pos3 → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal agmonConst * eLpNorm f 2 volume ^ (1 / 4 : ℝ) *
      eLpNorm (classicalLaplacian f) 2 volume ^ (3 / 4 : ℝ) := by
  have hg := (classicalLaplacian_contDiff hf).continuous.memLp_of_hasCompactSupport
    (classicalLaplacian_compact hs) (p := 2) (μ := volume)
  have hu := hf.continuous.memLp_of_hasCompactSupport hs (p := 2) (μ := volume)
  have hC := agmonConst_pos
  rw [eLpNorm_exponent_top hf.continuous.aestronglyMeasurable]
  have hlt : ENNReal.ofReal (agmonConst * lpNorm f 2 volume ^ (1 / 4 : ℝ) *
      lpNorm (classicalLaplacian f) 2 volume ^ (3 / 4 : ℝ)) =
      ENNReal.ofReal agmonConst * eLpNorm f 2 volume ^ (1 / 4 : ℝ) *
        eLpNorm (classicalLaplacian f) 2 volume ^ (3 / 4 : ℝ) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg lpNorm_nonneg _)),
      ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg (by norm_num)]
    simp only [lpNorm, ENNReal.ofReal_toReal hu.eLpNorm_ne_top, ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  rw [← hlt]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards with x
  have h := optimize_scale (A := lpNorm f 2 volume) (B := lpNorm (classicalLaplacian f) 2 volume)
    (K := lpNorm agmonKernel 2 volume) (z := ‖f x‖) lpNorm_nonneg lpNorm_nonneg lpNorm_nonneg
    (fun t ht => by
      have he := weighted_plancherel (hs.toSchwartzMap hf) x ht
      rw [schwartz_lap] at he
      exact he)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg lpNorm_nonneg _))
    (Real.rpow_nonneg lpNorm_nonneg _))


end Fourier

section Graph

open ContinuousLinearMap
open scoped Convolution

private abbrev Ltwo (d : ℕ) := Lp ℂ 2 (volume : Measure (Euclid d))

private def graph (d : ℕ) : Set (Ltwo d × Ltwo d) :=
  {z | ∃ f : Euclid d → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ⇑z.1 =ᵐ[volume] f ∧ ⇑z.2 =ᵐ[volume] classicalLaplacian f}

private def diffK (i : Fin d) (k : Euclid d → ℝ) (x : Euclid d) :=
  fderiv ℝ k x (EuclideanSpace.single i 1)

private theorem diffK_smooth {k : Euclid d → ℝ} (hk : ContDiff ℝ ∞ k) (i : Fin d) :
    ContDiff ℝ ∞ (diffK i k) :=
  (hk.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem diff_conv {k : Euclid d → ℝ} (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k)
    {u : Euclid d → ℂ} (hu : LocallyIntegrable u volume) (i : Fin d) :
    coordDeriv i (k ⋆[lsmul ℝ ℝ] u) = diffK i k ⋆[lsmul ℝ ℝ] u := by
  funext x
  let L := lsmul ℝ ℝ (E := ℂ)
  have hi := (hs.fderiv ℝ).convolutionExists_left (L.precompL (Euclid d))
    (hk.continuous_fderiv (by simp)) hu x
  unfold coordDeriv
  rw [(hs.hasFDerivAt_convolution_left L (hk.of_le (by simp)) hu x).fderiv,
    convolution_eq_swap, convolution_lsmul_swap, ContinuousLinearMap.integral_apply hi.integrable_swap]
  rfl

private def lapConv (ρ : ContDiffBump (0 : Euclid d)) : Ltwo d →L[ℝ] Ltwo d :=
  ∑ i, TauCeti.convolutionLp ENNReal.ofNat_ne_top (diffK i (diffK i (ρ.normed volume))) volume

private theorem lapConv_ae (ρ : ContDiffBump (0 : Euclid d)) {u : Euclid d → ℂ}
    (hu : MemLp u 2 volume) :
    ⇑(lapConv ρ (hu.toLp u)) =ᵐ[volume] classicalLaplacian (smoothAverage ρ u) := by
  let k := ρ.normed volume
  have hk : ContDiff ℝ ∞ k := ρ.contDiff_normed
  have hs : HasCompactSupport k := ρ.hasCompactSupport_normed
  have hl := hu.locallyIntegrable one_le_two
  have hi (i : Fin d) : HasCompactSupport (diffK i k) := hs.fderiv_apply ℝ _
  have eq (i : Fin d) :
      ⇑(TauCeti.convolutionLp ENNReal.ofNat_ne_top (diffK i (diffK i k)) volume (hu.toLp u))
        =ᵐ[volume] coordDeriv i (coordDeriv i (smoothAverage ρ u)) := by
    unfold smoothAverage
    rw [diff_conv hk hs hl, diff_conv (diffK_smooth hk i) (hi i) hl]
    exact TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top
      ((diffK_smooth (diffK_smooth hk i) i).continuous.integrable_of_hasCompactSupport
        ((hi i).fderiv_apply ℝ _)) hu
  unfold lapConv
  rw [sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr eq] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

private theorem compact_dense {u : Euclid d → ℂ} (hu : MemLp u 2 volume) :
    hu.toLp u ∈ closure {z : Ltwo d | ∃ f : Euclid d → ℂ, ∃ hf : MemLp f 2 volume,
      HasCompactSupport f ∧ z = hf.toLp f} := by
  apply EMetric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hd, hde⟩ := exists_between hε
  obtain ⟨f,hs,he,_,hf⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hd.ne'
  exact ⟨_, ⟨f,hf,hs,rfl⟩, by rw [Lp.edist_toLp_toLp]; exact he.trans_lt hde⟩

/-- Approximate the input of each convolution by compactly supported continuous functions.
Differentiating its kernel controls the entire graph pair before the bump radius tends to zero. -/
private theorem graph_dense {u : Euclid d → ℂ} (hu : IsGlobalH2 d u) :
    (hu.memLp.toLp u, hu.laplacian_memLp.toLp _) ∈ closure (graph d) := by
  let r (n : ℕ) := ((n:ℝ) + 1)⁻¹
  have hr (n) : 0 < r n := by unfold r; positivity
  let b : ℕ → ContDiffBump (0 : Euclid d) := fun n =>
    ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have ht : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := TauCeti.tendsto_normedBumpLp (p := 2) (mu := volume) (F := ℂ) ENNReal.ofNat_ne_top ht
  apply isClosed_closure.mem_of_tendsto ((h (hu.memLp.toLp u)).prodMk_nhds
    (h (hu.laplacian_memLp.toLp _)))
  filter_upwards with n
  let ρ := b n
  let T := TauCeti.normedBumpLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top ρ volume
  have he : T (hu.laplacian_memLp.toLp _) = lapConv ρ (hu.memLp.toLp u) := by
    apply Lp.ext
    refine (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top ρ
      hu.laplacian_memLp).trans ?_
    rw [show convolution (ρ.normed volume) (weakLaplacian d u) (lsmul ℝ ℝ) volume =
      classicalLaplacian (smoothAverage ρ u) from (hu.average_laplacian ρ).symm]
    exact (lapConv_ae ρ hu.memLp).symm
  change (T _, T _) ∈ _
  rw [he]
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (compact_dense hu.memLp)
  apply mem_closure_of_tendsto (((T.continuous.tendsto _).comp hlim).prodMk_nhds
    (((lapConv ρ).continuous.tendsto _).comp hlim))
  filter_upwards with m
  obtain ⟨f,hf,hs,heq⟩ := hz m
  simp only [Function.comp_apply, heq]
  exact ⟨smoothAverage ρ f, smoothAverage_contDiff _ (hf.locallyIntegrable one_le_two),
    ρ.hasCompactSupport_normed.convolution _ hs,
    TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top ρ hf, lapConv_ae ρ hf⟩


/-- Extend a multiplicative estimate in the graph norm of the Laplacian. -/
theorem IsGlobalH2.extend_estimate {u : Euclid d → ℂ} (hu : IsGlobalH2 d u)
    {w : Euclid d → ℝ} (hw : AEStronglyMeasurable w volume)
    {p C : ℝ≥0∞} (hC : C ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ f : Euclid d → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (w • f) p volume ≤ C * eLpNorm f 2 volume ^ a *
        eLpNorm (classicalLaplacian f) 2 volume ^ b) :
    eLpNorm (w • u) p volume ≤ C * eLpNorm u 2 volume ^ a *
      eLpNorm (weakLaplacian d u) 2 volume ^ b := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (graph_dense hu)
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht.fst_nhds).exists_seq_tendsto_ae
  have hl : ∀ᵐ x ∂volume, Tendsto (fun n => (w • ⇑(z (ns n)).1) x) atTop (𝓝 ((w • u) x)) := by
    filter_upwards [hae,hu.memLp.coeFn_toLp] with x hx he
    exact (tendsto_const_nhds (x := w x)).smul (he ▸ hx : Tendsto _ _ (𝓝 (u x)))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => hw.smul (Lp.aestronglyMeasurable (z (ns n)).1)) _
    (hw.smul hu.memLp.aestronglyMeasurable) hl).trans ?_
  have h₁ := (ENNReal.continuous_rpow_const (y := a)).continuousAt.tendsto.comp
    (continuous_eNorm.continuousAt.tendsto.comp ht.fst_nhds)
  have h₂ := (ENNReal.continuous_rpow_const (y := b)).continuousAt.tendsto.comp
    (continuous_eNorm.continuousAt.tendsto.comp ht.snd_nhds)
  have ht' := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul h₁ (Or.inr hC))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hb (by finiteness))) h₂
    (Or.inr (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg ha (by finiteness))))
  rw [← Lp.eNorm_toLp hu.memLp, ← Lp.eNorm_toLp hu.laplacian_memLp,
    ← (ht'.comp hns.tendsto_atTop).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards with n
  obtain ⟨f,hf,hc,hv,hd⟩ := hz (ns n)
  change eLpNorm (w • ⇑(z (ns n)).1) p volume ≤ C * ‖(z (ns n)).1‖ₑ ^ a * ‖(z (ns n)).2‖ₑ ^ b
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hv, eLpNorm_congr_ae hd,
    eLpNorm_congr_ae (show w • ⇑(z (ns n)).1 =ᵐ[volume] w • f from
      (EventuallyEq.rfl (f := w)).smul hv)]
  exact hs f hf hc

end Graph


theorem agmon_3D {h : Pos3 → ℂ} (hh : IsGlobalH2 3 h) :
    eLpNorm h ⊤ volume ≤ ENNReal.ofReal agmonConst * eLpNorm h 2 volume ^ (1 / 4 : ℝ) *
      eLpNorm (weakLaplacian 3 h) 2 volume ^ (3 / 4 : ℝ) := by
  have he (f : Pos3 → ℂ) : (fun _ : Pos3 => (1 : ℝ)) • f = f := by ext; simp
  conv_lhs => rw [← he h]
  exact hh.extend_estimate aestronglyMeasurable_const ENNReal.ofReal_ne_top
    (by norm_num) (by norm_num) (fun f hf hs => by rw [he]; exact agmon_smooth hf hs)

theorem agmon_3D_Lp_interp {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : Pos3 → ℂ, IsGlobalH2 3 h →
      eLpNorm h (ENNReal.ofReal (2 * q / (q - 2))) volume ≤
        ENNReal.ofReal C * (eLpNorm h 2 volume) ^ (1 - 3 / (2 * q)) *
          (eLpNorm (weakLaplacian 3 h) 2 volume) ^ (3 / (2 * q)) := by
  have hq0 : 0 < q := by linarith
  have ht : 0 ≤ 2 / q := by positivity
  have ht' : 2 / q ≤ 1 := (div_le_one hq0).mpr hq.le
  have hC := agmonConst_pos
  refine ⟨agmonConst ^ (2 / q), by positivity, fun h hh => ?_⟩
  have hinv : (ENNReal.ofReal (2 * q / (q - 2)))⁻¹ =
      ENNReal.ofReal (1 - 2 / q) * 2⁻¹ + ENNReal.ofReal (2 / q) * (⊤ : ℝ≥0∞)⁻¹ := by
    have hq' : 0 < q - 2 := by linarith
    rw [ENNReal.inv_top, mul_zero, add_zero, ← ENNReal.ofReal_inv_of_pos (by positivity),
      show (2 * q / (q - 2))⁻¹ = (1 - 2 / q) * 2⁻¹ by field_simp,
      ENNReal.ofReal_mul (sub_nonneg.mpr ht'), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  refine (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨ht,ht'⟩ hinv).trans
    ((mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (agmon_3D hh) ht)).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht, ENNReal.mul_rpow_of_nonneg _ _ ht,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hC.le ht,
    show 1 - 3 / (2*q) = (1 - 2/q) + (1/4)*(2/q) by ring,
    ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ht') (by positivity),
    show (3/4)*(2/q) = 3/(2*q) by ring]
  ac_rfl


section Lifting

open scoped InnerProductSpace

private theorem sum_inj_le {ι : Type*} [Fintype ι] {k : ι → Fin d}
    (hk : Function.Injective k) {f : Fin d → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (k i) ≤ ∑ i, f i := by
  rw [← Finset.sum_image hk.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg hf

theorem IsGlobalH2.partial_trace_le {u : Euclid d → ℂ} (hu : IsGlobalH2 d u)
    {ι : Type*} [Fintype ι] {k : ι → Fin d} (hk : Function.Injective k) :
    eLpNorm (fun x => ∑ i, weakHessian d u (k i) (k i) x) 2 volume ≤
      eLpNorm (weakLaplacian d u) 2 volume := by
  let A (i j : Fin d) := ∫ x, ‖weakHessian d u i j x‖ ^ 2
  have hn (i j) : 0 ≤ A i j := by unfold A; positivity
  have hb : ∑ i, ∑ j, A (k i) (k j) ≤ ∑ i, ∑ j, A i j :=
    (Finset.sum_le_sum fun i _ => sum_inj_le hk (hn (k i))).trans
      (sum_inj_le hk (f := fun i => ∑ j, A i j) fun i => Finset.sum_nonneg fun j _ => hn i j)
  let H (i : ι) := weakHessian d u (k i) (k i)
  have hm (i) : MemLp (H i) 2 volume := hu.hessian_memLp _ _
  have hi (i j) : Integrable (fun x => ⟪H i x, H j x⟫_ℝ) volume := by
    refine (L2.integrable_inner (𝕜 := ℝ) ((hm i).toLp _) ((hm j).toLp _)).congr ?_
    filter_upwards [(hm i).coeFn_toLp,(hm j).coeFn_toLp] with x hx hy
    rw [hx,hy]
  have ht : MemLp (fun x => ∑ i, H i x) 2 volume := memLp_finsetSum _ fun i _ => hm i
  apply (ENNReal.toReal_le_toReal ht.eLpNorm_ne_top hu.laplacian_memLp.eLpNorm_ne_top).mp
  change lpNorm (fun x => ∑ i, H i x) 2 volume ≤ lpNorm (weakLaplacian d u) 2 volume
  apply le_of_sq_le_sq _ lpNorm_nonneg
  rw [lp_two_sq ht.aestronglyMeasurable, lp_two_sq hu.laplacian_memLp.aestronglyMeasurable,
    ← hu.hessian_energy]
  refine le_trans (le_of_eq ?_) hb
  unfold A
  simp_rw [hu.mixed_energy]
  change _ = ∑ i, ∑ j, ∫ x, ⟪H i x, H j x⟫_ℝ
  simp_rw [← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply integral_congr_ae
  filter_upwards with x
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]

private theorem outer_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B F : α → ℝ≥0∞} (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    (hF : AEStronglyMeasurable F μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    {C : ℝ≥0∞} (h : ∀ x, F x ≤ C * A x ^ a * B x ^ b) :
    eLpNorm F 2 μ ≤ C * eLpNorm A 2 μ ^ a * eLpNorm B 2 μ ^ b := by
  have : ENNReal.HolderTriple (2 / ENNReal.ofReal a) (2 / ENNReal.ofReal b) 2 := by
    apply ENNReal.HolderTriple.of_toReal
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal ha.le,
      ENNReal.toReal_ofReal hb.le]
    exact ⟨by rw [inv_div, inv_div, ← add_div, hab, one_div], by positivity, by positivity⟩
  let U := fun x => A x ^ a
  let V := fun x => B x ^ b
  calc
    _ ≤ eLpNorm (fun x => C * (U * V) x) 2 μ := by
      apply eLpNorm_mono_eNorm_ae hF
      filter_upwards with x
      simpa only [eNorm_eq_self, Pi.mul_apply, U, V, mul_assoc] using h x
    _ = C * eLpNorm (U * V) 2 μ := eLpNorm_const_mul_ennreal_of_pos (by norm_num)
    _ ≤ C * (eLpNorm U (2 / ENNReal.ofReal a) μ * eLpNorm V (2 / ENNReal.ofReal b) μ) :=
      mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (by norm_num))
    _ = _ := by
      have h₁ := eLpNorm_eNorm_rpow (p := 2 / ENNReal.ofReal a) A hA ha
      have h₂ := eLpNorm_eNorm_rpow (p := 2 / ENNReal.ofReal b) B hB hb
      simp only [eNorm_eq_self, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne'
        ENNReal.ofReal_ne_top, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hb).ne'
        ENNReal.ofReal_ne_top] at h₁ h₂
      rw [← mul_assoc, ← h₁, ← h₂]

variable {n : ℕ}

private def splitE (i : Fin (n+1)) : Config (n+1) ≃L[ℝ] Pos3 × Config n :=
  LinearEquiv.toContinuousLinearEquiv
    { (Config.equivSplit i).toEquiv with
      map_add' := fun u v => by
        change Config.equivSplit i (u+v) = Config.equivSplit i u + Config.equivSplit i v
        apply Prod.ext
        · simp
        · apply PiLp.ext; rintro ⟨j,b⟩; simp
      map_smul' := fun c v => by
        change Config.equivSplit i (c • v) = c • Config.equivSplit i v
        apply Prod.ext
        · simp
        · apply PiLp.ext; rintro ⟨j,b⟩; simp }

private def assemble (i : Fin (n+1)) : (Pos3 × Config n) ≃L[ℝ] Euclid (3*(n+1)) :=
  (splitE i).symm.trans (configEquivEuclidean (n+1)).toContinuousLinearEquiv

private theorem assemble_single (i : Fin (n+1)) (b : Fin 3) :
    assemble i (EuclideanSpace.single b 1, 0) =
      EuclideanSpace.single (configIndex (n+1) (i,b)) 1 := by
  rw [← configEquivEuclidean_single]
  change configEquivEuclidean (n+1) ((splitE i).symm _) = _
  apply (configEquivEuclidean (n+1)).injective.eq_iff.mpr
  apply (splitE i).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (_,_) = Config.equivSplit i _
  apply Prod.ext
  · apply PiLp.ext; intro j; simp [EuclideanSpace.single]
  · apply PiLp.ext; rintro ⟨j,k⟩; simp [EuclideanSpace.single, Fin.succAbove_ne]

private def slice (i : Fin (n+1)) (f : Euclid (3*(n+1)) → ℂ) (y : Config n) (x : Pos3) :=
  f (assemble i (x,y))

private theorem slice_smooth (i : Fin (n+1)) {f : Euclid (3*(n+1)) → ℂ}
    (hf : ContDiff ℝ ∞ f) (y : Config n) : ContDiff ℝ ∞ (slice i f y) :=
  hf.comp ((assemble i).contDiff.comp (contDiff_id.prodMk contDiff_const))

private theorem slice_compact (i : Fin (n+1)) {f : Euclid (3*(n+1)) → ℂ}
    (hs : HasCompactSupport f) (y : Config n) : HasCompactSupport (slice i f y) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((hs.image (assemble i).symm.continuous).image continuous_fst) ?_
  intro x hx
  exact ⟨(x,y), ⟨assemble i (x,y), subset_tsupport f hx, (assemble i).symm_apply_apply _⟩, rfl⟩

private theorem slice_deriv (i : Fin (n+1)) {f : Euclid (3*(n+1)) → ℂ}
    (hf : ContDiff ℝ ∞ f) (y : Config n) (b : Fin 3) :
    coordDeriv b (slice i f y) = slice i (coordDeriv (configIndex (n+1) (i,b)) f) y := by
  funext x
  let e := assemble i
  have hd := (hf.differentiable (by simp) (e (x,y))).hasFDerivAt.comp x
    (e.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y))
  change fderiv ℝ (f ∘ e ∘ (fun t => (t,y))) x (EuclideanSpace.single b 1) = _
  rw [hd.fderiv]
  change fderiv ℝ f _ (assemble i (EuclideanSpace.single b 1,0)) = _
  rw [assemble_single]
  rfl


private def partialLap (i : Fin (n+1)) (f : Euclid (3*(n+1)) → ℂ) (x : Euclid (3*(n+1))) :=
  ∑ b : Fin 3, coordDeriv (configIndex (n+1) (i,b)) (coordDeriv (configIndex (n+1) (i,b)) f) x

private theorem partialLap_le (i : Fin (n+1)) {f : Euclid (3*(n+1)) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    eLpNorm (partialLap i f) 2 volume ≤ eLpNorm (classicalLaplacian f) 2 volume := by
  let k := fun b : Fin 3 => configIndex (n+1) (i,b)
  have hk : Function.Injective k := fun a b h =>
    congrArg Prod.snd ((configIndex (n+1)).injective h)
  have he (b : Fin 3) : weakHessian _ f (k b) (k b) =ᵐ[volume]
      coordDeriv (k b) (coordDeriv (k b) f) := by
    have hu := hasWeakPartialDerivEuclid_of_contDiff hf (k b)
    have hv := hasWeakPartialDerivEuclid_of_contDiff (coordDeriv_contDiff hf (k b)) (k b)
    exact (hv.congr hu.eq_rep.symm EventuallyEq.rfl).eq_rep
  rw [← eLpNorm_congr_ae (weakLaplacian_of_contDiff hf)]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    ((IsGlobalH2.of_contDiff hf hs).partial_trace_le hk)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact Finset.sum_congr rfl fun b _ => (hx b).symm

private theorem iterated (i : Fin (n+1)) {f : Euclid (3*(n+1)) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun y => eLpNorm (slice i f y) 2 volume) volume ∧
    eLpNorm (fun y => eLpNorm (slice i f y) 2 volume) 2 volume = eLpNorm f 2 volume := by
  have ht : MeasurePreserving (fun z : Config n × Pos3 => assemble i (z.2,z.1))
      (volume.prod volume) volume :=
    (measurePreserving_configEquivEuclidean _).comp
      ((Config.volume_preserving_equivSplit i).symm.comp Measure.measurePreserving_swap)
  have hm := hf.comp_quasiMeasurePreserving ht.quasiMeasurePreserving
  exact ⟨hm.eLpNorm_prod_right, (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hm).symm.trans
    (eLpNorm_comp_measurePreserving hf ht)⟩

private theorem exponent_pos {q : ℝ} (hq : 2 < q) :
    0 < 1 - 3 / (2 * q) ∧ 0 < 3 / (2 * q) :=
  ⟨sub_pos.mpr ((div_lt_one (by linarith : 0 < 2*q)).mpr (by linarith)),
    div_pos (by norm_num) (by linarith)⟩

private theorem smooth_absorb (i : Fin (n+1)) {q C : ℝ} (hq : 2 < q)
    (hc : ∀ h : Pos3 → ℂ, IsGlobalH2 3 h →
      eLpNorm h (ENNReal.ofReal (2*q/(q-2))) volume ≤ ENNReal.ofReal C *
        eLpNorm h 2 volume ^ (1-3/(2*q)) * eLpNorm (weakLaplacian 3 h) 2 volume ^ (3/(2*q)))
    {V : Euclid (3*(n+1)) → ℝ} (hV : AEStronglyMeasurable V volume) {M : ℝ≥0∞}
    (hv : ∀ y : Config n, let v := fun x : Pos3 => V (assemble i (x,y))
      AEStronglyMeasurable v volume ∧ eLpNorm v (ENNReal.ofReal q) volume = M)
    (f : Euclid (3*(n+1)) → ℂ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    eLpNorm (V • f) 2 volume ≤ ENNReal.ofReal C * M *
      eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (classicalLaplacian f) 2 volume ^ (3/(2*q)) := by
  have ha := (exponent_pos hq).1
  have hb := (exponent_pos hq).2
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q-2 := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (2*q/(q-2))) 2 := by
    apply ENNReal.HolderTriple.of_toReal
    rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
    exact ⟨by field_simp; ring, hq0, by positivity⟩
  have hg : Continuous (partialLap i f) :=
    continuous_finsetSum _ fun b _ => (coordDeriv_contDiff (coordDeriv_contDiff hf _) _).continuous
  obtain ⟨hA,eA⟩ := iterated i hf.continuous.aestronglyMeasurable
  obtain ⟨hB,eB⟩ := iterated i hg.aestronglyMeasurable
  obtain ⟨hF,eF⟩ := iterated i (hV.smul hf.continuous.aestronglyMeasurable)
  have hbound := partialLap_le i hf hs
  rw [← eB] at hbound
  rw [← eF, ← eA]
  refine le_trans (outer_holder hA hB hF ha hb (by ring) (C := ENNReal.ofReal C * M) ?_)
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hbound hb.le))
  intro y
  have hfy := slice_smooth i hf y
  have hhy := hc _ (IsGlobalH2.of_contDiff hfy (slice_compact i hs y))
  have hl : classicalLaplacian (slice i f y) = slice i (partialLap i f) y := by
    funext x
    unfold classicalLaplacian
    change _ = partialLap i f (assemble i (x,y))
    unfold partialLap
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [slice_deriv i hf, slice_deriv i (coordDeriv_contDiff hf _)]
    rfl
  rw [eLpNorm_congr_ae (weakLaplacian_of_contDiff hfy), hl] at hhy
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal q)
    (q := ENNReal.ofReal (2*q/(q-2))) (r := 2) (hv y).1 hfy.continuous.aestronglyMeasurable
  rw [(hv y).2] at hh
  exact hh.trans ((mul_le_mul' le_rfl hhy).trans_eq (by ac_rfl))


private theorem shifted_quasi (i : Fin (n+1)) (a : Config n → Pos3) (ha : Measurable a) :
    QuasiMeasurePreserving (fun X => particlePos i X - a (Config.equivSplit i X).2)
      volume volume := by
  have ht := (MeasurePreserving.id (volume : Measure (Config n))).skew_product
    (μc := (volume : Measure Pos3)) (μd := volume) (g := fun y x => x - a y)
    (measurable_snd.sub (ha.comp measurable_fst))
    (.of_forall fun y => (measurePreserving_sub_right volume (a y)).map_eq)
  simpa [Function.comp_def] using Measure.quasiMeasurePreserving_snd.comp
    (ht.comp (Measure.measurePreserving_swap.comp
      (Config.volume_preserving_equivSplit i))).quasiMeasurePreserving

private theorem pair_shift {i j : Fin (n+1)} (hij : i ≠ j) :
    ∃ a : Config n → Pos3, Measurable a ∧
      ∀ X : Config (n+1), particlePos j X = a (Config.equivSplit i X).2 := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  exact ⟨particlePos k, (particlePos k).continuous.measurable, fun _ => by ext; simp⟩

theorem particle_quasi (i : Fin N) : QuasiMeasurePreserving (particlePos i) volume volume := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    simpa [Function.comp_def] using Measure.quasiMeasurePreserving_fst.comp
      (Config.volume_preserving_equivSplit i).quasiMeasurePreserving

theorem particle_pair_quasi {i j : Fin N} (hij : i ≠ j) :
    QuasiMeasurePreserving (fun X => particlePos i X - particlePos j X) volume volume := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨a,ha,he⟩ := pair_shift hij
    simp_rw [he]
    exact shifted_quasi i a ha

private theorem shifted_absorb {q C : ℝ} (hq : 2 < q)
    (hc : ∀ h : Pos3 → ℂ, IsGlobalH2 3 h →
      eLpNorm h (ENNReal.ofReal (2*q/(q-2))) volume ≤ ENNReal.ofReal C *
        eLpNorm h 2 volume ^ (1-3/(2*q)) * eLpNorm (weakLaplacian 3 h) 2 volume ^ (3/(2*q)))
    (i : Fin (n+1)) {a : Config n → Pos3} (ha : Measurable a)
    {v : Pos3 → ℝ} (hv : MemLp v (ENNReal.ofReal q) volume) {f : Config (n+1) → ℂ}
    (hf : IsGlobalH2 (3*(n+1)) (f ∘ (configEquivEuclidean (n+1)).symm)) :
    eLpNorm ((fun X => v (particlePos i X - a (Config.equivSplit i X).2)) • f) 2 volume ≤
      ENNReal.ofReal C * eLpNorm v (ENNReal.ofReal q) volume *
        eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q)) := by
  let e := configEquivEuclidean (n+1)
  let V := fun X => v (particlePos i X - a (Config.equivSplit i X).2)
  have hV : AEStronglyMeasurable V volume :=
    hv.aestronglyMeasurable.comp_quasiMeasurePreserving (shifted_quasi i a ha)
  have hV' := hV.comp_quasiMeasurePreserving e.symm.measurePreserving.quasiMeasurePreserving
  have hm : AEStronglyMeasurable f volume := by
    simpa only [e, Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      hf.memLp.aestronglyMeasurable.comp_quasiMeasurePreserving e.measurePreserving.quasiMeasurePreserving
  have ht (y : Config n) : (fun x : Pos3 => (V ∘ e.symm) (assemble i (x,y))) =
      v ∘ (fun x => x - a y) := by
    funext x
    change V (e.symm (e ((Config.equivSplit i).symm (x,y)))) = _
    rw [e.symm_apply_apply]
    simp only [V, ← Config.equivSplit_fst, MeasurableEquiv.apply_symm_apply, Function.comp_apply]
  have he := hf.extend_estimate (p := 2) hV'
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hv.eLpNorm_ne_top)
    (exponent_pos hq).1.le (exponent_pos hq).2.le
    (smooth_absorb i hq hc hV' (fun y => by
      dsimp only
      rw [ht]
      exact ⟨hv.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (a y)).quasiMeasurePreserving,
        eLpNorm_comp_measurePreserving hv.aestronglyMeasurable (measurePreserving_sub_right volume _)⟩))
  change eLpNorm (V • f) 2 volume ≤ _
  rw [← eLpNorm_comp_measurePreserving (hV.smul hm) e.symm.measurePreserving,
    ← eLpNorm_comp_measurePreserving hm e.symm.measurePreserving]
  rw [show configWeakLaplacian f = weakLaplacian _ (f ∘ e.symm) ∘ e from rfl,
    eLpNorm_comp_measurePreserving hf.laplacian_memLp.aestronglyMeasurable e.measurePreserving]
  exact he

theorem coord_Lp_absorption_3N {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (i : Fin N) {v : Pos3 → ℝ}, MemLp v (ENNReal.ofReal q) volume →
      ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
        eLpNorm ((v ∘ particlePos i) • f) 2 volume ≤
          ENNReal.ofReal C * eLpNorm v (ENNReal.ofReal q) volume *
            eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q)) := by
  obtain ⟨C,hC,hc⟩ := agmon_3D_Lp_interp hq
  refine ⟨C,hC,fun {N} i {v} hv {f} hf => ?_⟩
  cases N with
  | zero => exact i.elim0
  | succ n =>
    simpa only [sub_zero, Function.comp_def] using
      shifted_absorb hq hc i (a := fun _ => 0) measurable_const hv hf

theorem pair_Lp_absorption_3N {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {i j : Fin N}, i ≠ j →
      ∀ {w : Pos3 → ℝ}, MemLp w (ENNReal.ofReal q) volume →
      ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
        eLpNorm ((fun X => w (particlePos i X - particlePos j X)) • f) 2 volume ≤
          ENNReal.ofReal C * eLpNorm w (ENNReal.ofReal q) volume *
            eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q)) := by
  obtain ⟨C,hC,hc⟩ := agmon_3D_Lp_interp hq
  refine ⟨C,hC,fun {N} {i j} hij {w} hw {f} hf => ?_⟩
  cases N with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨a,ha,he⟩ := pair_shift hij
    simp_rw [he]
    exact shifted_absorb hq hc i ha hw hf

end Lifting


section RelativeBound

private theorem absorb_scalar {C : ℝ≥0∞} (hc : C ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A B : ℝ≥0∞, C * A ^ a * B ^ b ≤
      ENNReal.ofReal η * B + ENNReal.ofReal K * A := by
  let t := ENNReal.ofReal η
  have ht : 0 < t := ENNReal.ofReal_pos.mpr hη
  have ht' : t ^ b ≠ 0 := (ENNReal.rpow_pos_of_nonneg ht hb.le).ne'
  let k := (C / t ^ b) ^ a⁻¹
  have hk : k ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.div_ne_top hc ht')
  have he : k ^ a * t ^ b = C := by
    unfold k
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ ha.ne', ENNReal.rpow_one,
      ENNReal.div_mul_cancel ht' (ENNReal.rpow_ne_top_of_nonneg hb.le ENNReal.ofReal_ne_top)]
  refine ⟨k.toReal, ENNReal.toReal_nonneg, fun A B => ?_⟩
  rw [ENNReal.ofReal_toReal hk]
  let S := t * B + k * A
  calc
    _ = (k * A) ^ a * (t * B) ^ b := by
      rw [← he, ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le]
      ac_rfl
    _ ≤ S ^ a * S ^ b := mul_le_mul' (ENNReal.rpow_le_rpow le_add_self ha.le)
      (ENNReal.rpow_le_rpow le_self_add hb.le)
    _ = S := by rw [← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le, hab, ENNReal.rpow_one]

theorem config_memLp_of_global {f : Config N → ℂ}
    (hf : IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm)) :
    MemLp f 2 volume ∧ MemLp (configWeakLaplacian f) 2 volume := by
  have ht := measurePreserving_configEquivEuclidean N
  exact ⟨by simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
    hf.memLp.comp_measurePreserving ht, hf.laplacian_memLp.comp_measurePreserving ht⟩

private theorem rel_bound {P : Config N → Pos3} (hP : QuasiMeasurePreserving P volume volume)
    {p : ℝ≥0∞} (hp : 2 < p) {v : Pos3 → ℝ} (hv : MemLp v p volume)
    (h : ∀ q : ℝ, 2 < q → MemLp v (ENNReal.ofReal q) volume →
      ∃ C : ℝ, ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
        eLpNorm ((v ∘ P) • f) 2 volume ≤ ENNReal.ofReal C * eLpNorm v (ENNReal.ofReal q) volume *
          eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q)))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
      MemLp ((v ∘ P) • f) 2 volume ∧ lpNorm ((v ∘ P) • f) 2 volume ≤
        η * lpNorm (configWeakLaplacian f) 2 volume + K * lpNorm f 2 volume := by
  have hm := hv.aestronglyMeasurable.comp_quasiMeasurePreserving hP
  suffices ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
      eLpNorm ((v ∘ P) • f) 2 volume ≤ ENNReal.ofReal η * eLpNorm (configWeakLaplacian f) 2 volume +
        ENNReal.ofReal K * eLpNorm f 2 volume by
    obtain ⟨K,hK,hb⟩ := this
    refine ⟨K,hK,fun {f} hf => ?_⟩
    obtain ⟨hf',hd⟩ := config_memLp_of_global hf
    have h₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := η)) hd.eLpNorm_ne_top
    have h₂ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K)) hf'.eLpNorm_ne_top
    have ht := ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩
    refine ⟨(hb hf).trans_lt (lt_top_iff_ne_top.mpr ht), ?_⟩
    have he := ENNReal.toReal_mono ht (hb hf)
    rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hη.le, ENNReal.toReal_ofReal hK] at he
    exact he
  by_cases ht : p = ⊤
  · subst p
    refine ⟨lpNorm v ⊤ volume, lpNorm_nonneg, fun {f} hf => le_trans ?_ le_add_self⟩
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hm.smul (config_memLp_of_global hf).1.aestronglyMeasurable)
    filter_upwards [hP.ae (ae_le_lpNorm_exponent_top hv)] with X hX
    change ‖v (P X) • f X‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  have hq : 2 < p.toReal := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) ht).mp (by simpa)
  have hv' : MemLp v (ENNReal.ofReal p.toReal) volume := by rwa [ENNReal.ofReal_toReal ht]
  obtain ⟨C,hC⟩ := h _ hq hv'
  obtain ⟨K,hK,hk⟩ := absorb_scalar
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hv'.eLpNorm_ne_top)
    (exponent_pos hq).1 (exponent_pos hq).2 (by ring) hη
  exact ⟨K,hK,fun hf => (hC hf).trans (hk _ _)⟩

theorem coord_Lp_infinitesimal_relBound (i : Fin N) {p : ℝ≥0∞} (hp : 2 < p)
    {v : Pos3 → ℝ} (hv : MemLp v p volume) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
      MemLp ((v ∘ particlePos i) • f) 2 volume ∧ lpNorm ((v ∘ particlePos i) • f) 2 volume ≤
        η * lpNorm (configWeakLaplacian f) 2 volume + K * lpNorm f 2 volume := by
  refine rel_bound (particle_quasi i) hp hv ?_ hη
  intro q hq hv'
  obtain ⟨C,_,hc⟩ := coord_Lp_absorption_3N hq
  exact ⟨C,fun hf => hc i hv' hf⟩

theorem pair_Lp_infinitesimal_relBound {i j : Fin N} (hij : i ≠ j) {p : ℝ≥0∞} (hp : 2 < p)
    {w : Pos3 → ℝ} (hw : MemLp w p volume) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
      MemLp ((fun X => w (particlePos i X - particlePos j X)) • f) 2 volume ∧
      lpNorm ((fun X => w (particlePos i X - particlePos j X)) • f) 2 volume ≤
        η * lpNorm (configWeakLaplacian f) 2 volume + K * lpNorm f 2 volume := by
  refine rel_bound (particle_pair_quasi hij) hp hw ?_ hη
  intro q hq hw'
  obtain ⟨C,_,hc⟩ := pair_Lp_absorption_3N hq
  exact ⟨C,fun hf => hc hij hw' hf⟩

end RelativeBound


section EnergyBounds

open scoped InnerProductSpace NNReal
open Metric

def dirichlet (u : Euclid d → ℂ) : ℝ :=
  ∑ i, ∫ x, ‖weakGrad d u i x‖ ^ 2

theorem dirichlet_nonneg (u : Euclid d → ℂ) : 0 ≤ dirichlet u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem energy_inner {u : Euclid d → ℂ} (hu : IsGlobalH2 d u) (z : Ltwo d × Ltwo d)
    (hz : ⇑z.1 =ᵐ[volume] u) (hl : ⇑z.2 =ᵐ[volume] weakLaplacian d u) :
    -⟪z.1,z.2⟫_ℝ = dirichlet u := by
  rw [dirichlet, hu.grad_energy, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hz, hl] with x hx hy
  rw [hx,hy]

private theorem smooth_energy {f : Euclid d → ℂ} (hf : ContDiff ℝ ∞ f) :
    dirichlet f = ∑ i, ∫ x, ‖coordDeriv i f x‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  have he : weakGrad _ f i =ᵐ[volume] coordDeriv i f :=
    (hasWeakPartialDerivEuclid_of_contDiff hf i).eq_rep
  filter_upwards [he] with x hx
  rw [hx]

private theorem extend_energy {u : Euclid d → ℂ} (hu : IsGlobalH2 d u)
    (T : Euclid d → ℂ → ℝ) (ht : ∀ x, Continuous (T x))
    (hm : ∀ f : Euclid d → ℂ, AEStronglyMeasurable f volume →
      AEStronglyMeasurable (fun x => T x (f x)) volume)
    {p : ℝ≥0∞} {B : ℝ → ℝ} (hb : Continuous B)
    (hs : ∀ f : Euclid d → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (fun x => T x (f x)) p volume ≤ ENNReal.ofReal (B (dirichlet f))) :
    eLpNorm (fun x => T x (u x)) p volume ≤ ENNReal.ofReal (B (dirichlet u)) := by
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (graph_dense hu)
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim.fst_nhds).exists_seq_tendsto_ae
  have he := (hlim.fst_nhds.inner (𝕜 := ℝ) hlim.snd_nhds).neg
  rw [energy_inner hu _ hu.memLp.coeFn_toLp hu.laplacian_memLp.coeFn_toLp] at he
  have hbound := ((ENNReal.continuous_ofReal.comp hb).tendsto _).comp (he.comp hns.tendsto_atTop)
  refine le_trans ?_ (le_of_eq hbound.liminf_eq)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => hm _ (Lp.aestronglyMeasurable (z (ns n)).1)) _
    (hm _ hu.memLp.aestronglyMeasurable) ?_).trans (liminf_le_liminf ?_)
  · filter_upwards [hae,hu.memLp.coeFn_toLp] with x hx heq
    exact ((ht x).tendsto _).comp (heq ▸ hx : Tendsto _ _ (𝓝 (u x)))
  filter_upwards with n
  obtain ⟨f,hf,hc,hv,hd⟩ := hz (ns n)
  change _ ≤ ENNReal.ofReal (B (-⟪(z (ns n)).1,(z (ns n)).2⟫_ℝ))
  rw [energy_inner (IsGlobalH2.of_contDiff hf hc) _ hv
    (hd.trans (weakLaplacian_of_contDiff hf).symm)]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (hs f hf hc)
  filter_upwards [hv] with x hx
  exact congrArg (T x) hx

private theorem general_op_sq (D : Euclid d →L[ℝ] ℂ) :
    ‖D‖ ^ 2 ≤ ∑ b, ‖D (EuclideanSpace.single b 1)‖ ^ 2 := by
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1
  apply D.opNorm_le_bound (Real.sqrt_nonneg _)
  intro v
  have hv := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv
  calc
    ‖D v‖ = ‖D (∑ b, v b • EuclideanSpace.single b 1)‖ := congrArg (fun z => ‖D z‖) hv.symm
    _ = ‖∑ b, v b • D (EuclideanSpace.single b 1)‖ := by simp
    _ ≤ ∑ b, ‖(v b) • D (EuclideanSpace.single b 1)‖ := norm_sum_le _ _
    _ = ∑ b, ‖D (EuclideanSpace.single b 1)‖ * ‖v b‖ := by simp [mul_comm]
    _ ≤ _ := by
      simpa only [← PiLp.norm_sq_eq_of_L2 _ v, Real.sqrt_sq (norm_nonneg v)] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => ‖D (EuclideanSpace.single b 1)‖)
          (fun b => ‖v b‖)

private theorem deriv_integral {f : Euclid d → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (i : Fin d) : Integrable (fun x => ‖coordDeriv i f x‖ ^ 2) volume :=
  ((coordDeriv_contDiff hf i).continuous.memLp_of_hasCompactSupport
    (coordDeriv_compact hs i)).integrable_norm_pow (by decide)

private theorem sobolev_energy {u : Euclid d → ℂ} (hu : IsGlobalH2 d u)
    {s : ℝ≥0} (hd : 0 < d) (hs : (s : ℝ)⁻¹ = 2⁻¹ - (d:ℝ)⁻¹) :
    eLpNorm u s volume ≤ ENNReal.ofReal
      ((eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Euclid d)) 2 : ℝ) *
        √(dirichlet u)) := by
  rw [← eLpNorm_norm u hu.memLp.aestronglyMeasurable]
  apply extend_energy hu (fun _ z => ‖z‖) (fun _ => continuous_norm) (fun _ h => h.norm)
    (B := fun t => _ * √t) (by fun_prop)
  intro f hf hfc
  rw [eLpNorm_norm f hf.continuous.aestronglyMeasurable]
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (hf.of_le (by simp)) hfc
    (p := 2) (p' := s) (by norm_num) (by simpa) (by simpa using hs)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
  apply mul_le_mul' le_rfl
  have hm : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  rw [← ofReal_lpNorm hm]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.le_sqrt lpNorm_nonneg (dirichlet_nonneg f)).mpr
  rw [lp_two_sq hm.aestronglyMeasurable, smooth_energy hf,
    ← integral_finsetSum _ (fun i _ => deriv_integral hf hfc i)]
  exact integral_mono ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (integrable_finsetSum _ (fun i _ => deriv_integral hf hfc i)) (fun x => general_op_sq _)


private def SmallForm (x : Euclid d) (V : Euclid d → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ U ∈ 𝓝 x, ∀ f : Euclid d → ℂ, IsGlobalH2 d f →
    Function.support f ⊆ U → Integrable (fun y => V y * ‖f y‖ ^ 2) volume ∧
      |∫ y, V y * ‖f y‖ ^ 2| ≤ η * dirichlet f

private theorem SmallForm.add {x : Euclid d} {V W : Euclid d → ℝ}
    (hv : SmallForm x V) (hw : SmallForm x W) : SmallForm x (V+W) := by
  intro η hη
  obtain ⟨U,hU,hu⟩ := hv _ (half_pos hη)
  obtain ⟨S,hS,hs⟩ := hw _ (half_pos hη)
  refine ⟨U ∩ S,inter_mem hU hS,fun f hf ht => ?_⟩
  obtain ⟨hi,hb⟩ := hu f hf (ht.trans inter_subset_left)
  obtain ⟨hj,hc⟩ := hs f hf (ht.trans inter_subset_right)
  simp only [Pi.add_apply, add_mul]
  rw [integral_add hi hj]
  exact ⟨hi.add hj,(abs_add_le _ _).trans ((add_le_add hb hc).trans_eq (by ring))⟩

private theorem small_sum {x : Euclid d} {ι : Type*} (s : Finset ι)
    (V : ι → Euclid d → ℝ) (hv : ∀ i ∈ s, SmallForm x (V i)) :
    SmallForm x (fun y => ∑ i ∈ s, V i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro η hη
    exact ⟨univ,univ_mem,fun f _ _ => by simpa using mul_nonneg hη.le (dirichlet_nonneg f)⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).add (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

private theorem SmallForm.scale {x : Euclid d} {V : Euclid d → ℝ}
    (hv : SmallForm x V) (c : ℝ) : SmallForm x (fun y => c * V y) := by
  intro η hη
  obtain ⟨U,hU,hu⟩ := hv (η / (|c| + 1)) (by positivity)
  refine ⟨U,hU,fun f hf ht => ?_⟩
  obtain ⟨hi,hb⟩ := hu f hf ht
  simp only [mul_assoc, integral_const_mul, abs_mul]
  refine ⟨hi.const_mul _, ?_⟩
  calc
    _ ≤ (|c| + 1) * (η / (|c| + 1) * dirichlet f) :=
      mul_le_mul (by linarith) hb (abs_nonneg _) (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

variable {n : ℕ}

/-- Integrability and the form bound follow together by integrating the three-dimensional
slice estimate over the spectator coordinates. -/
private theorem smooth_form (i : Fin (n+1)) {V : Euclid (3*(n+1)) → ℝ}
    (hm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hV : ∀ y : Config n, let v := fun x => V (assemble i (x,y))
      MemLp v (3/2) volume ∧ lpNorm v (3/2) volume ≤ M)
    {f : Euclid (3*(n+1)) → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    eLpNorm (fun x => V x * ‖f x‖ ^ 2) 1 volume ≤
      ENNReal.ofReal (M * sobolevConst3D ^ 2 * dirichlet f) := by
  let P := fun x => V x * ‖f x‖ ^ 2
  let e := assemble i
  let k := fun b : Fin 3 => configIndex (n+1) (i,b)
  let A := fun b x => ‖coordDeriv (k b) f x‖ ^ 2
  let C := M * sobolevConst3D ^ 2
  have hp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_configEquivEuclidean _).comp (Config.volume_preserving_equivSplit i).symm
  have hpm : AEStronglyMeasurable P volume := hm.mul (hf.continuous.norm.pow 2).aestronglyMeasurable
  have hpm' := hpm.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  have hi (b) : Integrable (A b ∘ e) (volume.prod volume) :=
    hp.integrable_comp_of_integrable (deriv_integral hf hs _)
  have hi' := (integrable_finsetSum Finset.univ fun b _ => (hi b).integral_prod_right).const_mul C
  have hpoint (y : Config n) : (∫ x, ‖P (e (x,y))‖) ≤
      C * ∑ b, ∫ x, A b (e (x,y)) := by
    obtain ⟨hv,hb⟩ := hV y
    have h := FormalChemPDE.smooth_slice_bound ((slice_smooth i hf y).of_le (by simp))
      (slice_compact i hs y) hv.norm
    change (∫ x, ‖V (e (x,y))‖ * ‖slice i f y x‖ ^ 2) ≤
      _ * sobolevConst3D ^ 2 * ∑ b, ∫ x, ‖coordDeriv b (slice i f y) x‖ ^ 2 at h
    rw [lpNorm_norm hv.aestronglyMeasurable] at h
    simp_rw [slice_deriv i hf] at h
    calc
      _ = ∫ x, ‖V (e (x,y))‖ * ‖slice i f y x‖ ^ 2 := by
        simp only [P, norm_mul, norm_pow, norm_norm, slice, e]
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hiP : Integrable (P ∘ e) (volume.prod volume) := by
    apply (integrable_prod_iff' hpm').mpr
    refine ⟨.of_forall fun y => ?_, hi'.mono' (hpm'.norm.comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right' ?_⟩
    · have hv := (hV y).1
      have hg : MemLp (fun x => ‖slice i f y x‖ ^ 2) 3 volume :=
        ((slice_smooth i hf y).continuous.norm.fun_pow 2).memLp_of_hasCompactSupport
          ((slice_compact i hs y).norm.comp_left (g := fun r : ℝ => r^2) (by norm_num))
      exact hv.integrable_mul hg
    · filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hpoint y
  have hP := (hp.integrable_comp hpm).mp hiP
  rw [← ofReal_lpNorm (memLp_one_iff_integrable.mpr hP), lpNorm_one_eq_integral_norm hpm]
  apply ENNReal.ofReal_le_ofReal
  rw [← hp.integral_comp e.toHomeomorph.measurableEmbedding]
  change (∫ z, ‖(P ∘ e) z‖ ∂volume.prod volume) ≤ _
  rw [integral_prod_symm _ hiP.norm]
  refine (integral_mono hiP.norm.integral_prod_right hi' hpoint).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun b _ => (hi b).integral_prod_right),
    smooth_energy hf]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM (sq_nonneg _))
  have hk : Function.Injective k := fun _ _ h => congrArg Prod.snd ((configIndex _).injective h)
  refine le_trans (le_of_eq ?_) (sum_inj_le hk (f := fun j => ∫ x, ‖coordDeriv j f x‖ ^ 2)
    (fun _ => by positivity))
  exact Finset.sum_congr rfl fun b _ => (integral_prod_symm _ (hi b)).symm.trans
    (hp.integral_comp e.toHomeomorph.measurableEmbedding (A b))


private theorem small_projection {p : ℝ≥0∞} (hp : 2 < p) {v : Pos3 → ℝ}
    (hv : LocallyMemLp v p volume) (i : Fin (n+1)) {P : Euclid (3*(n+1)) → Pos3}
    (hc : Continuous P) (hm : QuasiMeasurePreserving P volume volume)
    (ht : ∀ y : Config n, ∃ a, ∀ x, P (assemble i (x,y)) = x - a)
    (z : Euclid (3*(n+1))) : SmallForm z (v ∘ P) := by
  intro η hη
  let M := η / sobolevConst3D ^ 2
  have hM : 0 < M := div_pos hη (sq_pos_of_pos sobolevConst3D_pos)
  have hv' := hv.mono_exponent (show 3/2 ≤ p from le_trans (by rw [ENNReal.div_le_iff (by norm_num) (by finiteness)]; norm_num) hp.le)
  have h₁ := hv' (P z) 1 one_pos
  obtain ⟨δ,hδ,hd⟩ := h₁.eLpNorm_indicator_le (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (Or.inl (by finiteness))]; norm_num) (by finiteness)
    (ENNReal.ofReal_pos.mpr hM)
  obtain ⟨S,hS,ho,hμ⟩ := ({P z} : Set Pos3).exists_isOpen_lt_of_lt
    (μ := volume) δ (by simpa)
  let U := S ∩ ball (P z) 1
  have hU : MeasurableSet U := ho.measurableSet.inter measurableSet_ball
  let w := U.indicator v
  have hw : MemLp w (3/2) volume :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
      (h₁.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
  have hwM : lpNorm w (3/2) volume ≤ M := by
    have h := hd U hU.nullMeasurableSet
      ((Measure.restrict_le_self U).trans ((measure_mono inter_subset_left).trans hμ.le))
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet,
      Measure.restrict_restrict hU, inter_eq_self_of_subset_left (show U ⊆ ball (P z) 1 from
        inter_subset_right)] at h
    unfold lpNorm w
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hM.le)
  have hW := hw.aestronglyMeasurable.comp_quasiMeasurePreserving hm
  have hslice (y : Config n) : let g := fun x => (w ∘ P) (assemble i (x,y))
      MemLp g (3/2) volume ∧ lpNorm g (3/2) volume ≤ M := by
    obtain ⟨a,ha⟩ := ht y
    have he : (fun x => (w ∘ P) (assemble i (x,y))) = w ∘ fun x => x - a :=
      funext fun x => congrArg w (ha x)
    dsimp only
    rw [he]
    exact ⟨hw.comp_measurePreserving (measurePreserving_sub_right volume a),
      by unfold lpNorm; rw [eLpNorm_comp_measurePreserving hw.aestronglyMeasurable
        (measurePreserving_sub_right volume a)]; exact hwM⟩
  refine ⟨P ⁻¹' U,hc.continuousAt.preimage_mem_nhds
    (inter_mem (ho.mem_nhds (hS (mem_singleton _))) (ball_mem_nhds _ one_pos)), ?_⟩
  intro f hf hs
  have hb := extend_energy hf (fun x a => (w ∘ P) x * ‖a‖ ^ 2)
    (fun _ => by fun_prop) (fun _ h => hW.mul (h.norm.pow 2))
    (B := fun t => M * sobolevConst3D ^ 2 * t) (p := 1) (by fun_prop)
    (fun _ h c => smooth_form i hW hM.le hslice h c)
  have he : (fun x => (w ∘ P) x * ‖f x‖ ^ 2) = fun x => (v ∘ P) x * ‖f x‖ ^ 2 := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    · simp only [Function.comp_apply, w, indicator_of_mem (show P x ∈ U from hs hx)]
  rw [he, show M * sobolevConst3D ^ 2 = η from
    div_mul_cancel₀ _ (sq_pos_of_pos sobolevConst3D_pos).ne'] at hb
  have hi := memLp_one_iff_integrable.mp (hb.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg hη.le (dirichlet_nonneg _)),
    toReal_eLpNorm, lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at h
  exact (norm_integral_le_integral_norm _).trans h

private def totalV (N : ℕ) (v w : Pos3 → ℝ) (lam E : ℝ) (y : Euclid (3*N)) :=
  let X := (configEquivEuclidean N).symm y
  (∑ i, v (particlePos i X)) +
    lam * (∑ i, ∑ j ∈ Finset.Ioi i, w (particlePos i X - particlePos j X)) - E

private theorem total_small (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 2 < p)
    {v w : Pos3 → ℝ} (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    (lam E : ℝ) (z : Euclid (3*N)) : SmallForm z (totalV N v w lam E) := by
  cases N with
  | zero => omega
  | succ n =>
    let e := (configEquivEuclidean (n+1)).symm
    have ht (i : Fin (n+1)) (x : Pos3) (y : Config n) :
        e (assemble i (x,y)) = (Config.equivSplit i).symm (x,y) :=
      (configEquivEuclidean _).symm_apply_apply _
    have hcoord (i : Fin (n+1)) (g : Pos3 → ℝ) (hg : LocallyMemLp g p volume) :
        SmallForm z (fun y => g (particlePos i (e y))) := by
      refine small_projection hp hg i ((particlePos i).continuous.comp e.continuous)
        ((particle_quasi i).comp e.measurePreserving.quasiMeasurePreserving) ?_ z
      exact fun y => ⟨0, fun x => by simp [ht, ← Config.equivSplit_fst]⟩
    have hpair (i j : Fin (n+1)) (hij : i ≠ j) :
        SmallForm z (fun y => w (particlePos i (e y) - particlePos j (e y))) := by
      refine small_projection hp hw i (P := (fun X => particlePos i X - particlePos j X) ∘ e)
        (by fun_prop) ((particle_pair_quasi hij).comp e.measurePreserving.quasiMeasurePreserving) ?_ z
      obtain ⟨a,_,ha⟩ := pair_shift hij
      exact fun y => ⟨a y,fun x => by simp [ht, ha, ← Config.equivSplit_fst]⟩
    have h₁ := small_sum Finset.univ _ (fun i _ => hcoord i v hv)
    have h₂ := small_sum Finset.univ _ (fun i _ => small_sum (Finset.Ioi i) _
      (fun j hj => hpair i j (Finset.mem_Ioi.mp hj).ne))
    have h₃ := hcoord 0 (fun _ => -E) (fun x r _ => by
      have : IsFiniteMeasure (volume.restrict (ball x r)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      exact memLp_const _)
    unfold totalV
    simpa only [sub_eq_add_neg, Pi.add_def, e] using
      (h₁.add (h₂.scale lam)).add h₃


end EnergyBounds


section Caccioppoli

open scoped InnerProductSpace NNReal
open Metric

private theorem cutoff_bounds (d : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (z : Euclid d) (r : ℝ), 0 < r →
      ∃ χ : Euclid d → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        EqOn χ 1 (ball z r) ∧ tsupport χ ⊆ ball z (2*r) ∧
        (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ i x, ‖coordDeriv i χ x‖ ≤ 2*c/r) ∧
        ∀ x, ‖classicalLaplacian χ x‖ ≤ (d:ℝ) * (4*c/r^2) := by
  obtain ⟨c,hc,h⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Euclid d)
  refine ⟨c,hc,fun z r hr => ?_⟩
  obtain ⟨ψ,hψ,hb,h₁,hs,hg,hh⟩ := h z hr.le (show r < r+r/2 by linarith)
  let χ := Complex.ofRealCLM ∘ ψ
  have ht : tsupport χ ⊆ closedBall z (r+r/2) :=
    (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) ψ).trans hs
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hψ
  have hd (i : Fin d) : coordDeriv i χ =
      Complex.ofRealCLM ∘ fun x => ⟪gradient ψ x, EuclideanSpace.single i 1⟫_ℝ := by
    funext x
    unfold coordDeriv χ
    rw [(Complex.ofRealCLM.hasFDerivAt.comp x
      (hψ.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp [inner_gradient_left]
  have hgd : Differentiable ℝ (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (Euclid d)).symm.differentiable.comp
      ((hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp))
  have he (i : Fin d) : ‖(EuclideanSpace.single i 1 : Euclid d)‖ = 1 := by simp
  refine ⟨χ,hχ,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport χ) ht,
    fun x hx => ?_,ht.trans (closedBall_subset_ball (by linarith)),fun x => ?_,fun i x => ?_,
    fun x => ?_⟩
  · have hx' : ψ x = 1 := h₁ (ball_subset_closedBall hx)
    simp [χ,hx']
  · obtain ⟨hl,hu⟩ := hb (mem_range_self x)
    simpa [χ, abs_of_nonneg hl] using hu
  · rw [hd, Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [he, mul_one]
    exact (hg x).trans_eq (by ring_nf)
  unfold classicalLaplacian
  refine (norm_sum_le _ _).trans ?_
  have hi (i : Fin d) : ‖coordDeriv i (coordDeriv i χ) x‖ ≤ 4*c/r^2 := by
    let v : Euclid d := EuclideanSpace.single i 1
    have hd' := (hgd x).hasFDerivAt.inner ℝ (hasFDerivAt_const v x)
    rw [hd]
    unfold coordDeriv
    rw [(Complex.ofRealCLM.hasFDerivAt.comp x hd').fderiv,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    change ‖(fderivInnerCLM ℝ (gradient ψ x,v)) (fderiv ℝ (gradient ψ) x v,0)‖ ≤ _
    simp only [fderivInnerCLM_apply, inner_zero_right, zero_add]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right ((fderiv ℝ (gradient ψ) x).le_opNorm v) (norm_nonneg v)).trans ?_
    simp only [v,he,mul_one]
    exact (hh x).trans_eq (by ring_nf)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

private theorem cross_bound {a b u g h : ℂ} {D : ℝ} (hb : ‖b‖ ≤ D)
    (hh : h = a * g + b * u) :
    -2 * ⟪a*u,b*g⟫_ℝ ≤ (1/4:ℝ) * ‖h‖ ^ 2 + 6 * D^2 * ‖u‖^2 := by
  have he : ‖a*g‖ ≤ ‖h‖ + D * ‖u‖ := by
    rw [show a*g = h - b*u by rw [hh]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    gcongr
  have hD := (norm_nonneg b).trans hb
  have hi := (neg_le_abs _).trans (abs_real_inner_le_norm (a*u) (b*g))
  have hj : ‖a*u‖ * ‖b*g‖ ≤ D * ‖u‖ * (‖h‖ + D * ‖u‖) := by
    rw [show ‖a*u‖ * ‖b*g‖ = ‖b‖ * ‖u‖ * ‖a*g‖ by simp only [norm_mul]; ring]
    gcongr
  nlinarith only [hi.trans hj, sq_nonneg (‖h‖ / 2 - 2 * D * ‖u‖)]


private theorem localized_point {a u L : ℂ} {D H V : ℝ} (b g h : Fin d → ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ D) (hL : ‖L‖ ≤ H)
    (hh : ∀ i, h i = a * g i + b i * u) :
    -⟪a*u, a * ((2*V : ℝ) • u) + 2 * (∑ i, b i * g i) + L*u⟫_ℝ ≤
      -2 * (V * ‖a*u‖^2) + (1/4:ℝ) * (∑ i, ‖h i‖^2) +
        ((d:ℝ) * (6 * D^2) + H) * ‖u‖^2 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => cross_bound (hb i) (hh i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hl : -⟪a*u,L*u⟫_ℝ ≤ H * ‖u‖^2 := by
    refine ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ 1 * ‖u‖ * (H * ‖u‖) := by gcongr
      _ = _ := by ring
  rw [mul_smul_comm, two_mul (∑ i, b i * g i), inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_add_right, inner_sum]
  linarith only [hsum,hl]

private theorem grad_eq_on_ball {u χ : Euclid d → ℂ} (hu : IsLocalH2Euclid d u)
    (hχ : ContDiff ℝ ∞ χ) {z : Euclid d} {r : ℝ} (he : EqOn χ 1 (ball z r)) (i : Fin d) :
    weakGrad d (χ*u) i =ᵐ[volume.restrict (ball z r)] weakGrad d u i := by
  have ht : weakGrad d (χ*u) i =ᵐ[volume] χ * weakGrad d u i + coordDeriv i χ * u :=
    ((hu.first i).mul_smooth hχ).eq_rep
  filter_upwards [ae_restrict_of_ae ht, ae_restrict_mem measurableSet_ball] with x hx h
  have h₀ : χ =ᶠ[𝓝 x] fun _ => 1 := mem_of_superset (isOpen_ball.mem_nhds h) fun _ hy => he hy
  simp only [hx, Pi.add_apply, Pi.mul_apply, he h, Pi.one_apply, one_mul, coordDeriv,
    h₀.fderiv_eq, fderiv_const_apply, zero_apply, zero_mul, add_zero]

/-- Expand the energy of `χ * u` and absorb the first derivative term by Young's inequality. -/
private theorem localized_energy {u : Euclid d → ℂ} (hu : IsLocalH2Euclid d u)
    {V : Euclid d → ℝ} (hpde : ∀ᵐ x ∂volume, weakLaplacian d u x = (2 * V x) • u x)
    {z : Euclid d} {r c : ℝ} (hr : 0 < r) {χ : Euclid d → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (ht : tsupport χ ⊆ ball z (2*r))
    (ha : ∀ x, ‖χ x‖ ≤ 1) (hb : ∀ i x, ‖coordDeriv i χ x‖ ≤ 2*c/r)
    (hL : ∀ x, ‖classicalLaplacian χ x‖ ≤ (d:ℝ) * (4*c/r^2))
    (hi : Integrable (fun x => V x * ‖(χ*u) x‖ ^ 2) volume)
    (hv : |∫ x, V x * ‖(χ*u) x‖ ^ 2| ≤ (1/8) * dirichlet (χ*u)) :
    dirichlet (χ*u) ≤ (2 * d * (24*c^2 + 4*c)) / r^2 * ∫ x in ball z (2*r), ‖u x‖ ^ 2 := by
  let f := χ*u
  let S := ball z (2*r)
  let K := (d:ℝ) * (6 * (2*c/r)^2) + (d:ℝ) * (4*c/r^2)
  have hf : IsGlobalH2 d f := hu.mul_cutoff hχ hs
  let G := fun x => ∑ i, ‖weakGrad d f i x‖ ^ 2
  have hg (i) : Integrable (fun x => ‖weakGrad d f i x‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (hf.grad_memLp i).aestronglyMeasurable).mp (hf.grad_memLp i))
  have hG : Integrable G volume := integrable_finsetSum _ fun i _ => hg i
  have hU : Integrable (S.indicator (fun x => ‖u x‖ ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((memLp_two_iff_integrable_sq_norm (hu.memLp z (2*r) (by positivity)).aestronglyMeasurable).mp
        (hu.memLp z (2*r) (by positivity)))
  have hiL : Integrable (fun x => ⟪f x, weakLaplacian d f x⟫_ℝ) volume := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hf.memLp.toLp _) (hf.laplacian_memLp.toLp _)).congr ?_
    filter_upwards [hf.memLp.coeFn_toLp,hf.laplacian_memLp.coeFn_toLp] with x hx hy
    rw [hx,hy]
  have he (i) : weakGrad d f i =ᵐ[volume] χ * weakGrad d u i + coordDeriv i χ * u :=
    ((hu.first i).mul_smooth hχ).eq_rep
  have h := integral_mono_ae hiL.neg
    (((hi.const_mul (-2)).add (hG.const_mul (1/4))).add (hU.const_mul K))
  have hpoint : (-(fun x => ⟪f x, weakLaplacian d f x⟫_ℝ)) ≤ᵐ[volume]
      (fun x => -2 * (V x * ‖f x‖ ^ 2)) + (fun x => 1/4 * G x) +
        fun x => K * S.indicator (fun x => ‖u x‖ ^ 2) x := by
    filter_upwards [ae_all_iff.mpr he,hpde,weakLaplacian_mul_cutoff hu.toHasH2Derivatives hχ]
      with x hex hx hl
    simp only [Pi.neg_apply, Pi.add_apply]
    by_cases hxs : x ∈ S
    · rw [indicator_of_mem hxs]
      change -⟪χ x*u x, weakLaplacian d (χ*u) x⟫_ℝ ≤ _
      rw [hl,hx]
      exact localized_point (fun i => coordDeriv i χ x) (fun i => weakGrad d u i x)
        (fun i => weakGrad d f i x) (ha x) (fun i => hb i x) (hL x) (fun i => hex i)
    · have hzero : f x = 0 := by
        simp [f, image_eq_zero_of_notMem_tsupport (fun h => hxs (ht h))]
      simp only [hzero,inner_zero_left,neg_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
        mul_zero,zero_add,indicator_of_notMem hxs,add_zero]
      unfold G
      positivity
  specialize h hpoint
  simp only [Pi.neg_apply,Pi.add_apply] at h
  rw [integral_neg, ← hf.grad_energy, integral_add
    ((hi.const_mul (-2)).add (hG.const_mul (1/4)) |>.congr (EventuallyEq.rfl (f := fun x =>
      -2 * (V x * ‖(χ*u) x‖^2) + 1/4 * G x))) (hU.const_mul K),
    integral_add (hi.const_mul (-2)) (hG.const_mul (1/4)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator measurableSet_ball,
    show (∫ x, G x) = dirichlet f from integral_finsetSum _ (fun i _ => hg i)] at h
  have heK : 2 * d * (24*c^2 + 4*c) / r^2 = 2 * K := by unfold K; ring
  rw [heK]
  change dirichlet f ≤ _ at h
  change dirichlet f ≤ _
  change |∫ x, V x * ‖f x‖ ^ 2| ≤ _ at hv
  dsimp only [S,f] at *
  linarith only [h,(neg_le_abs _).trans hv]


private theorem local_cutoff_estimate {u : Euclid d → ℂ} (hu : IsLocalH2Euclid d u)
    {V : Euclid d → ℝ} (hpde : ∀ᵐ x ∂volume, weakLaplacian d u x = (2 * V x) • u x)
    {z : Euclid d} (hv : SmallForm z V) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ f : Euclid d → ℂ, IsGlobalH2 d f ∧ EqOn f u (ball z r) ∧
        (∀ i, weakGrad d f i =ᵐ[volume.restrict (ball z r)] weakGrad d u i) ∧
        dirichlet f ≤ C / r^2 * ∫ x in ball z (2*r), ‖u x‖ ^ 2 := by
  obtain ⟨U,hU,hsmall⟩ := hv (1/8) (by norm_num)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨c,hc,hcut⟩ := cutoff_bounds d
  refine ⟨2*d*(24*c^2+4*c)+1,R/2,by positivity,half_pos hR,fun r hr hrR => ?_⟩
  obtain ⟨χ,hχ,hs,he,ht,ha,hb,hL⟩ := hcut z r hr
  have hf := hu.mul_cutoff hχ hs
  have hsu : Function.support (χ*u) ⊆ U :=
    (Function.support_mul_subset_left χ u).trans ((subset_tsupport χ).trans
      (ht.trans ((ball_subset_ball (by linarith : 2*r ≤ R)).trans hsub)))
  obtain ⟨hi,hw⟩ := hsmall _ hf hsu
  refine ⟨χ*u,hf,fun x hx => by simp [he hx],grad_eq_on_ball hu hχ he,?_⟩
  refine (localized_energy hu hpde hr hχ hs ht ha hb hL hi hw).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)

private theorem residual_flat {u : Config N → ℂ} {v w : Pos3 → ℝ} {lam E : ℝ}
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0) :
    ∀ᵐ y ∂volume, weakLaplacian (3*N) (u ∘ (configEquivEuclidean N).symm) y =
      (2 * totalV N v w lam E y) • (u ∘ (configEquivEuclidean N).symm) y := by
  filter_upwards [(configEquivEuclidean N).symm.measurePreserving.quasiMeasurePreserving.ae hpde]
    with y hy
  simp only [schrodingerResidual, Pi.zero_apply, LinearIsometryEquiv.apply_symm_apply] at hy
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Function.comp_apply, totalV]
  linear_combination -2 * hy

private theorem ball_change (u : Config N → ℂ) (z : Config N) (r : ℝ) :
    (∫ y in ball (configEquivEuclidean N z) r, ‖(u ∘ (configEquivEuclidean N).symm) y‖^2) =
      ∫ X in ball z r, ‖u X‖^2 := by
  have he := (measurePreserving_configEquivEuclidean N).setIntegral_preimage_emb
    (configEquivEuclidean N).toHomeomorph.measurableEmbedding
    (fun y => ‖(u ∘ (configEquivEuclidean N).symm) y‖^2) (ball (configEquivEuclidean N z) r)
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
    (configEquivEuclidean N).isometry.preimage_ball] using he.symm

theorem caccioppoli_ball_bound {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp2 : 2 < p)
    {v w : Pos3 → ℝ} (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0) (X₀ : Config N) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      (∑ k, ∫ X in ball X₀ r, ‖configWeakGrad u k X‖ ^ 2) ≤
        C / r^2 * ∫ X in ball X₀ (2*r), ‖u X‖ ^ 2 := by
  let e := configEquivEuclidean N
  let g := u ∘ e.symm
  obtain ⟨C,R,hC,hR,h⟩ := local_cutoff_estimate hu.flat (residual_flat hpde)
    (total_small hN hp2 hv hw lam E (e X₀))
  refine ⟨C,R,hC,hR,fun r hr hrR => ?_⟩
  obtain ⟨f,hf,_,hg,he⟩ := h r hr hrR
  rw [ball_change] at he
  refine le_trans ?_ he
  unfold dirichlet
  rw [← (configIndex N).sum_comp]
  refine Finset.sum_le_sum fun k _ => ?_
  let j := configIndex N k
  have hi := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ‖weakGrad (3*N) g j y‖ ^ 2) (ball (e X₀) r)
  rw [e.isometry.preimage_ball] at hi
  have hfg : Integrable (fun y => ‖weakGrad (3*N) f j y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hf.grad_memLp j).aestronglyMeasurable).mp (hf.grad_memLp j)
  refine hi.trans_le (le_trans (le_of_eq (integral_congr_ae ?_))
    (setIntegral_le_integral hfg (.of_forall fun _ => sq_nonneg _)))
  filter_upwards [hg j] with x hx
  exact congrArg (fun a : ℂ => ‖a‖^2) hx.symm

end Caccioppoli


section Vanishing

open Metric
open scoped NNReal

private theorem dyadic_decay (m : ℝ → ℝ) (hn : ∀ r, 0 ≤ m r)
    (hm : ∀ a b, 0 < b → a ≤ b → m a ≤ m b) (k : ℕ)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), 2^k * m r ≤ m (2*r)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R → m r ≤ C * r^k := by
  obtain ⟨R,hR,hstep⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  change 0 < R at hR
  let C := (m (2*R)+1) / R^k
  have hc : 0 < C := div_pos (by linarith [hn (2*R)]) (by positivity)
  have aux (n : ℕ) (r : ℝ) (hr : 0 < r) (hrR : r ≤ 2*R) (hs : R ≤ 2^n * r) :
      m r ≤ C * r^k := by
    induction n generalizing r with
    | zero =>
      have hRr : R ≤ r := by simpa using hs
      calc
        m r ≤ m (2*R) := hm _ _ (by positivity) hrR
        _ ≤ m (2*R) + 1 := by linarith
        _ = C * R^k := (div_mul_cancel₀ _ (by positivity : R^k ≠ 0)).symm
        _ ≤ _ := by gcongr
    | succ n ih =>
      by_cases hr' : r ≤ R
      · have h₂ := ih (2*r) (by positivity) (by linarith) (by simpa only [pow_succ, mul_assoc] using hs)
        have h₁ : 2^k * m r ≤ m (2*r) := hstep ⟨hr,hr'⟩
        rw [mul_pow, mul_left_comm C] at h₂
        exact le_of_mul_le_mul_left (h₁.trans h₂) (by positivity)
      · exact ih r hr hrR ((not_le.mp hr').le.trans
          (le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))))
  refine ⟨C,R,hc,hR,fun r hr hrR => ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ)<2)
  exact aux n r hr (by linarith) ((div_lt_iff₀ hr).mp hn).le

private theorem density_point {u : Euclid d → ℂ} (hu : IsLocalH2Euclid d u)
    (hpos : 0 < volume {x | u x = 0}) :
    ∃ (z : Euclid d) (S : Set (Euclid d)), MeasurableSet S ∧ (∀ᵐ x ∂volume, x ∉ S → u x = 0) ∧
      Tendsto (fun r => volume.real (S ∩ closedBall z r) / r^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hm := hu.value.aestronglyMeasurable
  let S := {x | hm.mk u x ≠ 0}
  have hs : MeasurableSet S := (hm.measurable_mk (measurableSet_singleton 0)).compl
  have ht := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hs
  have hex : ∃ z ∉ S, Tendsto (fun r => volume (S ∩ closedBall z r) / volume (closedBall z r))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    by_contra h
    apply hpos.not_ge
    rw [← measure_empty (μ := (volume : Measure (Euclid d)))]
    apply measure_mono_ae
    filter_upwards [hm.ae_eq_mk,ht] with x hx htx
    intro hx0
    have hx' : x ∉ S := not_not.mpr (hx.symm.trans hx0)
    rw [indicator_of_notMem hx'] at htx
    exact (h ⟨x,hx',htx⟩).elim
  obtain ⟨z,_,hz⟩ := hex
  refine ⟨z,S,hs,hm.ae_eq_mk.mono (fun x hx h => hx.trans (not_not.mp h)),?_⟩
  let c := volume.real (ball (0 : Euclid d) 1)
  have hc : 0 < c := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne
  have hl := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz).mul_const c
  rw [ENNReal.toReal_zero,zero_mul] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [Function.comp_apply, ENNReal.toReal_div]
  change volume.real (S ∩ closedBall z r) / volume.real (closedBall z r) * c = _
  rw [Measure.addHaar_real_closedBall _ _ hr.le, finrank_euclideanSpace_fin]
  change _ / (_ * c) * c = _
  field_simp

private def sobConst (d : ℕ) : ℝ :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Euclid d)) 2

private theorem small_set_energy (hd : 3 ≤ d) {f : Euclid d → ℂ} (hf : IsGlobalH2 d f)
    {S : Set (Euclid d)} (ht : volume S ≠ ⊤) :
    (∫ y in S, ‖f y‖^2) ≤ sobConst d ^ 2 * dirichlet f * (volume.real S ^ (d:ℝ)⁻¹)^2 := by
  have hd' : (2:ℝ) < d := by exact_mod_cast hd
  have hm : 0 < (2:ℝ)⁻¹ - (d:ℝ)⁻¹ := sub_pos.mpr
    ((inv_lt_inv₀ (by linarith : (0:ℝ) < d) (by norm_num)).mpr hd')
  let s : ℝ≥0 := ⟨(2⁻¹ - (d:ℝ)⁻¹)⁻¹, by positivity⟩
  have he : (s : ℝ)⁻¹ = 2⁻¹ - (d:ℝ)⁻¹ := inv_inv _
  have h₂ : (2 : ℝ≥0∞) ≤ s := by
    rw [← ENNReal.coe_ofNat, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_ofNat]
    exact (le_inv_comm₀ (by norm_num) hm).mpr (sub_le_self _ (by positivity))
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h₂
    (hf.memLp.aestronglyMeasurable.restrict (s := S))
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
    one_div,one_div,he,sub_sub_cancel] at h
  have h' := h.trans (mul_le_mul' ((eLpNorm_mono_measure f Measure.restrict_le_self).trans
    (sobolev_energy hf (by omega) he)) le_rfl)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ht)) h'
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [← lp_two_sq hf.memLp.aestronglyMeasurable.restrict]
  refine (pow_le_pow_left₀ lpNorm_nonneg hreal 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (dirichlet_nonneg _)]
  rfl


private theorem density_energy (hd : 3 ≤ d) {u f : Euclid d → ℂ} (hf : IsGlobalH2 d f)
    {z : Euclid d} {r : ℝ} (hr : 0 < r) (hfu : EqOn f u (ball z r))
    {S : Set (Euclid d)} (hs : MeasurableSet S) (hu : ∀ᵐ x ∂volume, x ∉ S → u x = 0) :
    (∫ y in ball z r, ‖u y‖^2) ≤ sobConst d ^ 2 * dirichlet f *
      ((volume.real (S ∩ closedBall z r) / r^d) ^ (d:ℝ)⁻¹)^2 * r^2 := by
  have hz : ∀ᵐ x ∂volume.restrict (ball z r), x ∉ S → ‖f x‖^2 = 0 := by
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem measurableSet_ball] with x hx h
    exact fun h' => by simp [hfu h,hx h']
  have hi := (memLp_two_iff_integrable_sq_norm hf.memLp.aestronglyMeasurable).mp hf.memLp
  have ht : volume (S ∩ closedBall z r) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  have he : ((volume.real (S ∩ closedBall z r) / r^d) ^ (d:ℝ)⁻¹)^2 * r^2 =
      (volume.real (S ∩ closedBall z r) ^ (d:ℝ)⁻¹)^2 := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast hr.le (by omega), ← mul_pow, div_mul_cancel₀ _ hr.ne']
  rw [mul_assoc, he]
  rw [← setIntegral_congr_fun measurableSet_ball (f := fun x => ‖f x‖^2)
      (g := fun x => ‖u x‖^2) (fun x hx => congrArg (fun a : ℂ => ‖a‖^2) (hfu hx)),
    ← setIntegral_eq_integral_of_ae_compl_eq_zero hz, Measure.restrict_restrict hs]
  exact (setIntegral_mono_set (s := S ∩ ball z r) (t := S ∩ closedBall z r) hi.integrableOn (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun _ hx => ⟨hx.1,ball_subset_closedBall hx.2⟩)).trans (small_set_energy hd hf ht)

/-- The cutoff energy estimate lets us use the whole-space Sobolev inequality for complex
functions. The resulting squared density factor has exponent `2 / d`. -/
private theorem vanishing_flat (hd : 3 ≤ d) {u : Euclid d → ℂ} (hu : IsLocalH2Euclid d u)
    {V : Euclid d → ℝ} (hpde : ∀ᵐ x ∂volume, weakLaplacian d u x = (2 * V x) • u x)
    (hv : ∀ z, SmallForm z V) (hpos : 0 < volume {x | u x = 0}) :
    ∃ z : Euclid d, ∀ k : ℕ, ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → (∫ y in ball z r, ‖u y‖^2) ≤ C * r^k := by
  obtain ⟨z,S,hs,huS,ht⟩ := density_point hu hpos
  obtain ⟨C,R,hC,hR,hcut⟩ := local_cutoff_estimate hu hpde (hv z)
  refine ⟨z,fun k => ?_⟩
  let m := fun r => ∫ y in ball z r, ‖u y‖^2
  have hn (r) : 0 ≤ m r := integral_nonneg fun _ => sq_nonneg _
  refine dyadic_decay m hn ?_ k ?_
  · intro a b hb hab
    have hi := (memLp_two_iff_integrable_sq_norm (hu.memLp z b hb).aestronglyMeasurable).mp
      (hu.memLp z b hb)
    exact setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _)
      (.of_forall fun _ hx => ball_subset_ball hab hx)
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let A := fun r => ((volume.real (S ∩ closedBall z r) / r^d) ^ (d:ℝ)⁻¹)^2
  have hlim : Tendsto (fun r => 2^k * sobConst d ^ 2 * C * A r) (𝓝[>] 0) (𝓝 0) := by
    have hl := ((ht.rpow_const (p := (d:ℝ)⁻¹) (Or.inr (by positivity))).pow 2).const_mul
      (2^k * sobConst d ^ 2 * C)
    simpa only [Real.zero_rpow (by positivity : (d:ℝ)⁻¹ ≠ 0),zero_pow (by decide : 2 ≠ 0),
      mul_zero] using hl
  filter_upwards [hlim.eventually_lt_const one_pos,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hR)] with r hsmall hr hrR
  change 0 < r at hr
  obtain ⟨f,hf,hfu,_,he⟩ := hcut r hr (le_of_lt hrR)
  have hE := density_energy hd hf hr hfu hs huS
  calc
    2^k * m r ≤ 2^k * (sobConst d ^ 2 * dirichlet f * A r * r^2) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 2^k * (sobConst d ^ 2 * (C / r^2 * m (2*r)) * A r * r^2) := by
      have hA : 0 ≤ A r := sq_nonneg _
      gcongr
    _ = 2^k * sobConst d ^ 2 * C * A r * m (2*r) := by field_simp
    _ ≤ m (2*r) := mul_le_of_le_one_left (hn _) hsmall.le

theorem vanishes_infinite_order_of_pos_measure_zero_set
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0)
    (hpos : 0 < volume {X : Config N | u X = 0}) :
    ∃ X₀ : Config N, ∀ k : ℕ, ∃ C_k r_k : ℝ, 0 < C_k ∧ 0 < r_k ∧
      ∀ r : ℝ, 0 < r → r ≤ r_k →
        (∫ X in Metric.ball X₀ r, ‖u X‖ ^ 2) ≤ C_k * r ^ k := by
  let e := configEquivEuclidean N
  have hpos' : 0 < volume {y | (u ∘ e.symm) y = 0} := by
    exact hpos.trans_eq (e.symm.measurePreserving.measure_preimage_emb
      e.symm.toHomeomorph.measurableEmbedding {X | u X = 0}).symm
  obtain ⟨z,hz⟩ := vanishing_flat (d := 3*N) (by omega) hu.flat (residual_flat hpde)
    (total_small hN hp2 hv hw lam E) hpos'
  refine ⟨e.symm z, fun k => ?_⟩
  obtain ⟨C,R,hC,hR,h⟩ := hz k
  refine ⟨C,R,hC,hR,fun r hr hrR => ?_⟩
  rw [← ball_change, show configEquivEuclidean N (e.symm z) = z from e.apply_symm_apply z]
  exact h r hr hrR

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
            (∫ X in Metric.ball X₀ r, ‖u X‖ ^ 2) ≤ C * r ^ k := by
  intro hN p hp v w lam E hv hw u hu hpde hpos
  obtain ⟨X₀,h⟩ := vanishes_infinite_order_of_pos_measure_zero_set hN hp hv hw
    (lam := lam) (E := E) hu hpde hpos
  refine ⟨X₀,fun k => ?_⟩
  obtain ⟨C,R,_,hR,hk⟩ := h k
  exact ⟨C,R,hR,hk⟩

end Vanishing


section Subcritical

open Metric TauCeti
open scoped NNReal

/-- The ball estimate for a real Sobolev function with a zero set occupying at least half
the ball. The constant is independent of the centre, radius and zero set. -/
theorem sobolev_poincare_half_ball (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Euclid d) (r : ℝ), 0 < r →
      ∀ (S : Set (Euclid d)), MeasurableSet S → S ⊆ ball z r →
        volume.real (ball z r) / 2 ≤ volume.real S →
        ∀ u : W1p volume ⟨ball z r, isOpen_ball⟩ 2,
          ⇑(W1p.value u) =ᵐ[volume.restrict S] 0 →
          (∫ x in ball z r, ‖W1p.value u x‖ ^ 2) ≤ C * r^2 *
            (volume.real (ball z r \ S) / volume.real (ball z r)) ^ (d:ℝ)⁻¹ *
            ∫ x in ball z r, ‖W1p.gradient u x‖ ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hd' : (2:ℝ) < d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  let δ := (d:ℝ)⁻¹ / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hδd : δ < (d:ℝ)⁻¹ := half_lt_self (by positivity)
  have hδ' : δ < 2⁻¹ := hδd.trans ((inv_lt_inv₀ hdp (by norm_num)).mpr hd')
  let q : ℝ≥0 := ⟨(2⁻¹ - δ)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr hδ'.le)⟩
  have hq : (2:ℝ≥0∞) ≤ q := by
    rw [← ENNReal.coe_ofNat, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_ofNat]
    exact (le_inv_comm₀ (by norm_num) (sub_pos.mpr hδ')).mpr (sub_le_self _ hδ.le)
  have he : (2:ℝ≥0∞).toReal⁻¹ - (q : ℝ)⁻¹ = δ := by
    rw [ENNReal.toReal_ofNat, show (q : ℝ)⁻¹ = 2⁻¹ - δ from inv_inv _, sub_sub_cancel]
  let K := ((1 - δ) / ((d:ℝ)⁻¹ - δ)) ^ (1 - δ)
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  let C := 2 * (2 ^ d / (d:ℝ) * K)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C^2,by positivity, fun z r hr S hS hsub hhalf u hz => ?_⟩
  let B := ball z r
  let m := volume.real B
  let unitVol := volume.real (ball (0 : Euclid d) 1)
  have hm : 0 < m := measureReal_ball_pos volume z hr
  have hunitVol : 0 < unitVol := measureReal_ball_pos volume _ one_pos
  have hm' : m = r^d * unitVol := by
    unfold m B Measure.real
    rw [Measure.addHaar_ball_of_pos volume z hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hS0 : 0 < volume.real S := (half_pos hm).trans_le hhalf
  have hSne : volume S ≠ 0 := (ENNReal.toReal_pos_iff.mp hS0).1.ne'
  have hsp := W1p.eLpNorm_value_sub_setAverage_le_mul_measure_rpow_of_convex
    (by finiteness) (convex_ball z r) isBounded_ball hsub hSne hq he (by simpa using hδd) u
  have hav : (⨍ x in S, W1p.value u x ∂volume) = 0 :=
    (average_congr hz).trans (average_zero _)
  let A := diam B ^ d / (d:ℝ) * (K * unitVol ^ (1-(d:ℝ)⁻¹))
  have ha : 0 ≤ A := by unfold A; positivity
  simp only [hav,sub_zero,finrank_euclideanSpace_fin,Lp.eNorm_def] at hsp
  change eLpNorm (W1p.value u) q (volume.restrict B) ≤ ENNReal.ofReal A / volume S *
    volume B ^ ((d:ℝ)⁻¹ - δ) * eLpNorm (W1p.gradient u) 2 (volume.restrict B) at hsp
  have hconst : A / volume.real S * m ^ ((d:ℝ)⁻¹ - δ) ≤ C * r * m ^ (-δ) := by
    have h := TauCeti.diam_pow_div_mul_div_mul_rpow_le (n := d)
      (κ := (d:ℝ)⁻¹) (δ := δ) (mul_inv_cancel₀ hdp.ne') diam_nonneg
      (diam_ball (x := z) hr.le) hr hunitVol hK.le
    rw [← hm'] at h
    calc
      _ ≤ A / (m/2) * m ^ ((d:ℝ)⁻¹ - δ) := by gcongr
      _ = 2 * (A / m * m ^ ((d:ℝ)⁻¹ - δ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold C; ring)
  have hsmall : B \ S ⊆ B := sdiff_subset
  have hfin : volume (B \ S) ≠ ⊤ := ((measure_mono hsmall).trans_lt measure_ball_lt_top).ne
  have hval := (Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hsmall le_rfl)
  have hgr : MemLp (W1p.gradient u) 2 (volume.restrict (ball z r)) := Lp.memLp _
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hval.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.coe_toReal, one_div,one_div,he] at hH
  have hest := hH.trans (mul_le_mul' ((eLpNorm_mono_measure _
    (Measure.restrict_mono hsmall le_rfl)).trans hsp) le_rfl)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top hSne)
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hδd.le) measure_ball_lt_top.ne))
    hgr.eLpNorm_ne_top) (ENNReal.rpow_ne_top_of_nonneg hδ.le hfin)) hest
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal ha,
    ← ENNReal.toReal_rpow] at hreal
  let t := volume.real (B \ S)
  let G := lpNorm (W1p.gradient u) 2 (volume.restrict B)
  have ht : 0 ≤ t := measureReal_nonneg
  have hg : 0 ≤ G := lpNorm_nonneg
  have hbound : lpNorm (W1p.value u) 2 (volume.restrict (B \ S)) ≤
      C * r * (t/m)^δ * G := by
    refine hreal.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hg)
      (Real.rpow_nonneg ht δ)).trans_eq ?_)
    rw [Real.div_rpow ht hm.le, Real.rpow_neg hm.le]
    ring
  have hz' : ∀ᵐ x ∂volume.restrict B, x ∉ Sᶜ → ‖W1p.value u x‖^2 = 0 := by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hS).mp hz)] with x hx
    intro hn
    simp [hx (not_not.mp hn)]
  have heq : Sᶜ ∩ B = B \ S := by ext; simp [and_comm]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz', Measure.restrict_restrict hS.compl, heq,
    ← lp_two_sq hval.aestronglyMeasurable, ← lp_two_sq hgr.aestronglyMeasurable]
  refine (pow_le_pow_left₀ lpNorm_nonneg hbound 2).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast (div_nonneg ht hm.le),
    show δ * (↑(2:ℕ) : ℝ) = (d:ℝ)⁻¹ by unfold δ; norm_num]

end Subcritical

section Weighted

open Metric

private def WeightedBound (X₀ : Config N) (R q ε : ℝ) (V : Config N → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Config N → ℂ,
    IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
    (∀ᵐ X ∂volume, f X ≠ 0 → ‖X-X₀‖ ≤ R) →
    eLpNorm ((fun X => ‖X-X₀‖ ^ (-ε/2) * V X) • f) 2 volume ≤
      C * eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q))

variable {X₀ : Config N} {R q ε : ℝ}

private theorem WeightedBound.add {V W : Config N → ℝ}
    (hV : WeightedBound X₀ R q ε V) (hW : WeightedBound X₀ R q ε W) :
    WeightedBound X₀ R q ε (V+W) := by
  obtain ⟨A,hA,ha⟩ := hV
  obtain ⟨B,hB,hb⟩ := hW
  refine ⟨A+B, ENNReal.add_ne_top.mpr ⟨hA,hB⟩, fun f hf hs => ?_⟩
  have he : (fun X => ‖X-X₀‖ ^ (-ε/2) * (V+W) X) • f =
      (fun X => ‖X-X₀‖ ^ (-ε/2) * V X) • f + (fun X => ‖X-X₀‖ ^ (-ε/2) * W X) • f := by
    funext X
    change (‖X-X₀‖ ^ (-ε/2) * (V X + W X)) • f X =
      (‖X-X₀‖ ^ (-ε/2) * V X) • f X + (‖X-X₀‖ ^ (-ε/2) * W X) • f X
    rw [mul_add,add_smul]
  rw [he, add_mul, add_mul]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add (ha f hf hs) (hb f hf hs))

private theorem WeightedBound.scale {V : Config N → ℝ} (hV : WeightedBound X₀ R q ε V)
    (a : ℝ) : WeightedBound X₀ R q ε (fun X => a * V X) := by
  obtain ⟨A,hA,ha⟩ := hV
  refine ⟨‖a‖ₑ*A, ENNReal.mul_ne_top (by finiteness) hA, fun f hf hs => ?_⟩
  have he : (fun X => ‖X-X₀‖ ^ (-ε/2) * (a * V X)) • f =
      a • ((fun X => ‖X-X₀‖ ^ (-ε/2) * V X) • f) := by
    funext X
    change (‖X-X₀‖ ^ (-ε/2) * (a * V X)) • f X = a • (‖X-X₀‖ ^ (-ε/2) * V X) • f X
    rw [smul_smul, mul_left_comm]
  rw [he,eLpNorm_const_smul,mul_assoc (‖a‖ₑ*A),mul_assoc ‖a‖ₑ,← mul_assoc A]
  exact mul_le_mul' le_rfl (ha f hf hs)

private theorem weighted_sum {ι : Type*} (s : Finset ι) (V : ι → Config N → ℝ)
    (h : ∀ i ∈ s, WeightedBound X₀ R q ε (V i)) :
    WeightedBound X₀ R q ε (fun X => ∑ i ∈ s, V i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,ENNReal.zero_ne_top,fun f _ _ => by simp [show (fun _ : Config N => (0:ℝ)) = 0 from rfl]⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem weighted_lift {P : Config N → Pos3} (hP : QuasiMeasurePreserving P volume volume)
    {v g : Pos3 → ℝ} {s : Set Pos3} (hs : MeasurableSet s)
    (hm : AEStronglyMeasurable v (volume.restrict s))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict s))
    (hsub : ∀ X, ‖X-X₀‖ ≤ R → P X ∈ s)
    (hdom : ∀ᵐ X ∂volume, ‖X-X₀‖ ^ (-ε/2) * |v (P X)| ≤ g (P X))
    {C : ℝ} (hb : ∀ {w : Pos3 → ℝ}, MemLp w (ENNReal.ofReal q) volume →
      ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
        eLpNorm ((w ∘ P) • f) 2 volume ≤ ENNReal.ofReal C * eLpNorm w (ENNReal.ofReal q) volume *
          eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q))) :
    WeightedBound X₀ R q ε (v ∘ P) := by
  have hw := (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hg
  refine ⟨_,ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hw.eLpNorm_ne_top,fun f hf hsup => ?_⟩
  let t := fun X => ‖X-X₀‖ ^ (-ε/2)
  have ht : Measurable t := by unfold t; fun_prop
  have hv := (aestronglyMeasurable_indicator_iff hs).mpr hm
  have he : (fun X => t X * v (P X)) • f =ᵐ[volume]
      (fun X => t X * s.indicator v (P X)) • f := by
    filter_upwards [hsup] with X hx
    by_cases h : f X = 0
    · simp [h]
    · simp [indicator_of_mem (hsub X (hx h))]
  refine le_trans (le_of_eq (eLpNorm_congr_ae he)) (le_trans ?_ (hb hw hf))
  apply eLpNorm_mono_ae ((ht.aestronglyMeasurable.mul
    (hv.comp_quasiMeasurePreserving hP)).smul (config_memLp_of_global hf).1.aestronglyMeasurable)
  filter_upwards [hdom] with X hx
  change ‖(t X * s.indicator v (P X)) • f X‖ ≤ ‖s.indicator g (P X) • f X‖
  rw [norm_smul, norm_smul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases h : P X ∈ s
  · rw [indicator_of_mem h,indicator_of_mem h,Real.norm_of_nonneg
      (show 0 ≤ t X by unfold t; positivity),Real.norm_eq_abs,Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  · simp [indicator_of_notMem h]


/-- With the exponents fixed, one constant works for all test functions in the given ball.
The radius, centre and potentials may enter that constant. -/
theorem shifted_total_Lp_absorption_3N (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 2 < p)
    {v w : Pos3 → ℝ} (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    (lam E : ℝ) (hq : 2 < q) (hqa : q < effectiveExponent p) (he0 : 0 < ε)
    (he : ε < 6 * (1/q - 1/effectiveExponent p)) (X₀ : Config N) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Config N → ℂ, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
      (∀ᵐ X ∂volume, f X ≠ 0 → ‖X-X₀‖ ≤ R) →
      eLpNorm ((fun X => ‖X-X₀‖ ^ (-ε/2) * ((∑ i, v (particlePos i X)) +
        lam * ∑ i, ∑ j ∈ Finset.Ioi i, w (particlePos i X - particlePos j X) - E)) • f) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 volume ^ (1-3/(2*q)) *
        eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q)) := by
  obtain ⟨A,_,ha⟩ := coord_Lp_absorption_3N hq
  obtain ⟨B,_,hb⟩ := pair_Lp_absorption_3N hq
  have coord (i : Fin N) (g : Pos3 → ℝ) (hg : LocallyMemLp g p volume) :
      WeightedBound X₀ R q ε (g ∘ particlePos i) := by
    obtain ⟨hm,hd⟩ := shifted_coord_radial_memLp hp hg hq hqa he0 he X₀ i hR
    refine weighted_lift (particle_quasi i) measurableSet_ball
      (hg _ _ (by positivity)).aestronglyMeasurable hm ?_ hd (ha i)
    intro X hx
    rw [mem_ball,dist_eq_norm,← map_sub]
    exact (norm_particlePos_le i _).trans_lt (by linarith)
  have pair (i j : Fin N) (hij : i ≠ j) :
      WeightedBound X₀ R q ε (fun X => w (particlePos i X - particlePos j X)) := by
    obtain ⟨hm,hd⟩ := shifted_pair_radial_memLp hp hw hq hqa he0 he X₀ hij hR
    refine weighted_lift (particle_pair_quasi hij) measurableSet_ball
      (hw _ _ (by positivity)).aestronglyMeasurable hm ?_ hd (hb hij)
    intro X hx
    rw [mem_ball,dist_eq_norm]
    change ‖particlePos i X - particlePos j X - (particlePos i X₀ - particlePos j X₀)‖ < _
    rw [show particlePos i X - particlePos j X - (particlePos i X₀ - particlePos j X₀) =
      particlePos i (X-X₀) - particlePos j (X-X₀) by simp only [map_sub]; abel]
    refine (norm_particlePos_sub_le hij _).trans_lt ?_
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)]
  have h₁ := weighted_sum Finset.univ _ (fun i _ => coord i v hv)
  have h₂ := weighted_sum Finset.univ _ (fun i _ => weighted_sum (Finset.Ioi i) _
    (fun j hj => pair i j (Finset.mem_Ioi.mp hj).ne))
  have h₃ := coord ⟨0,hN⟩ (fun _ => -E) (fun x r _ => by
    have : IsFiniteMeasure (volume.restrict (ball x r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact memLp_const _)
  obtain ⟨K,hK,h⟩ := (h₁.add (h₂.scale lam)).add h₃
  refine ⟨K.toReal+1,by positivity,fun f hf hs => ?_⟩
  have hK' : K ≤ ENNReal.ofReal (K.toReal+1) :=
    (ENNReal.le_ofReal_iff_toReal_le hK (by positivity)).mpr (by linarith)
  simp only [sub_eq_add_neg,Pi.add_apply,Function.comp_apply] at h ⊢
  exact (h f hf hs).trans (mul_le_mul' (mul_le_mul' hK' le_rfl) le_rfl)

end Weighted

end FormalChemPDE.UCP
