/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The regularized vector-field divergence method is adapted from openai/math,
commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
lean/OAI/Analysis/CoulombRadii/FormDomain/RegularizedHardyField.lean and
lean/OAI/Analysis/CoulombRadii/FormDomain/HardyMollifier.lean (Apache-2.0).
Here the integration by parts acts on the squared spinor norm in configuration space.
-/
module

public import FormalChemPDE.ManyBody.SobolevH1
import all FormalChemPDE.ManyBody.SobolevH1
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.Interval.Finset.Fin

public section

noncomputable section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace FormalChemPDE

variable {N q : ℕ}

/-- The regularized radial vector field used in the three-dimensional Hardy inequality. -/
def regHardyField (ε : ℝ) (r : Pos3) : Pos3 := (‖r‖ ^ 2 + ε)⁻¹ • r

private theorem field_smooth {ε : ℝ} (hε : 0 < ε) (b : Fin 3) :
    ContDiff ℝ ∞ (fun r : Pos3 => regHardyField ε r b) :=
  (((contDiff_norm_sq ℝ).add contDiff_const).inv (fun r => (show ‖r‖^2 + ε ≠ 0 by positivity))).mul
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) b).contDiff

private theorem field_partial {ε : ℝ} (hε : 0 < ε) (b : Fin 3) (r : Pos3) :
    fderiv ℝ (fun x => regHardyField ε x b) r (EuclideanSpace.single b 1) =
      (‖r‖ ^ 2 + ε)⁻¹ - 2 * (r b)^2 / (‖r‖ ^ 2 + ε)^2 := by
  have hd := (hasStrictFDerivAt_norm_sq r).hasFDerivAt.add_const ε
  have hi := (hasFDerivAt_inv (show ‖r‖^2 + ε ≠ 0 by positivity)).comp r hd
  have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) b).hasFDerivAt (x := r)
  change fderiv ℝ (fun x : Pos3 => (‖x‖^2 + ε)⁻¹ * x b) r _ = _
  change (fderiv ℝ (fun x => ((fun y : ℝ => y⁻¹) ∘ fun t : Pos3 => ‖t‖^2 + ε) x *
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) b) x) r) _ = _
  rw [(hi.fun_mul hp).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply, EuclideanSpace.inner_single_right,
    EuclideanSpace.single, PiLp.proj_apply]
  ring

theorem regHardyField_divergence {ε : ℝ} (hε : 0 < ε) (r : Pos3) :
    (∑ b : Fin 3, fderiv ℝ (fun x => regHardyField ε x b) r (EuclideanSpace.single b 1)) =
      (‖r‖^2 + 3 * ε) / (‖r‖^2 + ε)^2 := by
  simp_rw [field_partial hε]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  field_simp [show ‖r‖^2 + ε ≠ 0 by positivity]
  ring

theorem regHardyField_divergence_ge {ε : ℝ} (hε : 0 < ε) (r : Pos3) :
    (‖r‖^2 + ε)⁻¹ ≤ ∑ b : Fin 3, fderiv ℝ (fun x => regHardyField ε x b) r
      (EuclideanSpace.single b 1) := by
  rw [regHardyField_divergence hε]
  have hd : 0 < ‖r‖^2 + ε := by positivity
  field_simp
  nlinarith

theorem regHardyField_sq_sum (ε : ℝ) (r : Pos3) :
    (∑ b : Fin 3, (regHardyField ε r b)^2) = ‖r‖^2 / (‖r‖^2 + ε)^2 := by
  rw [← EuclideanSpace.real_norm_sq_eq, regHardyField, norm_smul]
  simp [mul_pow, div_eq_inv_mul]

theorem regHardyField_sq_sum_le {ε : ℝ} (hε : 0 < ε) (r : Pos3) :
    (∑ b : Fin 3, (regHardyField ε r b)^2) ≤ (‖r‖^2 + ε)⁻¹ := by
  rw [regHardyField_sq_sum]
  have hd : 0 < ‖r‖^2 + ε := by positivity
  field_simp
  nlinarith

private abbrev direction (i : Fin N) (b : Fin 3) : Config N := EuclideanSpace.single (i,b) 1

private theorem particle_direction (i : Fin N) (b : Fin 3) :
    particlePos i (direction i b) = EuclideanSpace.single b 1 := by
  ext a
  simp [direction, EuclideanSpace.single]

private theorem relative_direction {i j : Fin N} (hij : i ≠ j) (b : Fin 3) :
    (particlePos i - particlePos j) (direction i b) = EuclideanSpace.single b 1 := by
  have hj : particlePos j (direction i b) = 0 := by
    ext a
    simp [direction, EuclideanSpace.single, hij.symm]
  simp [particle_direction, hj]

private theorem smooth_hardy (f : Config N → SpinSpace N q)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (i : Fin N)
    (L : Config N →L[ℝ] Pos3) (c : Pos3)
    (hL : ∀ b, L (direction i b) = EuclideanSpace.single b 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ X, (‖L X - c‖^2 + ε)⁻¹ * ‖f X‖^2 ≤
      4 * ∑ b, ∫ X, ‖fderiv ℝ f X (direction i b)‖^2 := by
  let r := fun X => L X - c
  let w := fun X => (‖r X‖^2 + ε)⁻¹
  let ρ := fun X => ‖f X‖^2
  let F := fun (b : Fin 3) X => regHardyField ε (r X) b
  let D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Fin 3) (g : Config N → E) :=
    fun X => fderiv ℝ g X (direction i b)
  have hr : ContDiff ℝ ∞ r := L.contDiff.sub contDiff_const
  have hw : Continuous w := (((hr.continuous.norm.pow 2).add continuous_const).inv₀
    fun X => (show ‖r X‖^2 + ε ≠ 0 by positivity))
  have hF (b) : ContDiff ℝ ∞ (F b) := (field_smooth hε b).comp hr
  have hρ : ContDiff ℝ ∞ ρ := hf.norm_sq ℝ
  have hsρ : HasCompactSupport ρ := hs.comp_left (g := fun y => ‖y‖^2) (by simp)
  have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Config N → E}
      (hg : ContDiff ℝ ∞ g) (b) : Continuous (D b g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hA (b) : Integrable (fun X => D b (F b) X * ρ X) :=
    ((hd (hF b) b).mul hρ.continuous).integrable_of_hasCompactSupport hsρ.mul_left
  have hB (b) : Integrable (fun X => F b X * D b ρ X) :=
    ((hF b).continuous.mul (hd hρ b)).integrable_of_hasCompactSupport
      (hsρ.fderiv_apply ℝ _).mul_left
  have hC (b) : Integrable (fun X => F b X ^ 2 * ρ X) :=
    (((hF b).continuous.pow 2).mul hρ.continuous).integrable_of_hasCompactSupport hsρ.mul_left
  have hG (b) : Integrable (fun X => ‖D b f X‖^2) := by
    have h₁ : Continuous (fun X => ‖D b f X‖^2) := (hd hf b).norm.pow 2
    apply h₁.integrable_of_hasCompactSupport
    exact (hs.fderiv_apply ℝ (direction i b)).comp_left (g := fun y : SpinSpace N q => ‖y‖^2) (by simp)
  have hipp (b) : (∫ X, F b X * D b ρ X) = -(∫ X, D b (F b) X * ρ X) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hA b) (hB b)
      (((hF b).continuous.mul hρ.continuous).integrable_of_hasCompactSupport hsρ.mul_left)
      (fun X _ => (hF b).differentiable (by simp) X) (fun X _ => hρ.differentiable (by simp) X)
  have hDF (b X) : D b (F b) X = fderiv ℝ (fun y => regHardyField ε y b) (r X)
      (EuclideanSpace.single b 1) := by
    have hh := ((field_smooth hε b).differentiable (by simp) (r X)).hasFDerivAt.comp X
      (L.hasFDerivAt.sub_const c)
    change (fderiv ℝ ((fun y => regHardyField ε y b) ∘ r) X) _ = _
    rw [hh.fderiv, ContinuousLinearMap.comp_apply, hL]
  have hpoint (b X) : (-2 : ℝ) * (F b X * D b ρ X) - F b X ^ 2 * ρ X ≤ 4 * ‖D b f X‖^2 := by
    have he : D b ρ X = 2 * inner ℝ (f X) (D b f X) := by
      change fderiv ℝ (fun y => ‖f y‖^2) X _ = _
      rw [((hf.differentiable (by simp) X).hasFDerivAt.norm_sq).fderiv]
      simp [D, two_mul]
    rw [he]
    have hp := sq_nonneg ‖F b X • f X + (2 : ℝ) • D b f X‖
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hp
    norm_num at hp
    dsimp [ρ]
    nlinarith
  let A := fun b X => 2 * (D b (F b) X * ρ X) - F b X ^ 2 * ρ X
  have hAi (b) : Integrable (A b) := ((hA b).const_mul 2).sub (hC b)
  calc
    _ ≤ ∫ X, ∑ b, A b X := by
      apply integral_mono ((hw.mul hρ.continuous).integrable_of_hasCompactSupport hsρ.mul_left)
        (integrable_finsetSum _ fun b _ => hAi b)
      intro X
      change w X * ρ X ≤ _
      simp only [A, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hDF]
      have h₁ := mul_le_mul_of_nonneg_right (regHardyField_divergence_ge hε (r X)) (sq_nonneg ‖f X‖)
      have h₂ := mul_le_mul_of_nonneg_right (regHardyField_sq_sum_le hε (r X)) (sq_nonneg ‖f X‖)
      dsimp [F, w, ρ]
      linarith
    _ = ∑ b, ∫ X, A b X := integral_finsetSum _ fun b _ => hAi b
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      have hh := integral_mono (((hB b).const_mul (-2)).sub (hC b)) ((hG b).const_mul 4) (hpoint b)
      dsimp only [A]
      rw [integral_sub ((hA b).const_mul 2) (hC b), integral_const_mul]
      simp only [Pi.sub_apply] at hh
      rw [integral_sub ((hB b).const_mul (-2)) (hC b), integral_const_mul, integral_const_mul,
        hipp] at hh
      linarith

theorem hardy3D_shifted_regularized (f : Config N → SpinSpace N q) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (i : Fin N) (c : Pos3) {ε : ℝ} (hε : 0 < ε) :
    ∫ X, (‖particlePos i X - c‖^2 + ε)⁻¹ * ‖f X‖^2 ≤
      4 * ∑ b : Fin 3, ∫ X, ‖fderiv ℝ f X (EuclideanSpace.single (i,b) 1)‖^2 :=
  smooth_hardy f hf hs i _ c (particle_direction i) hε

private theorem integral_sq_l2 (v : L2ManyBody N q) : (∫ X, ‖v X‖^2) = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem grad_nonneg (u : SobolevH1 N q) (i : Fin N) : 0 ≤ u.particleGradNormSq i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem grad_cont (i : Fin N) :
    Continuous (fun u : SobolevH1 N q => u.particleGradNormSq i) :=
  continuous_finsetSum _ fun b _ => (SobolevH1.weakDeriv (i,b)).continuous.norm.pow 2

/-- Fatou's lemma transfers the smooth bound along an a.e. convergent subsequence. -/
private theorem regularized_lintegral (u : SobolevH1 N q) (i : Fin N)
    (L : Config N →L[ℝ] Pos3) (c : Pos3)
    (hL : ∀ b, L (direction i b) = EuclideanSpace.single b 1) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ X, ENNReal.ofReal ((‖L X - c‖^2 + ε)⁻¹ * ‖u.toL2 X‖^2) ≤
      ENNReal.ofReal (4 * u.particleGradNormSq i) := by
  let w := fun X => (‖L X - c‖^2 + ε)⁻¹
  have hw : Continuous w := (((L.continuous.sub continuous_const).norm.pow 2).add
    continuous_const).inv₀ fun X => (show ‖L X - c‖^2 + ε ≠ 0 by positivity)
  let δ := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose f hf hs herr using fun n : ℕ =>
    dense_smoothCompactSupport_H1 u (show 0 < δ n by dsimp [δ]; positivity)
  let v := fun n => SobolevH1.ofSmoothCompact (f n) (hf n) (hs n)
  have hv : Tendsto v atTop (𝓝 u) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun n => norm_nonneg _) (fun n => (herr n).le))
  have hv₂ : Tendsto (fun n => (v n).toL2) atTop (𝓝 u.toL2) :=
    (SobolevH1.toL2.continuous.tendsto u).comp hv
  obtain ⟨k, hk, hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hv₂).exists_seq_tendsto_ae
  have hrep : ∀ᵐ X ∂volume, ∀ n, (v n).toL2 X = f n X :=
    ae_all_iff.mpr fun n => SobolevH1.ofSmoothCompact_toL2_ae _ _ _
  let F := fun n X => w X * ‖f (k n) X‖^2
  have hFi (n) : Integrable (F n) := by
    have hsq : HasCompactSupport (fun X => ‖f (k n) X‖^2) :=
      (hs (k n)).comp_left (g := fun y : SpinSpace N q => ‖y‖^2) (by simp)
    have hc : Continuous (F n) := hw.mul ((hf (k n)).continuous.norm.pow 2)
    exact hc.integrable_of_hasCompactSupport (hsq.mul_left (f := w))
  have hlim : ∀ᵐ X ∂volume, Tendsto (fun n => ENNReal.ofReal (F n X)) atTop
      (𝓝 (ENNReal.ofReal (w X * ‖u.toL2 X‖^2))) := by
    filter_upwards [hk', hrep] with X hx he
    change Tendsto (fun n => (v (k n)).toL2 X) _ _ at hx
    simp only [he] at hx
    exact (ENNReal.continuous_ofReal.tendsto _).comp (((hx.norm).pow 2).const_mul _)
  have hb (n) : (∫ X, F n X) ≤ 4 * (v (k n)).particleGradNormSq i := by
    apply (smooth_hardy (f (k n)) (hf _) (hs _) i L c hL hε).trans_eq
    apply congrArg (4 * ·)
    unfold SobolevH1.particleGradNormSq
    apply Finset.sum_congr rfl
    intro b _
    rw [← integral_sq_l2]
    exact integral_congr_ae ((SobolevH1.ofSmoothCompact_weakDeriv_ae (f (k n)) (hf _) (hs _)
      (i,b)).symm.mono fun X hx => congrArg (fun z => ‖z‖^2) hx)
  have hbound := (ENNReal.continuous_ofReal.tendsto _).comp
    ((((grad_cont i).tendsto u).comp (hv.comp hk.tendsto_atTop)).const_mul 4)
  calc
    _ = ∫⁻ X, liminf (fun n => ENNReal.ofReal (F n X)) atTop :=
      lintegral_congr_ae (hlim.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ X, ENNReal.ofReal (F n X)) atTop :=
      lintegral_liminf_le' fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hFi n).aemeasurable
    _ ≤ liminf (fun n => ENNReal.ofReal (4 * (v (k n)).particleGradNormSq i)) atTop := by
      apply liminf_le_liminf (.of_forall fun n => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (.of_forall fun X => by dsimp [F,w]; positivity)]
      exact ENNReal.ofReal_le_ofReal (hb n)
    _ = _ := hbound.liminf_eq

private theorem singular_hardy (u : SobolevH1 N q) (i : Fin N)
    (L : Config N →L[ℝ] Pos3) (c : Pos3)
    (hL : ∀ b, L (direction i b) = EuclideanSpace.single b 1)
    (hz : ∀ᵐ X ∂volume, L X - c ≠ 0) :
    Integrable (fun X => (‖L X - c‖^2)⁻¹ * ‖u.toL2 X‖^2) ∧
    ∫ X, (‖L X - c‖^2)⁻¹ * ‖u.toL2 X‖^2 ≤ 4 * u.particleGradNormSq i := by
  let s := fun X => ‖L X - c‖^2
  let δ := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  let F := fun n X => ENNReal.ofReal ((s X + δ n)⁻¹ * ‖u.toL2 X‖^2)
  let f := fun X => (s X)⁻¹ * ‖u.toL2 X‖^2
  have hs : Measurable s := ((L.continuous.sub continuous_const).norm.pow 2).measurable
  have hρ := (Lp.aestronglyMeasurable u.toL2).norm.pow 2
  have hf : AEStronglyMeasurable f volume := hs.inv.aestronglyMeasurable.mul hρ
  have hn : 0 ≤ᵐ[volume] f := .of_forall fun X => by dsimp [f,s]; positivity
  have hδ (n) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hm := lintegral_tendsto_of_tendsto_of_monotone (f := F)
    (F := fun X => ENNReal.ofReal (f X)) (μ := volume)
    (fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((hs.add measurable_const).inv.aemeasurable).mul hρ.aemeasurable)) (by
        apply Eventually.of_forall
        intro X m n hmn
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply inv_anti₀ (show 0 < s X + δ n by dsimp [s,δ]; positivity)
        apply add_le_add_right
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
      ) (by
        filter_upwards [hz] with X hx
        have hpos : s X ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
        have ht : Tendsto (fun n => s X + δ n) atTop (𝓝 (s X)) := by
          simpa using hδ₀.const_add (s X)
        exact (ENNReal.continuous_ofReal.tendsto _).comp ((ht.inv₀ hpos).mul_const _))
  have hbound := le_of_tendsto' hm (fun n => regularized_lintegral u i L c hL (hδ n))
  have hI : Integrable f := ⟨hf, (hasFiniteIntegral_iff_ofReal hn).mpr
    (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (grad_nonneg u i))).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hI hn]

private theorem shifted_result (u : SobolevH1 N q) (i : Fin N) (c : Pos3) :
    Integrable (fun X => (‖particlePos i X - c‖^2)⁻¹ * ‖u.toL2 X‖^2) ∧
    ∫ X, (‖particlePos i X - c‖^2)⁻¹ * ‖u.toL2 X‖^2 ≤ 4 * u.particleGradNormSq i := by
  apply singular_hardy u i _ c (particle_direction i)
  simpa only [ae_iff, not_not, sub_eq_zero] using volume_particlePos_eq_const i c

theorem hardy3D_shifted_integrable (u : SobolevH1 N q) (i : Fin N) (c : Pos3) :
    Integrable (fun X => (‖particlePos i X - c‖^2)⁻¹ * ‖u.toL2 X‖^2) volume :=
  (shifted_result u i c).1

theorem hardy3D_shifted (u : SobolevH1 N q) (i : Fin N) (c : Pos3) :
    ∫ X, (‖particlePos i X - c‖^2)⁻¹ * ‖u.toL2 X‖^2 ≤ 4 * u.particleGradNormSq i :=
  (shifted_result u i c).2

private theorem pair_result (u : SobolevH1 N q) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun X => (‖particlePos i X - particlePos j X‖^2)⁻¹ * ‖u.toL2 X‖^2) ∧
    ∫ X, (‖particlePos i X - particlePos j X‖^2)⁻¹ * ‖u.toL2 X‖^2 ≤ 4 * u.particleGradNormSq i := by
  have hz : ∀ᵐ X ∂volume, (particlePos i - particlePos j) X - 0 ≠ 0 := by
    simpa only [ae_iff, not_not, sub_zero, sub_apply, sub_eq_zero]
      using volume_particlePos_eq_particlePos hij
  simpa only [sub_zero, sub_apply] using
    singular_hardy u i _ 0 (relative_direction hij) hz

theorem hardy3D_pair_integrable (u : SobolevH1 N q) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun X => (‖particlePos i X - particlePos j X‖^2)⁻¹ * ‖u.toL2 X‖^2) volume :=
  (pair_result u hij).1

theorem hardy3D_pair (u : SobolevH1 N q) {i j : Fin N} (hij : i ≠ j) :
    ∫ X, (‖particlePos i X - particlePos j X‖^2)⁻¹ * ‖u.toL2 X‖^2 ≤ 4 * u.particleGradNormSq i :=
  (pair_result u hij).2

private theorem coulomb_from_hardy (u : SobolevH1 N q) (i : Fin N)
    (r : Config N → Pos3) (hr : Continuous r)
    (hi : Integrable (fun X => (‖r X‖^2)⁻¹ * ‖u.toL2 X‖^2))
    (hb : ∫ X, (‖r X‖^2)⁻¹ * ‖u.toL2 X‖^2 ≤ 4 * u.particleGradNormSq i) :
    Integrable (fun X => ‖r X‖⁻¹ * ‖u.toL2 X‖^2) ∧
    ∫ X, ‖r X‖⁻¹ * ‖u.toL2 X‖^2 ≤ 2 * Real.sqrt (u.particleGradNormSq i) * ‖u.toL2‖ := by
  let f := fun X => ‖r X‖⁻¹ • u.toL2 X
  have hf : MemLp f 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (hr.norm.measurable.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u.toL2))).mpr
    change Integrable (fun X => ‖‖r X‖⁻¹ • u.toL2 X‖^2) volume
    simpa only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow] using hi
  let v := hf.toLp f
  have he : (fun X => inner ℝ (v X) (u.toL2 X)) =ᵐ[volume] fun X => ‖r X‖⁻¹ * ‖u.toL2 X‖^2 :=
    hf.coeFn_toLp.mono fun X hx => by simp [v, hx, f, real_inner_smul_left]
  have hv : ‖v‖^2 = ∫ X, (‖r X‖^2)⁻¹ * ‖u.toL2 X‖^2 := by
    rw [← integral_sq_l2]
    apply integral_congr_ae
    exact hf.coeFn_toLp.mono fun X hx => by
      simp [v, hx, f, norm_smul, mul_pow]
  have hv' : ‖v‖ ≤ 2 * Real.sqrt (u.particleGradNormSq i) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hv, mul_pow, Real.sq_sqrt (grad_nonneg u i)]
    linarith
  refine ⟨(L2.integrable_inner v u.toL2 (𝕜 := ℝ)).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def]
  exact (real_inner_le_norm v u.toL2).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))

private theorem young_bound {I G B ε : ℝ} (hG : 0 ≤ G) (hε : 0 < ε)
    (hI : I ≤ 2 * Real.sqrt G * B) : I ≤ ε * G + ε⁻¹ * B^2 := by
  apply hI.trans
  apply (mul_le_mul_iff_right₀ hε).mp
  rw [mul_add, ← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε.ne', one_mul]
  nlinarith [sq_nonneg (ε * Real.sqrt G - B), Real.sq_sqrt hG,
    congrArg (fun x : ℝ => ε^2 * x) (Real.sq_sqrt hG)]

theorem coulomb_single_integrable (u : SobolevH1 N q) (i : Fin N) (c : Pos3) :
    Integrable (fun X => ‖particlePos i X - c‖⁻¹ * ‖u.toL2 X‖^2) volume :=
  (coulomb_from_hardy u i _ ((particlePos i).continuous.sub continuous_const)
    (hardy3D_shifted_integrable u i c) (hardy3D_shifted u i c)).1

theorem coulomb_single_sqrt_bound (u : SobolevH1 N q) (i : Fin N) (c : Pos3) :
    ∫ X, ‖particlePos i X - c‖⁻¹ * ‖u.toL2 X‖^2 ≤
      2 * Real.sqrt (u.particleGradNormSq i) * ‖u.toL2‖ :=
  (coulomb_from_hardy u i _ ((particlePos i).continuous.sub continuous_const)
    (hardy3D_shifted_integrable u i c) (hardy3D_shifted u i c)).2

theorem coulomb_single_eps_bound (u : SobolevH1 N q) (i : Fin N) (c : Pos3) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ X, ‖particlePos i X - c‖⁻¹ * ‖u.toL2 X‖^2 ≤
      ε * u.particleGradNormSq i + ε⁻¹ * ‖u.toL2‖^2 :=
  young_bound (grad_nonneg u i) hε (coulomb_single_sqrt_bound u i c)

theorem coulomb_pair_integrable (u : SobolevH1 N q) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun X => ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.toL2 X‖^2) volume :=
  (coulomb_from_hardy u i _ ((particlePos i).continuous.sub (particlePos j).continuous)
    (hardy3D_pair_integrable u hij) (hardy3D_pair u hij)).1

private theorem pair_eps_left (u : SobolevH1 N q) {i j : Fin N} (hij : i ≠ j) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.toL2 X‖^2 ≤
      ε * u.particleGradNormSq i + ε⁻¹ * ‖u.toL2‖^2 :=
  young_bound (grad_nonneg u i) hε
    (coulomb_from_hardy u i _ ((particlePos i).continuous.sub (particlePos j).continuous)
      (hardy3D_pair_integrable u hij) (hardy3D_pair u hij)).2

theorem coulomb_pair_eps_bound (u : SobolevH1 N q) {i j : Fin N} (hij : i ≠ j) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.toL2 X‖^2 ≤
      (ε / 2) * (u.particleGradNormSq i + u.particleGradNormSq j) + ε⁻¹ * ‖u.toL2‖^2 := by
  have hj := pair_eps_left u hij.symm hε
  simp_rw [norm_sub_rev (particlePos j _) (particlePos i _)] at hj
  linarith [pair_eps_left u hij hε]

private theorem inner_integrable (u v : SobolevH1 N q) (r : Config N → Pos3) (hr : Continuous r)
    (hu : Integrable (fun X => ‖r X‖⁻¹ * ‖u.toL2 X‖^2))
    (hv : Integrable (fun X => ‖r X‖⁻¹ * ‖v.toL2 X‖^2)) :
    Integrable (fun X => ‖r X‖⁻¹ • inner ℂ (u.toL2 X) (v.toL2 X)) := by
  apply (hu.add hv).mono'
    (hr.norm.measurable.inv.aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable u.toL2).inner (Lp.aestronglyMeasurable v.toL2)))
  apply Eventually.of_forall
  intro X
  change ‖‖r X‖⁻¹ • inner ℂ (u.toL2 X) (v.toL2 X)‖ ≤ _
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, Pi.add_apply, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_inner_le_norm (𝕜 := ℂ) (u.toL2 X) (v.toL2 X)).trans
  nlinarith [sq_nonneg (‖u.toL2 X‖ - ‖v.toL2 X‖), mul_nonneg (norm_nonneg (u.toL2 X)) (norm_nonneg (v.toL2 X))]

theorem coulomb_single_inner_integrable (u v : SobolevH1 N q) (i : Fin N) (c : Pos3) :
    Integrable (fun X => ‖particlePos i X - c‖⁻¹ • inner ℂ (u.toL2 X) (v.toL2 X)) volume :=
  inner_integrable u v _ ((particlePos i).continuous.sub continuous_const)
    (coulomb_single_integrable u i c) (coulomb_single_integrable v i c)

theorem coulomb_pair_inner_integrable (u v : SobolevH1 N q) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun X => ‖particlePos i X - particlePos j X‖⁻¹ • inner ℂ (u.toL2 X) (v.toL2 X)) volume :=
  inner_integrable u v _ ((particlePos i).continuous.sub (particlePos j).continuous)
    (coulomb_pair_integrable u hij) (coulomb_pair_integrable v hij)

private theorem sum_upper_swap (f : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, f i j) =
      ∑ j : Fin N, ∑ i ∈ Finset.Iio j, f i j :=
  Finset.sum_comm' fun i j => by simp

private theorem sum_pair_grads (g : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (g i + g j)) =
      ((N - 1 : ℕ) : ℝ) * ∑ i, g i := by
  simp only [Finset.sum_add_distrib]
  rw [sum_upper_swap (fun _ j => g j), ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Ioi, Fin.card_Iio, ← add_mul, ← Nat.cast_add]
  rw [Nat.sub_add_cancel (show i.val ≤ N - 1 by omega)]

private theorem sum_pair_const (B : ℝ) :
    (∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, B) = (Nat.choose N 2 : ℝ) * B := by
  rw [sum_upper_swap (fun _ _ => B)]
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id, Nat.choose_two_right]

theorem coulomb_repulsion_eps_bound_sharp (u : SobolevH1 N q) {ε : ℝ} (hε : 0 < ε) :
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.toL2 X‖^2) ≤
      (ε * ((N - 1 : ℕ) : ℝ) / 2) * u.gradNormSq +
        (ε⁻¹ * (Nat.choose N 2 : ℝ)) * ‖u.toL2‖^2 := by
  calc
    _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        ((ε / 2) * (u.particleGradNormSq i + u.particleGradNormSq j) + ε⁻¹ * ‖u.toL2‖^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
        coulomb_pair_eps_bound u (Finset.mem_Ioi.mp hj).ne hε
    _ = _ := by
      let g := fun (i j : Fin N) => u.particleGradNormSq i + u.particleGradNormSq j
      change (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ((ε / 2) * g i j + ε⁻¹ * ‖u.toL2‖^2)) = _
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pair_const]
      dsimp only [g]
      rw [sum_pair_grads, ← SobolevH1.gradNormSq_eq_sum_particleGradNormSq]
      ring

theorem coulomb_repulsion_form_bound_sharp (u : SobolevH1 N q) :
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.toL2 X‖^2) ≤
      (((N - 1 : ℕ) : ℝ) / 2) * u.gradNormSq + (Nat.choose N 2 : ℝ) * ‖u.toL2‖^2 := by
  simpa using coulomb_repulsion_eps_bound_sharp u (ε := 1) zero_lt_one

theorem coulomb_repulsion_form_bound (u : SobolevH1 N q) :
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.toL2 X‖^2) ≤
      ((N - 1 : ℕ) : ℝ) * u.gradNormSq + (Nat.choose N 2 : ℝ) * ‖u.toL2‖^2 := by
  apply (coulomb_repulsion_form_bound_sharp u).trans
  apply add_le_add_left
  have hG : 0 ≤ u.gradNormSq := by
    rw [SobolevH1.gradNormSq_eq_sum_particleGradNormSq]
    exact Finset.sum_nonneg fun i _ => grad_nonneg u i
  have hn : 0 ≤ ((N - 1 : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hG

theorem nuclear_attraction_eps_bound {M : ℕ} (u : SobolevH1 N q)
    (Z : Fin M → ℝ) (R : Fin M → Pos3) {η : ℝ} (hη : 0 < η) :
    (∑ j : Fin N, ∑ a : Fin M, |Z a| * ∫ X, ‖particlePos j X - R a‖⁻¹ * ‖u.toL2 X‖^2) ≤
      η * u.gradNormSq + ((N : ℝ) * (∑ a : Fin M, |Z a|)^2 / η) * ‖u.toL2‖^2 := by
  let T := ∑ a : Fin M, |Z a|
  have hj (j : Fin N) :
      (∑ a : Fin M, |Z a| * ∫ X, ‖particlePos j X - R a‖⁻¹ * ‖u.toL2 X‖^2) ≤
        η * u.particleGradNormSq j + η⁻¹ * (T * ‖u.toL2‖)^2 := by
    apply young_bound (grad_nonneg u j) hη
    calc
      _ ≤ ∑ a : Fin M, |Z a| * (2 * Real.sqrt (u.particleGradNormSq j) * ‖u.toL2‖) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (coulomb_single_sqrt_bound u j (R a)) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; dsimp [T]; ring
  apply (Finset.sum_le_sum (fun j _ => hj j)).trans_eq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← SobolevH1.gradNormSq_eq_sum_particleGradNormSq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [T]
  ring

theorem nuclear_attraction_quarter_bound {M : ℕ} (u : SobolevH1 N q)
    (Z : Fin M → ℝ) (R : Fin M → Pos3) :
    (∑ j : Fin N, ∑ a : Fin M, |Z a| * ∫ X, ‖particlePos j X - R a‖⁻¹ * ‖u.toL2 X‖^2) ≤
      (1 / 4 : ℝ) * u.gradNormSq + (4 * (N : ℝ) * (∑ a : Fin M, |Z a|)^2) * ‖u.toL2‖^2 := by
  apply (nuclear_attraction_eps_bound u Z R (η := 1/4) (by norm_num)).trans_eq
  ring

end FormalChemPDE
