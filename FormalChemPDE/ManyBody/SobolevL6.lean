/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.ManyBody.SobolevH1
import all FormalChemPDE.ManyBody.SobolevH1
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace FormalChemPDE

/-- A dimension-three Sobolev constant common to all real Hilbert targets. -/
def sobolevConst3D : ℝ :=
  (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Pos3) 2 : ℝ) + 1

theorem sobolevConst3D_pos : 0 < sobolevConst3D := by
  unfold sobolevConst3D
  positivity

theorem sobolev3D_smooth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Pos3 → H} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    eLpNorm f 6 volume ≤ ENNReal.ofReal sobolevConst3D * eLpNorm (fderiv ℝ f) 2 volume := by
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Pos3) hf hs
    (p := 2) (p' := 6) (by norm_num) (by simp) (by norm_num)
  apply le_trans (by simpa using h)
  gcongr
  simp [sobolevConst3D, ENNReal.ofReal_add]

variable {n q : ℕ}

/-- Squared norm of the spin-valued wavefunction integrated over the spectator coordinates. -/
@[expose] def sliceL2Sq (Φ : L2ManyBody (n+1) q) (j : Fin (n+1)) (x : Pos3) : ℝ :=
  ∫ y : Config n, ‖Φ ((Config.equivSplit j).symm (x,y))‖ ^ 2

theorem sliceL2Sq_nonneg (Φ : L2ManyBody (n+1) q) (j : Fin (n+1)) (x : Pos3) :
    0 ≤ sliceL2Sq Φ j x := integral_nonneg fun _ => sq_nonneg _

private theorem split_sq_integrable (Φ : L2ManyBody (n+1) q) (j : Fin (n+1)) :
    Integrable (fun z : Pos3 × Config n => ‖Φ ((Config.equivSplit j).symm z)‖ ^ 2)
      (volume.prod volume) :=
  ((Config.volume_preserving_equivSplit j).symm.integrable_comp_emb (Config.equivSplit j).symm.measurableEmbedding).2
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φ)).1 (Lp.memLp Φ))

theorem sliceL2Sq_integrable (Φ : L2ManyBody (n+1) q) (j : Fin (n+1)) :
    Integrable (sliceL2Sq Φ j) volume := (split_sq_integrable Φ j).integral_prod_left

/-- Real potentials modulo almost-everywhere equality. -/
def PotentialSpaceV : Submodule ℝ (Pos3 →ₘ[volume] ℝ) where
  carrier := {h | ∃ b d : Pos3 → ℝ, MemLp b (3/2) volume ∧ MemLp d ⊤ volume ∧ ⇑h =ᵐ[volume] b + d}
  zero_mem' := ⟨0, 0, MemLp.zero, MemLp.zero, by simpa using (AEEqFun.coeFn_zero (α := Pos3) (β := ℝ) (μ := volume))⟩
  add_mem' := by
    rintro f g ⟨b, d, hb, hd, he⟩ ⟨b', d', hb', hd', he'⟩
    refine ⟨b+b', d+d', hb.add hb', hd.add hd', ?_⟩
    filter_upwards [AEEqFun.coeFn_add f g, he, he'] with x hx h h'
    simp_all only [Pi.add_apply]
    ring
  smul_mem' := by
    rintro c f ⟨b, d, hb, hd, he⟩
    refine ⟨c • b, c • d, hb.const_smul c, hd.const_smul c, ?_⟩
    filter_upwards [AEEqFun.coeFn_smul c f, he] with x hx h
    simpa only [Pi.smul_apply, Pi.add_apply, smul_add] using hx.trans (congrArg (c • ·) h)

theorem mem_PotentialSpaceV_iff (h : Pos3 →ₘ[volume] ℝ) :
    h ∈ PotentialSpaceV ↔ ∃ b d : Pos3 → ℝ, MemLp b (3/2) volume ∧ MemLp d ⊤ volume ∧
      ⇑h =ᵐ[volume] b + d := Iff.rfl

namespace PotentialSpaceV

instance instCoeFun : CoeFun PotentialSpaceV (fun _ => Pos3 → ℝ) := ⟨fun h => ⇑h.val⟩

def ofMemLpThreeHalves (b : Pos3 → ℝ) (hb : MemLp b (3/2) volume) : PotentialSpaceV :=
  ⟨AEEqFun.mk b hb.aestronglyMeasurable, b, 0, hb, MemLp.zero, by simpa using AEEqFun.coeFn_mk b hb.aestronglyMeasurable⟩

def ofMemLpTop (d : Pos3 → ℝ) (hd : MemLp d ⊤ volume) : PotentialSpaceV :=
  ⟨AEEqFun.mk d hd.aestronglyMeasurable, 0, d, MemLp.zero, hd, by simpa using AEEqFun.coeFn_mk d hd.aestronglyMeasurable⟩

def const (c : ℝ) : PotentialSpaceV := ofMemLpTop _ (memLp_top_const c)

theorem ofMemLpThreeHalves_ae (b : Pos3 → ℝ) (hb : MemLp b (3/2) volume) :
    ⇑(ofMemLpThreeHalves b hb) =ᵐ[volume] b := AEEqFun.coeFn_mk _ _

theorem ofMemLpTop_ae (d : Pos3 → ℝ) (hd : MemLp d ⊤ volume) :
    ⇑(ofMemLpTop d hd) =ᵐ[volume] d := AEEqFun.coeFn_mk _ _

theorem const_ae (c : ℝ) : ⇑(const c) =ᵐ[volume] fun _ => c := ofMemLpTop_ae _ _

private theorem invNorm_mem (R : Pos3) :
    AEEqFun.mk (fun x : Pos3 => ‖x - R‖⁻¹) (by fun_prop) ∈ PotentialSpaceV := by
  let f := fun x : Pos3 => ‖x‖⁻¹
  let s := Metric.closedBall (0 : Pos3) 1
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hnear : MemLp (s.indicator f) (3/2) volume := by
    rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet,
      ← integrable_norm_rpow_iff hm.aestronglyMeasurable.restrict (by norm_num) (by finiteness)]
    refine IntegrableOn.mono_set (t := Metric.ball (0 : Pos3) 2) ?_
      (Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3/2) (by simp) (by norm_num)
      _ (by fun_prop)
    apply Eventually.of_forall
    intro x
    simp [f, Real.norm_eq_abs, abs_of_nonneg, Real.rpow_nonneg,
      Real.inv_rpow (norm_nonneg x), Real.rpow_neg (norm_nonneg x), ENNReal.toReal_div]
  have hfar : MemLp (sᶜ.indicator f) ⊤ volume := by
    refine memLp_top_of_bound (hm.indicator measurableSet_closedBall.compl).aestronglyMeasurable 1 ?_
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_notMem, hx]
    · rw [Set.indicator_of_mem (Set.mem_compl hx)]
      have hx' : 1 < ‖x‖ := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hx
      simpa [f] using inv_le_one_of_one_le₀ hx'.le
  have ht := measurePreserving_add_right (volume : Measure Pos3) (-R)
  refine ⟨_, _, hnear.comp_measurePreserving ht, hfar.comp_measurePreserving ht, ?_⟩
  filter_upwards [AEEqFun.coeFn_mk (fun x : Pos3 => ‖x - R‖⁻¹) (μ := volume) (by fun_prop)] with x hx
  rw [hx]
  simp [Function.comp_apply, sub_eq_add_neg, f]

def invNorm (R : Pos3) : PotentialSpaceV := ⟨_, invNorm_mem R⟩

theorem invNorm_ae (R : Pos3) : ⇑(invNorm R) =ᵐ[volume] fun x => ‖x-R‖⁻¹ :=
  AEEqFun.coeFn_mk _ _

end PotentialSpaceV

@[expose] def Mk_4E1 (n : ℕ) (bNormL32 dNormLinf lam E : ℝ) : ℝ :=
  max (1 / 2 + sobolevConst3D ^ 2 * bNormL32 + lam * (n : ℝ))
    (((n + 1 : ℕ) : ℝ) * dNormLinf + lam * (((n : ℝ) + 1) * n / 2) + |E|)

private def splitLinear (j : Fin (n+1)) : Config (n+1) ≃L[ℝ] Pos3 × Config n :=
  LinearEquiv.toContinuousLinearEquiv
    { (Config.equivSplit j).toEquiv with
      map_add' := fun u v => by
        change Config.equivSplit j (u+v) = Config.equivSplit j u + Config.equivSplit j v
        apply Prod.ext
        · simp
        · apply PiLp.ext; rintro ⟨i,b⟩; simp
      map_smul' := fun c v => by
        change Config.equivSplit j (c • v) = c • Config.equivSplit j v
        apply Prod.ext
        · simp
        · apply PiLp.ext; rintro ⟨i,b⟩; simp }

private theorem split_single (j : Fin (n+1)) (b : Fin 3) :
    (splitLinear j).symm (EuclideanSpace.single b 1, 0) = EuclideanSpace.single (j,b) 1 := by
  apply (splitLinear j).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (_, _) = Config.equivSplit j _
  apply Prod.ext
  · apply PiLp.ext
    intro k
    simp [EuclideanSpace.single]
  · apply PiLp.ext
    rintro ⟨i,k⟩
    simp [EuclideanSpace.single, Fin.succAbove_ne]

private theorem opNorm_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Pos3 →L[ℝ] H) : ‖D‖ ^ 2 ≤ ∑ b : Fin 3, ‖D (EuclideanSpace.single b 1)‖ ^ 2 := by
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1
  apply D.opNorm_le_bound (Real.sqrt_nonneg _)
  intro v
  have hv := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv
  calc
    ‖D v‖ = ‖∑ b, v b • D (EuclideanSpace.single b 1)‖ := by
      calc
        _ = ‖D (∑ b, v b • EuclideanSpace.single b 1)‖ := congrArg (fun z => ‖D z‖) hv.symm
        _ = _ := by simp
    _ ≤ ∑ b, ‖(v b) • D (EuclideanSpace.single b 1)‖ := norm_sum_le _ _
    _ = ∑ b, ‖D (EuclideanSpace.single b 1)‖ * ‖v b‖ := by simp [norm_smul, mul_comm]
    _ ≤ _ := by
      simpa only [← PiLp.norm_sq_eq_of_L2 _ v, Real.sqrt_sq (norm_nonneg v)] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => ‖D (EuclideanSpace.single b 1)‖)
          (fun b => ‖v b‖)

private theorem normSq_lpNorm {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {μ : Measure α} {f : α → H} (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    lpNorm (fun x => ‖f x‖ ^ 2) p μ = lpNorm f (p*2) μ ^ 2 := by
  simpa [lpNorm, ← ENNReal.toReal_rpow] using
    congrArg ENNReal.toReal (eLpNorm_norm_rpow (p := p) f hf (show 0 < (2:ℝ) by norm_num))

private theorem lpNorm_two_sq {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {μ : Measure α} {f : α → H} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := (normSq_lpNorm hf 1).symm
  rw [lpNorm_one_eq_integral_norm (by fun_prop)] at h
  simpa [Real.norm_eq_abs] using h

private instance : ENNReal.HolderTriple (3/2) 3 1 := ⟨by
  have h : (3/2 : ℝ≥0∞) ≠ 0 := by norm_num
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div, h]⟩

private theorem holder_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p r : ℝ≥0∞} [ENNReal.HolderTriple p r 1] {b g : α → ℝ} (hb : MemLp b p μ) (hg : MemLp g r μ) :
    (∫ x, b x * g x ∂μ) ≤ lpNorm b p μ * lpNorm g r μ := by
  have hi : MemLp (fun x => b x * g x) 1 μ := hb.mul hg
  calc
    _ ≤ ‖∫ x, b x * g x ∂μ‖ := le_abs_self _
    _ ≤ ∫ x, ‖b x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = lpNorm (fun x => b x * g x) 1 μ := (lpNorm_one_eq_integral_norm hi.aestronglyMeasurable).symm
    _ ≤ _ := by
      simp only [lpNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hb.eLpNorm_ne_top hg.eLpNorm_ne_top)
        (eLpNorm_smul_le_mul_eLpNorm hb.aestronglyMeasurable hg.aestronglyMeasurable)

private theorem particle_quasi (j : Fin (n+1)) :
    QuasiMeasurePreserving (particlePos j) volume volume := by
  simpa [Function.comp_def] using Measure.quasiMeasurePreserving_fst.comp (Config.volume_preserving_equivSplit j).quasiMeasurePreserving

private theorem split_unfold (j : Fin (n+1)) (z : Pos3 × Config n) :
    particlePos j ((Config.equivSplit j).symm z) = z.1 := by
  rw [← Config.equivSplit_fst, MeasurableEquiv.apply_symm_apply]

private theorem smooth_slice_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Pos3 → H} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {w : Pos3 → ℝ} (hw : MemLp w (3/2) volume) :
    (∫ x, w x * ‖f x‖ ^ 2) ≤ lpNorm w (3/2) volume * sobolevConst3D ^ 2 *
      ∑ b : Fin 3, ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single b 1)‖ ^ 2 := by
  let D := fderiv ℝ f
  have hD : Continuous D := hf.continuous_fderiv one_ne_zero
  have hDs : HasCompactSupport D := hs.fderiv ℝ
  have hm : MemLp D 2 volume := hD.memLp_of_hasCompactSupport hDs
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top)
    (sobolev3D_smooth hf hs)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal sobolevConst3D_pos.le] at h
  have hg : lpNorm f 6 volume ≤ sobolevConst3D * lpNorm D 2 volume := h
  have hd (b : Fin 3) : Integrable (fun x => ‖D x (EuclideanSpace.single b 1)‖ ^ 2) :=
    ((hD.clm_apply continuous_const).memLp_of_hasCompactSupport (hs.fderiv_apply ℝ (EuclideanSpace.single b 1)) (p := 2)).integrable_norm_pow (p := 2) (by decide)
  calc
    _ ≤ _ := holder_integral (g := fun x => ‖f x‖ ^ 2) hw ((hf.continuous.norm.fun_pow 2).memLp_of_hasCompactSupport
      (hs.norm.comp_left (g := fun r : ℝ => r^2) (by norm_num)) (p := 3))
    _ = lpNorm w (3/2) volume * lpNorm f 6 volume ^ 2 := by rw [normSq_lpNorm hf.continuous.aestronglyMeasurable]; norm_num
    _ ≤ lpNorm w (3/2) volume * (sobolevConst3D * lpNorm D 2 volume) ^ 2 := by gcongr <;> simp
    _ = lpNorm w (3/2) volume * sobolevConst3D ^ 2 * ∫ x, ‖D x‖ ^ 2 := by rw [mul_pow, lpNorm_two_sq hD.aestronglyMeasurable, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg lpNorm_nonneg (sq_nonneg _))
      rw [← integral_finsetSum _ (fun b _ => hd b)]
      exact integral_mono ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm)
        (integrable_finsetSum _ (fun b _ => hd b)) (fun x => opNorm_sq_le (D x))

private theorem weighted_marginal (Φ : L2ManyBody (n+1) q) (j : Fin (n+1))
    {w : Pos3 → ℝ} (hw : AEStronglyMeasurable w volume)
    (hi : Integrable (fun x => |w x| * sliceL2Sq Φ j x)) :
    Integrable (fun X => w (particlePos j X) * ‖Φ X‖ ^ 2) ∧
      (∫ X, w (particlePos j X) * ‖Φ X‖ ^ 2) = ∫ x, w x * sliceL2Sq Φ j x := by
  let e := Config.equivSplit j
  let F := fun z : Pos3 × Config n => w z.1 * ‖Φ (e.symm z)‖ ^ 2
  have hf : AEStronglyMeasurable F (volume.prod volume) :=
    (hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (split_sq_integrable Φ j).aestronglyMeasurable
  have hF : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff hf).2
    refine ⟨((split_sq_integrable Φ j).prod_right_ae).mono fun x hx => hx.const_mul (w x), ?_⟩
    simpa only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm, integral_const_mul,
      sliceL2Sq, e] using hi
  have he (X : Config (n+1)) : F (e X) = w (particlePos j X) * ‖Φ X‖ ^ 2 := by simp [F,e]
  constructor
  · exact ((Config.volume_preserving_equivSplit j).integrable_comp_of_integrable hF).congr (.of_forall he)
  · calc
      _ = ∫ z, F z ∂(volume.prod volume) := by simp only [← he]; exact (Config.volume_preserving_equivSplit j).integral_comp e.measurableEmbedding F
      _ = _ := by rw [integral_prod F hF]; simp only [F, integral_const_mul, sliceL2Sq, e]

private theorem weighted_smooth (j : Fin (n+1)) {f : Config (n+1) → SpinSpace (n+1) q}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) {w : Pos3 → ℝ}
    (hw : MemLp w (3/2) volume) (hwt : MemLp w ⊤ volume) :
    (∫ X, w (particlePos j X) * ‖f X‖ ^ 2) ≤ lpNorm w (3/2) volume * sobolevConst3D ^ 2 *
      ∑ b : Fin 3, ∫ X, ‖fderiv ℝ f X (EuclideanSpace.single (j,b) 1)‖ ^ 2 := by
  let e := splitLinear j
  let F := fun z : Pos3 × Config n => f (e.symm z)
  let A := fun b : Fin 3 => fun X => ‖fderiv ℝ f X (EuclideanSpace.single (j,b) 1)‖ ^ 2
  have hA (b : Fin 3) : Integrable (A b) := by
    have hc := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := EuclideanSpace.single (j,b) (1:ℝ)))
    exact (hc.memLp_of_hasCompactSupport (hs.fderiv_apply ℝ _) (p := 2)).integrable_norm_pow (p := 2) (by decide)
  have hpres := (Config.volume_preserving_equivSplit j).symm
  have hA' (b : Fin 3) : Integrable (fun z : Pos3 × Config n => A b (e.symm z)) (volume.prod volume) :=
    hpres.integrable_comp_of_integrable (hA b)
  have hsq : Integrable (fun X => ‖f X‖ ^ 2) := (hf.continuous.memLp_of_hasCompactSupport hs (p := 2)).integrable_norm_pow (p := 2) (by decide)
  have hwtop : MemLp (fun z : Pos3 × Config n => w z.1) ⊤ (volume.prod volume) :=
    memLp_top_of_bound (hwt.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) _
      (Measure.quasiMeasurePreserving_fst.ae (ae_le_lpNorm_exponent_top hwt))
  have hwF : Integrable (fun z : Pos3 × Config n => w z.1 * ‖F z‖ ^ 2) (volume.prod volume) :=
    (hpres.integrable_comp_of_integrable hsq).mul_of_top_right hwtop
  have hpoint (y : Config n) :
      (∫ x, w x * ‖F (x,y)‖ ^ 2) ≤ lpNorm w (3/2) volume * sobolevConst3D ^ 2 *
        ∑ b, ∫ x, A b (e.symm (x,y)) := by
    have hc : ContDiff ℝ 1 (fun x => F (x,y)) := (hf.of_le (by simp)).comp
      (e.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))
    have hsc : HasCompactSupport (fun x => F (x,y)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((hs.image e.continuous).image continuous_fst) ?_
      intro x hx
      exact ⟨(x,y), ⟨e.symm (x,y), subset_tsupport f hx, e.apply_symm_apply _⟩, rfl⟩
    have he (x : Pos3) (b : Fin 3) : fderiv ℝ (fun t => F (t,y)) x (EuclideanSpace.single b 1) =
        fderiv ℝ f (e.symm (x,y)) (EuclideanSpace.single (j,b) 1) := by
      have hd := (hf.differentiable (by simp) (e.symm (x,y))).hasFDerivAt.comp x
        (e.symm.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y))
      change fderiv ℝ (f ∘ e.symm ∘ (fun t => (t,y))) x _ = _
      rw [hd.fderiv]
      change fderiv ℝ f _ ((splitLinear j).symm (EuclideanSpace.single b 1,0)) = _
      rw [split_single]
    simpa only [he, A] using smooth_slice_bound hc hsc hw
  let C := lpNorm w (3/2) volume * sobolevConst3D ^ 2
  calc
    _ = ∫ z : Pos3 × Config n, w z.1 * ‖F z‖ ^ 2 ∂(volume.prod volume) := by
      change _ = ∫ z : Pos3 × Config n, w z.1 * ‖f ((Config.equivSplit j).symm z)‖ ^ 2 ∂(volume.prod volume)
      simpa only [split_unfold] using (hpres.integral_comp (Config.equivSplit j).symm.measurableEmbedding
        (fun X => w (particlePos j X) * ‖f X‖ ^ 2)).symm
    _ = ∫ y, ∫ x, w x * ‖F (x,y)‖ ^ 2 := integral_prod_symm _ hwF
    _ ≤ ∫ y, C * ∑ b, ∫ x, A b (e.symm (x,y)) := integral_mono hwF.integral_prod_right
      ((integrable_finsetSum _ fun b _ => (hA' b).integral_prod_right).const_mul C) hpoint
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun b _ => (hA' b).integral_prod_right)]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      exact (integral_prod_symm _ (hA' b)).symm.trans
        (hpres.integral_comp (Config.equivSplit j).symm.measurableEmbedding (A b))

private theorem integral_sq_L2 {N : ℕ} (u : L2ManyBody N q) :
    (∫ X, ‖u X‖ ^ 2) = ‖u‖ ^ 2 := (lpNorm_two_sq (Lp.aestronglyMeasurable u)).symm

private theorem bounded_weight_continuous {w : Config (n+1) → ℝ} (hw : MemLp w ⊤ volume) :
    Continuous (fun u : L2ManyBody (n+1) q => ∫ X, w X * ‖u X‖ ^ 2) := by
  let B := (innerSL ℝ (E := SpinSpace (n+1) q)).holderL (volume : Measure (Config (n+1))) 2 2 1
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure (Config (n+1))) ⊤ 1 (hw.toLp w)
  refine (P.continuous.comp (B.continuous₂.comp (continuous_id.prodMk continuous_id))).congr ?_
  intro u
  change P (B u u) = _
  rw [show P (B u u) = ∫ X, hw.toLp w X * B u u X from ContinuousLinearMap.lpPairing_eq_integral ..]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp, (innerSL ℝ).coeFn_holder (r := 1) u u] with X hX hB
  change (B u u) X = ⟪u X, u X⟫_ℝ at hB
  rw [hX, hB, real_inner_self_eq_norm_sq]

-- A bounded test potential gives a continuous quadratic functional on L².
-- Its estimate on smooth wavefunctions therefore extends in the H¹ graph norm.
private theorem weighted_H1 (j : Fin (n+1)) {w : Pos3 → ℝ} (hw : MemLp w (3/2) volume)
    (hwt : MemLp w ⊤ volume) (u : SobolevH1 (n+1) q) :
    (∫ X, w (particlePos j X) * ‖SobolevH1.toL2 u X‖ ^ 2) ≤
      lpNorm w (3/2) volume * sobolevConst3D ^ 2 * u.particleGradNormSq j := by
  let K := {v : SobolevH1 (n+1) q | (∫ X, w (particlePos j X) * ‖SobolevH1.toL2 v X‖ ^ 2) ≤
    lpNorm w (3/2) volume * sobolevConst3D ^ 2 * v.particleGradNormSq j}
  have hw' : MemLp (fun X => w (particlePos j X)) ⊤ volume := memLp_top_of_bound
    (hwt.aestronglyMeasurable.comp_quasiMeasurePreserving (particle_quasi j)) _
    ((particle_quasi j).ae (ae_le_lpNorm_exponent_top hwt))
  have hK : IsClosed K := isClosed_le ((bounded_weight_continuous hw').comp SobolevH1.toL2.continuous)
    (continuous_const.mul (continuous_finsetSum _ fun b _ => ((SobolevH1.weakDeriv (j,b)).continuous.norm.pow 2)))
  change u ∈ K
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f,hf,hs,hd⟩ := dense_smoothCompactSupport_H1 u hε
  let v := SobolevH1.ofSmoothCompact f hf hs
  refine ⟨v, ?_, by simpa [dist_comm u, dist_eq_norm, v] using hd⟩
  have hev := SobolevH1.ofSmoothCompact_toL2_ae f hf hs
  have he (b : Fin 3) : ‖SobolevH1.weakDeriv (j,b) v‖ ^ 2 =
      ∫ X, ‖fderiv ℝ f X (EuclideanSpace.single (j,b) 1)‖ ^ 2 := by
    rw [← integral_sq_L2]
    exact integral_congr_ae ((SobolevH1.ofSmoothCompact_weakDeriv_ae f hf hs (j,b)).fun_comp (fun z => ‖z‖ ^ 2))
  change (∫ X, w (particlePos j X) * ‖SobolevH1.toL2 v X‖ ^ 2) ≤ _ * ∑ b, ‖SobolevH1.weakDeriv (j,b) v‖ ^ 2
  simp_rw [he]
  refine le_trans (le_of_eq (integral_congr_ae (g := fun X => w (particlePos j X) * ‖f X‖ ^ 2) ?_))
    (weighted_smooth j hf hs hw hwt)
  filter_upwards [hev] with X hX using congrArg (fun z => w (particlePos j X) * ‖z‖^2) hX

private theorem lpNorm_three_cube {f : Pos3 → ℝ} (hf : AEStronglyMeasurable f volume)
    (hp : ∀ x, 0 ≤ f x) : lpNorm f 3 volume ^ 3 = ∫ x, f x ^ 3 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  have hI := integral_nonneg (f := fun x => f x ^ 3) (μ := volume) (fun x => pow_nonneg (hp x) _)
  norm_num [Real.norm_eq_abs, abs_of_nonneg (hp _)]
  rw [← Real.rpow_mul_natCast hI]; norm_num

private theorem slice_bound (u : SobolevH1 (n+1) q) (j : Fin (n+1)) :
    eLpNorm (sliceL2Sq (SobolevH1.toL2 u) j) 3 volume ≤
      ENNReal.ofReal (sobolevConst3D ^ 2 * u.particleGradNormSq j) := by
  let ρ := sliceL2Sq (SobolevH1.toL2 u) j
  have hρ : Integrable ρ := sliceL2Sq_integrable _ _
  have hpos : ∀ x, 0 ≤ ρ x := sliceL2Sq_nonneg _ _
  -- Test against the square of the truncated density. Cancelling its L³ norm
  -- gives a bound uniform in the truncation level, to which Fatou applies.
  let t := fun (k : ℕ) (x : Pos3) => min (ρ x) (k : ℝ)
  have ht k : AEStronglyMeasurable (t k) volume := (hρ.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have ht0 (k : ℕ) (x : Pos3) : 0 ≤ t k x := le_min (hpos x) (Nat.cast_nonneg k)
  have htρ (k : ℕ) (x : Pos3) : t k x ≤ ρ x := min_le_left ..
  have htk (k : ℕ) (x : Pos3) : t k x ≤ k := min_le_right ..
  apply Lp.eLpNorm_le_of_ae_tendsto (f := t) (u := atTop) _ ht hρ.aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    obtain ⟨k,hk⟩ := exists_nat_ge (ρ x)
    apply tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun i hi => ?_⟩)
    exact (min_eq_left (hk.trans (by exact_mod_cast hi))).symm
  · apply Eventually.of_forall
    intro k
    have h3 : MemLp (t k) 3 volume := by
      apply (integrable_norm_rpow_iff (ht k) (by norm_num) (by norm_num)).1
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (ht0 k _)]
      refine (hρ.const_mul ((k:ℝ)^2)).mono' ((ht k).pow 3) (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (ht0 k x) 3)]
      calc
        _ = t k x ^ 2 * t k x := pow_succ _ _
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (ht0 k x) (htk k x) 2) (htρ k x) (ht0 k x) (sq_nonneg _)
    let w := fun x => t k x ^ 2
    have hw : MemLp w (3/2) volume := by
      have h := (h3.norm_rpow_div 2)
      simpa [w, Real.norm_eq_abs, abs_of_nonneg (ht0 k _)] using h
    have hwt : MemLp w ⊤ volume := memLp_top_of_bound ((ht k).pow 2) ((k:ℝ)^2)
      (.of_forall fun x => by simpa [w, Real.norm_eq_abs] using pow_le_pow_left₀ (ht0 k x) (htk k x) 2)
    have hwi : Integrable (fun x => |w x| * ρ x) := hρ.mul_of_top_right hwt.norm
    have hle := weighted_H1 j hw hwt u
    rw [(weighted_marginal _ j hw.aestronglyMeasurable hwi).2] at hle
    have hn : lpNorm w (3/2) volume = lpNorm (t k) 3 volume ^ 2 := by
      have h := normSq_lpNorm (ht k) (3/2)
      simpa [w, Real.norm_eq_abs, abs_of_nonneg (ht0 k _), ENNReal.div_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)] using h
    rw [hn] at hle
    have hc : lpNorm (t k) 3 volume ^ 3 ≤ lpNorm (t k) 3 volume ^ 2 *
        (sobolevConst3D ^ 2 * u.particleGradNormSq j) := by
      rw [lpNorm_three_cube (ht k) (ht0 k), ← mul_assoc]
      refine le_trans (integral_mono ?_ (hρ.mul_of_top_right hwt) ?_) hle
      · simpa [Real.norm_eq_abs, abs_of_nonneg (ht0 k _)] using h3.integrable_norm_pow (p := 3) (by decide)
      · intro x
        exact (pow_succ _ 2).le.trans (mul_le_mul_of_nonneg_left (htρ k x) (sq_nonneg _))
    rw [← ofReal_lpNorm h3]
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : lpNorm (t k) 3 volume = 0
    · rw [hz]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rw [pow_succ] at hc
      exact le_of_mul_le_mul_left hc (sq_pos_of_ne_zero hz)

/-- The marginal amplitude is in L⁶, with a bound using only this particle's three derivatives. -/
theorem sobolev_L6_L2_coord (u : SobolevH1 (n+1) q) (j : Fin (n+1)) :
    MemLp (fun x => Real.sqrt (sliceL2Sq (SobolevH1.toL2 u) j x)) 6 volume ∧
    eLpNorm (sliceL2Sq (SobolevH1.toL2 u) j) 3 volume ≤
      ENNReal.ofReal (sobolevConst3D ^ 2 * u.particleGradNormSq j) := by
  have hb := slice_bound u j
  have hρ : MemLp (sliceL2Sq (SobolevH1.toL2 u) j) 3 volume := hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_, hb⟩
  have h := hρ.norm_rpow_div (1/2)
  convert! h using 1
  · ext x
    simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (sliceL2Sq_nonneg _ _ _)]
  · simp [div_eq_mul_inv]; norm_num

theorem sobolev_L6_L2_coord_real (u : SobolevH1 (n+1) q) (j : Fin (n+1)) :
    (∫ x, sliceL2Sq (SobolevH1.toL2 u) j x ^ 3) ^ (1/3 : ℝ) ≤
      sobolevConst3D ^ 2 * u.particleGradNormSq j := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (slice_bound u j)
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (sliceL2Sq_integrable _ _).aestronglyMeasurable, ENNReal.toReal_ofReal
      (show 0 ≤ sobolevConst3D ^ 2 * u.particleGradNormSq j from
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at h
  simpa [Real.norm_eq_abs, abs_of_nonneg (sliceL2Sq_nonneg _ _ _), one_div] using h

theorem integral_sliceL2Sq (u : L2ManyBody (n+1) q) (j : Fin (n+1)) :
    (∫ x, sliceL2Sq u j x) = ‖u‖ ^ 2 := by
  change (∫ x, ∫ y, ‖u ((Config.equivSplit j).symm (x,y))‖ ^ 2) = _
  exact (integral_prod _ (split_sq_integrable u j)).symm.trans
    (((Config.volume_preserving_equivSplit j).symm.integral_comp
      (Config.equivSplit j).symm.measurableEmbedding (fun X => ‖u X‖ ^ 2)).trans (integral_sq_L2 u))

private theorem form_marginal {b d : Pos3 → ℝ} (hb : MemLp b (3/2) volume)
    (hd : MemLp d ⊤ volume) (u : SobolevH1 (n+1) q) (j : Fin (n+1)) :
    Integrable (fun x => |b x + d x| * sliceL2Sq (SobolevH1.toL2 u) j x) ∧
    (∫ x, |b x + d x| * sliceL2Sq (SobolevH1.toL2 u) j x) ≤
      sobolevConst3D ^ 2 * lpNorm b (3/2) volume * u.particleGradNormSq j +
        lpNorm d ⊤ volume * ‖SobolevH1.toL2 u‖ ^ 2 := by
  let ρ := sliceL2Sq (SobolevH1.toL2 u) j
  have hρ := sliceL2Sq_integrable (SobolevH1.toL2 u) j
  have hp (x : Pos3) : 0 ≤ ρ x := sliceL2Sq_nonneg _ _ _
  have h3 : MemLp ρ 3 volume := (slice_bound u j).trans_lt ENNReal.ofReal_lt_top
  have hb' : Integrable (fun x => |b x| * ρ x) := memLp_one_iff_integrable.1 (hb.norm.mul h3)
  have hd' : Integrable (fun x => |d x| * ρ x) := hρ.mul_of_top_right hd.norm
  have ha : Integrable (fun x => |b x + d x| * ρ x) := by
    apply (hb'.add hd').mono' (((hb.aestronglyMeasurable.add hd.aestronglyMeasurable).norm).mul hρ.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖|b x+d x| * ρ x‖ ≤ |b x| * ρ x + |d x| * ρ x
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg (b x + d x)) (hp x)), ← add_mul (|b x|) (|d x|)]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (hp x)
  refine ⟨ha, ?_⟩
  have hρbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (slice_bound u j)
  rw [ENNReal.toReal_ofReal (show 0 ≤ sobolevConst3D ^ 2 * u.particleGradNormSq j from
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at hρbound
  calc
    _ ≤ ∫ x, |b x| * ρ x + |d x| * ρ x := integral_mono ha (hb'.add hd') fun x => by
      rw [← add_mul (|b x|) (|d x|)]; exact mul_le_mul_of_nonneg_right (abs_add_le ..) (hp x)
    _ = _ := integral_add hb' hd'
    _ ≤ lpNorm b (3/2) volume * lpNorm ρ 3 volume + ∫ x, lpNorm d ⊤ volume * ρ x := by
      apply add_le_add
      · simpa only [Real.norm_eq_abs, lpNorm_fun_abs hb.aestronglyMeasurable] using holder_integral hb.norm h3
      · apply integral_mono_ae hd' (hρ.const_mul _)
        filter_upwards [ae_le_lpNorm_exponent_top hd] with x hx using mul_le_mul_of_nonneg_right hx (hp x)
    _ ≤ _ := by
      rw [integral_const_mul, show (∫ x, ρ x) = _ from integral_sliceL2Sq _ _]
      apply add_le_add_left
      rw [mul_comm (sobolevConst3D ^ 2) (lpNorm b _ _), mul_assoc]
      exact mul_le_mul_of_nonneg_left hρbound lpNorm_nonneg

theorem integrable_potential_mul_norm_sq {b d : Pos3 → ℝ} (hb : MemLp b (3/2) volume)
    (hd : MemLp d ⊤ volume) (u : SobolevH1 (n+1) q) (j : Fin (n+1)) :
    Integrable (fun X => (b (particlePos j X) + d (particlePos j X)) * ‖SobolevH1.toL2 u X‖ ^ 2) :=
  (weighted_marginal (SobolevH1.toL2 u) j (hb.aestronglyMeasurable.add hd.aestronglyMeasurable)
    (form_marginal hb hd u j).1).1

theorem potential_L32_Linfty_form_bound_coord {b d : Pos3 → ℝ} (hb : MemLp b (3/2) volume)
    (hd : MemLp d ⊤ volume) (u : SobolevH1 (n+1) q) (j : Fin (n+1)) :
    (∫ X, |b (particlePos j X) + d (particlePos j X)| * ‖SobolevH1.toL2 u X‖ ^ 2) ≤
      sobolevConst3D ^ 2 * (eLpNorm b (3/2) volume).toReal * u.particleGradNormSq j +
        (eLpNorm d ⊤ volume).toReal * ‖SobolevH1.toL2 u‖ ^ 2 := by
  have h := form_marginal hb hd u j
  have e := weighted_marginal (SobolevH1.toL2 u) j (w := fun x => |b x + d x|)
    (hb.aestronglyMeasurable.add hd.aestronglyMeasurable).norm (by simpa only [abs_abs] using h.1)
  exact e.2.trans_le h.2

theorem potential_L32_Linfty_form_bound {b d : Pos3 → ℝ} (hb : MemLp b (3/2) volume)
    (hd : MemLp d ⊤ volume) (u : SobolevH1 (n+1) q) :
    (∑ j : Fin (n+1), ∫ X, |b (particlePos j X) + d (particlePos j X)| * ‖SobolevH1.toL2 u X‖ ^ 2) ≤
      sobolevConst3D ^ 2 * (eLpNorm b (3/2) volume).toReal * u.gradNormSq +
        ((n+1 : ℕ) : ℝ) * (eLpNorm d ⊤ volume).toReal * ‖SobolevH1.toL2 u‖ ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => potential_L32_Linfty_form_bound_coord hb hd u j).trans_eq ?_
  rw [u.gradNormSq_eq_sum_particleGradNormSq, Finset.sum_add_distrib, Finset.mul_sum]
  simp [mul_assoc]

theorem potential_L32_Linfty_infinitesimal_form_bound (n q : ℕ) (h : PotentialSpaceV)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH1 (n+1) q,
    (∑ j : Fin (n+1), ∫ X, |h (particlePos j X)| * ‖SobolevH1.toL2 u X‖ ^ 2) ≤
      η * u.gradNormSq + C * ‖SobolevH1.toL2 u‖ ^ 2 := by
  obtain ⟨b,d,hb,hd,he⟩ := (mem_PotentialSpaceV_iff h.val).1 h.property
  let ε := η / sobolevConst3D ^ 2
  have hε : 0 < ε := div_pos hη (sq_pos_of_pos sobolevConst3D_pos)
  obtain ⟨M,hM,hsmall⟩ := hb.eLpNorm_indicator_norm_ge_pos_le (ENNReal.ofReal_pos.2 hε)
  let s := {x : Pos3 | M ≤ ‖b x‖₊}
  have hs : NullMeasurableSet s volume := nullMeasurableSet_le aemeasurable_const hb.aestronglyMeasurable.norm.aemeasurable
  let g := s.indicator b
  let a := sᶜ.indicator b + d
  have hg : MemLp g (3/2) volume := hb.indicator hs
  have ha : MemLp a ⊤ volume := by
    apply MemLp.add _ hd
    refine memLp_top_of_bound (hb.aestronglyMeasurable.indicator₀ hs.compl) M (.of_forall fun x => ?_)
    by_cases hx : x ∈ s
    · simp [hx,hM.le]
    · rw [indicator_of_mem (mem_compl hx)]
      exact (lt_of_not_ge hx).le
  have hea : ⇑h =ᵐ[volume] g + a := he.trans (.of_forall fun x => by
    by_cases hx : x ∈ s <;> simp [g,a,hx])
  have hsg : sobolevConst3D ^ 2 * (eLpNorm g (3/2) volume).toReal ≤ η := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
    rw [ENNReal.toReal_ofReal hε.le] at ht
    exact (le_div_iff₀' (sq_pos_of_pos sobolevConst3D_pos)).1 ht
  refine ⟨((n+1 : ℕ) : ℝ) * (eLpNorm a ⊤ volume).toReal, by positivity, fun u => ?_⟩
  calc
    _ = _ := Finset.sum_congr rfl (g := fun j : Fin (n+1) => ∫ X, |g (particlePos j X) + a (particlePos j X)| * ‖SobolevH1.toL2 u X‖^2) fun j _ =>
      integral_congr_ae (((particle_quasi j).ae hea).mono fun X hx => congrArg (fun t : ℝ => |t| * ‖SobolevH1.toL2 u X‖^2) hx)
    _ ≤ _ := potential_L32_Linfty_form_bound hg ha u
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hsg (show 0 ≤ u.gradNormSq from Finset.sum_nonneg fun _ _ => sq_nonneg _)) _

private theorem integrable_abs_potential (h : PotentialSpaceV) (u : SobolevH1 (n+1) q) (j : Fin (n+1)) :
    Integrable (fun X => |h (particlePos j X)| * ‖SobolevH1.toL2 u X‖ ^ 2) := by
  obtain ⟨b,d,hb,hd,he⟩ := (mem_PotentialSpaceV_iff h.val).1 h.property
  have hi := (integrable_potential_mul_norm_sq hb hd u j).norm
  apply hi.congr
  filter_upwards [(particle_quasi j).ae he] with X hx
  change ‖(b (particlePos j X) + d (particlePos j X)) * ‖SobolevH1.toL2 u X‖ ^ 2‖ = _
  change h (particlePos j X) = b _ + d _ at hx
  simp [hx, Real.norm_eq_abs]

theorem integrable_potential_inner (h : PotentialSpaceV) (u v : SobolevH1 (n+1) q) (j : Fin (n+1)) :
    Integrable (fun X => (h (particlePos j X) : ℂ) * ⟪SobolevH1.toL2 u X, SobolevH1.toL2 v X⟫_ℂ) := by
  have hm := h.val.aestronglyMeasurable.comp_quasiMeasurePreserving (particle_quasi j)
  apply ((integrable_abs_potential h u j).add (integrable_abs_potential h v j)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul
      ((Lp.aestronglyMeasurable (SobolevH1.toL2 u)).inner (Lp.aestronglyMeasurable (SobolevH1.toL2 v))))
  apply Eventually.of_forall
  intro X
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.add_apply, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_inner_le_norm ..).trans ?_
  nlinarith [sq_nonneg (‖SobolevH1.toL2 u X‖ - ‖SobolevH1.toL2 v X‖), sq_nonneg ‖SobolevH1.toL2 u X‖,
    sq_nonneg ‖SobolevH1.toL2 v X‖]

private theorem particle_local (j : Fin (n+1)) {w : Pos3 → ℝ} (hw : LocallyIntegrable w volume) :
    LocallyIntegrable (fun X => w (particlePos j X)) volume := by
  apply locallyIntegrable_iff.2
  intro K hK
  let e := Config.equivSplit j
  have hc : Continuous e := (splitLinear j).continuous
  let A := Prod.fst '' (e '' K)
  let B := Prod.snd '' (e '' K)
  have hA : IsCompact A := (hK.image hc).image continuous_fst
  have hB : IsCompact B := (hK.image hc).image continuous_snd
  have hrect : IntegrableOn (fun z : Pos3 × Config n => w z.1) (A ×ˢ B) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    have h := (hw.integrableOn_isCompact hA).mul_prod (integrableOn_const (C := (1:ℝ)) (s := B) (μ := volume) hB.measure_lt_top.ne)
    simpa only [mul_one] using h
  have hp := ((Config.volume_preserving_equivSplit j).integrableOn_comp_preimage e.measurableEmbedding
    (s := A ×ˢ B) (f := fun z => w z.1)).2 hrect
  apply (show IntegrableOn (fun X => w (particlePos j X)) (e ⁻¹' (A ×ˢ B)) volume from by
    simpa only [Function.comp_def, Config.equivSplit_fst] using hp).mono_set
  intro X hX
  exact ⟨⟨e X,⟨X,hX,rfl⟩,rfl⟩,⟨e X,⟨X,hX,rfl⟩,rfl⟩⟩

private theorem potential_norm_rpow_local (h : PotentialSpaceV) :
    LocallyIntegrable (fun x => ‖h x‖ ^ (3 / 2 : ℝ)) volume := by
  obtain ⟨b, d, hb, hd, he⟩ := (mem_PotentialSpaceV_iff h.val).1 h.property
  apply locallyIntegrable_iff.2
  intro K hK
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hm : MemLp (⇑h) (3 / 2) (volume.restrict K) :=
    ((hb.restrict K).add ((hd.restrict K).mono_exponent le_top)).ae_eq
      (ae_restrict_of_ae he.symm)
  simpa [IntegrableOn, ENNReal.toReal_div] using
    (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by finiteness)).2 hm

private theorem potential_coord_smul_mem_L65 (h : PotentialSpaceV) (u : SobolevH1 (n+1) q)
    (j : Fin (n+1)) {K : Set (Config (n+1))} (hK : IsCompact K) :
    MemLp (fun X => (h (particlePos j X) : ℂ) • SobolevH1.toL2 u X)
      (6 / 5 : ℝ≥0∞) (volume.restrict K) := by
  let a := fun X => h (particlePos j X)
  let f := fun X => Real.sqrt |a X|
  have ha : AEStronglyMeasurable a volume :=
    h.val.aestronglyMeasurable.comp_quasiMeasurePreserving (particle_quasi j)
  have hf : AEStronglyMeasurable f volume := Real.continuous_sqrt.comp_aestronglyMeasurable ha.norm
  have ha32 : MemLp a (3 / 2) (volume.restrict K) := by
    apply (integrable_norm_rpow_iff ha.restrict (by norm_num) (by finiteness)).1
    simpa [IntegrableOn, ENNReal.toReal_div, a] using
      (particle_local j (potential_norm_rpow_local h)).integrableOn_isCompact hK
  have hf3 : MemLp f 3 (volume.restrict K) := by
    convert! ha32.norm_rpow_div (1 / 2) using 1
    · ext X
      simp [f, Real.sqrt_eq_rpow, Real.norm_eq_abs]
    · simp [div_eq_mul_inv, ENNReal.inv_mul_cancel_right]
  -- The global form estimate controls the other square-root factor in L².
  have hfu : MemLp (fun X => f X * ‖SobolevH1.toL2 u X‖) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hf.mul (Lp.aestronglyMeasurable _).norm)).2
    simpa [f, a, Real.norm_eq_abs, mul_pow, Real.sq_sqrt] using integrable_abs_potential h u j
  let : ENNReal.HolderTriple 3 2 (6 / 5) := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).1
    norm_num [ENNReal.toReal_add, ENNReal.toReal_div]⟩
  apply (hf3.mul (hfu.restrict K)).congr_norm
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable ha).smul
      (Lp.aestronglyMeasurable (SobolevH1.toL2 u))).restrict)
  apply Eventually.of_forall
  intro X
  simp [f, ← mul_assoc, ← sq, norm_smul, Real.norm_eq_abs, a]

/-- The shifted potential times an H¹ wavefunction belongs to L⁶⁄⁵ on each compact set. -/
theorem potential_mul_H1_mem_L65_loc (h : PotentialSpaceV) (c : ℝ) (u : SobolevH1 (n+1) q)
    {K : Set (Config (n+1))} (hK : IsCompact K) :
    MemLp (fun X : Config (n+1) =>
      (((∑ j : Fin (n+1), h (particlePos j X)) - c : ℝ) : ℂ) • SobolevH1.toL2 u X)
      (6 / 5 : ℝ≥0∞) (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hu : MemLp (⇑(SobolevH1.toL2 u)) (6 / 5) (volume.restrict K) :=
    ((Lp.memLp _).restrict K).mono_exponent (by
      rw [ENNReal.div_le_iff (by simp) (by simp)]
      norm_num)
  have hs := memLp_finsetSum Finset.univ fun j _ => potential_coord_smul_mem_L65 h u j hK
  apply (hs.sub (hu.const_smul (c : ℂ))).ae_eq
  exact .of_forall fun X => by
    simp [Complex.ofReal_sub, Complex.ofReal_sum, sub_smul, Finset.sum_smul]

theorem potential_mul_H1_mem_L1loc (h : PotentialSpaceV) (c : ℝ) (u : SobolevH1 (n+1) q) :
    LocallyIntegrable (fun X : Config (n+1) =>
      (((∑ j : Fin (n+1), h (particlePos j X)) - c : ℝ) : ℂ) • SobolevH1.toL2 u X) volume := by
  apply locallyIntegrable_iff.2
  intro K hK
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (potential_mul_H1_mem_L65_loc h c u hK).integrable (by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num)

end FormalChemPDE
