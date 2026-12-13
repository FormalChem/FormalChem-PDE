module

public import FormalChemPDE.UCP.CarlemanWeight
public import FormalChemPDE.UCP.CoordAbsorption
import all FormalChemPDE.UCP.CoordAbsorption
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace FormalChemPDE.UCP

variable {N d : ℕ} {ε R δ τ q : ℝ} {z : Config N} {u : Config N → ℂ}
  {v w : Pos3 → ℝ} {lam E : ℝ}

/-! ## Weighted norms in particle coordinates -/

private def weighted (z : Config N) (a ε τ : ℝ) (u : Config N → ℂ) (X : Config N) :=
  (‖X-z‖ ^ a * Real.exp (τ * carlemanProfile ε ‖X-z‖)) • u X

private def source (z : Config N) (ε τ : ℝ) (u : Config N → ℂ) (X : Config N) :=
  (‖X-z‖ * Real.exp (τ * carlemanProfile ε ‖X-z‖)) • u X

private theorem norm_root {f : Config N → ℂ} (hf : AEStronglyMeasurable f volume) :
    (∫ X, ‖f X‖ ^ 2) ^ (1 / 2 : ℝ) = lpNorm f 2 volume := by
  rw [← lp_two_sq hf, ← Real.sqrt_eq_rpow, Real.sqrt_sq lpNorm_nonneg]

private theorem weighted_sq (z : Config N) (ε τ : ℝ) (u : Config N → ℂ) (X : Config N) :
    ‖weighted z (1+ε/2) ε τ u X‖ ^ 2 =
      ‖X-z‖ ^ (2+ε) * Real.exp (2*τ*carlemanProfile ε ‖X-z‖) * ‖u X‖ ^ 2 := by
  rw [weighted, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
    ← Real.exp_nat_mul, ← Real.rpow_mul_natCast (norm_nonneg _)]
  push_cast
  rw [show (1+ε/2)*2 = 2+ε by ring, mul_assoc 2]

private theorem source_sq (z : Config N) (ε τ : ℝ) (u : Config N → ℂ) (X : Config N) :
    ‖source z ε τ u X‖ ^ 2 =
      ‖X-z‖ ^ 2 * Real.exp (2*τ*carlemanProfile ε ‖X-z‖) * ‖u X‖ ^ 2 := by
  rw [source, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
    ← Real.exp_nat_mul]
  push_cast
  rw [mul_assoc 2]

private theorem unshift {f : Config N → ℂ}
    (h : IsGlobalH2 (3*N) (fun x => f ((configEquivEuclidean N).symm x + z))) :
    IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) := by
  simpa only [map_add, map_neg, LinearIsometryEquiv.symm_apply_apply, add_assoc,
    neg_add_cancel, add_zero, Function.comp_def] using h.translate (-configEquivEuclidean N z)

private theorem weighted_shift (z : Config N) (a ε τ : ℝ) (u : Config N → ℂ) :
    (fun x => weighted z a ε τ u ((configEquivEuclidean N).symm x + z)) =
      carlemanTransform a ε τ (fun x => u ((configEquivEuclidean N).symm x + z)) := by
  funext x
  simp [weighted, carlemanTransform, carlemanFactor, carlemanWeight]

private theorem shifted_integral (z : Config N) (f : Config N → ℝ) :
    (∫ x, f ((configEquivEuclidean N).symm x + z)) = ∫ X, f X := by
  rw [(configEquivEuclidean N).symm.measurePreserving.integral_comp
    (configEquivEuclidean N).symm.toHomeomorph.measurableEmbedding (fun X => f (X+z))]
  exact integral_add_right_eq_self f z

private theorem lap_root {f : Config N → ℂ} (hf : IsGlobalH2 (3*N)
    (f ∘ (configEquivEuclidean N).symm)) (z : Config N) :
    (∫ x, ‖weakLaplacian (3*N) (fun y => f ((configEquivEuclidean N).symm y + z)) x‖ ^ 2)
      ^ (1/2 : ℝ) = lpNorm (configWeakLaplacian f) 2 volume := by
  rw [← norm_root (config_memLp_of_global hf).2.aestronglyMeasurable,
    ← shifted_integral z (fun X => ‖configWeakLaplacian f X‖ ^ 2)]
  congr 1
  apply integral_congr_ae
  filter_upwards [IsLocalH2.laplacian_translate hf.localize z] with x hx
  rw [hx]

private theorem source_meas (hf : IsGlobalH2 (3*N) (u ∘ (configEquivEuclidean N).symm))
    (z : Config N) (ε τ : ℝ) :
    AEStronglyMeasurable (source z ε τ (configWeakLaplacian u)) volume := by
  have hm : Measurable (fun X => ‖X-z‖ * Real.exp (τ * carlemanProfile ε ‖X-z‖)) := by
    unfold carlemanProfile
    fun_prop
  exact hm.aestronglyMeasurable.smul (config_memLp_of_global hf).2.aestronglyMeasurable

private theorem source_root (hf : IsGlobalH2 (3*N) (u ∘ (configEquivEuclidean N).symm))
    (z : Config N) (ε τ : ℝ) :
    (∫ x, ‖x‖ ^ 2 * Real.exp (2*τ*carlemanProfile ε ‖x‖) *
      ‖weakLaplacian (3*N) (fun y => u ((configEquivEuclidean N).symm y + z)) x‖ ^ 2)
      ^ (1/2 : ℝ) = lpNorm (source z ε τ (configWeakLaplacian u)) 2 volume := by
  rw [← norm_root (source_meas hf z ε τ),
    ← shifted_integral z (fun X => ‖source z ε τ (configWeakLaplacian u) X‖ ^ 2)]
  congr 1
  apply integral_congr_ae
  filter_upwards [IsLocalH2.laplacian_translate hf.localize z] with x hx
  simp only [hx, source_sq, add_sub_cancel_right, LinearIsometryEquiv.norm_map]

private theorem interpolation_decay {A B : ℝ} (_hA : 0 < A) (hB : 0 < B) (hq : 2 < q) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ τ : ℝ, T ≤ τ → ∀ D : ℝ, 0 ≤ D →
      A * (B * R ^ 2 * τ ^ (-(3/2 : ℝ)) * D) ^ (1-3/(2*q)) *
        (B * τ ^ (1/2 : ℝ) * D) ^ (3/(2*q)) ≤ D/4 := by
  let b := 3/(2*q)
  let K := A * (B*R^2) ^ (1-b) * B ^ b
  have hneg : 0 < 3/2 - 3/q := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < q)).mpr
    (by linarith))
  have ht := (tendsto_rpow_neg_atTop hneg).const_mul K
  rw [mul_zero] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((ht.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/4))).and (eventually_ge_atTop 1))
  refine ⟨T,(hT T le_rfl).2,fun t ht' D hD => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hT t ht').2
  have he : -(3/2)*(1-b) + (1/2)*b = -(3/2 - 3/q) := by
    unfold b
    ring
  have hd : D ^ (1-b) * D ^ b = D := by
    rw [← Real.rpow_add_of_nonneg hD (exponent_pos hq).1.le (exponent_pos hq).2.le,
      sub_add_cancel, Real.rpow_one]
  calc
    _ = K * t ^ (-(3/2 - 3/q)) * D := by
      rw [Real.mul_rpow (by positivity) hD, Real.mul_rpow (by positivity) hD,
        Real.mul_rpow (by positivity : 0 ≤ B * R^2) (by positivity),
        Real.mul_rpow hB.le (by positivity : 0 ≤ t ^ (1/2 : ℝ)), ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le,
        ← he, Real.rpow_add ht0]
      conv_rhs => rw [← hd]
      unfold K b
      ring
    _ ≤ D/4 := by nlinarith [(hT t ht').1]


private def potential (N : ℕ) (v w : Pos3 → ℝ) (lam E : ℝ) (X : Config N) :=
  (∑ i, v (particlePos i X)) +
    lam * (∑ i, ∑ j ∈ Finset.Ioi i, w (particlePos i X - particlePos j X)) - E

private theorem absorb_norm {F G H : Config N → ℂ}
    (hm : MemLp G 2 volume) (hb : lpNorm G 2 volume ≤ lpNorm F 2 volume / 4)
    (he : G - (1/2 : ℝ) • F = H) :
    lpNorm F 2 volume ≤ 4 * lpNorm H 2 volume := by
  have h := lpNorm_le_lpNorm_add_lpNorm_sub (f := (1/2 : ℝ) • F) hm one_le_two
  rw [he, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by norm_num)] at h
  linarith

private theorem weighted_product (z : Config N) (ε τ : ℝ) (he₀ : 0 < ε) (u : Config N → ℂ)
    (v w : Pos3 → ℝ) (lam E : ℝ) :
    (fun X => ‖X-z‖ ^ (-ε/2) * potential N v w lam E X) • weighted z (1+ε/2) ε τ u -
      (1/2 : ℝ) • source z ε τ (configWeakLaplacian u) =
      source z ε τ (schrodingerResidual N v w lam E u) := by
  funext X
  change (‖X-z‖ ^ (-ε/2) * potential N v w lam E X) • weighted z (1+ε/2) ε τ u X -
    (1/2 : ℝ) • source z ε τ (configWeakLaplacian u) X = _
  by_cases h : 0 < ‖X-z‖
  · have he : ‖X-z‖ ^ (-ε/2) * ‖X-z‖ ^ (1+ε/2) = ‖X-z‖ := by
      rw [← Real.rpow_add h, show -ε/2 + (1+ε/2) = 1 by ring, Real.rpow_one]
    simp only [weighted, source, smul_smul]
    rw [show ‖X-z‖ ^ (-ε/2) * potential N v w lam E X *
      (‖X-z‖ ^ (1+ε/2) * Real.exp (τ * carlemanProfile ε ‖X-z‖)) =
      ‖X-z‖ * potential N v w lam E X * Real.exp (τ * carlemanProfile ε ‖X-z‖) by
        rw [← mul_assoc, mul_right_comm _ (potential ..), he]]
    simp only [Complex.real_smul, potential, configWeakLaplacian, schrodingerResidual]
    push_cast
    ring
  · have h0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    simp [source, weighted, h0, Real.zero_rpow (show 1+ε/2 ≠ 0 by positivity)]

private theorem to_real_bound {f g L : Config N → ℂ} {A : ℝ}
    (hA : 0 < A) (hq : 2 < q) (hf : MemLp f 2 volume) (hl : MemLp L 2 volume)
    (h : eLpNorm g 2 volume ≤ ENNReal.ofReal A * eLpNorm f 2 volume ^ (1-3/(2*q)) *
      eLpNorm L 2 volume ^ (3/(2*q))) :
    MemLp g 2 volume ∧ lpNorm g 2 volume ≤ A * lpNorm f 2 volume ^ (1-3/(2*q)) *
      lpNorm L 2 volume ^ (3/(2*q)) := by
  obtain ⟨ha,hb⟩ := exponent_pos hq
  have ht := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := A))
    (ENNReal.rpow_ne_top_of_nonneg ha.le hf.eLpNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hb.le hl.eLpNorm_ne_top)
  refine ⟨h.trans_lt (lt_top_iff_ne_top.mpr ht), ?_⟩
  simpa only [lpNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hA.le]
    using ENNReal.toReal_mono ht h

private def Carleman (z : Config N) (R ε : ℝ) (v w : Pos3 → ℝ) (lam E : ℝ) : Prop :=
  ∃ T C : ℝ, 1 ≤ T ∧ 0 < C ∧ ∀ {δ τ : ℝ}, 0 < δ → δ < R → T ≤ τ →
    ∀ (u : Config N → ℂ), IsShiftedAnnulusH2 N z δ R u →
      (∫ X, ‖weighted z (1+ε/2) ε τ u X‖ ^ 2) ^ (1/2 : ℝ) ≤
        C * τ ^ (-(3/2 : ℝ)) *
          (∫ X, ‖source z ε τ (schrodingerResidual N v w lam E u) X‖ ^ 2) ^ (1/2 : ℝ)

set_option maxHeartbeats 800000 in
private theorem absorbed (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 2 < p)
    (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    (lam E : ℝ) (hq : 2 < q) (hqa : q < effectiveExponent p)
    (he : 0 < ε) (he' : ε ≤ 1/2) (heq : ε < 6 * (1/q - 1/effectiveExponent p))
    (z : Config N) (hR : 0 < R) (hr : R ^ ε ≤ 1/2) :
    Carleman z R ε v w lam E := by
  have hd : 3 ≤ 3*N := by omega
  obtain ⟨A,hA,ha⟩ := shifted_total_Lp_absorption_3N hN hp hv hw lam E hq hqa he heq z hR
  obtain ⟨B,hB,hb⟩ := cartesian_carleman_profile_H2 _ hd he he' hR hr
  obtain ⟨T,hT,ht⟩ := interpolation_decay (R := R) hA hB hq
  refine ⟨T, 4 * (B * R ^ 2), hT, by positivity, ?_⟩
  intro δ τ hδ hδR hτ u hu
  let e := configEquivEuclidean N
  let f := weighted z (1+ε/2) ε τ u
  let L := source z ε τ (configWeakLaplacian u)
  let G := (fun X => ‖X-z‖ ^ (-ε/2) * potential N v w lam E X) • f
  have hu' : IsAnnulusH2 (3*N) δ R (fun x => u (e.symm x + z)) := hu
  have hu₀ := unshift (z := z) (f := u) hu'.toIsGlobalH2
  have hf' : IsAnnulusH2 (3*N) δ R (fun x => f (e.symm x + z)) := by
    unfold f e
    rw [weighted_shift]
    exact (hu'.weighted hδ hδR he _ _).1
  have hf := unshift (z := z) (f := f) hf'.toIsGlobalH2
  obtain ⟨hm,hl⟩ := config_memLp_of_global hf
  have hs : ∀ᵐ X ∂volume, f X ≠ 0 → ‖X-z‖ ≤ R := by
    filter_upwards [(e.measurePreserving.comp (measurePreserving_sub_right volume z)).quasiMeasurePreserving.ae
      hf'.support] with X hx
    simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
      sub_add_cancel, LinearIsometryEquiv.norm_map] at hx
    exact fun h => (hx h).2
  obtain ⟨hg,hg'⟩ := to_real_bound (g := G) hA hq hm hl (ha f hf hs)
  have hest := hb hδ hδR (hT.trans hτ) _ hu'
  have hfe : (fun x => ((‖x‖ ^ (1 + ε/2) * Real.exp (τ * carlemanProfile ε ‖x‖) : ℝ) : ℂ) *
      u (e.symm x + z)) = fun x => f (e.symm x + z) := by
    funext x
    simp [f, weighted, Complex.real_smul]
  dsimp only at hest
  have hfx := congrFun hfe
  simp only [hfx] at hest
  rw [shifted_integral z (fun X => ‖f X‖ ^ 2), norm_root hm.aestronglyMeasurable,
    lap_root hf z, source_root hu₀ z ε τ] at hest
  have hsmall : lpNorm G 2 volume ≤ lpNorm L 2 volume / 4 := by
    refine hg'.trans (le_trans ?_ (ht τ hτ _ lpNorm_nonneg))
    have ht0 : 0 < τ := zero_lt_one.trans_le (hT.trans hτ)
    obtain ⟨h₁,h₂⟩ := exponent_pos hq
    have hD : 0 ≤ lpNorm L 2 volume := lpNorm_nonneg
    have hf0 : 0 ≤ lpNorm f 2 volume := lpNorm_nonneg
    have hl0 : 0 ≤ lpNorm (configWeakLaplacian f) 2 volume := lpNorm_nonneg
    gcongr
    · exact hest.1
    · exact hest.2
  have hfinal := absorb_norm hg hsmall (weighted_product z ε τ he u v w lam E)
  have hmeas := hg.aestronglyMeasurable.sub ((source_meas hu₀ z ε τ).const_smul (1/2 : ℝ))
  change AEStronglyMeasurable (G - (1/2 : ℝ) • L) volume at hmeas
  rw [show G - (1/2 : ℝ) • L = _ from weighted_product z ε τ he u v w lam E] at hmeas
  rw [norm_root hm.aestronglyMeasurable, norm_root hmeas]
  refine hest.1.trans ?_
  have ht0 : 0 < τ := zero_lt_one.trans_le (hT.trans hτ)
  exact (mul_le_mul_of_nonneg_left hfinal (by positivity :
    0 ≤ B * R ^ 2 * τ ^ (-(3/2 : ℝ)))).trans_eq (by ring)

/-- One exponent works at every centre and every admissible outer radius. -/
theorem carleman_lp_absorption_3N
    (N : ℕ) : 1 ≤ N →
    ∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) < p →
    ∀ (v w : Pos3 → ℝ) (lam E : ℝ),
      LocallyMemLp v p volume → LocallyMemLp w p volume →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
        ∀ (X₀ : Config N) (R : ℝ), 0 < R → R ^ ε ≤ 1 / 2 →
          ∃ (τ₀ C : ℝ), 1 ≤ τ₀ ∧ 0 < C ∧
            ∀ {δ τ : ℝ}, 0 < δ → δ < R → τ₀ ≤ τ →
            ∀ (u : Config N → ℂ),
              IsShiftedAnnulusH2 N X₀ δ R u →
              (∫ X, ‖X - X₀‖ ^ (2 + ε) * Real.exp (2 * τ * carlemanProfile ε ‖X - X₀‖) * ‖u X‖ ^ 2) ^ (1 / 2 : ℝ) ≤
                C * τ ^ (-(3 / 2 : ℝ)) *
                  (∫ X, ‖X - X₀‖ ^ 2 * Real.exp (2 * τ * carlemanProfile ε ‖X - X₀‖) *
                    ‖schrodingerResidual N v w lam E u X‖ ^ 2) ^ (1 / 2 : ℝ) := by
  intro hN p hp v w lam E hv hw
  obtain ⟨q,ε,_,hq,hqa,he,he'⟩ := exists_radial_exponents hp
  obtain ⟨he₁,heq⟩ := lt_min_iff.mp he'
  refine ⟨ε,he,he₁.le,fun z R hR hr => ?_⟩
  simpa only [Carleman, weighted_sq, source_sq] using
    absorbed hN hp hv hw lam E hq hqa he he₁.le heq z hR hr

/-! ## Errors from the two cutoffs -/

private def cutoffError (χ : Euclid (3*N) → ℂ) (u : Config N → ℂ) (X : Config N) : ℂ :=
  -(∑ k, coordDeriv (configIndex N k) χ (configEquivEuclidean N X) * configWeakGrad u k X) -
    (1/2 : ℂ) * classicalLaplacian χ (configEquivEuclidean N X) * u X

private theorem coord_sub {χ ψ : Euclid d → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hp : ContDiff ℝ ∞ ψ) (i : Fin d) :
    coordDeriv i (χ - ψ) = coordDeriv i χ - coordDeriv i ψ := by
  funext x
  simp only [coordDeriv, fderiv_sub (hc.differentiable (by simp) x)
    (hp.differentiable (by simp) x), sub_apply, Pi.sub_apply]

private theorem cutoffError_sub {χ ψ : Euclid (3*N) → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hp : ContDiff ℝ ∞ ψ) (u : Config N → ℂ) (X : Config N) :
    cutoffError (χ - ψ) u X = cutoffError χ u X - cutoffError ψ u X := by
  have hl : classicalLaplacian (χ - ψ) = classicalLaplacian χ - classicalLaplacian ψ := by
    funext x
    simp only [classicalLaplacian, coord_sub hc hp,
      coord_sub (coordDeriv_contDiff hc _) (coordDeriv_contDiff hp _), Pi.sub_apply,
      Finset.sum_sub_distrib]
  simp only [cutoffError, hl, coord_sub hc hp, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem cutoff_residual (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0)
    {χ : Euclid (3*N) → ℂ} (hc : ContDiff ℝ ∞ χ) :
    schrodingerResidual N v w lam E ((χ ∘ configEquivEuclidean N) * u) =ᵐ[volume]
      cutoffError χ u := by
  let e := configEquivEuclidean N
  have he : ((χ ∘ e) * u) ∘ e.symm = χ * (u ∘ e.symm) := by
    funext x
    simp
  filter_upwards [hpde, e.measurePreserving.quasiMeasurePreserving.ae
    (weakLaplacian_mul_cutoff hu.flat.toHasH2Derivatives hc)] with X hx h
  simp only [schrodingerResidual, Pi.zero_apply] at hx
  unfold e at he h
  simp only [schrodingerResidual, he, h, Function.comp_apply, Pi.mul_apply, cutoffError,
    configWeakGrad, LinearIsometryEquiv.symm_apply_apply]
  rw [← (configIndex N).sum_comp (fun i => coordDeriv i χ (e X) *
    weakGrad (3*N) (u ∘ e.symm) i (e X))]
  linear_combination χ (configEquivEuclidean N X) * hx


private structure Cut (z : Config N) (c r : ℝ) (χ : Euclid (3*N) → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  one : EqOn χ 1 (ball (configEquivEuclidean N z) r)
  supp : tsupport χ ⊆ ball (configEquivEuclidean N z) (2*r)
  grad : ∀ i x, ‖coordDeriv i χ x‖ ≤ 2*c/r
  lap : ∀ x, ‖classicalLaplacian χ x‖ ≤ (↑(3*N) : ℝ) * (4*c/r^2)

private theorem cuts (z : Config N) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℝ, 0 < r → ∃ χ, Cut z c r χ := by
  obtain ⟨c,hc,h⟩ := cutoff_bounds (3*N)
  refine ⟨c,hc,fun r hr => ?_⟩
  obtain ⟨χ,ha,hb,hd,he,_,hf,hg⟩ := h (configEquivEuclidean N z) r hr
  exact ⟨χ,ha,hb,hd,he,hf,hg⟩

variable {c r : ℝ} {χ ψ : Euclid (3*N) → ℂ}

private theorem Cut.inside (h : Cut z c r χ) {X : Config N} (hx : ‖X-z‖ < r) :
    χ (configEquivEuclidean N X) = 1 :=
  h.one (by simpa only [mem_ball, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map])

private theorem Cut.outside (h : Cut z c r χ) {X : Config N} (hx : 2*r ≤ ‖X-z‖) :
    χ (configEquivEuclidean N X) = 0 :=
  image_eq_zero_of_notMem_tsupport fun t => (not_lt.mpr hx) (by
    simpa only [mem_ball, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] using h.supp t)

private theorem Cut.error_support (h : Cut z c r χ) (X : Config N)
    (hn : cutoffError χ u X ≠ 0) : r ≤ ‖X-z‖ ∧ ‖X-z‖ < 2*r := by
  let x := configEquivEuclidean N X
  have aux (a : ℂ) (ha : χ =ᶠ[𝓝 x] fun _ => a) : False := by
    have he (i : Fin (3*N)) : coordDeriv i χ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ha.eventuallyEq_nhds] with y hy
      simp [coordDeriv, hy.fderiv_eq]
    have hl : classicalLaplacian χ x = 0 := Finset.sum_eq_zero fun i _ => by
      change fderiv ℝ (coordDeriv i χ) x (EuclideanSpace.single i 1) = 0
      rw [(he i).fderiv_eq]
      simp
    apply hn
    change -(∑ k, coordDeriv (configIndex N k) χ x * configWeakGrad u k X) -
      (1/2 : ℂ) * classicalLaplacian χ x * u X = 0
    simp [hl, fun i => (he i).eq_of_nhds]
  constructor
  · by_contra! hx
    have hm : x ∈ ball (configEquivEuclidean N z) r := by
      simpa only [x, mem_ball, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    exact aux 1 (mem_of_superset (isOpen_ball.mem_nhds hm) fun _ hy => h.one hy)
  · have hm : x ∈ tsupport χ := by
      by_contra hn'
      exact aux 0 (notMem_tsupport_iff_eventuallyEq.mp hn')
    simpa only [x, mem_ball, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] using h.supp hm

private def gradDensity (u : Config N → ℂ) (X : Config N) :=
  ∑ k, ‖configWeakGrad u k X‖ ^ 2

private def errorMajorant (c r : ℝ) (u : Config N → ℂ) (X : Config N) :=
  (2*r)^2 * (2 * ((↑(3*N) : ℝ) * (2*c/r)^2) * gradDensity u X +
    2 * ((↑(3*N) : ℝ) * (4*c/r^2))^2 * ‖u X‖^2)

private theorem Cut.bound (h : Cut z c r χ) (u : Config N → ℂ) (X : Config N) :
    (2*r)^2 * ‖cutoffError χ u X‖^2 ≤ errorMajorant c r u X := by
  let a := fun k => coordDeriv (configIndex N k) χ (configEquivEuclidean N X)
  let b := fun k => configWeakGrad u k X
  let l := classicalLaplacian χ (configEquivEuclidean N X)
  have hsum : (∑ k, ‖a k‖ ^ 2) ≤ (↑(3*N) : ℝ) * (2*c/r)^2 := by
    simpa [mul_comm N 3, mul_comm (N:ℝ) 3] using
      (Finset.sum_le_sum (s := Finset.univ) fun k _ =>
        pow_le_pow_left₀ (norm_nonneg (a k)) (h.grad (configIndex N k) (configEquivEuclidean N X)) 2)
  have hg : ‖∑ k, a k * b k‖ ^ 2 ≤ (↑(3*N) : ℝ) * (2*c/r)^2 * gradDensity u X := by
    have h₁ := norm_sum_le Finset.univ (fun k => a k * b k)
    simp only [norm_mul] at h₁
    exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_right hsum (by positivity)))
  have hl : ‖(1/2 : ℂ) * l * u X‖ ^ 2 ≤
      ((↑(3*N) : ℝ) * (4*c/r^2))^2 * ‖u X‖^2 := by
    rw [norm_mul, mul_pow, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (h.lap _)
  unfold errorMajorant
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht := norm_sub_le (-(∑ k, a k * b k)) ((1/2 : ℂ) * l * u X)
  rw [norm_neg] at ht
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  nlinarith only [hg,hl,sq_nonneg (‖∑ k, a k * b k‖ - ‖(1/2 : ℂ) * l * u X‖)]


/-- Majorant for the squared residual including the radial factor, before the exponential. -/
private def cutoffEnergy (z : Config N) (c r : ℝ) (u : Config N → ℂ) :=
  (ball z (2*r)).indicator (errorMajorant c r u)

private theorem cutoffEnergy_nonneg (z : Config N) (c r : ℝ) (u : Config N → ℂ) :
    0 ≤ cutoffEnergy z c r u := by
  intro X
  exact indicator_nonneg (fun x _ => by unfold errorMajorant gradDensity; positivity) X

private theorem cutoffEnergy_integral (hu : IsLocalH2 N u) (z : Config N) (c : ℝ) (hr : 0 < r) :
    Integrable (cutoffEnergy z c r u) volume ∧
    (∫ X, cutoffEnergy z c r u X) =
      (2*r)^2 * (2 * ((↑(3*N) : ℝ) * (2*c/r)^2) *
        (∑ k, ∫ X in ball z (2*r), ‖configWeakGrad u k X‖ ^ 2) +
        2 * ((↑(3*N) : ℝ) * (4*c/r^2))^2 * ∫ X in ball z (2*r), ‖u X‖^2) := by
  have hf (k : Fin N × Fin 3) : IntegrableOn (fun X => ‖configWeakGrad u k X‖^2)
      (ball z (2*r)) volume := (hu.grad_memLp k z _ (by positivity)).norm.integrable_sq
  have hg : IntegrableOn (gradDensity u) (ball z (2*r)) volume :=
    integrable_finsetSum _ fun k _ => hf k
  have hv : IntegrableOn (fun X => ‖u X‖^2) (ball z (2*r)) volume :=
    (hu.memLp z _ (by positivity)).norm.integrable_sq
  unfold cutoffEnergy errorMajorant
  constructor
  · rw [integrable_indicator_iff measurableSet_ball]
    exact ((hg.const_mul _).add (hv.const_mul _)).const_mul _
  rw [integral_indicator measurableSet_ball, integral_const_mul,
    integral_add (hg.const_mul _) (hv.const_mul _), integral_const_mul, integral_const_mul]
  unfold gradDensity
  rw [integral_finsetSum _ (fun k _ => hf k)]

private theorem Cut.weighted_bound (h : Cut z c r χ) (he : 0 < ε) (hr : 0 < r)
    (hrR : 2*r ≤ R) (hR : R ^ ε ≤ 1/2) (ht : 0 < τ) (u : Config N → ℂ) (X : Config N) :
    ‖source z ε τ (cutoffError χ u) X‖^2 ≤
      Real.exp (2*τ*carlemanProfile ε r) * cutoffEnergy z c r u X := by
  rw [source_sq]
  by_cases hn : cutoffError χ u X = 0
  · simp only [hn, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (cutoffEnergy_nonneg z c r u X)
  obtain ⟨h₁,h₂⟩ := h.error_support X hn
  have hw := (carlemanWeight_strictAntiOn he hR).antitoneOn
    (show r ∈ Ioc 0 R from ⟨hr, by linarith⟩) ⟨hr.trans_le h₁,h₂.le.trans hrR⟩ h₁
  rw [cutoffEnergy, indicator_of_mem (show X ∈ ball z (2*r) by rwa [mem_ball, dist_eq_norm]),
    mul_comm (‖X-z‖^2), mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (by positivity)))
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₂.le 2)
      (sq_nonneg _)).trans (h.bound u X)) (by positivity) (by positivity)

private theorem sub_sq (a b : ℂ) : ‖a-b‖^2 ≤ 2 * ‖a‖^2 + 2 * ‖b‖^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖-‖b‖)])

private theorem residual_bound (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0)
    (he : 0 < ε) (hr : 0 < r) (hd : 0 < δ) (hdr : δ ≤ r)
    (hR : (2*r) ^ ε ≤ 1/2) (ht : 0 < τ) (hc : Cut z c r χ) (hp : Cut z c δ ψ) :
    (∫ X, ‖source z ε τ (schrodingerResidual N v w lam E
      (((χ - ψ) ∘ configEquivEuclidean N) * u)) X‖^2) ≤
    2 * Real.exp (2*τ*carlemanProfile ε r) * (∫ X, cutoffEnergy z c r u X) +
    2 * Real.exp (2*τ*carlemanProfile ε δ) * (∫ X, cutoffEnergy z c δ u X) := by
  have hi := (cutoffEnergy_integral hu z c hr).1.const_mul (2 * Real.exp (2*τ*carlemanProfile ε r))
  have hj := (cutoffEnergy_integral hu z c hd).1.const_mul (2 * Real.exp (2*τ*carlemanProfile ε δ))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.add hj)
  filter_upwards [cutoff_residual hu hpde (hc.smooth.sub hp.smooth)] with X hx
  change schrodingerResidual N v w lam E (((χ - ψ) ∘ configEquivEuclidean N) * u) X =
    cutoffError (χ - ψ) u X at hx
  simp only [source, hx, cutoffError_sub hc.smooth hp.smooth, smul_sub, Pi.add_apply]
  refine (sub_sq _ _).trans (add_le_add ?_ ?_)
  · rw [mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (hc.weighted_bound he hr le_rfl hR ht u X) (by norm_num)
  · rw [mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (hp.weighted_bound he hd (by linarith) hR ht u X) (by norm_num)


private def FlatAt (u : Config N → ℂ) (z : Config N) : Prop :=
  ∀ k : ℕ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ t : ℝ, 0 < t → t ≤ r₀ →
    ∫ X in ball z t, ‖u X‖^2 ≤ C * t^k

private def Caccioppoli (u : Config N → ℂ) (z : Config N) : Prop :=
  ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ t : ℝ, 0 < t → t ≤ r₀ →
    (∑ k, ∫ X in ball z t, ‖configWeakGrad u k X‖^2) ≤
      C / t^2 * ∫ X in ball z (2*t), ‖u X‖^2

/-- Caccioppoli costs two powers of radius, independently of the order chosen. -/
private theorem cutoffEnergy_decay (hu : IsLocalH2 N u) (hf : FlatAt u z) (hg : Caccioppoli u z)
    (c : ℝ) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∫ X, cutoffEnergy z c r u X) ≤ K * r^k / r^2 := by
  obtain ⟨A,a,ha,h⟩ := hf k
  obtain ⟨B,b,hB,hb,g⟩ := hg
  let D : ℝ := ↑(3*N)
  let K := 8 * D * c^2 * B * |A| * 4^k + 128 * D^2 * c^2 * |A| * 2^k
  refine ⟨K, by unfold K D; positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (show (0:ℝ) < a/4 by positivity)), nhdsWithin_le_nhds
    (gt_mem_nhds (show (0:ℝ) < b/2 by positivity))] with r hr hra hrb
  change 0 < r at hr
  change r < a/4 at hra
  change r < b/2 at hrb
  have h₁ (t : ℝ) (ht : 0 < t) (hta : t ≤ a) :
      (∫ X in ball z t, ‖u X‖^2) ≤ |A| * t^k :=
    (h t ht hta).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h₂ := (g (2*r) (by positivity) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (h₁ _ (by positivity) (by linarith)) (by positivity))
  rw [(cutoffEnergy_integral hu z c hr).2]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
    (mul_le_mul_of_nonneg_left (h₁ (2*r) (by positivity) (by linarith)) (by positivity)))
      (by positivity)).trans_eq ?_
  unfold K D
  rw [show 2*(2*r) = 4*r by ring, mul_pow 4 r, mul_pow 2 r k]
  field_simp
  ring

private theorem inner_limit (hu : IsLocalH2 N u) (hf : FlatAt u z) (hg : Caccioppoli u z)
    (he : 0 < ε) (ht : 0 < τ) (c : ℝ) :
    Tendsto (fun r => 2 * Real.exp (2*τ*carlemanProfile ε r) * (∫ X, cutoffEnergy z c r u X))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*τ+2)
  obtain ⟨K,hK,h⟩ := cutoffEnergy_decay hu hf hg c k
  have ha : 0 < (k:ℝ) - 2 - 2*τ := by linarith
  let C := 2 * Real.exp (2*τ*ε⁻¹) * K
  have hl : Tendsto (fun r : ℝ => C * r ^ ((k:ℝ)-2-2*τ)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ := ((Real.continuous_rpow_const ha.le).continuousAt (x := 0)).tendsto
    simpa only [Real.zero_rpow ha.ne', mul_zero] using (h₀.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · exact .of_forall fun r => mul_nonneg (by positivity) (integral_nonneg (cutoffEnergy_nonneg z c r u))
  filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hb hr hr1
  change 0 < r at hr
  have hw : 2*τ*carlemanProfile ε r ≤ 2*τ*ε⁻¹ - Real.log r * (2*τ) := by
    unfold carlemanProfile
    have h₁ := Real.rpow_le_one hr.le (le_of_lt (show r < 1 from hr1)) he.le
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*τ*ε⁻¹)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw)
    (by norm_num : (0:ℝ) ≤ 2)) hb (integral_nonneg (cutoffEnergy_nonneg z c r u))
      (by positivity)).trans_eq ?_
  unfold C
  rw [Real.exp_sub, ← Real.rpow_def_of_pos hr, Real.rpow_sub hr, Real.rpow_sub hr,
    Real.rpow_natCast, Real.rpow_two]
  field_simp


/-! ## Removing the inner cutoff and the Carleman parameter -/

private def shell (z : Config N) (s r : ℝ) := ball z (r/2) \ ball z s

private theorem annular (hu : IsLocalH2 N u) (hc : Cut z c r χ) (hp : Cut z c δ ψ)
    (hdr : δ ≤ r) :
    IsShiftedAnnulusH2 N z δ (2*r) (((χ - ψ) ∘ configEquivEuclidean N) * u) := by
  refine hu.shifted_cutoff ((hc.smooth.sub hp.smooth).comp (configEquivEuclidean N).contDiff)
    ((hc.compact.sub hp.compact).comp_homeomorph (configEquivEuclidean N).toHomeomorph)
    (fun X hx => ?_)
  simp only [Function.comp_apply] at hx
  constructor
  · by_contra! h
    exact hx (by rw [hc.inside (h.trans_le hdr), hp.inside h, sub_self])
  · by_contra! h
    exact hx (by rw [hc.outside h.le, hp.outside (by linarith), sub_self])

private theorem shell_bound {s : ℝ} (hs : 0 < s) (hd : 0 < δ) (hdr : δ < r)
    (hds : 2*δ ≤ s) (he : 0 < ε) (hR : (2*r) ^ ε ≤ 1/2) (ht : 0 < τ)
    (hu : IsLocalH2 N u) (hc : Cut z c r χ) (hp : Cut z c δ ψ) :
    s ^ (2+ε) * Real.exp (2*τ*carlemanProfile ε r) *
      (∫ X in shell z s r, ‖u X‖^2) ≤
      ∫ X, ‖weighted z (1+ε/2) ε τ (((χ - ψ) ∘ configEquivEuclidean N) * u) X‖^2 := by
  let f := ((χ - ψ) ∘ configEquivEuclidean N) * u
  have ha : IsAnnulusH2 (3*N) δ (2*r) (fun x => f ((configEquivEuclidean N).symm x + z)) :=
    annular hu hc hp hdr.le
  have hw : IsGlobalH2 (3*N) (weighted z (1+ε/2) ε τ f ∘ (configEquivEuclidean N).symm) := by
    apply unshift (z := z)
    rw [weighted_shift]
    exact (ha.weighted hd (by linarith) he _ _).1.toIsGlobalH2
  have hi := (config_memLp_of_global hw).1.norm.integrable_sq
  refine le_trans ?_ (setIntegral_le_integral (s := shell z s r) hi
    (.of_forall fun _ => sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun X => by dsimp; positivity) hi.restrict
  filter_upwards [ae_restrict_mem (show MeasurableSet (shell z s r) from
    measurableSet_ball.diff measurableSet_ball)] with X hx
  simp only [shell, Set.mem_sdiff, mem_ball, dist_eq_norm, not_lt] at hx
  have hxr : ‖X-z‖ < r := by linarith [hx.1]
  have hφ := (carlemanWeight_strictAntiOn he hR)
    (show ‖X-z‖ ∈ Ioc 0 (2*r) from ⟨hs.trans_le hx.2,by linarith⟩)
    ⟨hd.trans hdr,by linarith⟩ hxr
  have hfx : f X = u X := by
    simp [f, hc.inside hxr, hp.outside (hds.trans hx.2)]
  change _ ≤ ‖weighted z (1+ε/2) ε τ f X‖ ^ 2
  rw [weighted_sq, hfx]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow hs.le hx.2 (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ.le (by positivity)))
    (by positivity) (by positivity)) (by positivity)

private theorem square_estimate {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < τ)
    (h : a ^ (1/2 : ℝ) ≤ C * τ ^ (-(3/2 : ℝ)) * b ^ (1/2 : ℝ)) :
    a ≤ C^2 * τ ^ (-3 : ℝ) * b := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt ha, mul_pow, Real.sq_sqrt hb, mul_pow,
    ← Real.rpow_mul_natCast ht.le, show -(3/2:ℝ)*(↑(2:ℕ) : ℝ) = -3 by norm_num] at hh
  exact hh

/-- Keep a fixed punctured ball on the left while the inner cutoff shrinks.
The common outer exponential then cancels and the factor τ⁻³ tends to zero. -/
private theorem shell_decay (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0)
    (hf : FlatAt u z) (hg : Caccioppoli u z) (he : 0 < ε) (hr : 0 < r)
    (hR : (2*r) ^ ε ≤ 1/2) (hcar : Carleman z (2*r) ε v w lam E)
    {s : ℝ} (hs : 0 < s) : (∫ X in shell z s r, ‖u X‖^2) = 0 := by
  obtain ⟨T,C,hT,_,h⟩ := hcar
  obtain ⟨c,_,hcuts⟩ := cuts z
  obtain ⟨χ,hc⟩ := hcuts r hr
  let A := ∫ X in shell z s r, ‖u X‖^2
  let B := ∫ X, cutoffEnergy z c r u X
  have hh (τ : ℝ) (hτ : T ≤ τ) :
      s ^ (2+ε) * A ≤ C^2 * τ ^ (-3 : ℝ) * (2*B) := by
    have ht : 0 < τ := zero_lt_one.trans_le (hT.trans hτ)
    let W := Real.exp (2*τ*carlemanProfile ε r)
    apply le_of_mul_le_mul_right _ (show 0 < W from Real.exp_pos _)
    rw [mul_right_comm _ A, show C^2 * τ ^ (-3 : ℝ) * (2*B) * W =
      C^2 * τ ^ (-3 : ℝ) * (2*W*B) by ring]
    have hl := ((inner_limit hu hf hg he ht c).const_add (2*W*B)).const_mul (C^2*τ^(-3:ℝ))
    rw [add_zero] at hl
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr),
      nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < s/2 by positivity))] with δ hd hdr hds
    change 0 < δ at hd
    change δ < r at hdr
    change δ < s/2 at hds
    obtain ⟨ψ,hp⟩ := hcuts δ hd
    have hcarr := h hd (by linarith) hτ _ (annular hu hc hp hdr.le)
    refine (shell_bound hs hd hdr (by linarith) he hR ht hu hc hp).trans
      ((square_estimate (by positivity) (by positivity) ht hcarr).trans ?_)
    exact mul_le_mul_of_nonneg_left (residual_bound hu hpde he hr hd hdr.le hR ht hc hp)
      (by positivity)
  have hl := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3)).const_mul (C^2)).mul_const (2*B)
  rw [mul_zero,zero_mul] at hl
  have ha := ge_of_tendsto hl (eventually_atTop.2 ⟨T,hh⟩)
  exact le_antisymm (nonpos_of_mul_nonpos_right ha (by positivity)) (integral_nonneg fun _ =>
    sq_nonneg _)


private theorem from_shells (hN : 1 ≤ N) (hu : IsLocalH2 N u) (hr : 0 < r)
    (h : ∀ s : ℝ, 0 < s → (∫ X in shell z s r, ‖u X‖^2) = 0) :
    u =ᵐ[volume.restrict (ball z (r/2))] 0 := by
  have : NeZero N := ⟨by omega⟩
  have hn : ∀ᵐ X ∂volume, X ≠ z := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure (Config N))) z)
  have hall : ∀ᵐ X ∂volume, ∀ n : ℕ, X ∈ shell z (1/((n:ℝ)+1)) r → ‖u X‖^2 = 0 := by
    apply ae_all_iff.mpr
    intro n
    apply (ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)).mp
    have hi : IntegrableOn (fun X => ‖u X‖^2) (shell z (1/((n:ℝ)+1)) r) volume :=
      ((hu.memLp z (r/2) (by positivity)).norm.integrable_sq).mono_measure
        (Measure.restrict_mono_set _ sdiff_subset)
    exact (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp (h _ (by positivity))
  filter_upwards [ae_restrict_of_ae hn, ae_restrict_of_ae hall,
    ae_restrict_mem measurableSet_ball] with X hx ha hb
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hx)
  simpa using ha n ⟨hb,not_lt.mpr hn.le⟩

/-- The radius is uniform in the centre once the radial exponents are fixed. -/
theorem garrigue_strong_ucp_at_point_radius
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0) (X₀ : Config N)
    (hvan : ∀ k : ℕ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∫ X in ball X₀ r, ‖u X‖ ^ 2 ≤ C * r ^ k)
    {q ε : ℝ} (hq : 2 < q) (hqa : q < effectiveExponent p)
    (he : 0 < ε) (he' : ε ≤ 1/2) (heq : ε < 6 * (1/q - 1/effectiveExponent p))
    (R : ℝ) (hR : 0 < R) (hr : R ^ ε ≤ 1/2) :
    u =ᵐ[volume.restrict (ball X₀ (R/4))] 0 := by
  have hg := caccioppoli_ball_bound hN hp2 hv hw hu hpde X₀
  have ha := absorbed hN hp2 hv hw lam E hq hqa he he' heq X₀ hR hr
  have ht : 2*(R/2) = R := by ring
  rw [show R/4 = R/2/2 by ring]
  apply from_shells hN hu (by positivity)
  intro s hs
  exact shell_decay hu hpde hvan hg he (by positivity) (by rwa [ht]) (by rwa [ht]) hs

private theorem uniform_radius (hN : 1 ≤ N) {p : ℝ≥0∞} (hp : 2 < p)
    (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    (hu : IsLocalH2 N u) (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Config N, FlatAt u z →
      u =ᵐ[volume.restrict (ball z (R/4))] 0 := by
  obtain ⟨q,ε,_,hq,hqa,he,he'⟩ := exists_radial_exponents hp
  obtain ⟨he₁,heq⟩ := lt_min_iff.mp he'
  refine ⟨(1/2:ℝ) ^ ε⁻¹, by positivity, fun z hz =>
    garrigue_strong_ucp_at_point_radius hN hp hv hw hu hpde z hz hq hqa he he₁.le heq _
      (by positivity) (Real.rpow_inv_rpow (by norm_num) he.ne').le⟩

/-- Infinite-order vanishing at a point forces vanishing on a neighbourhood. -/
theorem garrigue_strong_ucp_at_point
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0) (X₀ : Config N)
    (hvan : ∀ k : ℕ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∫ X in ball X₀ r, ‖u X‖ ^ 2 ≤ C * r ^ k) :
    ∃ r : ℝ, 0 < r ∧ u =ᵐ[volume.restrict (ball X₀ r)] 0 := by
  obtain ⟨R,hR,h⟩ := uniform_radius hN hp2 hv hw hu hpde
  exact ⟨R/4, by positivity, h X₀ hvan⟩


/-! ## Connectedness and the positive-measure theorem -/

private theorem flat_of_zero {t : ℝ} (ht : 0 < t)
    (h : u =ᵐ[volume.restrict (ball z t)] 0) : FlatAt u z := by
  refine fun k => ⟨0,t,ht,fun s _ hs => ?_⟩
  rw [zero_mul]
  have hz : (fun X => ‖u X‖^2) =ᵐ[volume.restrict (ball z s)] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hs) h] with X hx
    simp [hx]
  rw [integral_congr_ae hz,integral_zero]

private theorem propagate (hR : 0 < R)
    (h : ∀ z : Config N, FlatAt u z → u =ᵐ[volume.restrict (ball z (R/4))] 0)
    (hz : FlatAt u z) : u =ᵐ[volume] 0 := by
  let Ω := {x : Config N | ∃ t : ℝ, 0 < t ∧ u =ᵐ[volume.restrict (ball x t)] 0}
  have hn : Ω.Nonempty := ⟨z,R/4,by positivity,h z hz⟩
  have ho : IsOpen Ω := by
    refine Metric.isOpen_iff.mpr ?_
    rintro x ⟨t,ht,hx⟩
    refine ⟨t/2,by positivity,fun y hy => ⟨t/2,by positivity,?_⟩⟩
    rw [mem_ball] at hy
    exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) hx
  have hc : IsClosed Ω := by
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨x,⟨t,ht,hx⟩,hxy⟩ := Metric.mem_closure_iff.mp hy (R/8) (by positivity)
    refine ⟨R/8,by positivity,?_⟩
    exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith))
      (h x (flat_of_zero ht hx))
  have hall : Ω = univ := (show IsClopen Ω from ⟨hc,ho⟩).eq_univ hn
  have hb (x : Config N) : u =ᵐ[volume.restrict (ball x (R/4))] 0 := by
    obtain ⟨t,ht,hx⟩ := (show x ∈ Ω by rw [hall]; exact mem_univ _)
    exact h x (flat_of_zero ht hx)
  obtain ⟨S,hS,hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Config N => ball x (R/4)) (fun _ => isOpen_ball)
  have he : (⋃ x ∈ S, ball x (R/4)) = univ := hcov.trans (eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨x,mem_ball_self (by positivity)⟩)
  have ha := (ae_restrict_biUnion_iff (μ := volume) (fun x => ball x (R/4)) hS
    (fun X => u X = 0)).mpr fun x _ => hb x
  rwa [he,Measure.restrict_univ] at ha

/-- Global Euclidean unique continuation for locally Lᵖ one- and two-body potentials. -/
theorem garrigue_ucp_euclidean
    (N : ℕ) : 1 ≤ N →
    ∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) < p →
    ∀ (v w : Pos3 → ℝ) (lam E : ℝ),
      LocallyMemLp v p volume → LocallyMemLp w p volume →
      ∀ (u : Config N → ℂ), IsLocalH2 N u →
        (∀ᵐ X ∂volume, schrodingerResidual N v w lam E u X = 0) →
        0 < volume {X : Config N | u X = 0} →
        ∀ᵐ X ∂volume, u X = 0 := by
  intro hN p hp v w lam E hv hw u hu hpde hpos
  obtain ⟨z,hz⟩ := infinite_order_vanishing_of_pos_measure N hN hp v w lam E hv hw u hu hpde hpos
  obtain ⟨R,hR,h⟩ := uniform_radius hN hp hv hw hu hpde
  exact propagate hR h hz

/-- Version with implicit potentials and eigenfunction for applications to eigenstates. -/
theorem garrigue_ucp_euclidean_of_residual
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0)
    (hpos : 0 < volume {X : Config N | u X = 0}) : u =ᵐ[volume] 0 :=
  garrigue_ucp_euclidean N hN hp2 v w lam E hv hw u hu hpde hpos

/-! ## Analyticity of the Coulomb potential away from collisions -/

private theorem analytic_inv_dist {F : Config N → Pos3} {X : Config N}
    (hf : AnalyticAt ℝ F X) (hn : F X ≠ 0) :
    AnalyticAt ℝ (fun Y => ‖F Y‖⁻¹) X := by
  have hsq : AnalyticAt ℝ (fun Y => ‖F Y‖^2) X := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    apply Finset.analyticAt_fun_sum
    intro i _
    let e : Pos3 →L[ℝ] ℝ := PiLp.proj 2 _ i
    exact ((e.analyticAt _).comp hf).pow 2
  have hl := AnalyticAt.comp (f := fun Y => ‖F Y‖^2) (x := X)
    (analyticAt_log (pow_pos (norm_pos_iff.mpr hn) 2)) hsq
  have ha := (hl.fun_mul (analyticAt_const (v := (1/2 : ℝ)))).rexp
  refine AnalyticAt.fun_inv (f := fun Y => ‖F Y‖) (ha.congr ?_) (norm_ne_zero_iff.mpr hn)
  filter_upwards [hf.continuousAt.eventually_ne hn] with Y hy
  simp only [Function.comp_apply, Real.log_pow]
  push_cast
  rw [show 2 * Real.log ‖F Y‖ * (1/2) = Real.log ‖F Y‖ by ring,
    Real.exp_log (norm_pos_iff.mpr hy)]

/-- The total Coulomb potential is real analytic wherever all nuclear and pair
distances are nonzero. No analyticity hypothesis is needed for unique continuation. -/
theorem coulomb_potential_analyticOn_off_collisions {N M : ℕ} (Z : Fin M → ℝ)
    (R : Fin M → Pos3) (lam : ℝ) :
    AnalyticOnNhd ℝ (fun X : Config N =>
      (∑ i, -(∑ a, Z a * ‖particlePos i X - R a‖⁻¹)) +
      lam * ∑ i, ∑ j ∈ Finset.Ioi i, ‖particlePos i X - particlePos j X‖⁻¹)
      {X | (∀ i j : Fin N, i ≠ j → particlePos i X ≠ particlePos j X) ∧
        (∀ (i : Fin N) (a : Fin M), particlePos i X ≠ R a)} := by
  rintro X ⟨hp,hn⟩
  apply AnalyticAt.add
  · apply Finset.analyticAt_fun_sum
    intro i _
    apply AnalyticAt.neg
    apply Finset.analyticAt_fun_sum
    intro a _
    exact analyticAt_const.mul (analytic_inv_dist
      (((particlePos i).analyticAt X).sub analyticAt_const) (sub_ne_zero.mpr (hn i a)))
  · apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact analytic_inv_dist (((particlePos i).analyticAt X).sub ((particlePos j).analyticAt X))
      (sub_ne_zero.mpr (hp i j (Finset.mem_Ioi.mp hj).ne))

end FormalChemPDE.UCP
