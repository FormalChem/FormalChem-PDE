/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.Theorem8ABounds
public import FormalChemPDE.Periodic.ThermalAnalyticity
public import Mathlib
public import TauCeti
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import all FormalChemPDE.Periodic.ThermalAnalyticity
import all FormalChemPDE.Periodic.ThermalSemigroupAnalytic
import all FormalChemPDE.Periodic.PeriodicDensityIdentity
import all FormalChemPDE.Periodic.PeriodicManyBody
import all FormalChemPDE.Periodic.PeriodicSpectrum
import all FormalChemPDE.Periodic.PeriodicGibbs
import all FormalChemPDE.Periodic.Theorem8ABounds

@[expose] public section

noncomputable section
namespace FormalChemPDE.Periodic

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

private theorem weakThermalSelection {p : ℝ≥0∞} (hp : 1 < p) (ht : p ≠ ⊤)
    (v : ℕ → Lp0Torus3 p hp.le ht) {C : ℝ} (hb : ∀ᶠ k in atTop, ‖v k‖ ≤ C) :
    ∃ (u : Lp0Torus3 p hp.le ht) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ l : StrongDual ℝ (Lp0Torus3 p hp.le ht),
        Tendsto (fun k => l (v (φ k))) atTop (𝓝 (l u)) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let P := Lp0Torus3 p hp.le ht
  let : UniformConvexSpace (Lp ℝ p lebesgueTorus3) := Lp.uniformConvexSpace hp ht
  let : UniformConvexSpace P := by
    constructor
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := exists_forall_sphere_dist_add_le_two_sub (Lp ℝ p lebesgueTorus3) hε
    exact ⟨δ,hδ,fun x hx y hy hxy => h (x:=x.val) hx (y:=y.val) hy hxy⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have hc := TauCeti.isCompact_toWeakSpace_closedBall (𝕜:=ℝ) (E:=P)
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 C
  have hh (k : ℕ) : toWeakSpace ℝ P (v (N+k)) ∈ toWeakSpace ℝ P '' Metric.closedBall 0 C :=
    ⟨_,show v (N+k) ∈ Metric.closedBall 0 C by simpa using hN (N+k) (by omega),rfl⟩
  obtain ⟨_,⟨u,_,rfl⟩,s,hs,hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hc hh
  exact ⟨u,fun k => N+s k,fun _ _ h => Nat.add_lt_add_left (hs h) N,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim⟩

section Minty
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : E →L[ℝ] F →L[ℝ] ℝ) (D : E → F) (ha : AnalyticOnNhd ℝ D Set.univ)
  (hd : ∀ x f, f ≠ 0 → 0 < B f (-(fderiv ℝ D x f)))

include ha hd in
private theorem thermalAntitone (x y : E) : 0 ≤ B (y-x) (D x - D y) := by
  by_cases he : y = x
  · simp [he]
  let f := y - x
  let u := fun t : ℝ => x + t • f
  let g := fun t : ℝ => -B f (D (u t))
  have hm : StrictMono g := by
    apply strictMono_of_deriv_pos
    intro t
    have hu : HasDerivAt u f t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const f).const_add x)
    have h := (ha (u t) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hu
    have hg : HasDerivAt g (-B f (fderiv ℝ D (u t) f)) t :=
      ((B f).hasFDerivAt.comp_hasDerivAt t h).neg
    rw [hg.deriv,← map_neg]
    exact hd _ _ (sub_ne_zero.mpr he)
  have hl := hm zero_lt_one
  simp only [g,u,f,zero_smul,one_smul,add_zero,add_sub_cancel,neg_lt_neg_iff] at hl
  rw [map_sub]
  exact sub_nonneg.mpr hl.le

/- The weak–strong graph of the thermal map is closed. The derivative at the
limit supplies a separating direction for the Minty inequality. -/
include ha hd in
private theorem thermalGraphLimit (v : ℕ → E) (u : E) (y : F)
    (hw : ∀ l : StrongDual ℝ E, Tendsto (fun k => l (v k)) atTop (𝓝 (l u)))
    (hy : Tendsto (fun k => D (v k)) atTop (𝓝 y))
    (hs : Function.Surjective (fderiv ℝ D u)) : D u = y := by
  have hw' := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto (𝕜 := ℝ)).mpr hw
  obtain ⟨R,_,hr⟩ := hw'.isBounded_range_of_toWeakSpace.exists_pos_norm_le
  have hi (x : E) : 0 ≤ B (u-x) (D x - y) := by
    have ht : Tendsto (fun k => B (v k - x) (D (v k) - y)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        (show Tendsto (fun k => (‖B‖ * (R+‖x‖)) * ‖D (v k)-y‖) atTop (𝓝 0) by
          simpa only [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul (‖B‖ * (R+‖x‖)))
      apply ((B _).le_opNorm _).trans
      exact mul_le_mul_of_nonneg_right ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add_left (hr _ (Set.mem_range_self k)) _))
        (norm_nonneg _))) (norm_nonneg _)
    have h := (hw (B.flip (D x - y))).sub_const (B x (D x - y))
    rw [map_sub B,sub_apply]
    apply ge_of_tendsto (show Tendsto (fun k => B (v k - x) (D x - D (v k))) atTop
      (𝓝 (B u (D x-y) - B x (D x-y))) from by
        have hl := h.sub ht
        rw [sub_zero] at hl
        refine hl.congr' (Eventually.of_forall fun k => ?_)
        simp only [ContinuousLinearMap.flip_apply,map_sub,sub_apply]
        abel)
    exact Eventually.of_forall fun k => thermalAntitone B D ha hd x (v k)
  obtain ⟨f,hf⟩ := hs (y - D u)
  by_contra hne
  have hf0 : f ≠ 0 := fun he => hne (sub_eq_zero.mp (hf.symm.trans (by rw [he,map_zero]))).symm
  have hp := hd u f hf0
  rw [hf,neg_sub] at hp
  have ht : Tendsto (fun t : ℝ => u + t • f) (𝓝[>] 0) (𝓝 u) := by
    simpa only [zero_smul,add_zero] using (by fun_prop :
      Continuous (fun t : ℝ => u + t • f)).continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  have hl := (B f).continuous.continuousAt.tendsto.comp
    ((((ha u (Set.mem_univ _)).continuousAt.tendsto.comp ht)).sub_const y)
  obtain ⟨t,hpos,ht'⟩ := ((hl.eventually (lt_mem_nhds hp)).and self_mem_nhdsWithin).exists
  have h := hi (u + t • f)
  rw [sub_add_cancel_left,map_neg,map_smul,neg_apply,
    smul_apply,smul_eq_mul] at h
  exact (not_lt.mpr h) (neg_neg_of_pos (mul_pos ht' hpos))

include ha hd in
private theorem thermalGlobal [CompleteSpace E] [CompleteSpace F] (V : Set F)
    (hc : Convex ℝ V) (ho : IsOpen V) (hr : IsOpen (Set.range D))
    (hm : Set.MapsTo D Set.univ V) (hi : Function.Injective D)
    (he : ∀ x, ∃ e : E ≃L[ℝ] F, fderiv ℝ D x = e.toContinuousLinearMap)
    (hb : ∀ (v : ℕ → E) (y : F), y ∈ V → Tendsto (fun k => D (v k)) atTop (𝓝 y) →
      ∃ (u : E) (s : ℕ → ℕ), StrictMono s ∧ ∀ l : StrongDual ℝ E,
        Tendsto (fun k => l (v (s k))) atTop (𝓝 (l u))) :
    AnalyticOnNhd ℝ D Set.univ ∧ ∃ g : F → E, AnalyticOnNhd ℝ g V ∧
      Set.MapsTo D Set.univ V ∧ (∀ v, g (D v) = v) ∧ (∀ y ∈ V, D (g y) = y) := by
  have hs : V ⊆ Set.range D := by
    apply hc.isPreconnected.subset_of_closure_inter_subset hr
      ⟨D 0, hm (Set.mem_univ 0), Set.mem_range_self 0⟩
    rintro y ⟨hcl,hy⟩
    obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp hcl
    choose v hv using hz
    have ht : Tendsto (fun k => D (v k)) atTop (𝓝 y) :=
      hl.congr' (Eventually.of_forall fun k => (hv k).symm)
    obtain ⟨u,s,hsm,hw⟩ := hb v y hy ht
    obtain ⟨e,heq⟩ := he u
    exact ⟨u, thermalGraphLimit B D ha hd (v ∘ s) u y hw (ht.comp hsm.tendsto_atTop)
      (by rw [heq]; exact e.surjective)⟩
  have hL := Function.leftInverse_invFun hi
  have hR : ∀ y ∈ V, D (Function.invFun D y) = y := fun _ hy => Function.invFun_eq (hs hy)
  exact ⟨ha, Function.invFun D, analyticOnNhd_globalInverse_banach isOpen_univ ho ha
    (fun x _ => he x) (fun x _ => hL x) hR (fun _ _ => Set.mem_univ _),hm,hL,hR⟩

end Minty


private theorem thermalBoundAlong {n q : ℕ} (hq : q = 1 ∨ q = 2)
    {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (y : PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hy : y ∈ centeredDensityConeWPlus p hp2 hp3 (n+1))
    (ht : Tendsto (fun k => centeredGibbsDensityMap n q (by omega) hp2 hp3 w lam hlam β hβ (v k))
      atTop (𝓝 y)) : ∃ C : ℝ, ∀ᶠ k in atTop, ‖v k‖ ≤ C := by
  let ρ := fun k => canonicalGibbsDensityMap n q (by omega) hp2 hp3 w lam hlam β hβ (v k)
  let c : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3) :=
    constW2p (((n+1:ℕ) : ℝ) / torusVol)
  let r := y.val + c
  have hρ (k) : ρ k ∈ DensityConeWPlus p hp2 hp3 (n+1) :=
    canonicalGibbsDensityMap_mem_DensityConeWPlus n q (by omega) hp2 hp3 w lam hlam β hβ (v k)
  have hr : Tendsto ρ atTop (𝓝 r) := (continuous_subtype_val.continuousAt.tendsto.comp ht).add_const c
  obtain ⟨Φ,_,hmono,_,hb⟩ := theorem_8A_finite_temp n q hq hp2 hp3 w hlam hβ
  let f := r.contRep hp2
  let m := sInf (Set.range f)
  have hm : 0 < m := hy
  have hlim : Tendsto (fun k => (ρ k).contRep hp2) atTop (𝓝 f) := by
    simpa only [Function.comp_def,PeriodicW2p.contRepCLM_apply,f] using
      ((PeriodicW2p.contRepCLM hp2).continuous.tendsto r).comp hr
  refine ⟨Φ (‖r‖+1) (m/2)⁻¹,?_⟩
  filter_upwards [hr.norm.eventually (gt_mem_nhds (lt_add_one ‖r‖)),
    (Metric.tendsto_nhds.mp hlim) (m/2) (half_pos hm)] with k hk hd
  have hl : m/2 ≤ sInf (Set.range ((ρ k).contRep hp2)) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have hx : m ≤ f x := csInf_le ((isCompact_range f.continuous).bddBelow) ⟨x,rfl⟩
    rw [dist_eq_norm] at hd
    have h := (((ρ k).contRep hp2 - f).norm_coe_le_norm x).trans hd.le
    rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at h
    linarith only [hx,(abs_le.mp h).1]
  have hn : 0 < ‖ρ k‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h0 : (ρ k).contRep hp2 = 0 := by
      rw [← PeriodicW2p.contRepCLM_apply,he,map_zero]
    have hpos := (hρ k).2
    simp [h0] at hpos
  exact (hb β le_rfl (v k) _ (hρ k)
    (canonicalGibbsDensityW2p_ae_eq n q (by omega) hp2 hp3 w lam hlam β hβ (v k)).symm).trans
    (hmono _ _ _ _ hn hk.le (inv_pos.mpr (hρ k).2)
      (by simpa only [one_div] using one_div_le_one_div_of_le (half_pos hm) hl))

/-- Theorem 8B(1) — `centeredGibbsDensityMap` is a global real-analytic diffeomorphism onto `centeredDensityConeWPlus`.
    The result for `canonicalGibbsDensityMap` onto `DensityConeWPlus` follows by adding `constW2p ((n+1)/torusVol)`. -/
theorem theorem_8B1_global_thermal_diffeo
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) :
    let hp1 := lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2
    let hptop := ne_top_of_lt hp3
    let f := centeredGibbsDensityMap n q (by rcases hq with rfl | rfl <;> omega) hp2 hp3 w lam hlam β hβ
    let V := centeredDensityConeWPlus p hp2 hp3 (n + 1)
    AnalyticOnNhd ℝ f Set.univ ∧
    ∃ g : PeriodicW2p0 p hp1 hptop → Lp0Torus3 p (le_of_lt hp1) hptop,
      AnalyticOnNhd ℝ g V ∧
      Set.MapsTo f Set.univ V ∧
      (∀ v, g (f v) = v) ∧
      (∀ y ∈ V, f (g y) = y) := by
  intro hp1 hptop f V
  have hq' : 0 < q := by omega
  have ha := centeredGibbsDensityMap_analytic n q hq' hp2 hp3 w lam hlam β hβ
  have he := thermal_derivative_isEquiv n q hq' hp2 hp3 w lam hlam β hβ
  have hm : Set.MapsTo f Set.univ V := fun v _ =>
    centeredGibbsDensityMap_mem_centeredDensityConeWPlus n q hq' hp2 hp3 w lam hlam β hβ v
  let : Fact (1 ≤ p) := ⟨hp1.le⟩
  let L := (W2pAmbient.valueL p).comp
    ((PeriodicW2pSubmodule p hp1 hptop).subtypeL.comp (PeriodicW2p0Submodule p hp1 hptop).subtypeL)
  let B := ((thermalLpPairing hp2.le hp3).flip.comp L).flip
  have hd (x a) (hne : a ≠ 0) : 0 < B a (-(fderiv ℝ f x a)) :=
    thermalPairing_strict n q hq' hp2 hp3 w lam hlam β hβ x a hne
  refine thermalGlobal B f ha hd V (convex_centeredDensityConeWPlus p hp2 hp3 (n+1))
    (isOpen_centeredDensityConeWPlus p hp2 hp3 (n+1))
    (isOpen_range_centeredGibbsDensityMap n q hq' hp2 hp3 w lam hlam β hβ) hm
    (centeredGibbsDensityMap_injective n q hq' hp2 hp3 w lam hlam β hβ) he ?_
  intro v y hy ht
  obtain ⟨_,hb⟩ := thermalBoundAlong hq hp2 hp3 w hlam hβ v y hy ht
  exact weakThermalSelection hp1 hptop v hb

namespace ThermalVariational

/- The support argument is kept private so the thermal module has no dependency
on the continuation and proximal results. -/
local instance (priority := 4000) l2AsAddGroup (m q : ℕ) : AddCommGroup (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).normedAddCommGroup.toAddCommGroup

local instance (priority := 4000) l2AsModule (m q : ℕ) : Module ℂ (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).toSubmodule.module

private theorem lieb_real_value {n q : ℕ} {w : AdmissiblePairInteraction} {lam : ℝ}
    (hlam : 0 ≤ lam) {x : Lp ℝ 2 lebesgueTorus3} (hx : liebFunctional n q w.pot lam x ≠ ⊤) :
    ∃ r : ℝ, liebFunctional n q w.pot lam x = r := by
  obtain ⟨b,hb⟩ := liebFunctional_bddBelow n q w hlam
  exact ⟨_, (EReal.coe_toReal hx ((EReal.bot_lt_coe b).trans_le (hb x)).ne').symm⟩

private theorem eq_of_hasSum_eq {ι : Type*} {f g : ι → ℝ} {s : ℝ}
    (hf : HasSum f s) (hg : HasSum g s) (h : ∀ i, f i ≤ g i) (i : ι) : f i = g i := by
  have hs := hg.sub hf
  have hl := hs.summable.le_tsum i (fun j _ => sub_nonneg.mpr (h j))
  rw [hs.tsum_eq, sub_self] at hl
  exact le_antisymm (h i) (sub_nonpos.mp hl)

private theorem lieb_minimizer_rayleigh_eq {n q : ℕ} {w : AdmissiblePairInteraction}
    {lam : ℝ} (hlam : 0 ≤ lam) {σ V : Lp ℝ 2 lebesgueTorus3}
    {Γ : PeriodicEnsemble n q} (hΓ : IsGibbsConstrainedMinimizer w.pot lam 0 σ Γ)
    (hs : InLiebSubdiff n q w.pot lam σ (-V)) (i : Γ.index) (hi : 0 < Γ.weight i) :
    (periodicForm V w.pot lam (Γ.state i) (Γ.state i)).re =
      periodicGroundEnergy (n+1) q V w.pot lam := by
  let b := ensembleKinetic Γ + lam * ensembleInteraction w.pot Γ
  have hb : (b:EReal) ≤ gibbsFreeEnergy n q w.pot lam 0 σ := by
    simpa only [NNReal.coe_zero,zero_mul,sub_zero] using hΓ.2.le
  let E := b + ⟪V,σ⟫_ℝ
  have lower (z : H1AsTorus (n+1) q) (hz : ‖H1AsTorus.toL2As (N:=n+1) (q:=q) z‖ = 1) :
      E ≤ (periodicForm V w.pot lam z z).re := by
    let m := periodicDensity_H1_memLp z
    let η := m.toLp _
    have he := m.coeFn_toLp.symm
    have h := real_potential_test n q w.pot lam 0 hs hb (gibbsFreeEnergy_le_pure w.pot lam 0 z hz he)
    change b + ⟪-V,η-σ⟫_ℝ ≤ _ at h
    rw [inner_neg_left,inner_sub_right] at h
    rw [form_density_pairing z V w.pot lam he]
    dsimp only [E]
    linarith only [h]
  have hw : HasSum Γ.weight 1 := Γ.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  have hw' := hw.mul_right E
  rw [one_mul] at hw'
  have hi' := eq_of_hasSum_eq hw' (hasSum_ensemble_form Γ V σ hΓ.1 w lam hlam)
    (fun j => mul_le_mul_of_nonneg_left (lower _ (Γ.orthonormal.norm_eq_one j)) (Γ.weight_nonneg j)) i
  apply le_antisymm
  · rw [← mul_left_cancel₀ hi.ne' hi']
    apply le_csInf
    · exact ⟨_,Γ.state i,Γ.orthonormal.norm_eq_one i,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact lower z hz
  exact rayleigh_of_gibbs_subdiff w.pot lam 0 V σ hs hb _ (Γ.orthonormal.norm_eq_one i)


private theorem liebFunctional_attained {n q : ℕ} {w : AdmissiblePairInteraction}
    {lam : ℝ} (hlam : 0 ≤ lam) {ρ : Lp ℝ 2 lebesgueTorus3}
    (hfin : liebFunctional n q w.pot lam ρ ≠ ⊤) :
    ∃ Θ : PeriodicEnsemble n q, IsGibbsConstrainedMinimizer w.pot lam 0 ρ Θ := by
  obtain ⟨a,ha⟩ := lieb_real_value hlam hfin
  let S := {r : ℝ | a < r}
  have hn : S.Nonempty := ⟨a+1,by change a < a+1; linarith⟩
  obtain ⟨r,hr,ht,hrS⟩ := exists_seq_tendsto_sInf hn (show BddBelow S from ⟨a,fun _ h => le_of_lt h⟩)
  rw [show S = Set.Ioi a from rfl,csInf_Ioi] at ht
  have hΓ (k) : ∃ Γ : PeriodicEnsemble n q, ensembleDensity Γ =ᵐ[lebesgueTorus3] ρ ∧
      ensembleKinetic Γ + lam*ensembleInteraction w.pot Γ ≤ r k := by
    have hk : liebFunctional n q w.pot lam ρ < ↑(r k) :=
      ha.trans_lt (EReal.coe_lt_coe_iff.mpr (hrS k))
    obtain ⟨_,⟨Γ,hΓ,rfl⟩,hE⟩ := sInf_lt_iff.mp hk
    exact ⟨Γ,hΓ,(EReal.coe_lt_coe_iff.mp (by simpa only [NNReal.coe_zero,zero_mul,sub_zero] using hE)).le⟩
  choose Γ hρ hE using hΓ
  let m := ∑ j : Fin (n+1), ∑ _k ∈ Finset.Ioi j, min w.lowerBound 0
  have hK (k) : ensembleKinetic (Γ k) ≤ r 0-lam*m := by
    have h := mul_le_mul_of_nonneg_left (ensembleInteraction_lower w (Γ k)) hlam
    change lam*m ≤ _ at h
    linarith only [h,hE k,hr (Nat.zero_le k)]
  obtain ⟨Θ,s,hs,H⟩ := ensemble_limit_columns n q Γ hK
  have hlow (A : Set Torus3) (hA : MeasurableSet A) :
      (∫ x in A, ensembleDensity Θ x ∂lebesgueTorus3) ≤ ∫ x in A, ρ x ∂lebesgueTorus3 := by
    obtain ⟨L,hL⟩ := ensemble_set_mass_operator n q A hA
    let N : ℝ := ((n+1:ℕ):ℝ)
    have hNpos : 0 < N := by dsimp [N]; positivity
    let c := (∫ x in A, ρ x ∂lebesgueTorus3)/N
    have he (k) : (∑' i, (Γ (s k)).weight i * ‖L ((Γ (s k)).state i)‖^2) ≤ c := by
      apply (le_div_iff₀ hNpos).mpr
      rw [mul_comm,← hL]
      exact (integral_congr_ae (ae_restrict_of_ae (hρ _))).le
    have h := H _ L (fun _ => c) c tendsto_const_nhds he
    rw [hL]
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hNpos).mp h)
  have hΘ : ensembleDensity Θ =ᵐ[lebesgueTorus3] ρ := by
    have hi := (Lp.memLp ρ).integrable (by norm_num)
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (ensembleDensity_integrable Θ) hi
    intro A hA _
    have h₁ := integral_add_compl hA (ensembleDensity_integrable Θ)
    have h₂ := integral_add_compl hA hi
    rw [ensembleDensity_integral] at h₁
    rw [← integral_congr_ae (hρ 0),ensembleDensity_integral] at h₂
    exact le_antisymm (hlow A hA) (by linarith only [h₁,h₂,hlow Aᶜ hA.compl])
  refine ⟨Θ,hΘ,le_antisymm ?_ (gibbsFreeEnergy_le_trial w.pot lam 0 Θ hΘ)⟩
  obtain ⟨ι,hι,hL⟩ := ensemble_intrinsic_operator n q w hlam
  let := hι
  obtain ⟨L,b,hE'⟩ := hL
  have hb (k) : (∑' i, (Γ (s k)).weight i*‖L ((Γ (s k)).state i)‖^2) ≤ r (s k)-b := by
    have h := hE (s k)
    rw [hE'] at h
    linarith only [h]
  have he := H _ L _ _ ((ht.comp hs.tendsto_atTop).sub_const b) hb
  unfold liebFunctional at ha
  rw [ha,EReal.coe_le_coe_iff,NNReal.coe_zero,zero_mul,sub_zero,hE']
  linarith only [he]


private theorem single_mode_gap {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hs : A.IsFormalAdjoint A) (b : HilbertBasis I ℂ H) (d : I → ℝ)
    (hb : ∀ i, ∃ h : b i ∈ A.domain, A ⟨_,h⟩ = (d i : ℂ) • b i)
    {E : ℝ} (hd : ∀ i, E ≤ d i) (u : A.domain)
    (i : I) :
    (d i - E) * ‖⟪b i,(u:H)⟫_ℂ‖^2 ≤ (⟪(u:H), A u⟫_ℂ).re - E * ‖(u:H)‖^2 := by
  have hcoeff (i : I) : ⟪b i,A u⟫_ℂ = (d i : ℂ) * ⟪b i,(u:H)⟫_ℂ := by
    obtain ⟨hi,hi'⟩ := hb i
    have h := hs ⟨b i,hi⟩ u
    simp only [hi',inner_smul_left,Complex.conj_ofReal] at h
    exact h.symm
  have ht (i : I) : (⟪(u:H),b i⟫_ℂ * ⟪b i,A u⟫_ℂ).re = d i * ‖⟪b i,(u:H)⟫_ℂ‖^2 := by
    rw [hcoeff, mul_left_comm, ← inner_conj_symm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum := Complex.hasSum_re (b.hasSum_inner_mul_inner (u:H) (A u))
  simp only [ht] at hsum
  have hdiff := hsum.sub ((b.hasSum_norm_sq_inner (u:H)).mul_left E)
  have hi := hdiff.summable.le_tsum i (fun j _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (hd j) (sq_nonneg _)))
  rw [hdiff.tsum_eq] at hi
  rw [sub_mul]
  exact hi

set_option maxHeartbeats 800000 in
private theorem ground_graph_of_minimal_form {m q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3}
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : H1AsTorus m q)
    (hn : ‖H1AsTorus.toL2As (N:=m) (q:=q) u‖ = 1)
    (hu : (periodicForm (toL2Lp v.val hp2) w.pot lam u u).re =
      periodicGroundEnergy m q (toL2Lp v.val hp2) w.pot lam) :
    let x := H1AsTorus.toL2As (N:=m) (q:=q) u
    let E := periodicGroundEnergy m q (toL2Lp v.val hp2) w.pot lam
    (x,(E:ℂ) • x) ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).graph := by
  intro x E
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
  let J := H1AsTorus.toL2As (N:=m) (q:=q)
  let L := H2AsTorus.toH1As (N:=m) (q:=q)
  let Q := fun a : H1AsTorus m q => (periodicForm (toL2Lp v.val hp2) w.pot lam a a).re
  have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
  have hd (i) : E ≤ s.eigval i := by
    unfold E
    rw [periodicGroundEnergy_eq_iInf_eigval m q hp2 hp3 v w lam hlam]
    exact ciInf_le s.bddBelow i
  apply graph_of_supported_eigencoefficients hH.isClosed s.basis s.eigval s.hasEigenvector
  intro i hi
  have hgap (a : H1AsTorus m q) :
      (s.eigval i-E) * ‖⟪s.basis i,J a⟫_ℂ‖^2 ≤ Q a - E * ‖J a‖^2 := by
    refine isClosed_property (p:=fun a =>
      (s.eigval i-E) * ‖⟪s.basis i,J a⟫_ℂ‖^2 ≤ Q a - E * ‖J a‖^2)
      (denseRange_H2As_to_H1As m q) ?_ ?_ a
    · have hc : Continuous Q := Complex.continuous_re.comp (continuous_periodicForm_diag m q _ w lam)
      exact isClosed_le (continuous_const.mul ((continuous_const.inner (𝕜:=ℂ) J.continuous).norm.pow 2))
        (hc.sub (continuous_const.mul (J.continuous.norm.pow 2)))
    · intro z
      let J₂ := H2AsTorus.toL2As (N:=m) (q:=q)
      have hz : J₂ z ∈ H.domain :=
        (periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam m q).symm.le
          (show J₂ z ∈ J₂.toLinearMap.range from ⟨z,rfl⟩)
      have hQ : Q (L z) = (⟪J₂ z, H ⟨_,hz⟩⟫_ℂ).re :=
        congrArg Complex.re (periodicHamiltonian_form_eq m q hp2 hp3 v w lam hlam (L z) z).symm
      change (s.eigval i-E) * ‖⟪s.basis i,J₂ z⟫_ℂ‖^2 ≤ Q (L z) - E * ‖J₂ z‖^2
      exact (single_mode_gap hH.isFormalAdjoint s.basis s.eigval s.hasEigenvector hd ⟨J₂ z,hz⟩ i).trans_eq
        (congrArg (fun r : ℝ => r - E * ‖J₂ z‖^2) hQ.symm)
  have hg := hgap u
  rw [show Q u = E from hu,show ‖J u‖ = 1 from hn,one_pow,mul_one,sub_self] at hg
  rw [HilbertBasis.repr_apply_apply] at hi
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_left hg
    (sq_pos_of_pos (norm_pos_iff.mpr hi)))) (hd i)


/-- Inverse of the variational implication, including the endpoint exponent two. -/
private theorem groundEnsemble_of_inLiebSubdiff {n q : ℕ} {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    {ρ : Lp ℝ 2 lebesgueTorus3}
    (hs : InLiebSubdiff n q w.pot lam ρ (-toL2Lp v.val hp2)) :
    ∃ Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ := by
  obtain ⟨Δ,hΔ⟩ := liebFunctional_attained (n:=n) (q:=q) (w:=w) hlam hs.1
  let I := {a // 0 < Δ.weight a}
  let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
  let J₂ := H2AsTorus.toL2As (N:=n+1) (q:=q)
  let H := periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  have hg (i : I) : (J (Δ.state i.val),(E:ℂ) • J (Δ.state i.val)) ∈ H.graph :=
    ground_graph_of_minimal_form (hp2:=hp2) (hp3:=hp3) v w lam hlam (Δ.state i.val)
      (Δ.orthonormal.norm_eq_one _) (lieb_minimizer_rayleigh_eq hlam hΔ hs i.val i.property)
  have he (i : I) : ∃ u, J₂ u = J (Δ.state i.val) := by
    exact (periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam (n+1) q).le
      (LinearPMap.mem_domain_of_mem_graph (hg i))
  choose u hu using he
  have horth : Orthonormal ℂ (fun i => J₂ (u i)) := by
    simp only [hu]
    exact Δ.orthonormal.comp Subtype.val Subtype.val_injective
  have hw : ∑' i : I, Δ.weight i.val = 1 := by
    simpa only [mul_one] using (tsum_positive_weights Δ.weight Δ.weight_nonneg
      (fun _ => 1)).trans (by simpa only [mul_one] using Δ.weight_tsum)
  have hev (i : I) : ∃ h : J₂ (u i) ∈ H.domain, H ⟨_,h⟩ = (E:ℂ) • J₂ (u i) := by
    rw [hu]
    have hi := hg i
    exact ⟨LinearPMap.mem_domain_of_mem_graph hi,H.mem_graph_snd_inj (H.mem_graph _) hi rfl⟩
  let Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam :=
    { index := I
      countable := by unfold I; infer_instance
      weight := fun i => Δ.weight i.val
      weight_nonneg := fun i => i.property.le
      weight_tsum := hw
      stateH2 := u
      orthonormal := horth
      is_ground_eigen := hev }
  refine ⟨Γ,EventuallyEq.trans (Eventually.of_forall fun x => ?_) hΔ.1⟩
  change (∑' i : I, Δ.weight i.val * periodicDensity (n:=n) (q:=q) (J₂ (u i)) x) = _
  simp only [hu]
  exact tsum_positive_weights Δ.weight Δ.weight_nonneg
    (fun i => periodicDensity (n:=n) (q:=q) (J (Δ.state i)) x)


private theorem thermalSupportLimit {n q : ℕ} {w : AdmissiblePairInteraction} {lam : ℝ}
    (hlam : 0 ≤ lam) (z : Lp ℝ 2 lebesgueTorus3)
    (hz : liebFunctional n q w.pot lam z < ⊤)
    (V : ℕ → Lp ℝ 2 lebesgueTorus3) (u : Lp ℝ 2 lebesgueTorus3)
    (hw : ∀ y, Tendsto (fun k => ⟪V k,y⟫_ℝ) atTop (𝓝 ⟪u,y⟫_ℝ))
    (β : ℕ → ℝ) (hβ : ∀ k, 0 < β k) (ht : Tendsto β atTop atTop)
    (Γ : ℕ → PeriodicEnsemble n q) {C : ℝ} (hc : ∀ k, vonNeumannEntropy (Γ k) ≤ C)
    (hm : ∀ k, IsGibbsConstrainedMinimizer w.pot lam ⟨(β k)⁻¹, (inv_pos.mpr (hβ k)).le⟩ z (Γ k))
    (hs : ∀ k, InGibbsSubdiff n q w.pot lam ⟨(β k)⁻¹, (inv_pos.mpr (hβ k)).le⟩ z (-(V k))) :
    InLiebSubdiff n q w.pot lam z (-u) := by
  obtain ⟨a,ha⟩ := lieb_real_value hlam hz.ne
  unfold liebFunctional at ha
  refine ⟨hz.ne,fun y => ?_⟩
  rw [ha,← EReal.coe_add,inner_neg_left]
  apply le_sInf
  rintro _ ⟨Δ,hΔ,rfl⟩
  rw [EReal.coe_le_coe_iff,NNReal.coe_zero,zero_mul,sub_zero]
  have hl : Tendsto (fun k => a - (β k)⁻¹*C - ⟪V k,y-z⟫_ℝ) atTop (𝓝 (a + -⟪u,y-z⟫_ℝ)) := by
    simpa only [Pi.inv_apply,zero_mul,sub_eq_add_neg,neg_zero,add_zero] using
      ((ht.inv_tendsto_atTop.mul_const C).const_sub a).sub (hw (y-z))
  apply le_of_tendsto hl
  refine Eventually.of_forall fun k => ?_
  have h₁ := ha.ge.trans (gibbsFreeEnergy_le_trial w.pot lam 0 (Γ k) (hm k).1)
  rw [EReal.coe_le_coe_iff,NNReal.coe_zero,zero_mul,sub_zero] at h₁
  have h₂ := ((hs k).2 y).trans (gibbsFreeEnergy_le_trial w.pot lam _ Δ hΔ)
  rw [← (hm k).2,← EReal.coe_add,EReal.coe_le_coe_iff,inner_neg_left] at h₂
  change ensembleKinetic (Γ k) + lam * ensembleInteraction w.pot (Γ k) -
    (β k)⁻¹ * vonNeumannEntropy (Γ k) + -⟪V k,y-z⟫_ℝ ≤
    ensembleKinetic Δ + lam * ensembleInteraction w.pot Δ - (β k)⁻¹ * vonNeumannEntropy Δ at h₂
  have hpos := (inv_pos.mpr (hβ k)).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (hc k) hpos,
    mul_nonneg hpos (vonNeumannEntropy_nonneg Δ)]

end ThermalVariational

section ZeroTemperature

variable (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1))

include hq hρ in
theorem canonicalGibbsDensityMap_preimage {β : ℝ} (hβ : 0 < β) :
    ∃ v, canonicalGibbsDensityMap n q (by omega) hp2 hp3 w lam hlam β hβ v = ρ := by
  obtain ⟨_,g,_,_,_,hr⟩ := theorem_8B1_global_thermal_diffeo n q hq hp2 hp3 w hlam hβ
  rw [densityConeWPlus_eq_image] at hρ
  obtain ⟨y,hy,he⟩ := hρ
  refine ⟨g y,?_⟩
  unfold canonicalGibbsDensityMap
  rw [hr y hy]
  exact he

include hq hρ in
private theorem thermalGroundLimit
    (β : ℕ → ℝ) (hb : ∀ k, 1 ≤ β k) (ht : Tendsto β atTop atTop)
    (v : ℕ → Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))
    (hv : ∀ k, canonicalGibbsDensityMap n q (by omega) hp2 hp3 w lam hlam
      (β k) (zero_lt_one.trans_le (hb k)) (v k) = ρ)
    (u : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))
    (hw : ∀ l : StrongDual ℝ (Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)),
      Tendsto (fun k => l (v k)) atTop (𝓝 (l u))) :
    ∃ Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 u w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp := by
  have hq' : 0 < q := by omega
  have hβ (k) := zero_lt_one.trans_le (hb k)
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let z := toL2Lp ρ.toLp hp2.le
  have hz : ⇑z =ᵐ[lebesgueTorus3] ρ.toLp := ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp
  let Γ (k) := canonicalGibbsState n q hq' hp2.le hp3 w lam hlam (β k) (hβ k) (v k)
  have he (k) : (Γ k).density =ᵐ[lebesgueTorus3] z := by
    refine EventuallyEq.trans ?_ hz.symm
    rw [← hv k]
    exact (canonicalGibbsDensityW2p_ae_eq n q hq' hp2 hp3 w lam hlam (β k) (hβ k) (v k)).symm
  have hm (k) := canonicalGibbsState_isConstrainedMinimizer (Γ k) z (he k)
  obtain ⟨C,_,hc⟩ := gibbs_kinetic_entropy_bounds n q hq' hp2 hp3 w hlam zero_lt_one
    (show 0 < ‖ρ‖+1 by positivity) hρ.2
  have hc' (k) : vonNeumannEntropy (Γ k).toEnsemble ≤ C :=
    (hc _ (by change (β k)⁻¹ ≤ (1:ℝ)⁻¹; exact inv_anti₀ zero_lt_one (hb k)) ρ hρ (lt_add_one _).le le_rfl _ (hm k)).2
  let J : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3) →L[ℝ] Lp ℝ 2 lebesgueTorus3 :=
    (Lp.ofExponentLEL ℝ ℝ hp2.le).comp (Lp0Submodule p (ne_top_of_lt hp3)).subtypeL
  have hJ (a) : J a = toL2Lp a.val hp2.le := by
    apply Lp.ext
    exact (EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp2.le a.val)).trans
      ((Lp.memLp a.val).mono_exponent hp2.le).coeFn_toLp.symm
  have hl (y : Lp ℝ 2 lebesgueTorus3) :
      Tendsto (fun k => ⟪J (v k),y⟫_ℝ) atTop (𝓝 ⟪J u,y⟫_ℝ) := by
    simp_rw [real_inner_comm y]
    exact hw ((innerSL ℝ y).comp J)
  have hs := ThermalVariational.thermalSupportLimit hlam z
    (liebFunctional_proper n q hq' hp2 hp3 w lam ρ hρ) _ (J u) hl β hβ ht
    (fun k => (Γ k).toEnsemble) hc' hm (fun k => by
      rw [hJ]; exact canonicalGibbsState_inGibbsSubdiff (Γ k) z (he k))
  rw [hJ] at hs
  obtain ⟨Δ,hΔ⟩ := ThermalVariational.groundEnsemble_of_inLiebSubdiff hp2.le hp3 u w hlam hs
  exact ⟨Δ,hΔ.trans hz⟩


include hq hρ in
theorem theorem_8B2_subseq_weak_convergence
    (β : ℕ → ℝ) (hb : ∀ k, 1 ≤ β k) (ht : Tendsto β atTop atTop)
    (v : ℕ → Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))
    (hv : ∀ k, canonicalGibbsDensityMap n q (by omega) hp2 hp3 w lam hlam
      (β k) (zero_lt_one.trans_le (hb k)) (v k) = ρ) :
    ∃ (u : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))
      (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 u w lam hlam) (s : ℕ → ℕ),
      StrictMono s ∧ (∀ l : StrongDual ℝ (Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)),
        Tendsto (fun k => l (v (s k))) atTop (𝓝 (l u))) ∧
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp := by
  obtain ⟨Φ,_,_,_,hΦ⟩ := theorem_8A_finite_temp n q hq hp2 hp3 w hlam zero_lt_one
  have hB (k) : ‖v k‖ ≤ Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹ := by
    refine hΦ _ (hb k) _ ρ hρ ?_
    rw [← hv k]
    exact (canonicalGibbsDensityW2p_ae_eq n q (by omega) hp2 hp3 w lam hlam (β k)
      (zero_lt_one.trans_le (hb k)) (v k)).symm
  obtain ⟨u,s,hsm,hw⟩ := weakThermalSelection (lt_trans (by norm_num) hp2)
    (ne_top_of_lt hp3) v (Eventually.of_forall hB)
  obtain ⟨Γ,hΓ⟩ := thermalGroundLimit n q hq hp2 hp3 w hlam ρ hρ (β ∘ s)
    (fun k => hb (s k)) (ht.comp hsm.tendsto_atTop) (v ∘ s) (fun k => hv (s k)) u hw
  exact ⟨u,Γ,s,hsm,hw,hΓ⟩

end ZeroTemperature

/-- Theorem 8B(2) (Existence) — UNCONDITIONAL: global interacting ensemble `v`-representability
    `𝒱_ens^+(λ) = 𝒲_+`. -/
theorem theorem_8B2_ensemble_v_rep_exists
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    ∃ (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
      (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
      groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) := by
  let β (k : ℕ) : ℝ := k+1
  have hb (k) : 1 ≤ β k := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have ht : Tendsto β atTop atTop := tendsto_atTop_mono
    (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose v hv using fun k => canonicalGibbsDensityMap_preimage n q hq hp2 hp3 w hlam ρ_star hρ
    (zero_lt_one.trans_le (hb k))
  obtain ⟨u,Γ,_,_,_,hΓ⟩ := theorem_8B2_subseq_weak_convergence n q hq hp2 hp3 w hlam ρ_star hρ β hb ht v hv
  exact ⟨u,Γ,hΓ⟩

namespace ThermalCompactness

private def osc (R : ℝ) (x y : Torus3) : ℝ :=
  Real.sqrt (∑' k, (‖char3 k x - char3 k y‖ * (1+freqSq k)⁻¹)^2) * Real.sqrt R

private theorem osc_majorant (k : Fin 3 → ℤ) (x y : Torus3) :
    ‖(‖char3 k x - char3 k y‖ * (1+freqSq k)⁻¹)^2‖ ≤ 4 * ((1+freqSq k)⁻¹)^2 := by
  rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := norm_sub_le (char3 k x) (char3 k y)
  rw [norm_char3,norm_char3] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

private theorem osc_continuous (R : ℝ) (x : Torus3) : Continuous (osc R x) := by
  apply Continuous.mul _ continuous_const
  apply Continuous.sqrt
  exact continuous_tsum (fun k => (((continuous_const.sub (char3C k).continuous).norm).mul
    continuous_const).pow 2) (summable_inverse_freqSq_sq.mul_left 4) (fun k y => osc_majorant k x y)

/- A common modulus independent of the multiplicity of the Hilbert fibre. -/
private theorem field_modulus {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : PeriodicH2 H) {R : ℝ}
    (hR : (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) ≤ R)
    (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) :
    ∃ U : C(Torus3,H), ⇑u.toL2 =ᵐ[haarTorus3] U ∧ (∀ x, ‖U x‖ = 1) ∧
      ∀ x y, ‖U x - U y‖ ≤ osc R x y := by
  let c := fourierCoeff3 u.toL2
  let W k := 1 + freqSq k
  have hW k : 0 < W k := by dsimp [W]; linarith [freqSq_nonneg k]
  have hs : Summable (fun k => W k ^ 2 * ‖c k‖ ^ 2) := by
    simpa only [W,c,PeriodicH2.fourierEquiv,Equiv.coe_fn_mk,parsevalEquivTorus3_apply] using (PeriodicH2.fourierEquiv u).property
  have hc : Summable (fun k => ‖c k‖) := by
    apply (summable_inverse_freqSq_sq.add hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    have hprod : (W k)⁻¹ * (W k * ‖c k‖) = ‖c k‖ := by rw [← mul_assoc,inv_mul_cancel₀ (hW k).ne',one_mul]
    change ‖c k‖ ≤ (W k)⁻¹^2 + W k^2 * ‖c k‖^2
    nlinarith only [sq_nonneg ((W k)⁻¹-W k*‖c k‖),hprod,norm_nonneg (c k)]
  let a (k : Fin 3 → ℤ) := char3C k • ContinuousMap.const Torus3 (c k)
  have ha : Summable a := Summable.of_norm_bounded hc fun k => by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖char3 k x • c k‖ ≤ ‖c k‖
    rw [norm_smul,norm_char3,one_mul]
  let T := ContinuousMap.toLp (E:=H) 2 haarTorus3 ℂ
  have hT k : T (a k) = smulCharLp k (c k) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℂ) (a k),coeFn_smulCharLp k (c k)] with x hx hy
    exact hx.trans hy.symm
  have hv := isHilbertSum_modeIsometry.hasSum_linearIsometryEquiv_symm (parsevalEquivTorus3 H u.toL2)
  change HasSum (fun k => modeIsometry k (parsevalEquivTorus3 H u.toL2 k))
    ((parsevalEquivTorus3 H).symm (parsevalEquivTorus3 H u.toL2)) at hv
  simp only [LinearIsometryEquiv.symm_apply_apply,parsevalEquivTorus3_apply,modeIsometry_apply] at hv
  have he := ((ha.hasSum.mapL T).congr_fun fun k => (hT k).symm).unique hv
  have hrep : ⇑u.toL2 =ᵐ[haarTorus3] ⇑(∑' k, a k) := by
    rw [← he]
    exact ContinuousMap.coeFn_toLp ..

  let U := ∑' k, a k
  have : haarTorus3.IsOpenPosMeasure := by unfold haarTorus3; infer_instance
  have hn : (fun x => ‖U x‖) = fun _ => (1:ℝ) :=
    Measure.eq_of_ae_eq (μ:=haarTorus3) (by
      filter_upwards [hrep,hu] with x hx h
      exact (congrArg norm hx.symm).trans h) U.continuous.norm continuous_const
  refine ⟨U,hrep,congrFun hn,fun x y => ?_⟩
  let b k := ‖char3 k x - char3 k y‖ * (W k)⁻¹
  have hb : Summable (fun k => b k ^ (2:ℝ)) := by
    simp_rw [Real.rpow_two]
    exact Summable.of_norm_bounded (summable_inverse_freqSq_sq.mul_left 4)
      (fun k => osc_majorant k x y)
  have hg : Summable (fun k => (W k * ‖c k‖) ^ (2:ℝ)) := by
    simpa only [Real.rpow_two,mul_pow] using hs
  obtain ⟨hm,hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun k => show 0 ≤ b k from
      mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (hW k).le))
    (fun k => mul_nonneg (hW k).le (norm_nonneg (c k))) hb hg
  have heq k : ‖a k x - a k y‖ = b k * (W k * ‖c k‖) := by
    change ‖char3 k x • c k - char3 k y • c k‖ = _
    rw [← sub_smul,norm_smul]
    unfold b
    rw [mul_assoc,inv_mul_cancel_left₀ (hW k).ne']
  have hdiff := (ContinuousMap.hasSum_apply ha.hasSum x).sub (ContinuousMap.hasSum_apply ha.hasSum y)
  change ‖(∑' k, a k) x - (∑' k, a k) y‖ ≤ _
  rw [← hdiff.tsum_eq]
  refine (norm_tsum_le_tsum_norm (hm.congr fun k => (heq k).symm)).trans ?_
  simp_rw [heq]
  apply hle.trans
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow,mul_pow (W _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _)

private theorem modulus_compact (A : ℝ) (d : Torus3 → Torus3 → ℝ)
    (hd : ∀ x, Continuous (d x)) (hz : ∀ x, d x x = 0) :
    ∃ K : Set C(Torus3,ℝ), IsCompact K ∧ ∀ f : Torus3 → ℝ, (∀ x, ‖f x‖ ≤ A) →
      (∀ x y, ‖f x - f y‖ ≤ d x y) → ∃ g ∈ K, ⇑g = f := by
  let S := {f : Torus3 → ℝ | (∀ x, ‖f x‖ ≤ A) ∧ (∀ x y, ‖f x - f y‖ ≤ d x y)}
  have hc : IsClosed S := by
    simp only [S,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_le (continuous_apply x).norm continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_apply x).sub (continuous_apply y)).norm continuous_const)
  have hs : IsCompact S := by
    apply (isCompact_univ_pi fun _ : Torus3 => isCompact_closedBall (0:ℝ) A).of_isClosed_subset hc
    intro f hf x _
    simpa using hf.1 x
  have hcont (f) (hf : f ∈ S) : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [((hd x).tendsto x).eventually (gt_mem_nhds ((hz x).trans_lt hε))] with y hy
    rw [dist_comm,dist_eq_norm]
    exact (hf.2 x y).trans_lt hy
  let K := {f : C(Torus3,ℝ) | ⇑f ∈ S}
  have hi : ContinuousMap.toFun '' K = S := by
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ h => h))
      (fun f hf => ⟨⟨f,hcont f hf⟩,hf,rfl⟩)
  refine ⟨K,ArzelaAscoli.isCompact_of_equicontinuous K (hi.symm ▸ hs) ?_,
    fun f h₁ h₂ => ⟨⟨f,hcont f ⟨h₁,h₂⟩⟩,⟨h₁,h₂⟩,rfl⟩⟩
  intro x
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  filter_upwards [((hd x).tendsto x).eventually (gt_mem_nhds ((hz x).trans_lt hε))] with y hy f
  rw [dist_eq_norm]
  exact (f.property.2 x y).trans_lt hy

section Expectations

variable {X H I : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (P : I → X →L[ℂ] H)
  (hP : ∀ a, HasSum (fun i => ‖P i a‖^2) (‖a‖^2))

private def expect (A : H →L[ℂ] H) (x y : X) : ℝ :=
  ∑' i, (⟪P i x,A (P i y)⟫_ℂ).re

include hP in
private theorem expect_bound (A : H →L[ℂ] H) (x y : X) :
    Summable (fun i => (⟪P i x,A (P i y)⟫_ℂ).re) ∧
    ‖expect P A x y‖ ≤ ‖A‖ * (‖x‖ * ‖y‖) := by
  have h (z : X) : Summable (fun i => ‖P i z‖^(2:ℝ)) := by
    simpa only [Real.rpow_two] using (hP z).summable
  obtain ⟨hs,hb⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (h x) (h y)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow,(hP x).tsum_eq,(hP y).tsum_eq,
    Real.sqrt_sq (norm_nonneg _)] at hb
  have hl i : ‖(⟪P i x,A (P i y)⟫_ℂ).re‖ ≤ ‖A‖ * (‖P i x‖ * ‖P i y‖) := by
    rw [Real.norm_eq_abs, mul_left_comm]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)))
  have ht := (hs.mul_left ‖A‖).of_nonneg_of_le (fun _ => norm_nonneg _) hl
  refine ⟨ht.of_norm,(norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hl (hs.mul_left ‖A‖)).trans ?_)⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

include hP in
private theorem expect_diff (A B : H →L[ℂ] H) (x y : X) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖expect P A x x - expect P B y y‖ ≤ ‖A-B‖ + (‖B‖+‖B‖)*‖x-y‖ := by
  have he : expect P A x x - expect P B y y =
      expect P (A-B) x x + (expect P B (x-y) x + expect P B y (x-y)) := by
    unfold expect
    have hs := fun T a b => (expect_bound P hP T a b).1
    rw [← (hs A x x).tsum_sub (hs B y y), ← (hs B (x-y) x).tsum_add (hs B y (x-y)),
      ← (hs (A-B) x x).tsum_add ((hs B (x-y) x).add (hs B y (x-y)))]
    apply tsum_congr
    intro i
    simp only [sub_apply,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
    ring
  rw [he,add_mul]
  have h₁ := (expect_bound P hP (A-B) x x).2
  have h₂ := (expect_bound P hP B (x-y) x).2
  have h₃ := (expect_bound P hP B y (x-y)).2
  rw [hx,one_mul,mul_one] at h₁
  rw [hx,mul_one] at h₂
  rw [hy,one_mul] at h₃
  exact (norm_add_le _ _).trans (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add h₂ h₃)))

variable [CompleteSpace X]

private theorem compact_expectations (A : C(Torus3,H →L[ℂ] H)) (R : ℝ) :
    ∃ K : Set C(Torus3,ℝ), IsCompact K ∧
    ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (I : Type) (P : I → X →L[ℂ] H),
      (∀ a, HasSum (fun i => ‖P i a‖^2) (‖a‖^2)) →
      ∀ u : PeriodicH2 X, (∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) →
        (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) ≤ R →
        ∃ g ∈ K, ⇑g =ᵐ[lebesgueTorus3] fun x => expect P (A x) (u.toL2 x) (u.toL2 x) := by
  let d x y := ‖A x - A y‖ + (‖A y‖ + ‖A y‖) * osc R x y
  have hd (x) : Continuous (d x) :=
    (continuous_const.sub A.continuous).norm.add
      ((A.continuous.norm.add A.continuous.norm).mul (osc_continuous R x))
  have hz (x) : d x x = 0 := by simp [d,osc]
  obtain ⟨K,hK,h⟩ := modulus_compact ‖A‖ d hd hz
  refine ⟨K,hK,?_⟩
  intro X _ _ _ I P hP u hu hR
  obtain ⟨U,he,hn,ho⟩ := field_modulus u hR hu
  let f x := expect P (A x) (U x) (U x)
  have hf x : ‖f x‖ ≤ ‖A‖ := ((expect_bound P hP (A x) (U x) (U x)).2).trans
    (by rw [hn,one_mul,mul_one]; exact A.norm_coe_le_norm x)
  have hf' x y : ‖f x - f y‖ ≤ d x y :=
    (expect_diff P hP _ _ _ _ (hn x) (hn y)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (ho x y) (by positivity)) _)
  obtain ⟨g,hg,hg'⟩ := h f hf hf'
  refine ⟨g,hg,Measure.ae_smul_measure ?_ _⟩
  filter_upwards [he] with x hx
  rw [hx]; exact congrFun hg' x

end Expectations


section Interaction

attribute [local instance 4000] ThermalVariational.l2AsModule ThermalVariational.l2AsAddGroup

local instance (n : ℕ) : BorelSpace (Torus3N n) := by
  change BorelSpace (Fin n → Torus3)
  exact Pi.borelSpace

private theorem row_operator {n : ℕ} (q : ℕ) (j : Fin n) (b : C(Torus3,ℝ)) :
    ∃ A : C(Torus3,L2Torus3N n q →L[ℂ] L2Torus3N n q), ∀ x (u : L2Torus3N n q),
      Integrable (fun Y => b (x-Y j) * ‖u Y‖^2) (lebesgueTorus3N n) ∧
      (⟪u,A x u⟫_ℂ).re = ∫ Y, b (x-Y j) * ‖u Y‖^2 ∂lebesgueTorus3N n := by
  let χ : C(Torus3 × Torus3N n,ℂ) :=
    ⟨fun z => (b (z.1 - z.2 j) : ℂ), Complex.continuous_ofReal.comp
      (b.continuous.comp (continuous_fst.sub ((continuous_apply j).comp continuous_snd)))⟩
  let ν := lebesgueTorus3N n
  let T := ((ContinuousLinearMap.lsmul ℂ ℂ (E:=SpinSpace n q)).holderL ν ⊤ 2 2).comp
    (ContinuousMap.toLp ⊤ ν ℂ)
  refine ⟨⟨fun x => T (χ.curry x), T.continuous.comp χ.curry.continuous⟩,fun x u => ?_⟩
  let v := modeMultiplication ν (χ.curry x) u
  have he : (fun Y => (⟪u Y,v Y⟫_ℂ).re) =ᵐ[ν] fun Y => b (x-Y j)*‖u Y‖^2 := by
    filter_upwards [modeMultiplication_ae ν (χ.curry x) u] with Y h
    change (⟪u Y,modeMultiplication ν (χ.curry x) u Y⟫_ℂ).re = _
    rw [h,inner_smul_right]
    change ((b (x-Y j):ℂ) * _).re = _
    rw [Complex.re_ofReal_mul,← RCLike.re_eq_complex_re,← InnerProductSpace.norm_sq_eq_re_inner]
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) u v).re.congr he,?_⟩
  change (⟪u,v⟫_ℂ).re = _
  rw [L2.inner_def,← RCLike.re_eq_complex_re,← integral_re (L2.integrable_inner (𝕜:=ℂ) u v)]
  exact integral_congr_ae he

private theorem pair_row_integrable {n q : ℕ} (x : Torus3) (w : AdmissiblePairInteraction)
    (hw : ∀ᵐ Y ∂lebesgueTorus3N n, ∀ j, 0 ≤ w.shifted (x-Y j))
    (lam : ℝ) (hlam : 0 ≤ lam) (u : L2AsTorus n q) (W : L2Torus3N n q)
    (hW : ∀ᵐ Y ∂lebesgueTorus3N n,
      W Y = ((lam * ∑ j, w.shifted (x-Y j):ℝ):ℂ) • u.val Y) :
    ∀ j : Fin n, Integrable (fun Y => lam * w.shifted (x-Y j) * ‖u.val Y‖^2) (lebesgueTorus3N n) := by
  let f (j : Fin n) (Y : Torus3N n) := lam * (w.shifted (x-Y j) * ‖u.val Y‖^2)
  have he : (fun Y => (⟪u.val Y,W Y⟫_ℂ).re) =ᵐ[lebesgueTorus3N n] fun Y => ∑ j, f j Y := by
    filter_upwards [hW] with Y hx
    rw [hx,inner_smul_right,Complex.re_ofReal_mul]
    have hu : (⟪u.val Y,u.val Y⟫_ℂ).re = ‖u.val Y‖^2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    simp only [hu,mul_assoc,Finset.sum_mul,Finset.mul_sum,f]
  have hi : Integrable (fun Y => ∑ j, f j Y) (lebesgueTorus3N n) :=
    (L2.integrable_inner (𝕜:=ℂ) u.val W).re.congr he
  have hj j : Integrable (f j) (lebesgueTorus3N n) := by
    have hm : Measurable w.shifted := w.measurable.sub measurable_const
    refine hi.mono' (aestronglyMeasurable_const.mul
      ((hm.comp (measurable_const.sub (measurable_pi_apply j))).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.val).norm.pow 2))) ?_
    filter_upwards [hw] with Y h
    have hp k : 0 ≤ f k Y := mul_nonneg hlam (mul_nonneg (h k) (sq_nonneg _))
    rw [Real.norm_of_nonneg (hp j)]
    exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
  intro j
  simpa only [f,mul_assoc] using hj j

private theorem compact_approx {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (S : Set E) (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∀ x ∈ S, ∃ y ∈ K, ‖x-y‖ < ε) : IsCompact (closure S) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨K,hK,hk⟩ := h (ε/2) (half_pos hε)
  obtain ⟨t,ht,ht'⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (half_pos hε)
  refine ⟨t,ht,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hk x hx
  obtain ⟨z,hz,hyz⟩ := Set.mem_iUnion₂.mp (ht' hy)
  rw [← dist_eq_norm] at hxy
  exact Set.mem_iUnion₂.mpr ⟨z,hz,(dist_triangle x y z).trans_lt
    ((add_lt_add hxy (Metric.mem_ball.mp hyz)).trans_eq (add_halves ε))⟩

private theorem compact_row {n : ℕ} (q : ℕ) (j : Fin n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ht : p ≠ ⊤) (R : ℝ) (hR : 0 ≤ R) (w : Torus3 → ℝ) (hw : Measurable w)
    (hm : MemLp w p lebesgueTorus3) :
    ∃ K : Set (Lp ℝ p lebesgueTorus3), IsCompact K ∧
      ∀ (I : Type) [Countable I] (u : PeriodicH2 (ActiveFiberH I n q)),
      (∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) →
      (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) ≤ R →
      ∀ F : I × Fin q → Torus3 → Torus3N n → SpinSpace n q,
      (∀ a, AEStronglyMeasurable (Function.uncurry (F a)) (lebesgueTorus3.prod (lebesgueTorus3N n))) →
      (∀ a, ∀ᵐ x ∂haarTorus3, ∀ᵐ Y ∂lebesgueTorus3N n, F a x Y = (u.toL2 x a).val Y) →
      (∀ᵐ x ∂lebesgueTorus3,
        (∀ a, Integrable (fun Y => w (x-Y j)*‖(u.toL2 x a).val Y‖^2) (lebesgueTorus3N n)) ∧
        Summable (fun a => ∫ Y, w (x-Y j)*‖(u.toL2 x a).val Y‖^2 ∂lebesgueTorus3N n)) →
      ∃ f ∈ K, ⇑f =ᵐ[lebesgueTorus3] fun x =>
        ∑' a, ∫ Y, w (x-Y j)*‖(u.toL2 x a).val Y‖^2 ∂lebesgueTorus3N n := by
  let S := {f : Lp ℝ p lebesgueTorus3 | ∀ b : C(Torus3,ℝ), ∀ A : C(Torus3,L2Torus3N n q →L[ℂ] L2Torus3N n q),
    (∀ x (v : L2Torus3N n q), Integrable (fun Y => b (x-Y j) * ‖v Y‖^2) (lebesgueTorus3N n) ∧
      (⟪v,A x v⟫_ℂ).re = ∫ Y, b (x-Y j) * ‖v Y‖^2 ∂lebesgueTorus3N n) →
    ∃ g ∈ (compact_expectations A R).choose, ‖f - ContinuousMap.toLp p lebesgueTorus3 ℝ g‖ ≤
      sliceEmbeddingConstant^2 * R * lpNorm (w - ⇑b) p lebesgueTorus3}
  refine ⟨closure S,compact_approx S ?_,?_⟩
  · intro ε hε
    let B := sliceEmbeddingConstant^2 * R
    have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) hR
    let L := ContinuousMap.toLp p lebesgueTorus3 ℝ (E:=ℝ)
    obtain ⟨b,hb⟩ := (ContinuousMap.toLp_denseRange ℝ lebesgueTorus3 ℝ ht).exists_dist_lt
      (hm.toLp _) (show 0 < ε/(B+1) by positivity)
    have he : lpNorm (w - ⇑b) p lebesgueTorus3 = dist (hm.toLp _) (L b) := by
      rw [dist_eq_norm,Lp.norm_def,← toReal_eLpNorm]
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_ae
      filter_upwards [hm.coeFn_toLp,ContinuousMap.coeFn_toLp (p:=p) lebesgueTorus3 (𝕜:=ℝ) b,
        Lp.coeFn_sub (hm.toLp _) (L b)] with x hx hy hz
      exact (congrArg₂ (· - ·) hx.symm hy.symm).trans hz.symm
    obtain ⟨A,hA⟩ := row_operator q j b
    refine ⟨L '' (compact_expectations A R).choose,
      (compact_expectations A R).choose_spec.1.image L.continuous,fun f hf => ?_⟩
    obtain ⟨g,hg,hd⟩ := hf b A hA
    refine ⟨L g,⟨g,hg,rfl⟩,hd.trans_lt ?_⟩
    rw [he,mul_comm]
    exact (mul_le_mul_of_nonneg_left (lt_add_one B).le dist_nonneg).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < B+1)).mp hb)
  intro I _ u hu hE F hF hr hi
  let P (a : I × Fin q) := (L2AsTorus.toL2 (N:=n) (q:=q)).comp
    (lp.evalCLM ℂ (fun _ : I × Fin q => L2AsTorus n q) 2 a)
  have hP (v : ActiveFiberH I n q) : HasSum (fun i => ‖P i v‖^2) (‖v‖^2) :=
    ((mem_l2_iff_sq _).mp v.property).hasSum_iff.mpr (sum_sq_l2 v)
  let T (b : Torus3 → ℝ) (x : Torus3) := ∑' a, ∫ Y, b (x-Y j) * ‖F a x Y‖^2 ∂lebesgueTorus3N n
  have hT (b) (hb : Measurable b) (hb' : MemLp b p lebesgueTorus3) :=
    conditional_pair_sum_8A13 u P hP Fact.out ht (fun Y => Y j) (measurable_pi_apply j) b hb hb' F hF hr
  have hf : MemLp (T w) p lebesgueTorus3 := (hT w hw hm).1
  let f := hf.toLp _
  have he (b : Torus3 → ℝ) : T b =ᵐ[lebesgueTorus3] fun x =>
      ∑' a, ∫ Y, b (x-Y j)*‖P a (u.toL2 x) Y‖^2 ∂lebesgueTorus3N n := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_all_iff.mpr hr] with x hx
    exact tsum_congr fun a => integral_congr_ae ((hx a).mono fun Y hy =>
      congrArg (fun v => b (x-Y j)*‖v‖^2) hy)
  have hfw := hf.coeFn_toLp.trans (he w)
  refine ⟨f,subset_closure ?_,hfw⟩
  intro b A hA
  obtain ⟨g,hg,he'⟩ := (compact_expectations A R).choose_spec.2 _ _ P hP u hu hE
  let G := ContinuousMap.toLp p lebesgueTorus3 ℝ g
  have hsub : ⇑(f-G) =ᵐ[lebesgueTorus3] T (w-⇑b) := by
    filter_upwards [Lp.coeFn_sub f G,hfw,he',hi,he (w-⇑b),
      ContinuousMap.coeFn_toLp (p:=p) lebesgueTorus3 (𝕜:=ℝ) g] with x hx h₁ h₂ h₃ h₄ h₅
    refine hx.trans ((congrArg₂ (· - ·) h₁ (h₅.trans h₂)).trans (Eq.trans ?_ h₄.symm))
    unfold expect
    refine Eq.trans (h₃.2.tsum_sub (expect_bound P hP (A x) (u.toL2 x) (u.toL2 x)).1).symm ?_
    apply tsum_congr
    intro a
    rw [(hA x _).2,← integral_sub (h₃.1 a) (hA x _).1]
    simp only [Pi.sub_apply,sub_mul]
    rfl
  refine ⟨g,hg,?_⟩
  change ‖f-G‖ ≤ _
  rw [Lp.norm_def,eLpNorm_congr_ae hsub,toReal_eLpNorm]
  have hb := b.continuous.memLp_of_hasCompactSupport (p:=p) (μ:=lebesgueTorus3) (.of_compactSpace _)
  exact (hT _ (hw.sub b.continuous.measurable) (hm.sub hb)).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (sq_nonneg _)) lpNorm_nonneg)

private theorem compact_interaction (n q : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : Set (Lp ℝ p lebesgueTorus3), IsCompact K ∧
      ∀ (I : Type) [Countable I] (t : I → ℝ) (ψ : I → H2AsTorus (n+1) q) (r : C(Torus3,ℝ))
    (u : PeriodicH2 (ActiveFiberH I n q)) (W : Lp (ActiveFiberH I n q) 2 haarTorus3)
    (_hu : ∀ᵐ x ∂haarTorus3, ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
      (u.toL2 x (a,σ)).val Z τ = ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / r x:ℝ):ℂ) *
        H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ))
    (_hunit : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1)
    (_hE : (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) ≤ R)
    (_hW : ∀ᵐ x ∂haarTorus3, ∀ i, ∃ z : L2Torus3N n q,
      W x i = (antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto z ∧
        ∀ᵐ Y ∂lebesgueTorus3N n, z Y =
          ((lam * ∑ j, w.shifted (x-Y j):ℝ):ℂ) • (u.toL2 x i).val Y),
    ∃ f ∈ K, ⇑f =ᵐ[lebesgueTorus3] fun x => (⟪u.toL2 x,W x⟫_ℂ).re := by
  let b z := lam * w.shifted z
  have hb : Measurable b := measurable_const.mul (w.measurable.sub measurable_const)
  have hm : MemLp b p lebesgueTorus3 :=
    ((w.pot_memLp Fact.out hp3).sub (memLp_const _)).const_mul _
  choose K hK hk using fun j : Fin n => compact_row q j (ne_top_of_lt hp3) R hR b hb hm
  let S : (Fin n → Lp ℝ p lebesgueTorus3) → Lp ℝ p lebesgueTorus3 := fun f => ∑ j, f j
  have hS : Continuous S := continuous_finsetSum _ (fun j _ => continuous_apply j)
  refine ⟨S '' Set.univ.pi K,(isCompact_univ_pi hK).image hS,?_⟩
  intro I _ t ψ r u W hu hunit hE hW
  let Z a := H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a)
  let c (a : I) x := ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / r x:ℝ):ℂ)
  let F (i : I × Fin q) x Y := c i.1 x • fixedSpin i.2 (Z i.1 ((torusSplit 0).symm (x,Y)))
  have hF i : AEStronglyMeasurable (Function.uncurry (F i)) (lebesgueTorus3.prod (lebesgueTorus3N n)) := by
    have hc : Measurable (c i.1) := Complex.continuous_ofReal.measurable.comp
      (measurable_const.div r.continuous.measurable)
    have hz := (Lp.stronglyMeasurable (Z i.1)).comp_measurable (torusSplit 0).symm.measurable
    exact ((hc.comp measurable_fst).stronglyMeasurable.smul
      ((fixedSpin i.2).continuous.comp_stronglyMeasurable hz)).aestronglyMeasurable
  have hrep (i : I × Fin q) : ∀ᵐ x ∂haarTorus3, ∀ᵐ Y ∂lebesgueTorus3N n,
      F i x Y = (u.toL2 x i).val Y := by
    filter_upwards [hu] with x hx
    filter_upwards [hx i.1 i.2] with Y hY
    ext τ
    exact (hY τ).symm
  let a (x : Torus3) (j : Fin n) (i : I × Fin q) :=
    ∫ Y, b (x-Y j)*‖(u.toL2 x i).val Y‖^2 ∂lebesgueTorus3N n
  have hrows : ∀ᵐ x ∂lebesgueTorus3, (∀ j i, Integrable
      (fun Y => b (x-Y j)*‖(u.toL2 x i).val Y‖^2) (lebesgueTorus3N n)) ∧
      (∀ j, Summable (a x j)) ∧ (⟪u.toL2 x,W x⟫_ℂ).re = ∑ j, ∑' i, a x j i := by
    filter_upwards [shifted_pair_slice_nonneg n w,Measure.ae_smul_measure hW (ENNReal.ofReal torusVol)]
      with x hw hW'
    have ha j i : 0 ≤ a x j i := integral_nonneg_of_ae (hw.mono fun _ hx =>
      mul_nonneg (mul_nonneg hlam (hx j)) (sq_nonneg _))
    have he i : (⟪u.toL2 x i,W x i⟫_ℂ).re = ∑ j, a x j i := by
      obtain ⟨z,hz,hz'⟩ := hW' i
      rw [hz,projected_pair_inner x w hw lam hlam _ z hz']
      simp only [a,b,mul_assoc,integral_const_mul]
    have hs := (Complex.hasSum_re (lp.hasSum_inner (𝕜:=ℂ) (u.toL2 x) (W x))).congr_fun
      (fun i => (he i).symm)
    refine ⟨fun j i => ?_,fun j => hs.summable.of_nonneg_of_le (ha j)
      (fun i => Finset.single_le_sum (fun k _ => ha k i) (Finset.mem_univ j)),
      (sum_nonnegative_rows (a x) ha hs).2⟩
    obtain ⟨z,_,hz'⟩ := hW' i
    exact pair_row_integrable x w hw lam hlam _ z hz' j
  choose f hf he using fun j => hk j I u hunit hE F hF hrep
    (hrows.mono fun _ hx => ⟨hx.1 j,hx.2.1 j⟩)
  refine ⟨S f,⟨f,fun j _ => hf j,rfl⟩,?_⟩
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f,hrows,ae_all_iff.mpr he] with x hx hy hz
  refine hx.trans ?_
  rw [Finset.sum_apply,hy.2.2]
  exact Finset.sum_congr rfl fun j _ => hz j

end Interaction

section Estimates

private theorem radial_bounds {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    {K : ℝ} (hK : 0 < K) (s : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ R : ℝ, 0 < R ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (g D W Q b : Torus3 → ℝ) (f : PeriodicH1Real) (E : ℝ),
      MemLp g p lebesgueTorus3 → lpNorm g p lebesgueTorus3 ≤ K →
      MemLp b p lebesgueTorus3 → lpNorm b p lebesgueTorus3 ≤ K →
      MemLp D 2 lebesgueTorus3 → (∀ᵐ x ∂lebesgueTorus3, |D x| ≤ (1+L)/2) →
      MemLp W p lebesgueTorus3 → (∀ᵐ x ∂lebesgueTorus3, 0 ≤ W x) →
      (∀ φ : PeriodicH1 ℂ, -s * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      (∀ᵐ x ∂lebesgueTorus3, v.val x = g x + D x - W x - Q x/2) →
      (∀ᵐ x ∂lebesgueTorus3, f.toL2 x^2 = Q x) →
      (∑ j, ‖f.d1 j‖^2) + (∫ x, Q x^2 ∂lebesgueTorus3)/4 ≤ E →
      E ≤ (∫ x, Q x^2 ∂lebesgueTorus3) + (∫ x, b x*Q x ∂lebesgueTorus3) + K*(1+L)^2 →
      ‖f‖^2 ≤ R ∧ E ≤ R ∧ (∫ x, Q x ∂lebesgueTorus3) ≤ R := by
  let hp : 1 ≤ p := le_trans (by norm_num) hp2.le
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp⟩
  let T := integralTorus3CLM p ht
  let Z := lpNorm (fun _ : Torus3 => s) p lebesgueTorus3
  let A := K + 2*(K+Z) + 2*‖T‖*K + torusVol
  have hv := torusVol_pos
  have hz : 0 ≤ Z := lpNorm_nonneg
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hKA : K ≤ A := by dsimp only [A]; linarith [mul_nonneg (norm_nonneg T) hK.le]
  have hp₂ : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by norm_num) ht).mpr hp2
  have hp₃ : p.toReal < 3 := by simpa using (ENNReal.toReal_lt_toReal ht (by norm_num)).mpr hp3
  obtain ⟨C,hC,hc⟩ := theorem_8A_Q_H1_bound hp₂ hp₃ hA
  rw [ENNReal.ofReal_toReal ht] at hc
  obtain ⟨_,_,hb⟩ := energy_square_lp hp hp3.le
  let R := C*(1+L)^2 + A*(1+L)
  refine ⟨R,by unfold R; positivity,?_⟩
  intro v g D W Q b f E hg hgK hB' hbK _hdm hd _hW hw hflo hr hQ hlo hhi
  obtain ⟨hmQ,_⟩ := hb f Q hQ
  have hrad : ∀ᵐ x ∂lebesgueTorus3, v.val x ≤ g x+(1+L)/2-Q x/2 := by
    filter_upwards [hr,hw,hd] with x hx hw hd
    linarith only [hx,hw,(le_abs_self _).trans hd]
  have hi : (∫ x, g x ∂lebesgueTorus3) ≤ ‖T‖*K := by
    have ht' := T.le_opNorm (hg.toLp _)
    have hval : T (hg.toLp _) = (∫ x, g x ∂lebesgueTorus3) :=
      (integralTorus3CLM_apply p ht _).trans (integral_congr_ae hg.coeFn_toLp)
    rw [hval,Real.norm_eq_abs,Lp.norm_def,eLpNorm_congr_ae hg.coeFn_toLp,toReal_eLpNorm] at ht'
    exact ((le_abs_self _).trans ht').trans (mul_le_mul_of_nonneg_left hgK (norm_nonneg _))
  have hmass : (∫ x, Q x ∂lebesgueTorus3) ≤ A*(1+L) := by
    refine (conditional_mass_bound v g Q (hg.integrable hp) (hmQ.integrable hp) hrad).trans ?_
    have ht' : 2*‖T‖*K + torusVol ≤ A := by dsimp [A]; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht' (by positivity))
    linarith only [hi,mul_nonneg (mul_nonneg (norm_nonneg T) hK.le) hL]
  have hgs : MemLp (fun x => g x+s) p lebesgueTorus3 := hg.add (memLp_const _)
  have hgs' : 2*lpNorm (fun x => g x+s) p lebesgueTorus3 ≤ A := by
    have h' : lpNorm (fun x => g x+s) p lebesgueTorus3 ≤ lpNorm g p lebesgueTorus3 + Z :=
      lpNorm_add_le (g:=fun _ => s) hg hp
    dsimp only [A]
    linarith only [h',hgK,hK,hv,mul_nonneg (norm_nonneg T) hK.le]
  obtain ⟨hf,_,hE⟩ := hc v.val g b Q f s L E hL ((Lp.memLp _).mono_exponent hp2.le)
    (hg.mono_exponent hp2.le) hgs hgs' hB' (hbK.trans hKA) hflo hrad hQ hmass hlo
    (hhi.trans (by gcongr))
  have hR : C*(1+L)^2 ≤ R := le_add_of_nonneg_right (by positivity)
  exact ⟨hf.trans hR,hE.trans hR,hmass.trans (le_add_of_nonneg_left (by positivity))⟩

private theorem field_bounds {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    {K : ℝ} (hK : 0 < K) (s : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ R : ℝ, 0 < R ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : NonnegSelfAdjointWithSqrt H) (u : PeriodicH2 H) (Au D W z : Lp H 2 haarTorus3)
      (f : PeriodicH1Real) (g : Torus3 → ℝ) (d : Fin 3 → Torus3 → ℝ),
      let Q := conditionalEnergy u z
      let b x := ∑ i, (d i x)^2
      let T := u.negLaplacian + (2:ℂ) • Au
      let Wbar x := (⟪u.toL2 x,W x⟫_ℂ).re
      MemLp g p lebesgueTorus3 → lpNorm g p lebesgueTorus3 ≤ K →
      MemLp b p lebesgueTorus3 → lpNorm b p lebesgueTorus3 ≤ K →
      (∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) →
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x) →
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.sqrtOp.domain, A.sqrtOp ⟨_,d⟩ = z x) →
      (∀ᵐ x ∂haarTorus3, ‖D x‖ ≤ (1+L)/2) →
      (∫ x, ‖W x‖^2 ∂lebesgueTorus3) ≤ K →
      MemLp Wbar p lebesgueTorus3 → (∀ᵐ x ∂lebesgueTorus3, 0 ≤ Wbar x) →
      (∀ φ : PeriodicH1 ℂ, -s * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      (∀ᵐ x ∂haarTorus3, T x = ((2*(g x-v.val x):ℝ):ℂ) • u.toL2 x +
        (∑ i, (d i x:ℂ) • u.d1 i x) + (2:ℂ) • D x - (2:ℂ) • W x) →
      (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => Real.sqrt (Q x)) →
      (∑ j, ‖f.d1 j‖^2) + (∫ x, Q x^2 ∂lebesgueTorus3)/4 ≤ torusVol*‖T‖^2 →
      ‖f‖^2 ≤ R ∧ (∫ x, Q x ∂lebesgueTorus3) ≤ R ∧
      (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) ≤ R ∧
      ∀ᵐ x ∂lebesgueTorus3, v.val x = g x + (⟪u.toL2 x,D x⟫_ℂ).re - Wbar x - (f.toL2 x)^2/2 := by
  let M := 3*torusVol+12*K
  have hv : 1 ≤ torusVol := by
    unfold torusVol
    exact one_le_pow₀ (by linarith [Real.two_le_pi])
  have hM : 0 < M := by dsimp [M]; linarith
  have hkm : K ≤ M := by dsimp [M]; linarith
  obtain ⟨R,hR,h⟩ := radial_bounds hp2 hp3 hM s hL
  refine ⟨2*(1+R),by positivity,?_⟩
  intro v H _ _ _ A u Au D W z f g d Q b T Wbar hg hgK hb hbK hu hAu hz hD hW hw hw0 hfloor he hf hq
  let B x := ∑ i, (d i x:ℂ) • u.d1 i x
  let Dbar x := (⟪u.toL2 x,D x⟫_ℂ).re
  have hd := drift_control_8A u z hu d
  obtain ⟨hr,hs⟩ := theorem_8A_u_H2_bound A u Au z hu hAu hz v.val g B D W
    (hd.mono fun _ hx => hx.1) he
  have hQ : ∀ᵐ x ∂lebesgueTorus3, f.toL2 x^2 = Q x := by
    filter_upwards [hf] with x hx
    rw [hx,Real.sq_sqrt (conditionalEnergy_nonneg _ _ _)]
  have hdm : MemLp Dbar 2 lebesgueTorus3 := by
    have hm : MemLp Dbar 2 haarTorus3 := (Lp.memLp D).norm.mono'
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u.toL2).inner (Lp.aestronglyMeasurable D))) (by
      filter_upwards [hu] with x hx
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hx,one_mul])))
    exact hm.smul_measure ENNReal.ofReal_ne_top
  have hd' : ∀ᵐ x ∂lebesgueTorus3, |Dbar x| ≤ (1+L)/2 := by
    apply Measure.ae_smul_measure
    filter_upwards [hu,hD] with x hx hy
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rwa [hx,one_mul]))
  have hm : MemLp ((3:ℝ) • b) p lebesgueTorus3 := hb.const_smul _
  have hm' : lpNorm ((3:ℝ) • b) p lebesgueTorus3 ≤ M := by
    rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg (by norm_num)]
    dsimp only [M]
    linarith only [hv,hK,hbK]
  have hres := h v g Dbar Wbar Q ((3:ℝ) • b) f (torusVol*‖T‖^2)
    hg (hgK.trans hkm) hm hm' hdm hd' hw hw0 hfloor (hr.mono fun _ hx => hx.1) hQ hq
  have hupper : torusVol*‖T‖^2 ≤ (∫ x, Q x^2 ∂lebesgueTorus3) +
      (∫ x, ((3:ℝ) • b) x * Q x ∂lebesgueTorus3) + M*(1+L)^2 := by
    obtain ⟨_,_,h2⟩ := energy_square_lp (p:=2) one_le_two (by norm_num)
    apply tangential_integrated_8A T W _ Q (hm.mono_exponent hp2.le) (h2 f Q hQ).1 hK.le hL hW
    filter_upwards [hr,Measure.ae_smul_measure hd (ENNReal.ofReal torusVol),
      Measure.ae_smul_measure hD (ENNReal.ofReal torusVol)] with x hx hd hD
    have hu' : ‖B x‖^2 ≤ b x * Q x := hd.2
    change ‖T x‖^2 ≤ Q x^2 + (3*b x)*Q x + 3*(1+L)^2 + 12*‖W x‖^2
    have ht : ‖T x‖^2 ≤ Q x^2 + 3*‖B x‖^2 + 12*‖D x‖^2 + 12*‖W x‖^2 := hx.2.2
    linarith only [hu',ht,pow_le_pow_left₀ (norm_nonneg _) hD 2]
  obtain ⟨hf',ht,hq'⟩ := hres hupper
  have hle : R ≤ 2*(1+R) := by linarith
  refine ⟨hf'.trans hle,hq'.trans hle,hs.trans ?_,?_⟩
  · have ht' := (le_mul_of_one_le_left (sq_nonneg ‖T‖) hv).trans ht
    gcongr
  · filter_upwards [hr,hQ] with x hx hy
    rw [hy]
    exact hx.1

private theorem compact_radial_rhs {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp3 : p < 3)
    {g : Torus3 → ℝ} (hg : MemLp g p lebesgueTorus3)
    {K : Set (Lp ℝ p lebesgueTorus3)} (hK : IsCompact K) (R B : ℝ) :
    ∃ S : Set (Lp0Torus3 p Fact.out (ne_top_of_lt hp3)), IsCompact S ∧
      ∀ (v : Lp0Torus3 p Fact.out (ne_top_of_lt hp3)) (f d : PeriodicH1Real)
        (w : Lp ℝ p lebesgueTorus3), ‖f‖^2 ≤ R → ‖d‖^2 ≤ B → w ∈ K →
        (∀ᵐ x ∂lebesgueTorus3, v.val x = g x + d.toL2 x - w x - (f.toL2 x)^2/2) → v ∈ S := by
  let : Fact (1 ≤ 2*p) := ⟨one_le_mul_of_one_le_of_one_le one_le_two Fact.out⟩
  have h6 : 2*p < 6 := (ENNReal.mul_lt_mul_right (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num) hp3).trans_eq (by norm_num)
  have h6' : p < 6 := hp3.trans (by norm_num)
  let : ENNReal.HolderTriple (2*p) (2*p) p := by
    apply ENNReal.HolderTriple.of_toReal
    have hp := ENNReal.toReal_pos (zero_lt_two.trans hp2).ne' (ne_top_of_lt hp3)
    rw [Real.holderTriple_iff,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
    exact ⟨by field_simp; ring,by positivity,by positivity⟩
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL lebesgueTorus3 (2*p) (2*p) p
  obtain ⟨A,hA,ha⟩ := (isCompactOperator_H1Torus3Real_to_Lp h6).image_closedBall_subset_compact (Real.sqrt R)
  obtain ⟨D,hD,hd⟩ := (isCompactOperator_H1Torus3Real_to_Lp h6').image_closedBall_subset_compact (Real.sqrt B)
  let G := hg.toLp _
  let F := fun z : Lp ℝ (2*p) lebesgueTorus3 × Lp ℝ p lebesgueTorus3 × Lp ℝ p lebesgueTorus3 =>
    G + z.2.1 - z.2.2 - (1/2:ℝ) • M z.1 z.1
  have hF : Continuous F := ((continuous_const.add continuous_snd.fst).sub continuous_snd.snd).sub
    (((M.continuous.comp continuous_fst).clm_apply continuous_fst).const_smul (1/2:ℝ))
  let V := Lp0Submodule p (ne_top_of_lt hp3)
  have hV : IsClosed (V : Set (Lp ℝ p lebesgueTorus3)) := (integralTorus3CLM p _).isClosed_ker
  refine ⟨_,hV.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((hA.prod (hD.prod hK)).image hF),fun v f d w hf hd' hw he => ?_⟩
  let x := singleRealLp h6.le f
  let y := singleRealLp h6'.le d
  have hx : x ∈ A := ha ⟨f,by simpa using (Real.le_sqrt (norm_nonneg f)
    ((sq_nonneg _).trans hf)).mpr hf,rfl⟩
  have hy : y ∈ D := hd ⟨d,by simpa using (Real.le_sqrt (norm_nonneg d)
    ((sq_nonneg _).trans hd')).mpr hd',rfl⟩
  refine ⟨(x,y,w),⟨hx,hy,hw⟩,?_⟩
  change G + y - w - (1/2:ℝ) • M x x = v.val
  apply Lp.ext
  filter_upwards [he,hg.coeFn_toLp,singleRealLp_ae h6.le f,singleRealLp_ae h6'.le d,
    Lp.coeFn_sub (G+y-w) ((1/2:ℝ) • M x x),Lp.coeFn_sub (G+y) w,Lp.coeFn_add G y,
    Lp.coeFn_smul (1/2:ℝ) (M x x),(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=p) x x]
    with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  refine h₅.trans ((congrArg₂ (· - ·) (h₆.trans (congrArg (· - w t)
    (h₇.trans (congrArg₂ (· + ·) h₂ h₄)))) (h₈.trans (congrArg ((1/2:ℝ) • ·) h₉))).trans ?_)
  change g t + d.toL2 t - w t - 1/2 * (x t * x t) = v.val t
  rw [show x t = _ from h₃,h₁]
  ring


attribute [local instance 4000] ThermalVariational.l2AsModule ThermalVariational.l2AsAddGroup

set_option maxHeartbeats 12500000 in
private theorem compact_columns (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    {M c K : ℝ} (hM : 0 < M) (hc : 0 < c) (hK : 0 < K) (C : ℝ)
    {R : ℝ} (hR : 0 ≤ R)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) (hρM : ‖ρ‖ ≤ M)
    (hρc : c ≤ sInf (Set.range (ρ.contRep hp2))) :
    ∃ S : Set (Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)), IsCompact S ∧
    ∀ (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)), ‖v‖ ≤ R →
      (∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      let r x := Real.sqrt (ρ.contRep hp2 x)
      let s := (n:ℝ)*C
      ∀ (I : Type) [Countable I] (t e : I → ℝ) (ψ : I → H2AsTorus (n+1) q) (Y : I → L2Torus3N (n+1) q)
        (A : NonnegSelfAdjointWithSqrt (ActiveFiberH I n q))
        (u : PeriodicH2 (ActiveFiberH I n q)) (D W : Lp (ActiveFiberH I n q) 2 haarTorus3),
        (∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) → HasConditionalEnergyEstimate A u →
        (∀ᵐ x ∂haarTorus3, ‖D x‖ ≤ K*(1+Real.log (2+‖v‖))) →
        (∫ x, ‖W x‖^2 ∂lebesgueTorus3) ≤ K →
        (∃ T : ActiveFiberH I n q →ₗ.[ℂ] ActiveFiberH I n q, IsSelfAdjoint T ∧
          ∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ T.domain, T ⟨_,h⟩ = D x) →
        ∀
          (_hu : ∀ᵐ x ∂haarTorus3, ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
      (u.toL2 x (a,σ)).val Z τ = ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / r x:ℝ):ℂ) *
        H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ))
          (_hY : ∀ a, ∀ᵐ X ∂lebesgueTorus3N (n+1), Y a X =
      ((lam * ∑ j : Fin n, w.shifted (X 0-X j.succ):ℝ):ℂ) • H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) X)
          (_he : ∀ a, ∃ d : H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a) ∈ (periodicHamiltonianWithPair (n+1) q v.val w.shifted lam).domain,
      periodicHamiltonianWithPair (n+1) q v.val w.shifted lam ⟨_,d⟩ = (e a:ℂ) • H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a))
          (_ha : ∀ (Au : Lp (ActiveFiberH I n q) 2 haarTorus3),
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x) →
      ∀ᵐ x ∂haarTorus3, ∀ i, ∃ d : u.toL2 x i ∈ (periodicHamiltonianWithPair n q v.val w.shifted lam).domain,
      Au x i = (s:ℂ) • u.toL2 x i + periodicHamiltonianWithPair n q v.val w.shifted lam ⟨_,d⟩)
          (_hD : ∀ᵐ x ∂haarTorus3, ∀ i, D x i = ((e i.1+s:ℝ):ℂ) • u.toL2 x i)
          (_hW : ∀ᵐ x ∂haarTorus3, ∀ i, (W x i).val =
      ((Real.sqrt (((n+1:ℕ):ℝ)*t i.1) / r x:ℝ):ℂ) •
        ((antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto
          (spinSliceComponent i.2 (outerWave n q (Y i.1) x))).val), v ∈ S := by
  let hp : 1 ≤ p := le_trans (by norm_num) hp2.le
  have coeff := density_coefficients_8A hp2 hp3 hM hc
  let G := coeff.choose
  have hG : 0 < G := coeff.choose_spec.1
  have hcoeff := coeff.choose_spec.2 (N:=n+1)
  let : Fact (1 ≤ p) := ⟨hp⟩
  let P := G+K
  have hP : 0 < P := add_pos hG hK
  have hGP : G ≤ P := le_add_of_nonneg_right hK.le
  let B := K*(1+Real.log (2+R))
  have hB : 0 ≤ B := mul_nonneg hK.le (add_nonneg zero_le_one (Real.log_nonneg (by linarith)))
  have est := field_bounds hp2 hp3 hP C (show 0 ≤ 2*B by positivity)
  let J := est.choose
  have hJ : 0 < J := est.choose_spec.1
  have h := est.choose_spec.2
  let b x := ρ.gradNormSq x / (ρ.contRep hp2 x)^2
  let g x := (∑ i, ρ.d2 i i x) / (4*ρ.contRep hp2 x) - b x/8
  have hco := hcoeff ρ hρ hρM hρc
  have hg : MemLp g p lebesgueTorus3 := hco.2.1
  obtain ⟨U,hU,hwu⟩ := compact_interaction n q hp3 w lam hlam hJ.le
  obtain ⟨S,hS,hs⟩ := compact_radial_rhs hp2 hp3 hg hU J (B^2 * (torusVol + 4*J))
  refine ⟨S,hS,?_⟩
  intro v hv hfloor r s I _ t e ψ Y A u D W hu hA hd hw hgraph hu' hY he ha hD hW
  unfold HasConditionalEnergyEstimate at hA
  let Au := hA.choose
  let z := hA.choose_spec.choose
  let F := hA.choose_spec.choose_spec.choose_spec.choose
  have hdata := hA.choose_spec.choose_spec.choose_spec.choose_spec
  have hAu := hdata.1
  have hz := hdata.2.1
  have hF := hdata.2.2.2.1
  have hgrad := hdata.2.2.2.2.2
  have amp := DensityConeWPlus.exists_sqrt_H2 hρ
  let f := amp.choose
  have hf := amp.choose_spec
  let d (i : Fin 3) (x : Torus3) := ρ.d1 i x / ρ.contRep hp2 x
  have hr x : 0 < r x := Real.sqrt_pos.mpr (hc.trans_le (hρc.trans
    (csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩)))
  have hdb : (fun x => ∑ i, (d i x)^2) = b := by
    funext x
    simp only [d,b,div_pow,PeriodicW2p.gradNormSq,Finset.sum_div]
  have hb := hco.1
  have hb' := hco.2.2.1
  have hg' := hco.2.2.2
  have heq := active_expanded_equation_8A7 t e ψ v.val w.shifted lam s Y f r g d
    hr hf u Au D W hu' hY he (ha Au hAu) hD hW
  have hex := heq.1
  have hw' := heq.2
  let r' : C(Torus3,ℝ) := ⟨r,Real.continuous_sqrt.comp (ρ.contRep hp2).continuous⟩
  have marginal := physical_interaction_expectation_8A13 t ψ r' u W hu' hp hp3 w lam hlam hw'
  have hm := marginal.1
  have hn := marginal.2.1
  have hd' : ∀ᵐ x ∂haarTorus3, ‖D x‖ ≤ B := by
    filter_upwards [hd] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (Real.log_le_log (by positivity) (add_le_add_right hv 2)) 1) hK.le)
  have hh := h v (ActiveFiberH I n q) A u Au D W z F g d hg (hg'.trans hGP)
    (by rw [hdb]; exact hb) (by rw [hdb]; exact hb'.trans hGP) hu hAu hz
    (hd'.mono fun _ hx => by linarith only [hx]) (hw.trans (le_add_of_nonneg_left hG.le))
    hm hn hfloor hex hF hgrad
  obtain ⟨T,hT,hTD⟩ := hgraph
  obtain ⟨δ,hδ,_,hδ'⟩ := theorem_8A_Dbar_H1_bound T hT u D z B J hu hTD hd' hh.2.1
  obtain ⟨ω,hω,heω⟩ := hwu I t ψ r' u W hu' hu hh.2.2.1 hw'
  refine hs v F δ ω hh.1 hδ' hω ?_
  filter_upwards [hh.2.2.2,hδ,heω] with x hx hy hz
  rw [hy,hz]
  exact hx

set_option maxHeartbeats 10200000 in
set_option synthInstance.maxHeartbeats 300000 in
private theorem compact_ensemble (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    {M c K C : ℝ} (hM : 0 < M) (hc : 0 < c) (hK : 0 < K) (hC : 0 ≤ C)
    {R : ℝ} (hR : 0 ≤ R)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) (hρM : ‖ρ‖ ≤ M)
    (hρc : c ≤ sInf (Set.range (ρ.contRep hp2))) :
    ∃ S : Set (Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)), IsCompact S ∧
    ∀ (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)), ‖v‖ ≤ R →
      (∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      ∀ (Γ : PeriodicEnsemble n q) (ψ : Γ.index → H2AsTorus (n+1) q) (e : Γ.index → ℝ),
        ensembleKinetic Γ ≤ C →
        (∀ a, Γ.state a = H2AsTorus.toH1As (N:=n+1) (q:=q) (ψ a)) →
        (∀ a, ∃ d : H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a) ∈
          (periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam).domain,
          periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam ⟨_,d⟩ =
            (e a:ℂ) • H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)) →
        Summable (fun a => Γ.weight a * (1+e a^2) * ‖ψ a‖^2) →
        ((fun x => ∑' a, Γ.weight a * periodicDensity (H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)) x)
          =ᵐ[lebesgueTorus3] ρ.toLp) →
        (∀ x, let m a := Γ.weight a * ‖sliceH2 (ψ a).val x‖^2
              ∑' a, e a^2 * m a ≤ (K*(1+Real.log (2+‖v‖)))^2 * (∑' a, m a) + 1) →
        v ∈ S := by
  classical
  let s := (n:ℝ)*C
  let S := -(lam * ((n+1).choose 2:ℝ) * w.lowerBound)
  let N := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have pair := normalized_first_pair_8A8 n q w lam hc
  let B := pair.choose
  have hB : 0 ≤ B := pair.choose_spec.1
  have hW := pair.choose_spec.2
  let P := B*(1+2*C) + 1 + (4*K + 2*(1+N/c+(S+s)^2))
  have hP : 0 < P := by dsimp only [P]; positivity
  have cols := compact_columns n q hp2 hp3 w hlam hM hc hP C hR ρ hρ hρM hρc
  have h := cols.choose_spec.2
  refine ⟨cols.choose,cols.choose_spec.1,?_⟩
  intro v hv hfloor Γ ψ e hkin hstate he hs hm hcut
  let I := {a // 0 < Γ.weight a}
  let spec := periodicSpectralDecomp n q hp2.le hp3 v w lam hlam
  let L := 1+Real.log (2+‖v‖)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith [norm_nonneg v]))
  have hlow x := hρc.trans (csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩)
  have hs' : Summable (fun a => Γ.weight a * ‖ψ a‖^2) := by
    refine hs.of_nonneg_of_le (fun a => mul_nonneg (Γ.weight_nonneg a) (sq_nonneg _)) ?_
    intro a
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Γ.weight_nonneg a)
      (le_add_of_nonneg_right (sq_nonneg _))) (sq_nonneg _)
  let hf := shifted_spectator_floor n q hp2.le hp3 v w lam hlam hfloor
  let A := fiberOp_of_nonneg (shiftedPairSpectralDecomp n q hp2.le hp3 v w lam hlam) s hf (I × Fin q)
  have energy := exists_conditional_energy_8A (n:=n) (q:=q) (ι:=Γ.index)
    Γ.weight Γ.weight_nonneg ψ hs' ρ hρ hm v w lam hlam hfloor
  let u := energy.choose
  have hu := energy.choose_spec.1
  have hA := energy.choose_spec.2
  have pairfield := hW Γ (ρ.contRep hp2) hlow
  let Y := pairfield.choose
  let Wu := pairfield.choose_spec.choose
  have hY := pairfield.choose_spec.choose_spec.1
  have hWu := pairfield.choose_spec.choose_spec.2.1
  have hWu' := pairfield.choose_spec.choose_spec.2.2
  have diag := conditional_diagonal_bound spec.basis Γ.weight e Γ.weight_nonneg ψ hs
    (ρ.contRep hp2) hc hlow (K*L) (S+s) hcut u hu
  let D := diag.choose_spec.choose
  have hD := diag.choose_spec.choose_spec.2.2.1
  have hD' := diag.choose_spec.choose_spec.2.2.2
  have hDlim : ∀ᵐ x ∂haarTorus3, ‖D x‖ ≤ P*L := by
    obtain ⟨a,_,ha,ha'⟩ := choose_conditional_cutoff hK (div_nonneg hN.le hc.le) (norm_nonneg v) (S+s)
    change a ≤ (4*K+2*(1+N/c+(S+s)^2))*L at ha
    change Real.sqrt (2*((K*L)^2+N/c)+2*(S+s)^2) ≤ _ at ha'
    have hpL : 1+(4*K+2*(1+N/c+(S+s)^2)) ≤ P := by
      dsimp only [P]
      linarith only [mul_nonneg hB (show 0 ≤ 1+2*C by positivity)]
    filter_upwards [hD'] with x hx
    exact hx.trans (ha'.trans (by
      linarith only [hL,ha,mul_le_mul_of_nonneg_right hpL (zero_le_one.trans hL),
        mul_nonneg hP.le (zero_le_one.trans hL)]))
  have hWlim : (∫ x, ‖Wu x‖^2 ∂lebesgueTorus3) ≤ P := by
    refine hWu'.trans ((mul_le_mul_of_nonneg_left (by gcongr : 1+2*ensembleKinetic Γ ≤ 1+2*C) hB).trans ?_)
    unfold P
    exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  refine h v hv hfloor I (fun a => Γ.weight a.val) (fun a => e a.val+S)
    (fun a => ψ a.val) (fun a => Y a.val) A u D Wu (hu.mono fun _ hx => hx.1) hA hDlim hWlim
    ⟨diag.choose,diag.choose_spec.choose_spec.1,diag.choose_spec.choose_spec.2.1⟩
    (hu.mono fun _ hx => hx.2) ?_ ?_ ?_ ?_ hWu
  · intro a
    have hya := hY a.val
    rw [hstate] at hya
    exact hya
  · intro a
    rw [periodicHamiltonian_shifted (n+1) q hp2.le hp3 v w lam hlam]
    exact eigenvector_add_constant _ _ _ S (he a.val)
  · exact conditional_action (I:=I) hp2.le hp3 v w lam hlam s hf u
  · filter_upwards [hD] with x hx i
    rw [hx,add_assoc]


end Estimates

private theorem inverse_compact (n q : ℕ) (hq : q = 1 ∨ q = 2)
    {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) :
    ∃ S : Set (Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)), IsCompact S ∧
      ∀ (β : ℝ) (hb : 1 ≤ β) (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)),
        canonicalGibbsDensityMap n q (by omega) hp2 hp3 w lam hlam β (zero_lt_one.trans_le hb) v = ρ →
        v ∈ S := by
  have hq' : 0 < q := by omega
  have hM : 0 < ‖ρ‖+1 := by positivity
  have hρM := (lt_add_one ‖ρ‖).le
  have hc : 0 < sInf (Set.range (ρ.contRep hp2)) := hρ.2
  obtain ⟨Φ,_,_,_,hΦ⟩ := theorem_8A_finite_temp n q hq hp2 hp3 w hlam zero_lt_one
  obtain ⟨C,hC,hform⟩ := ground_or_gibbs_uniform_form_bounds n q hq hp2 hp3 w hlam zero_lt_one hM hc
  obtain ⟨G,a,b,hG,ha,hb,hcut⟩ :=
    canonicalGibbsState_slice_energy_bound n q hq' hp2 hp3 w hlam zero_lt_one hM hc
  obtain ⟨S,hS,hs⟩ := compact_ensemble n q hp2 hp3 w hlam hM hc
    (show 0 < G+a+b by positivity) hC (le_max_left 0 (Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹))
    ρ hρ hρM le_rfl
  refine ⟨S,hS,?_⟩
  intro β hβ v hv
  let Γ := canonicalGibbsState n q hq' hp2.le hp3 w lam hlam β (zero_lt_one.trans_le hβ) v
  have hm : Γ.density =ᵐ[lebesgueTorus3] ρ.toLp := by
    rw [← hv]
    exact (canonicalGibbsDensityW2p_ae_eq n q hq' hp2 hp3 w lam hlam β (zero_lt_one.trans_le hβ) v).symm
  obtain ⟨hkin,_,_,_,hfloor⟩ := hform v ρ Γ.toEnsemble hρ hρM le_rfl hm (.inr ⟨β,hβ,rfl⟩)
  refine hs v ((hΦ β hβ v ρ hρ hm).trans (le_max_right ..)) hfloor Γ.toEnsemble Γ.spec.eigvec
    Γ.spec.eigval hkin (fun _ => rfl) Γ.spec.eigen_eq (canonicalGibbs_energy_H2_summable Γ) hm ?_
  intro x
  exact enlarge_slice_cutoff Γ.spec.eigval (fun i => Γ.weight i * ‖sliceH2 (Γ.spec.eigvec i).val x‖^2)
    hG ha.le hb.le le_rfl (norm_nonneg v) (fun i => mul_nonneg (Γ.toEnsemble.weight_nonneg i) (sq_nonneg _))
    (hcut β hβ v ρ hρ hρM le_rfl hm x)

end ThermalCompactness

/-- At fixed positive density the inverse potentials have a strongly converging
subsequence, with a ground ensemble representing the same density at its limit. -/
theorem theorem_8B2_subseq_strong_convergence
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (β : ℕ → ℝ) (hb : ∀ k, 1 ≤ β k) (ht : Tendsto β atTop atTop)
    (v : ℕ → Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))
    (hv : ∀ k, canonicalGibbsDensityMap n q (by omega) hp2 hp3 w lam hlam
      (β k) (zero_lt_one.trans_le (hb k)) (v k) = ρ_star) :
    ∃ (v_star : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))
      (Γ_star : PeriodicGroundStateEnsemble n q hp2.le hp3 v_star w lam hlam) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 v_star) ∧
      groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] ρ_star.toLp := by
  obtain ⟨S,hS,h⟩ := ThermalCompactness.inverse_compact n q hq hp2 hp3 w hlam ρ_star hρ
  obtain ⟨u,_,s,hsm,hs⟩ := hS.tendsto_subseq (fun k => h (β k) (hb k) (v k) (hv k))
  obtain ⟨Γ,hΓ⟩ := thermalGroundLimit n q hq hp2 hp3 w hlam ρ_star hρ (β ∘ s)
    (fun k => hb (s k)) (ht.comp hsm.tendsto_atTop) (v ∘ s) (fun k => hv (s k)) u
    (fun l => (l.continuous.tendsto u).comp hs)
  exact ⟨u,Γ,s,hsm,hs,hΓ⟩

end FormalChemPDE.Periodic

