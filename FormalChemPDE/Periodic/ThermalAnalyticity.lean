/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.ThermalSemigroupAnalytic
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Criteria
import all FormalChemPDE.Periodic.PeriodicManyBody
import all FormalChemPDE.Periodic.PeriodicSpectrum
import all FormalChemPDE.Periodic.PeriodicDensityIdentity
import all FormalChemPDE.Periodic.ThermalSemigroupAnalytic

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

open scoped Topology ENNReal InnerProductSpace
open Filter MeasureTheory

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 40000

attribute [local instance 4000] thermalSemi thermalUniform thermalTopology thermalAdd
  thermalComplete thermalInner thermalNormedH thermalModH thermalCompleteH
attribute [local instance] thermalH2Real thermalH2Tower thermalHSReal thermalHSTower

/- The resolvent transports the Hilbert basis expansion into the graph domain.
We control first-coordinate marginals a.e. by the graph norm and only evaluate
continuous representatives after passing to the closure. -/
section SpectralCore

set_option maxHeartbeats 2300000 in
theorem thermal_eigenvectors_dense (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
    Dense (Submodule.span ℂ (Set.range s.eigvec) : Set (H2AsTorus m q)) := by
  intro s
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let J := H2AsTorus.toL2As (N := m) (q := q)
  let S := Submodule.span ℂ (Set.range s.eigvec)
  have hz := (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q).I_mem_resolventSet
  let R := periodicResolventH2 m q hp2 hp3 v w lam hlam Complex.I hz
  have hr (a) : R (s.basis a) ∈ S := by
    obtain ⟨hd,hh⟩ := s.hasEigenvector a
    have he : R (s.basis a) = (Complex.I - s.eigval a)⁻¹ • s.eigvec a := by
      apply H2AsTorus.toL2As_injective m q
      rw [periodicResolventH2_toL2, map_smul, ← s.basis_eq]
      exact LinearPMap.resolvent_apply_of_apply_eq_smul hz ⟨_,hd⟩ hh
    rw [he]
    exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self a))
  intro u
  have hu : J u ∈ H.domain := by
    exact (congrArg (fun S => J u ∈ S) (periodicHamiltonian_domain_eq_H2As (m := m) (q := q)
      hp2 hp3 v w lam hlam)).mpr ⟨u,rfl⟩
  let x := Complex.I • J u - H ⟨J u,hu⟩
  have hx : R x = u := by
    apply H2AsTorus.toL2As_injective m q
    rw [periodicResolventH2_toL2]
    exact LinearPMap.resolvent_smul_sub_apply hz ⟨J u,hu⟩
  rw [← hx]
  apply isClosed_closure.mem_of_tendsto ((s.basis.hasSum_repr x).mapL R)
  refine Eventually.of_forall fun t => subset_closure ?_
  simp only [map_smul]
  exact S.sum_mem fun a _ => S.smul_mem _ (hr a)

private theorem thermalPlaneMode (m q : ℕ) (π : Equiv.Perm (Fin m)) :
    ∃ u : H2Torus3N m q, ⇑(H2Torus3N.toL2 (N := m) (q := q) u) =ᵐ[lebesgueTorus3N m]
      fun X => WithLp.toLp 2 fun _ : Fin m → Fin q =>
        ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ i, fourier 1 (X (π i) 0) ^ i.val := by
  let k : TorusMode m := fun j l => if l = 0 then (π.symm j).val else 0
  let c := Real.sqrt (torusVol ^ m)
  let v : SpinSpace m q := WithLp.toLp 2 fun _ => ((Equiv.Perm.sign π : ℤ) : ℂ)
  refine ⟨spinFourierModeH2 k (c • v), (spinFourierMode_ae k (c • v)).trans ?_⟩
  refine Eventually.of_forall fun X => ?_
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (pow_pos torusVol_pos _)).ne'
  have he : characterN k X = ∏ i, fourier 1 (X (π i) 0) ^ i.val := by
    unfold characterN
    rw [← Equiv.prod_comp π]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold char3
    rw [Finset.prod_eq_single 0]
    · simp only [k, ite_true, Equiv.symm_apply_apply, fourier_apply, natCast_zsmul,
        AddCircle.toCircle_nsmul, Circle.coe_pow, one_zsmul]
    · intro l _ hl
      simp [k, hl]
    · simp
  dsimp only
  rw [he, smul_comm _ c, inv_smul_smul₀ hc]
  ext σ
  exact mul_comm _ _

theorem thermalPlaneWave_H2 (m q : ℕ) (hq : 0 < q) :
    ∃ u : H2AsTorus m q, ⇑(H2AsTorus.toL2 (N := m) (q := q) u) =ᵐ[lebesgueTorus3N m]
      slaterPlaneWave m q := by
  classical
  obtain ⟨z,hz,_⟩ := exists_ne_zero_planeWaveSlater m q hq
  choose u hu using thermalPlaneMode m q
  let J := H2Torus3N.toL2 (N := m) (q := q)
  have he : ⇑(J (∑ π, u π)) =ᵐ[lebesgueTorus3N m] slaterPlaneWave m q := by
    change ⇑(J.toLinearMap (∑ π, u π)) =ᵐ[lebesgueTorus3N m] _
    rw [map_sum J.toLinearMap]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun π => J (u π)),
      ae_all_iff.mpr hu] with X hX hv
    refine hX.trans ?_
    ext σ
    simp only [J, hv, slaterPlaneWave, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp,
      Matrix.det_apply', Matrix.vandermonde_apply]
  have h : J (∑ π, u π) = z.val := Lp.ext (he.trans hz.symm)
  exact ⟨⟨∑ π, u π, show J (∑ π, u π) ∈ antisymmetricL2TorusSubspace ℂ m q by rw [h]; exact z.property⟩, he⟩

end SpectralCore

section PositiveDensity

private theorem thermalPlaneWave_slice (n q : ℕ) (hq : 0 < q)
    (z : L2AsTorus (n+1) q) (hz : ⇑z.val =ᵐ[lebesgueTorus3N (n+1)] slaterPlaneWave (n+1) q) :
    ∃ r : C(Torus3, ℝ), (∀ x, 0 < r x) ∧
      ⇑r =ᵐ[lebesgueTorus3] periodicDensity (n := n) (q := q) z := by
  let F := slaterPlaneWave (n+1) q
  let g := fun (x : Torus3) (Y : Torus3N n) => ‖F (Fin.cons x Y)‖ ^ 2
  have hg : Continuous (Function.uncurry g) :=
    ((slaterPlaneWave_continuous _ _).comp
      (Continuous.finCons (A := fun _ : Fin (n+1) => Torus3) continuous_fst continuous_snd)).norm.pow 2
  have hr : Continuous fun x => ∫ Y, g x Y ∂lebesgueTorus3N n := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := lebesgueTorus3N n) hg isCompact_univ
  refine ⟨⟨fun x => ((n+1 : ℕ) : ℝ) * ∫ Y, g x Y ∂lebesgueTorus3N n, continuous_const.mul hr⟩, ?_, ?_⟩
  · intro x
    let e := Infinite.natEmbedding (AddCircle (2 * Real.pi))
    let X : Torus3N (n+1) := fun j k => e j.val - e 0 + x k
    let Y : Torus3N n := fun j => X j.succ
    have hX : Fin.cons x Y = X := by
      funext j
      cases j using Fin.cases with
      | zero => simp [X]
      | succ j => exact Fin.cons_succ ..
    have hf : F X ≠ 0 := by
      intro he
      let σ : Fin (n+1) → Fin q := fun _ => ⟨0,hq⟩
      have hdet := congrArg (fun u : SpinSpace (n+1) q => u σ) he
      refine (Matrix.det_vandermonde_ne_zero_iff (v := fun j => fourier 1 (X j 0))).mpr ?_ hdet
      intro i j hij
      simp only [fourier_one] at hij
      have h := AddCircle.injective_toCircle (by positivity) (Subtype.ext hij)
      exact Fin.ext (e.injective (sub_left_inj.mp (add_right_cancel h)))
    have : (lebesgueTorus3N n).IsOpenPosMeasure := by
      have he : lebesgueTorus3 = volume := volume_eq_lebesgueTorus3CZ.symm
      rw [lebesgueTorus3N, he, ← volume_pi]; infer_instance
    have hc : Continuous (g x) := by
      change Continuous (Function.uncurry g ∘ fun Y : Torus3N n => (x,Y))
      exact hg.comp (continuous_const.prodMk continuous_id)
    exact mul_pos (by positivity : (0:ℝ) < (n+1 : ℕ))
      (integral_pos_of_integrable_nonneg_ne_zero (x := Y) hc
        (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ => sq_nonneg _)
        (by simp only [g,hX]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hf)))
  · filter_upwards [Measure.ae_ae_of_ae_prod
      ((measurePreserving_torusSplit (n := n) 0).symm.quasiMeasurePreserving.ae hz)] with x hx
    refine congrArg (((n+1 : ℕ) : ℝ) * ·) (integral_congr_ae ?_)
    filter_upwards [hx] with Y hY
    change z.val ((torusSplit 0).symm (x,Y)) = F ((torusSplit 0).symm (x,Y)) at hY
    exact congrArg (fun u => ‖u‖ ^ 2) ((congrArg F (split_zero_cons x Y).symm).trans hY.symm)

private theorem thermalDensity_add_bound {n q : ℕ} (u v : L2AsTorus (n+1) q) :
    ∀ᵐ x ∂lebesgueTorus3, periodicDensity (n := n) (q := q) (u+v) x ≤
      2 * (periodicDensity (n := n) (q := q) u x + periodicDensity (n := n) (q := q) v x) := by
  let e := (torusSplit (n := n) 0).symm
  have he := (measurePreserving_torusSplit (n := n) 0).symm
  have hi (z : L2AsTorus (n+1) q) := he.integrable_comp_of_integrable
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z.val)).mp (Lp.memLp z.val))
  filter_upwards [(hi u).prod_right_ae, (hi v).prod_right_ae, (hi (u+v)).prod_right_ae,
    Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae (Lp.coeFn_add u.val v.val))]
    with x hu hv huv hadd
  unfold periodicDensity
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change _ ≤ 2 * ((∫ Y, ‖u.val (e (x,Y))‖^2 ∂lebesgueTorus3N n) + ∫ Y, ‖v.val (e (x,Y))‖^2 ∂lebesgueTorus3N n)
  dsimp only [Function.comp_def] at hu hv
  rw [← integral_add hu hv, ← integral_const_mul]
  refine integral_mono_ae huv ((hu.add hv).const_mul 2) ?_
  filter_upwards [hadd] with Y h
  change (u.val + v.val) (e (x,Y)) = u.val (e (x,Y)) + v.val (e (x,Y)) at h
  change ‖(u.val + v.val) (e (x,Y))‖^2 ≤ 2 * (‖u.val (e (x,Y))‖^2 + ‖v.val (e (x,Y))‖^2)
  rw [h]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖u.val (e (x,Y))‖ - ‖v.val (e (x,Y))‖)])


private theorem thermalDensity_smul {n q : ℕ} (a : ℂ) (u : L2AsTorus (n+1) q) :
    ∀ᵐ x ∂lebesgueTorus3, periodicDensity (n := n) (q := q) (a • u) x =
      ‖a‖^2 * periodicDensity (n := n) (q := q) u x := by
  filter_upwards [Measure.ae_ae_of_ae_prod ((measurePreserving_torusSplit (n := n) 0).symm
    |>.quasiMeasurePreserving.ae (Lp.coeFn_smul a u.val))] with x hx
  unfold periodicDensity
  rw [mul_left_comm (‖a‖^2), ← integral_const_mul (‖a‖^2)]
  refine congrArg (((n+1 : ℕ) : ℝ) * ·) (integral_congr_ae ?_)
  filter_upwards [hx] with Y h
  change (a • u.val) ((torusSplit 0).symm (x,Y)) = a • u.val ((torusSplit 0).symm (x,Y)) at h
  change ‖(a • u.val) ((torusSplit 0).symm (x,Y))‖^2 = _
  rw [h,norm_smul,mul_pow]
  rfl

private theorem thermalDensity_positive_of_dense {V X ι : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup X] [NormedSpace ℂ X]
    (J : V →L[ℂ] X) (d : X → Torus3 → ℝ)
    (hadd : ∀ u v, ∀ᵐ x ∂lebesgueTorus3, d (u+v) x ≤ 2 * (d u x + d v x))
    (hscale : ∀ (a : ℂ) u, ∀ᵐ x ∂lebesgueTorus3, d (a • u) x = ‖a‖^2 * d u x)
    (N K : ℝ) (hbound : ∀ u, ∀ᵐ x ∂lebesgueTorus3, d (J u) x ≤ N * (K * ‖u‖)^2)
    (z : V) (s : C(Torus3,ℝ)) (hs : ∀ x, 0 < s x) (he : ⇑s =ᵐ[lebesgueTorus3] d (J z))
    (ψ : ι → V) (r : C(Torus3,ℝ)) (hd : Dense (↑(Submodule.span ℂ (Set.range ψ)) : Set V))
    (hψ : ∀ i, ∃ c : ℝ, ∀ᵐ x ∂lebesgueTorus3, d (J (ψ i)) x ≤ c * r x)
    (hn : ∀ᵐ x ∂lebesgueTorus3, 0 ≤ r x) : 0 < sInf (Set.range r) := by
  have hspan (u : V) (hu : u ∈ Submodule.span ℂ (Set.range ψ)) :
      ∃ c : ℝ, ∀ᵐ x ∂lebesgueTorus3, d (J u) x ≤ c * r x := by
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i,rfl⟩ := hu; exact hψ i
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero]
      filter_upwards [hscale 0 0] with x hx
      simpa using hx.le
    | add y w _ _ hy hw =>
      obtain ⟨a,ha⟩ := hy
      obtain ⟨b,hb⟩ := hw
      refine ⟨2 * (a+b), ?_⟩
      rw [map_add]
      filter_upwards [hadd (J y) (J w),ha,hb] with x hx hy hw
      rw [mul_assoc 2 (a+b) (r x),add_mul a b]
      exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add hy hw) (by norm_num))
    | smul a y _ hy =>
      obtain ⟨c,hc⟩ := hy
      refine ⟨‖a‖^2 * c, ?_⟩
      rw [map_smul]
      filter_upwards [hscale a (J y),hc] with x hx hy
      exact hx.le.trans ((mul_le_mul_of_nonneg_left hy (sq_nonneg ‖a‖)).trans_eq
        (mul_assoc (‖a‖^2) c (r x)).symm)
  have : lebesgueTorus3.IsOpenPosMeasure := by
    rw [show lebesgueTorus3 = volume from volume_eq_lebesgueTorus3CZ.symm]; infer_instance
  obtain ⟨x,hx⟩ := (isCompact_range r.continuous).sInf_mem (Set.range_nonempty r)
  rw [← hx]
  have hx0 : 0 ≤ r x := closure_minimal (Set.Subset.refl _)
    (isClosed_le continuous_const r.continuous) (Measure.dense_of_ae hn x)
  apply hx0.lt_of_ne
  intro hzero
  let b := fun u : V => N * (K * ‖z-u‖)^2
  have hb : Continuous b := by unfold b; fun_prop
  have hz' : s x ≤ 2 * b z := by
    refine closure_minimal ?_ (isClosed_le (f := fun _ => s x) continuous_const
      (continuous_const.mul hb)) (hd z)
    intro u hu
    obtain ⟨c,hc⟩ := hspan u hu
    have h : ∀ᵐ y ∂lebesgueTorus3, s y ≤ 2 * (c * r y + b u) := by
      filter_upwards [hc, he, hadd (J u) (J (z-u)),
        hbound (z-u)] with y hy hy' ha hb'
      rw [← map_add J, add_sub_cancel] at ha
      rw [hy']
      exact ha.trans (mul_le_mul_of_nonneg_left (add_le_add hy hb') (by norm_num))
    have h' : s x ≤ 2 * (c * r x + b u) := closure_minimal (Set.Subset.refl _)
      (isClosed_le s.continuous (continuous_const.mul
        ((continuous_const.mul r.continuous).add continuous_const))) (Measure.dense_of_ae h x)
    change s x ≤ 2 * b u
    simpa only [← hzero,mul_zero,zero_add] using h'
  exact (hs x).not_ge (by simpa [b] using hz')

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

set_option maxHeartbeats 3200000 in
theorem canonicalGibbsDensity_pos :
    0 < sInf (Set.range ((canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).contRep hp2)) := by
  let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v
  let r := (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).contRep hp2
  have he : ⇑r =ᵐ[lebesgueTorus3] Γ.density :=
    ((canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).contRep_ae_eq hp2).trans
      (canonicalGibbsDensityW2p_ae_eq n q hq hp2 hp3 w lam hlam β hβ v)
  have hw (i) : 0 < Γ.weight i := by
    rw [Γ.weight_eq]; exact div_pos (Real.exp_pos _) Γ.partition_pos
  have hn (x i) : 0 ≤ Γ.weight i * periodicDensity (n := n) (q := q)
      (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec i)) x :=
    mul_nonneg (hw i).le (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  obtain ⟨z,hz⟩ := thermalPlaneWave_H2 (n+1) q hq
  obtain ⟨s,hs,hz'⟩ := thermalPlaneWave_slice n q hq (H2AsTorus.toL2As (N := n+1) (q := q) z) hz
  refine thermalDensity_positive_of_dense (V := H2AsTorus (n+1) q) (X := L2AsTorus (n+1) q)
    (H2AsTorus.toL2As (N := n+1) (q := q))
    (periodicDensity (n := n) (q := q)) (thermalDensity_add_bound (n := n) (q := q))
    (thermalDensity_smul (n := n) (q := q)) _ _ (periodicDensity_ae_bound (n := n) (q := q))
    z s hs hz' Γ.spec.eigvec r
    (thermal_eigenvectors_dense (n+1) q hp2.le hp3 v w lam hlam) ?_ ?_
  · intro i
    refine ⟨(Γ.weight i)⁻¹, ?_⟩
    filter_upwards [he, thermalDensity_pointwise n q hq hp2.le hp3 w lam hlam β hβ v] with x hx hs
    rw [hx, le_inv_mul_iff₀ (hw i)]
    exact (hs.summable.le_tsum i (fun j _ => hn x j)).trans_eq hs.tsum_eq
  · filter_upwards [he, thermalDensity_pointwise n q hq hp2.le hp3 w lam hlam β hβ v] with x hx hs
    rw [hx, ← hs.tsum_eq]
    exact tsum_nonneg (hn x)

theorem canonicalGibbsDensityMap_mem_DensityConeWPlus :
    canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v ∈ DensityConeWPlus p hp2 hp3 (n+1) := by
  refine ⟨?_, canonicalGibbsDensity_pos n q hq hp2 hp3 w lam hlam β hβ v⟩
  refine (integral_congr_ae (canonicalGibbsDensityW2p_ae_eq n q hq hp2 hp3 w lam hlam β hβ v)).trans ?_
  simpa only [Nat.cast_add, Nat.cast_one] using
    canonicalGibbsDensity_integral n q hq hp2.le hp3 w lam hlam β hβ v

theorem centeredGibbsDensityMap_mem_centeredDensityConeWPlus :
    centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v ∈
      centeredDensityConeWPlus p hp2 hp3 (n+1) :=
  canonicalGibbsDensity_pos n q hq hp2 hp3 w lam hlam β hβ v

end PositiveDensity

section LogarithmicMean

def logMean (s t : ℝ) : ℝ :=
  if s = t then s else (s - t) / (Real.log s - Real.log t)

theorem logMean_comm (s t : ℝ) : logMean s t = logMean t s := by
  by_cases h : s = t
  · rw [h]
  simp only [logMean, ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [← neg_sub t s, ← neg_sub (Real.log t) (Real.log s), neg_div_neg_eq]

private theorem thermalLogMean_gt {s t : ℝ} (ht : 0 < t) (hst : t < s) :
    0 < logMean s t ∧ logMean s t ≤ (s + t) / 2 := by
  have hlog := sub_pos.mpr (Real.log_lt_log ht hst)
  rw [logMean, ite_eq_right hst.ne']
  refine ⟨div_pos (sub_pos.mpr hst) hlog, (div_le_iff₀ hlog).mpr ?_⟩
  let F := fun x => (x + t) * (Real.log x - Real.log t) - 2 * (x - t)
  have hd (x : ℝ) (hx : x ∈ Set.Ioi (0:ℝ)) :
      HasDerivAt F (Real.log x - Real.log t + (x+t) * x⁻¹ - 2) x := by
    have hx' : 0 < x := hx
    simpa only [one_mul,mul_one, F, Pi.mul_def, Pi.sub_def] using
      (((hasDerivAt_id' x).add_const t).mul ((Real.hasDerivAt_log hx'.ne').sub_const
        (Real.log t))).sub (((hasDerivAt_id' x).sub_const t).const_mul (2:ℝ))
  have hm : MonotoneOn F (Set.Ioi 0) := by
    have hf : DifferentiableOn ℝ F (Set.Ioi 0) := fun x hx =>
      (hd x hx).differentiableAt.differentiableWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) hf.continuousOn
      (hf.mono interior_subset)
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(hd x hx').deriv]
    have h := Real.log_le_sub_one_of_pos (div_pos ht hx')
    rw [Real.log_div ht.ne' hx'.ne', div_eq_mul_inv] at h
    rw [add_mul, mul_inv_cancel₀ hx'.ne']
    linarith
  have h := hm ht (ht.trans hst) hst.le
  unfold F at h
  linarith

theorem logMean_pos_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 < logMean s t ∧ logMean s t ≤ (s + t) / 2 := by
  rcases lt_trichotomy s t with h|h|h
  · rw [logMean_comm,add_comm]; exact thermalLogMean_gt hs h
  · subst t; simp only [logMean,ite_true]; exact ⟨hs,by linarith⟩
  · exact thermalLogMean_gt ht h

end LogarithmicMean


section Fredholm

variable {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def thermalZeroMean (I : Y →L[ℝ] ℝ) (e : Y) (he : I e = 1) : Y →L[ℝ] I.ker :=
  (ContinuousLinearMap.id ℝ Y - I.smulRight e).codRestrict I.ker fun x => by
    change I (x - I x • e) = 0
    rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]

def thermalExtension (I : Y →L[ℝ] ℝ) (e : Y) (he : I e = 1) (L : W ≃L[ℝ] I.ker)
    (T : I.ker →L[ℝ] W) : Y →L[ℝ] Y :=
  I.ker.subtypeL.comp (L.toContinuousLinearMap.comp ((-T).comp (thermalZeroMean I e he)))

omit [CompleteSpace Y] in
theorem thermalExtension_constant (I : Y →L[ℝ] ℝ) (e : Y) (he : I e = 1)
    (L : W ≃L[ℝ] I.ker) (T : I.ker →L[ℝ] W) : thermalExtension I e he L T e = 0 := by
  have h : thermalZeroMean I e he e = 0 := by
    apply Subtype.ext
    change e - I e • e = 0
    rw [he,one_smul,sub_self]
  simp [thermalExtension, h]

/-- Fill in the constant direction by a rank-one perturbation before applying
the index-zero criterion on the ambient Banach space. -/
theorem thermalFredholm_restriction (I : Y →L[ℝ] ℝ) (e : Y) (he : I e = 1)
    (L : W ≃L[ℝ] I.ker) (T : I.ker →L[ℝ] W) (M : Y →L[ℝ] Y)
    (hm : Function.Bijective M) (hk : IsCompactOperator (thermalExtension I e he L T - M))
    (ht : Function.Injective T) : Function.Bijective T := by
  let A := thermalExtension I e he L T
  let P := thermalZeroMean I e he
  let C := I.smulRight e
  let D := A + C
  have hC : IsCompactOperator C :=
    (isCompactOperator_of_locallyCompactSpace_dom I).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight e)
  have hD (x) : I (D x) = I x := by
    change I ((L (-T (P x))).val + I x • e) = _
    rw [map_add,map_smul,he,smul_eq_mul,mul_one,show I (L (-T (P x))).val = 0 from
      (L (-T (P x))).property,zero_add]
  have hi : Function.Injective D := by
    intro x y h
    have hxy := (hD x).symm.trans ((congrArg I h).trans (hD y))
    change (L (-T (P x))).val + I x • e = (L (-T (P y))).val + I y • e at h
    rw [hxy] at h
    have hp := ht (neg_injective (L.injective (Subtype.ext (add_right_cancel h))))
    have hv : x - I x • e = y - I y • e := congrArg Subtype.val hp
    rw [hxy] at hv
    exact sub_left_inj.mp hv
  have hM := ContinuousLinearMap.IsFredholm.of_bijective hm
  have hd : IsCompactOperator (D - M) := by
    rw [show D - M = (A-M)+C by dsimp only [D]; abel]
    exact hk.add hC
  have hf := hM.add_of_isCompactOperator hd
  have h0 := (ContinuousLinearMap.index_add_of_isCompactOperator hM hd).trans
    (M.index_eq_zero_of_bijective hm)
  rw [add_sub_cancel] at hf h0
  have hs := (hf.isInvertible_of_injective_of_index_eq_zero hi h0).bijective.surjective
  refine ⟨ht, fun z => ?_⟩
  obtain ⟨x,hx⟩ := hs (L z).val
  have hix : I x = 0 := (hD x).symm.trans ((congrArg I hx).trans (L z).property)
  change (L (-T (P x))).val + I x • e = (L z).val at hx
  rw [hix,zero_smul,add_zero] at hx
  exact ⟨-P x, (map_neg T _).trans (L.injective (Subtype.ext hx))⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def thermalMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : C(Torus3,ℝ)) :
    Lp ℝ p lebesgueTorus3 →L[ℝ] Lp ℝ p lebesgueTorus3 :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL lebesgueTorus3 ∞ p p
    (ContinuousMap.toLp ∞ lebesgueTorus3 ℝ r)

theorem thermalMultiplier_ae (r : C(Torus3,ℝ)) (x : Lp ℝ p lebesgueTorus3) :
    ⇑(thermalMultiplier p r x) =ᵐ[lebesgueTorus3] fun y => r y * x y := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p)
    (ContinuousMap.toLp ∞ lebesgueTorus3 ℝ r) x,
    ContinuousMap.coeFn_toLp (p := ∞) lebesgueTorus3 (𝕜 := ℝ) r] with y hy hr
  exact hy.trans (congrArg (· * x y) hr)

theorem thermalMultiplier_bijective (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : C(Torus3,ℝ))
    (hr : ∀ x, r x ≠ 0) : Function.Bijective (thermalMultiplier p r) := by
  let g : C(Torus3,ℝ) := ⟨fun x => (r x)⁻¹, r.continuous.inv₀ hr⟩
  have hl : Function.LeftInverse (thermalMultiplier p g) (thermalMultiplier p r) := by
    intro x
    apply Lp.ext
    filter_upwards [thermalMultiplier_ae g (thermalMultiplier p r x),thermalMultiplier_ae r x] with y h k
    exact h.trans ((congrArg (g y * ·) k).trans (inv_mul_cancel_left₀ (hr y) _))
  have ht : Function.RightInverse (thermalMultiplier p g) (thermalMultiplier p r) := by
    intro x
    apply Lp.ext
    filter_upwards [thermalMultiplier_ae r (thermalMultiplier p g x),thermalMultiplier_ae g x] with y h k
    exact h.trans ((congrArg (r y * ·) k).trans (mul_inv_cancel_left₀ (hr y) _))
  exact ⟨hl.injective,ht.surjective⟩

end Fredholm


section Global

private theorem thermalStrictMonotonicity {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E → F) (hD : AnalyticOnNhd ℝ D Set.univ) (B : E → F →L[ℝ] ℝ)
    (h : ∀ v f, f ≠ 0 → 0 < B f (-(fderiv ℝ D v f))) : Function.Injective D := by
  intro x y hxy
  by_contra hne
  let f := y - x
  let u := fun t : ℝ => x + t • f
  let g := fun t : ℝ => -B f (D (u t))
  have hm : StrictMono g := by
    apply strictMono_of_deriv_pos
    intro t
    have hu : HasDerivAt u f t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const f).const_add x)
    have hd := (hD (u t) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hu
    have hg : HasDerivAt g (-B f (fderiv ℝ D (u t) f)) t :=
      ((B f).hasFDerivAt.comp_hasDerivAt t hd).neg
    rw [hg.deriv,← map_neg]
    exact h _ _ (sub_ne_zero.mpr (Ne.symm hne))
  have he := hm zero_lt_one
  simp only [g, u, f, zero_smul, one_smul, add_zero, add_sub_cancel, hxy, lt_self_iff_false] at he

private theorem thermalOpenRange {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E → F) (hD : AnalyticOnNhd ℝ D Set.univ)
    (h : ∀ x, ∃ e : E ≃L[ℝ] F, fderiv ℝ D x = e.toContinuousLinearMap) :
    IsOpen (Set.range D) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,rfl⟩
  obtain ⟨e,he⟩ := h x
  have hd : HasStrictFDerivAt D e.toContinuousLinearMap x :=
    he ▸ (hD x (Set.mem_univ x)).hasStrictFDerivAt
  rw [← hd.map_nhds_eq_of_equiv]
  exact Filter.mem_map.mpr (Eventually.of_forall fun y => ⟨y,rfl⟩)

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

def thermalDensityPairing {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) :
    PeriodicW2p0 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3) →L[ℝ] ℝ := by
  letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let hp := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp2
  let ht := ne_top_of_lt hp3
  let U := Lp.ofExponentLEL (ν := lebesgueTorus3) ℝ ℝ hp2.le
  let A := (ContinuousLinearMap.mul ℝ ℝ).lpPairing lebesgueTorus3 2 2
  exact ((A (U f.val)).comp U).comp ((W2pAmbient.valueL p).comp
    ((PeriodicW2pSubmodule p hp ht).subtypeL.comp (PeriodicW2p0Submodule p hp ht).subtypeL))

theorem thermalDensityPairing_apply (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))
    (u : PeriodicW2p0 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3)) :
    thermalDensityPairing hp2 hp3 f u =
      ∫ x, f.val x * u.val.toLp x ∂lebesgueTorus3 := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  exact thermalLpPairing_apply hp2.le hp3 f u.val.toLp

theorem centeredGibbsDensityMap_injective_of_pairing_pos
    (h : ∀ z f, f ≠ 0 → 0 < thermalDensityPairing hp2 hp3 f
      (-(fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) z f))) :
    Function.Injective (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) :=
  thermalStrictMonotonicity _ (centeredGibbsDensityMap_analytic n q hq hp2 hp3 w lam hlam β hβ)
    (thermalDensityPairing hp2 hp3) h

theorem canonicalGibbsDensityMap_injective_of_centered
    (h : Function.Injective (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ)) :
    Function.Injective (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) := by
  intro x y hxy
  unfold canonicalGibbsDensityMap at hxy
  exact h (Subtype.ext (add_right_cancel hxy))

theorem isOpen_range_centeredGibbsDensityMap_of_isEquiv
    (h : ∀ z, ∃ e : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3) ≃L[ℝ]
      PeriodicW2p0 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3),
      fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) z = e.toContinuousLinearMap) :
    IsOpen (Set.range (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ)) :=
  thermalOpenRange _ (centeredGibbsDensityMap_analytic n q hq hp2 hp3 w lam hlam β hβ) h

end Global


section ScalarPotential

private theorem thermal_coordinate_ne (n : ℕ) {i j : Fin (n+1)} (h : i ≠ j) :
    ∀ᵐ X ∂lebesgueTorus3N (n+1), X i 0 ≠ X j 0 := by
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
  have ha (t : AddCircle (2 * Real.pi)) : ∀ᵐ x ∂lebesgueTorus3, x 0 ≠ t := by
    rw [show lebesgueTorus3 = volume from volume_eq_lebesgueTorus3CZ.symm, volume_pi]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume :
      Measure (AddCircle (2 * Real.pi)))) 0).ae (volume.ae_ne t)
  have hp : ∀ᵐ z ∂lebesgueTorus3.prod (lebesgueTorus3N n), z.1 0 ≠ z.2 l 0 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · exact Eventually.of_forall fun x =>
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => lebesgueTorus3) l).ae
          ((ha (x 0)).mono fun _ hy => Ne.symm hy)
    · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  exact (measurePreserving_torusSplit i).quasiMeasurePreserving.ae hp

theorem thermalPlaneWave_ne_zero_ae (n q : ℕ) (hq : 0 < q) :
    ∀ᵐ X ∂lebesgueTorus3N (n+1), slaterPlaneWave (n+1) q X ≠ 0 := by
  have h : ∀ᵐ X ∂lebesgueTorus3N (n+1), ∀ i j, i ≠ j → X i 0 ≠ X j 0 :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hij =>
      thermal_coordinate_ne n hij
  filter_upwards [h] with X hX
  intro he
  let σ : Fin (n+1) → Fin q := fun _ => ⟨0,hq⟩
  have hdet := congrArg (fun u : SpinSpace (n+1) q => u σ) he
  refine (Matrix.det_vandermonde_ne_zero_iff (v := fun j => fourier 1 (X j 0))).mpr ?_ hdet
  intro i j hij
  simp only [fourier_one] at hij
  exact not_ne_iff.mp fun hne => hX i j hne
    (AddCircle.injective_toCircle (by positivity) (Subtype.ext hij))

private theorem thermalSum_const {p : ℝ≥0∞} {hp : 1 ≤ p} {ht : p ≠ ∞}
    (n : ℕ) (f : Lp0Torus3 p hp ht) (c : ℝ)
    (h : ∀ᵐ X ∂lebesgueTorus3N (n+1), ∑ i, f.val (X i) = c) : f = 0 := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have : (lebesgueTorus3N n).IsOpenPosMeasure := by
    have he : lebesgueTorus3 = volume := volume_eq_lebesgueTorus3CZ.symm
    rw [lebesgueTorus3N, he, ← volume_pi]; infer_instance
  have hh := (measurePreserving_torusSplit (n := n) 0).symm.quasiMeasurePreserving.ae h
  obtain ⟨Y,hY⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)).exists
  let b := c - ∑ i, f.val (Y i)
  have he : ⇑f.val =ᵐ[lebesgueTorus3] fun _ => b := by
    filter_upwards [hY] with x hx
    change ∑ i, f.val ((torusSplit 0).symm (x,Y) i) = c at hx
    rw [split_zero_cons,Fin.sum_univ_succ] at hx
    simp only [Fin.cons_zero,Fin.cons_succ] at hx
    exact eq_sub_of_add_eq hx
  have h0 : integralTorus3CLM p ht f.val = 0 := f.property
  rw [integralTorus3CLM_apply, integral_congr_ae he, integral_const, smul_eq_mul,
    lebesgueTorus3CZ_real_univ] at h0
  have hb := (mul_eq_zero.mp h0).resolve_left torusVol_pos.ne'
  apply Subtype.ext
  apply Lp.ext
  rw [hb] at he
  exact he.trans (Lp.coeFn_zero ℝ p lebesgueTorus3).symm

end ScalarPotential


section Faithful

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

theorem thermalPotential_eq_scalar_imp_zero
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) (c : ℝ)
    (h : let s := periodicSpectralDecomp (n+1) q hp2.le hp3 v w lam hlam
         ∀ i, thermalPotential (n+1) q hp2.le hp3 f (s.eigvec i) = (c : ℂ) • s.basis i)
    (hq' : 0 < q) : f = 0 := by
  let s := periodicSpectralDecomp (n+1) q hp2.le hp3 v w lam hlam
  let J := H2AsTorus.toL2As (N := n+1) (q := q)
  let T := thermalPotential (n+1) q hp2.le hp3 f
  let A := T - (c : ℂ) • J
  have hs : Submodule.span ℂ (Set.range s.eigvec) ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change T (s.eigvec i) - (c : ℂ) • J (s.eigvec i) = 0
    exact sub_eq_zero.mpr ((h i).trans (congrArg ((c : ℂ) • ·) (s.basis_eq i)))
  obtain ⟨z,hz⟩ := thermalPlaneWave_H2 (n+1) q hq'
  have hz' : z ∈ A.ker := closure_minimal (show (↑(Submodule.span ℂ (Set.range s.eigvec)) :
    Set (H2AsTorus (n+1) q)) ⊆ A.ker from hs) A.isClosed_ker
      (thermal_eigenvectors_dense (n+1) q hp2.le hp3 v w lam hlam z)
  have he : T z = (c : ℂ) • J z := sub_eq_zero.mp hz'
  have hv := thermalPotential_ae (n+1) q hp2.le hp3 f z
  change ⇑(T z).val =ᵐ[lebesgueTorus3N (n+1)] _ at hv
  rw [he] at hv
  apply thermalSum_const n f c
  filter_upwards [hv,Lp.coeFn_smul (c : ℂ) (J z).val,hz,thermalPlaneWave_ne_zero_ae n q hq'] with X hu hc hX hn
  have hn' : (J z).val X ≠ 0 := fun h0 => hn (hX.symm.trans h0)
  exact Complex.ofReal_injective ((smul_left_inj hn').mp (hu.symm.trans hc))

end Faithful

section BKM

variable {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (b : HilbertBasis ι ℂ X) (s : ι → ℝ) (U : ι → X)

def bkmTerm (ij : ι × ι) : ℝ :=
  logMean (s ij.1) (s ij.2) * ‖⟪b ij.2, U ij.1⟫_ℂ‖ ^ 2

theorem thermal_bkm_summable (hs : ∀ i, 0 < s i)
    (hsym : ∀ i j, ‖⟪b i,U j⟫_ℂ‖ = ‖⟪b j,U i⟫_ℂ‖)
    (hu : Summable fun i => s i * ‖U i‖^2) :
    Summable (bkmTerm b s U) ∧
      ∑' ij, bkmTerm b s U ij ≤ ∑' i, s i * ‖U i‖^2 := by
  let F := fun ij : ι × ι => s ij.1 * ‖⟪b ij.2,U ij.1⟫_ℂ‖^2
  have hp : 0 ≤ F := fun ij => mul_nonneg (hs _).le (sq_nonneg _)
  have hrow (i) : HasSum (fun j => F (i,j)) (s i * ‖U i‖^2) :=
    (thermalSelf_parseval b (U i)).mul_left _
  have hf : Summable F := (summable_prod_of_nonneg hp).mpr
    ⟨fun i => (hrow i).summable, hu.congr fun i => (hrow i).tsum_eq.symm⟩
  have hF : ∑' ij, F ij = ∑' i, s i * ‖U i‖^2 :=
    hf.tsum_prod.trans (tsum_congr fun i => (hrow i).tsum_eq)
  let G := F ∘ Prod.swap
  have hg : Summable G := hf.comp_injective (Equiv.prodComm ι ι).injective
  have hG : ∑' ij, G ij = ∑' i, s i * ‖U i‖^2 :=
    ((Equiv.prodComm ι ι).tsum_eq F).trans hF
  have hle (ij) : bkmTerm b s U ij ≤ (F ij + G ij) / 2 := by
    refine (mul_le_mul_of_nonneg_right (logMean_pos_le (hs _) (hs _)).2 (sq_nonneg _)).trans_eq ?_
    simp only [F,G,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,hsym ij.1 ij.2]
    ring
  have hd := (hf.add hg).div_const 2
  have hk := hd.of_nonneg_of_le (fun ij => mul_nonneg (logMean_pos_le (hs _) (hs _)).1.le
    (sq_nonneg _)) hle
  refine ⟨hk, (hk.tsum_le_tsum hle hd).trans_eq ?_⟩
  rw [tsum_div_const,hf.tsum_add hg,hF,hG]
  ring

theorem thermal_bkm_sum_pos (hs : ∀ i, 0 < s i)
    (hk : Summable (bkmTerm b s U)) (hu : ∃ i, U i ≠ 0) :
    0 < ∑' i, ∑' j, bkmTerm b s U (i,j) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ : ∃ j, ⟪b j,U i⟫_ℂ ≠ 0 := by
    by_contra! he
    apply hi
    apply b.repr.injective
    rw [map_zero]
    exact Subtype.ext (funext fun j => (b.repr_apply_apply _ _).trans (he j))
  rw [← hk.tsum_prod]
  exact hk.tsum_pos (fun ij => mul_nonneg (logMean_pos_le (hs _) (hs _)).1.le
    (sq_nonneg _)) (i,j) (mul_pos (logMean_pos_le (hs i) (hs j)).1
      (pow_pos (norm_pos_iff.mpr hj) 2))

end BKM


set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] thermalL2Tower
attribute [local instance high] thermalH2SMul

section ContourResponse

open scoped BoundedContinuousFunction

private theorem thermalContour_ne {E e : ℝ} (he : E-1 < e) (y : ℝ) :
    thermalContour E y - (e : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im (sub_eq_zero.mp h)
  simp [thermalContour] at hi
  subst y
  have hr := congrArg Complex.re (sub_eq_zero.mp h)
  simp [thermalContour] at hr
  linarith

private theorem thermalDoublePole (t : ℝ) (ht : 0 < t) (E e : ℝ) (he : E-1 < e)
    (a : ℝ →ᵇ ℂ) (ha : ∀ y, a y = (thermalContour E y - (e : ℂ))⁻¹) :
    thermalIntegral t ht (E-2) (a * a) = ((-t * Real.exp (-t*e) : ℝ) : ℂ) := by
  let D := fun h : ℝ => h • a
  let F := fun h : ℝ => a * Ring.inverse (1 - D h)
  let T : (ℝ →ᵇ ℂ) →L[ℂ] ℂ := thermalIntegral t ht (E-2)
  have hD : HasDerivAt D a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const a
  have hi : HasFDerivAt (fun z : ℝ →ᵇ ℂ => Ring.inverse (1-z))
      (ContinuousLinearMap.id ℝ _) (D 0) := by
    rw [show D 0 = 0 from zero_smul _ _]
    exact thermalInverse_deriv
  have hF : HasDerivAt F (a*a) 0 :=
    (hi.comp_hasDerivAt 0 hD).const_mul a
  have hf := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hF
  have heq : (fun h : ℝ => ((Real.exp (-t*(e+h)) : ℝ) : ℂ)) =ᶠ[𝓝 0] T ∘ F := by
    filter_upwards [hD.continuousAt.norm.eventually_lt (continuousAt_const (y := (1:ℝ)))
      (by simp [D]), (continuousAt_const (y := E-1)).eventually_lt
      ((continuousAt_id (x := (0:ℝ))).const_add e) (by simpa using he)] with h hh he'
    have hr (y) : F h y = (thermalContour E y - ((e+h : ℝ) : ℂ))⁻¹ • (1:ℂ) := by
      have hx := congrArg (fun B : ℝ →ᵇ ℂ => B y)
        (Ring.inverse_mul_cancel (1-D h) (isUnit_one_sub_of_norm_lt_one hh))
      change (Ring.inverse (1-D h)) y * (1 - h • a y) = 1 at hx
      change a y * (Ring.inverse (1-D h)) y = _ * (1:ℂ)
      rw [mul_one]
      apply eq_inv_of_mul_eq_one_left
      rw [Complex.ofReal_add, ← sub_sub, mul_comm (a y), mul_assoc, mul_sub, ha,
        inv_mul_cancel₀ (thermalContour_ne he y), mul_comm _ (h:ℂ)]
      rw [ha,Complex.real_smul] at hx
      exact hx
    have hT := thermalIntegral_map (ContinuousLinearMap.id ℂ ℂ) t ht E (e+h) he' (F h) 1 hr
    rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
    exact (mul_one _).symm.trans hT.symm
  have hr := (((hasDerivAt_id' (0:ℝ)).const_add e).const_mul (-t)).exp.ofReal_comp
  have h := (hf.congr_of_eventuallyEq heq).unique hr
  simp only [add_zero,mul_one,mul_comm] at h ⊢
  exact h

private theorem thermalPolePair (t : ℝ) (ht : 0 < t) (E e d : ℝ) (he : E-1 < e)
    (hd : E-1 < d) (a b : ℝ →ᵇ ℂ)
    (ha : ∀ y, a y = (thermalContour E y - (e : ℂ))⁻¹)
    (hb : ∀ y, b y = (thermalContour E y - (d : ℂ))⁻¹) :
    thermalIntegral t ht (E-2) (a * b) =
      ((-t * logMean (Real.exp (-t*e)) (Real.exp (-t*d)) : ℝ) : ℂ) := by
  by_cases h : e = d
  · subst d
    have h' : b = a := BoundedContinuousFunction.ext fun y => (hb y).trans (ha y).symm
    rw [h',thermalDoublePole t ht E e he a ha,logMean,ite_eq_left rfl]
  have hl : Real.exp (-t * e) ≠ Real.exp (-t * d) := fun h' =>
    h (mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') (Real.exp_injective h'))
  have hsub : ((e : ℂ) - d) • (a*b) = a - b := by
    apply BoundedContinuousFunction.ext
    intro y
    change ((e : ℂ) - d) * (a y * b y) = a y - b y
    rw [ha,hb]
    field_simp [thermalContour_ne he y,thermalContour_ne hd y]
    ring
  have hr (x : ℝ) (hx : E-1 < x) (c : ℝ →ᵇ ℂ)
      (hc : ∀ y, c y = (thermalContour E y - (x : ℂ))⁻¹) :
      thermalIntegral t ht (E-2) c = (Real.exp (-t*x) : ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,← mul_one (Complex.exp _)]
    exact thermalIntegral_map (ContinuousLinearMap.id ℂ ℂ) t ht E x hx c 1
      (fun y => (hc y).trans (mul_one _).symm)
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show (e : ℂ) ≠ d from
    fun h' => h (Complex.ofReal_injective h')))
  rw [← smul_eq_mul,← map_smul,hsub,map_sub,hr e he a ha,hr d hd b hb,
    ← Complex.ofReal_sub,← Complex.ofReal_sub,← Complex.ofReal_mul, logMean,
    ite_eq_right hl, Real.log_exp, Real.log_exp, ← mul_sub]
  congr 1
  field_simp [sub_ne_zero.mpr h]

private theorem thermalIntegral_comm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
    (L : Y →L[ℂ] ℂ) (F : ℝ →ᵇ Y) (t : ℝ) (ht : 0 < t) (b : ℝ) :
    L (thermalIntegral t ht b F) = thermalIntegral t ht b (L.compLeftContinuousBounded ℝ F) := by
  have h {s : Set ℝ} {k : ℝ → ℂ} (hk : IntegrableOn k s)
      {g : ℝ → ℝ} (hg : Continuous g) :
      L (thermalIntegralPiece (Y := Y) (s := s) (k := k) (g := g) hk hg F) =
        thermalIntegralPiece (Y := ℂ) (s := s) (k := k) (g := g) hk hg (L.compLeftContinuousBounded ℝ F) := by
    change L (∫ y in s, k y • F (g y)) = ∫ y in s, k y • L (F (g y))
    rw [← L.integral_comp_comm (thermalIntegrable hk hg F)]
    simp only [map_smul]
  simp only [thermalIntegral, smul_apply,sub_apply,
    map_smul,map_sub,h]

private theorem thermalResolventEntry {X V ι : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (J : V →L[ℂ] X) (R : ThermalResolvents X V) (b : HilbertBasis ι ℂ X)
    (ψ : ι → V) (E : ℝ) (e : ι → ℝ) (hψ : ∀ i, J (ψ i) = b i)
    (hR : ∀ y i, R y (b i) = (thermalContour E y - e i)⁻¹ • ψ i) (i : ι) (y : ℝ) (x : X) :
    ⟪b i, J (R y x)⟫_ℂ = (thermalContour E y - e i)⁻¹ * ⟪b i,x⟫_ℂ := by
  have h : (innerSL ℂ (b i)).comp (J.comp (R y)) =
      (thermalContour E y - e i)⁻¹ • innerSL ℂ (b i) := by
    apply b.ext_continuousLinearMap
    intro j
    simp only [ContinuousLinearMap.comp_apply,hR,map_smul,hψ,innerSL_apply_apply,
      smul_apply,smul_eq_mul]
    by_cases hij : i = j
    · subst j; rfl
    rw [b.orthonormal.2 hij,mul_zero,mul_zero]
  exact DFunLike.congr_fun h x

private theorem thermalDerivative_entry {X V ι P : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (J : V →L[ℂ] X) (R : ThermalResolvents X V) (b : HilbertBasis ι ℂ X)
    (ψ : ι → V) (E : ℝ) (e : ι → ℝ) (hψ : ∀ i, J (ψ i) = b i)
    (hR : ∀ y i, R y (b i) = (thermalContour E y - e i)⁻¹ • ψ i)
    (he : ∀ i, E-1 < e i) (U : ThermalOperatorFamily P X V) (f : P)
    (t : ℝ) (ht : 0 < t) (i j : ι) :
    let W := thermalContourOperator t ht E (thermalResolventProduct R (thermalPerturbation U R f))
    ⟪b j,J (W (b i))⟫_ℂ =
      ((-t * logMean (Real.exp (-t*e i)) (Real.exp (-t*e j)) : ℝ) : ℂ) * ⟪b j,U f (ψ i)⟫_ℂ := by
  intro W
  let L := fun j i => ((innerSL ℂ (b j)).comp J).comp (ContinuousLinearMap.apply ℂ V (b i))
  let a := fun i => (L i i).compLeftContinuousBounded ℝ R
  have ha (i y) : a i y = (thermalContour E y - (e i : ℂ))⁻¹ := by
    change ⟪b i,J (R y (b i))⟫_ℂ = _
    rw [thermalResolventEntry J R b ψ E e hψ hR,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
    simp
  let F := thermalResolventProduct R (thermalPerturbation U R f)
  let z := ⟪b j,U f (ψ i)⟫_ℂ
  have hF : (L j i).compLeftContinuousBounded ℝ F = z • (a i * a j) := by
    apply BoundedContinuousFunction.ext
    intro y
    change ⟪b j,J (R y (U f (R y (b i))))⟫_ℂ = z * (a i y * a j y)
    rw [thermalResolventEntry J R b ψ E e hψ hR,hR,map_smul,inner_smul_right,ha,ha]
    unfold z
    ring
  let := NormedSpace.restrictScalars ℝ ℂ (X →L[ℂ] V)
  let := IsScalarTower.restrictScalars ℝ ℂ (X →L[ℂ] V)
  change (L j i) (thermalIntegral t ht (E-2) F) = _
  rw [thermalIntegral_comm,hF,map_smul,thermalPolePair t ht E _ _ (he i) (he j) _ _ (ha i) (ha j),
    smul_eq_mul,mul_comm]

theorem thermalSemigroup_response (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (t : ℝ) (ht : 0 < t)
    (v f : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)) :
    let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
    let A := thermalDerivative (thermalSemigroup m q hp2 hp3 w lam hlam t ht) v f
    ∀ i j, ⟪s.basis j, H2AsTorus.toL2As (N := m) (q := q) (A (s.basis i))⟫_ℂ =
      ((-t * logMean (Real.exp (-t*s.eigval i)) (Real.exp (-t*s.eigval j)) : ℝ) : ℂ) *
        ⟪s.basis j,thermalPotential m q hp2 hp3 f (s.eigvec i)⟫_ℂ := by
  intro s A i j
  let E := thermalFloor m q hp2 hp3 w lam hlam v
  let R := thermalResolvents m q hp2 hp3 w lam hlam v
  have hr (y i) : R y (s.basis i) = (thermalContour E y - s.eigval i)⁻¹ • s.eigvec i := by
    apply H2AsTorus.toL2As_injective m q
    let J := H2AsTorus.toL2As (N := m) (q := q)
    refine (thermalResolvents_apply m q hp2 hp3 w lam hlam v y (s.basis i)).trans ?_
    refine Eq.trans ?_ (map_smul J (thermalContour E y - (s.eigval i : ℂ))⁻¹ (s.eigvec i)).symm
    refine Eq.trans ?_ (congrArg ((thermalContour E y - (s.eigval i : ℂ))⁻¹ • ·) (s.basis_eq i))
    obtain ⟨hd,hh⟩ := s.hasEigenvector i
    exact LinearPMap.resolvent_apply_of_apply_eq_smul
      (thermalContour_resolvent s (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q) y).1
      ⟨_,hd⟩ hh
  have hA : A = thermalContourOperator t ht E (thermalResolventProduct R
      (thermalPerturbation (thermalPotential m q hp2 hp3) R f)) :=
    fderiv_thermalSemigroup m q hp2 hp3 w lam hlam t ht v f
  rw [hA]
  exact thermalDerivative_entry (H2AsTorus.toL2As (N := m) (q := q)) R s.basis s.eigvec E
    s.eigval (fun k => (s.basis_eq k).symm) hr
    (fun k => (sub_lt_self E zero_lt_one).trans_le (ciInf_le s.bddBelow k))
    (thermalPotential m q hp2 hp3) f t ht i j

end ContourResponse


section CovarianceFormula

private theorem thermalLogMean_square {a b Z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < Z) :
    (a+b) * logMean a b = 2 * Z * logMean (a^2 / Z) (b^2 / Z) := by
  by_cases h : a = b
  · subst b
    simp only [logMean,ite_true]
    field_simp
    ring
  have he : a^2 / Z ≠ b^2 / Z := by
    intro hx
    exact h ((sq_eq_sq₀ ha.le hb.le).mp ((div_left_inj₀ hz.ne').mp hx))
  have hl : Real.log a - Real.log b ≠ 0 := sub_ne_zero.mpr fun h' =>
    h ((Real.log_injOn_pos ha hb) h')
  rw [logMean,logMean,ite_eq_right h,ite_eq_right he,Real.log_div (by positivity) hz.ne',
    Real.log_div (by positivity) hz.ne',Real.log_pow,Real.log_pow,sub_sub_sub_cancel_right,
    ← mul_sub]
  norm_num
  field_simp
  ring

private theorem thermalSymmetrize {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (b : HilbertBasis ι ℂ X) (r : ι → ℝ) (U : ι → X) (t Z D : ℝ)
    (ht : 0 < t) (hr : ∀ i, 0 < r i) (hz : 0 < Z)
    (hsym : ∀ i j, ‖⟪b i,U j⟫_ℂ‖ = ‖⟪b j,U i⟫_ℂ‖)
    (h : let M := fun i j => t * logMean (r i) (r j) * ‖⟪b j,U i⟫_ℂ‖^2
         ∀ i, Summable (M i))
    (hd : HasSum (fun i => 2 * r i * ∑' j, t * logMean (r i) (r j) * ‖⟪b j,U i⟫_ℂ‖^2) D) :
    D = 2 * t * Z * ∑' i, ∑' j, bkmTerm b (fun i => r i ^ 2 / Z) U (i,j) := by
  let F := fun ij : ι × ι => r ij.1 * (t * logMean (r ij.1) (r ij.2) *
    ‖⟪b ij.2,U ij.1⟫_ℂ‖^2)
  have hf : Summable F := by
    refine (summable_prod_of_nonneg (fun ij => mul_nonneg (hr _).le
      (mul_nonneg (mul_pos ht (logMean_pos_le (hr _) (hr _)).1).le (sq_nonneg _)) :
      0 ≤ F)).mpr ⟨fun i => (h i).mul_left (r i), ?_⟩
    refine (hd.summable.div_const 2).congr fun i => ?_
    simp only [tsum_mul_left]
    ring
  let G := F ∘ Prod.swap
  have hg : Summable G := hf.comp_injective (Equiv.prodComm ι ι).injective
  have he : (∑' p, G p) = ∑' p, F p := (Equiv.prodComm ι ι).tsum_eq F
  have hD : D = ∑' p, (F p + G p) := by
    rw [hf.tsum_add hg,he,← two_mul,hf.tsum_prod,← hd.tsum_eq,← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [F,tsum_mul_left]
    ring
  rw [hD,(hf.add hg).tsum_prod,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [F,G,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,bkmTerm,hsym i j,
    logMean_comm (r j) (r i)]
  linear_combination t * ‖⟪b j,U i⟫_ℂ‖^2 * thermalLogMean_square (hr i) (hr j) hz

end CovarianceFormula

/- Differentiating the half-time operator gives a logarithmic mean of the
square roots of the probabilities. Exchanging the two basis indices recovers
the logarithmic mean of the probabilities, including at equal energies. -/
section HalfResponse

variable {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (b : HilbertBasis ι ℂ X) (r : ι → ℝ) (U A : ι → X) (t c : ℝ)

private theorem thermalCenteredEntry
    (ha : ∀ i j, ⟪b j,A i⟫_ℂ = ((-t * logMean (r i) (r j) : ℝ) : ℂ) * ⟪b j,U i⟫_ℂ) :
    ∀ i j, ⟪b j,A i + ((t*c*r i : ℝ) : ℂ) • b i⟫_ℂ =
      ((-t * logMean (r i) (r j) : ℝ) : ℂ) * ⟪b j,U i - (c : ℂ) • b i⟫_ℂ := by
  intro i j
  rw [inner_add_right,inner_smul_right,ha,inner_sub_right,inner_smul_right]
  by_cases h : j = i
  · subst j
    rw [logMean,ite_eq_left rfl]
    push_cast
    ring
  rw [b.orthonormal.2 h,mul_zero,mul_zero,add_zero,sub_zero]

private theorem thermalResponse_pos {D : ℝ}
    (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (ha : ∀ i j, ⟪b j,A i⟫_ℂ = ((-t * logMean (r i) (r j) : ℝ) : ℂ) * ⟪b j,U i⟫_ℂ)
    {Z : ℝ} (hz : 0 < Z)
    (hsym : ∀ i j, ‖⟪b i,U j - (c : ℂ) • b j⟫_ℂ‖ = ‖⟪b j,U i - (c : ℂ) • b i⟫_ℂ‖)
    (hc : HasSum (fun i => (r i)^2 * (⟪b i,U i - (c : ℂ) • b i⟫_ℂ).re) 0)
    (hd : HasSum (fun i => 2 * (⟪(r i : ℂ) • (U i - (c : ℂ) • b i),A i⟫_ℂ).re) D) :
    ((∃ i, U i ≠ (c : ℂ) • b i) → 0 < -D) ∧
      -D = 2 * t * Z * ∑' i, ∑' j, bkmTerm b (fun i => r i ^ 2 / Z)
        (fun i => U i - (c : ℂ) • b i) (i,j) := by
  let Y := fun i => U i - (c : ℂ) • b i
  let W := fun i => A i + ((t*c*r i : ℝ) : ℂ) • b i
  let M := fun i j => t * logMean (r i) (r j) * ‖⟪b j,Y i⟫_ℂ‖^2
  have hrow (i) : HasSum (M i) (-(⟪Y i,W i⟫_ℂ).re) := by
    have h := thermalEigen_parseval b (Y i) (W i) (fun j => -t * logMean (r i) (r j))
      (thermalCenteredEntry b r U A t c ha i)
    exact h.neg.congr_fun fun j => by simp only [M,neg_mul,neg_neg]
  have hM (i j) : 0 ≤ M i j :=
    mul_nonneg (mul_pos ht (logMean_pos_le (hr i) (hr j)).1).le (sq_nonneg _)
  have htotal : HasSum (fun i => 2 * r i * (-(⟪Y i,W i⟫_ℂ).re)) (-D) := by
    have h := (hd.add (hc.mul_left (2*t*c))).neg
    rw [mul_zero,add_zero] at h
    refine h.congr_fun fun i => ?_
    change _ = -(2 * (⟪(r i : ℂ) • Y i,A i⟫_ℂ).re +
      2*t*c * (r i ^ 2 * (⟪b i,Y i⟫_ℂ).re))
    unfold W
    rw [inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      show (⟪Y i,b i⟫_ℂ).re = (⟪b i,Y i⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _]
    ring
  constructor
  case right =>
    exact thermalSymmetrize b r Y t Z (-D) ht hr hz hsym (fun i => (hrow i).summable)
      (htotal.congr_fun fun i => congrArg (2 * r i * ·) (hrow i).tsum_eq)
  intro hu
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ : ∃ j, ⟪b j,Y i⟫_ℂ ≠ 0 := by
    by_contra! he
    apply sub_ne_zero.mpr hi
    apply b.repr.injective
    rw [map_zero]
    exact Subtype.ext (funext fun j => (b.repr_apply_apply _ _).trans (he j))
  rw [← htotal.tsum_eq]
  refine htotal.summable.tsum_pos (fun k => mul_nonneg
    (mul_pos (by norm_num) (hr k)).le ((hrow k).nonneg (hM k))) i ?_
  refine mul_pos (mul_pos (by norm_num) (hr i)) ?_
  rw [← (hrow i).tsum_eq]
  exact (hrow i).summable.tsum_pos (hM i) j (mul_pos
    (mul_pos ht (logMean_pos_le (hr i) (hr j)).1) (pow_pos (norm_pos_iff.mpr hj) 2))

end HalfResponse
section GibbsCovariance
open TauCeti

variable {P X V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

private theorem thermalColumnDerivative (J U : V →L[ℂ] X)
    (b : HilbertBasis ι ℂ X) (B : P → ThermalHS X V) (Z S : P → ℝ) (v f : P)
    (hB : DifferentiableAt ℝ B v) (hZ : DifferentiableAt ℝ Z v) (hS : DifferentiableAt ℝ S v)
    (hs : S v = 0)
    (hsym : ∀ x y, ⟪J x,U y⟫_ℂ = ⟪U x,J y⟫_ℂ)
    (he : ∀ z, ∃ (κ : Type) (d : HilbertBasis κ ℂ X),
      HasSum (fun i => (⟪J ((B z).toContinuousLinearMap (d i)),
        U ((B z).toContinuousLinearMap (d i))⟫_ℂ).re) (Z z * S z)) :
    let A := fderiv ℝ B v f
    HasSum (fun i => 2 * (⟪U ((B v).toContinuousLinearMap (b i)),
      J (A.toContinuousLinearMap (b i))⟫_ℂ).re) (Z v * fderiv ℝ S v f) := by
  intro A
  obtain ⟨⟨Q,hQ⟩,htr⟩ := thermalForm_inner (X := X) J U
  let T := thermalTraceMap b Q
  have h (z) : Z z * S z = T (B z) (B z) := by
    obtain ⟨κ,d,hd⟩ := he z
    obtain ⟨r,hr⟩ := htr (B z)
    refine (hd.unique (hr d)).trans ?_
    exact ((hr b).congr_fun (fun i => (hQ _).symm)).unique
      (thermalTrace_bound b Q (B z) (B z)).1.hasSum
  have hder := (T.hasFDerivAt.comp v hB.hasFDerivAt).clm_apply hB.hasFDerivAt
  have hd := DFunLike.congr_fun ((hZ.hasFDerivAt.mul hS.hasFDerivAt).unique
    (hder.congr_of_eventuallyEq (Eventually.of_forall h))) f
  change Z v * fderiv ℝ S v f + S v * fderiv ℝ Z v f =
    T (B v) A + T A (B v) at hd
  rw [hs,zero_mul,add_zero] at hd
  rw [hd]
  refine (((thermalTrace_bound b Q (B v) A).1.hasSum).add
    (thermalTrace_bound b Q A (B v)).1.hasSum).congr_fun ?_
  intro i
  let x := (B v).toContinuousLinearMap (b i)
  let y := A.toContinuousLinearMap (b i)
  have hh := hQ (x+y)
  simp only [map_add,add_apply,inner_add_left,inner_add_right,Complex.add_re] at hh
  rw [← hQ x, ← hQ y, hsym x y, show (⟪J y,U x⟫_ℂ).re = (⟪U x,J y⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _] at hh
  dsimp only at hh
  change 2 * (⟪U x,J y⟫_ℂ).re = Q x y + Q y x
  linarith only [hh]

end GibbsCovariance


section ResponseBridge

variable {P X V ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

private theorem thermalResponseBridge
    (J U : V →L[ℂ] X) (b : HilbertBasis ι ℂ X) (ψ : ι → V) (r : ι → ℝ)
    (B : P → ThermalHS X V) (Z S : P → ℝ) (v f : P) (t c : ℝ)
    (hB : DifferentiableAt ℝ B v) (hZ : DifferentiableAt ℝ Z v) (hS : DifferentiableAt ℝ S v)
    (hs : S v = 0) (hz : 0 < Z v) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (hψ : ∀ i, J (ψ i) = b i)
    (hb : ∀ i, (B v).toContinuousLinearMap (b i) = (r i : ℂ) • ψ i)
    (hsym : ∀ x y, ⟪J x,(U - (c : ℂ) • J) y⟫_ℂ = ⟪(U - (c : ℂ) • J) x,J y⟫_ℂ)
    (he : ∀ z, ∃ (κ : Type) (d : HilbertBasis κ ℂ X),
      HasSum (fun i => (⟪J ((B z).toContinuousLinearMap (d i)),
        (U - (c : ℂ) • J) ((B z).toContinuousLinearMap (d i))⟫_ℂ).re) (Z z * S z))
    (ha : ∀ i j, ⟪b j,J ((fderiv ℝ B v f).toContinuousLinearMap (b i))⟫_ℂ =
      ((-t * logMean (r i) (r j) : ℝ) : ℂ) * ⟪b j,U (ψ i)⟫_ℂ)
    (hc : HasSum (fun i => (r i)^2 * (⟪b i,U (ψ i) - (c : ℂ) • b i⟫_ℂ).re) 0) :
    ((∃ i, U (ψ i) ≠ (c : ℂ) • b i) → 0 < -fderiv ℝ S v f) ∧
    -fderiv ℝ S v f = 2 * t * ∑' i, ∑' j, bkmTerm b (fun i => r i ^ 2 / Z v)
      (fun i => U (ψ i) - (c : ℂ) • b i) (i,j) := by
  let A := fun i => J ((fderiv ℝ B v f).toContinuousLinearMap (b i))
  have h := thermalColumnDerivative J (U - (c : ℂ) • J) b B Z S v f hB hZ hS hs hsym he
  have hself (i j) : ‖⟪b i,U (ψ j) - (c : ℂ) • b j⟫_ℂ‖ =
      ‖⟪b j,U (ψ i) - (c : ℂ) • b i⟫_ℂ‖ := by
    have h' := hsym (ψ i) (ψ j)
    simp only [sub_apply,smul_apply,hψ] at h'
    rw [h',norm_inner_symm]
  have h' := thermalResponse_pos b r (fun i => U (ψ i)) A t c (D := Z v * fderiv ℝ S v f)
    ht hr ha hz hself hc (h.congr_fun fun i => by
      rw [hb,map_smul,sub_apply,smul_apply,hψ])
  rw [← mul_neg] at h'
  refine ⟨fun hu => pos_of_mul_pos_right (h'.1 hu) hz.le, ?_⟩
  apply mul_left_cancel₀ hz.ne'
  rw [h'.2]
  ring

omit [CompleteSpace X] [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem thermalScaledColumn (J U : V →L[ℂ] X) (u : V) (x : X) (h : J u = x)
    (a c : ℝ) :
    (⟪J ((a:ℂ) • u), (U - (c:ℂ) • J) ((a:ℂ) • u)⟫_ℂ).re =
      a^2 * (⟪x,U u - (c : ℂ) • x⟫_ℂ).re := by
  rw [map_smul,map_smul,sub_apply,smul_apply,h,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,sq,mul_assoc]

end ResponseBridge
section ThermalResponse

open TauCeti

private theorem thermalHS_fderiv {P X V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (B : P → ThermalHS X V) (S : P → X →L[ℂ] V) (v f : P)
    (hb : DifferentiableAt ℝ B v) (he : ∀ z, (B z).toContinuousLinearMap = S z) :
    (fderiv ℝ B v f).toContinuousLinearMap = fderiv ℝ S v f := by
  let L := (OperatorGauge.Carrier.toContinuousLinearMapL
    ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge X V)).restrictScalars ℝ
  have hL (a : ThermalHS X V) : L a = a.toContinuousLinearMap :=
    OperatorGauge.Carrier.toContinuousLinearMapL_apply a
  have hd := (L.hasFDerivAt.comp v hb.hasFDerivAt).congr_of_eventuallyEq
    (show S =ᶠ[𝓝 v] L ∘ B from Eventually.of_forall fun z => (he z).symm.trans (hL _).symm)
  rw [hd.fderiv]
  exact (hL _).symm

private theorem thermalInner_symmetric {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x y u v : X) (c : ℝ) (hx : u = (c : ℂ) • x) (hy : v = (c : ℂ) • y) :
    ⟪x,v⟫_ℂ = ⟪u,y⟫_ℂ := by
  rw [hx,hy,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

private theorem thermalL2_symmetric {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (x y u v : Lp X 2 μ) (c : Ω → ℝ)
    (hx : ⇑u =ᵐ[μ] fun z => (c z : ℂ) • x z) (hy : ⇑v =ᵐ[μ] fun z => (c z : ℂ) • y z) :
    ⟪x,v⟫_ℂ = ⟪u,y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,hy] with z hz hw
  exact thermalInner_symmetric (x z) (y z) (u z) (v z) (c z) hz hw

private theorem thermalShiftSymm {X V : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (J U : V →L[ℂ] X) (c : ℝ)
    (h : ∀ x y, ⟪J x,U y⟫_ℂ = ⟪U x,J y⟫_ℂ) :
    ∀ x y, ⟪J x,(U - (c : ℂ) • J) y⟫_ℂ = ⟪(U - (c : ℂ) • J) x,J y⟫_ℂ := by
  intro x y
  rw [sub_apply,sub_apply,smul_apply,smul_apply,inner_sub_right,inner_sub_left,
    h,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

private theorem thermalSubL2_symmetric {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (W : ClosedSubmodule ℂ (Lp X 2 μ)) (x y u v : W) (c : Ω → ℝ)
    (hx : ⇑u.val =ᵐ[μ] fun z => (c z : ℂ) • x.val z)
    (hy : ⇑v.val =ᵐ[μ] fun z => (c z : ℂ) • y.val z) :
    ⟪x,v⟫_ℂ = ⟪u,y⟫_ℂ :=
  thermalL2_symmetric x.val y.val u.val v.val c hx hy

private theorem thermalPotential_symmetric (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (f : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)) (c : ℝ) :
    let J := H2AsTorus.toL2As (N := m) (q := q)
    let U := thermalPotential m q hp2 hp3 f - (c : ℂ) • J
    ∀ x y, ⟪J x,U y⟫_ℂ = ⟪U x,J y⟫_ℂ := by
  intro J U
  let T := thermalPotential m q hp2 hp3 f
  refine thermalShiftSymm J T c ?_
  intro x y
  exact thermalSubL2_symmetric (antisymmetricL2TorusSubspace ℂ m q) (J x) (J y) (T x) (T y)
    (fun X => ∑ i, f.val (X i)) (thermalPotential_ae m q hp2 hp3 f x)
    (thermalPotential_ae m q hp2 hp3 f y)

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

private theorem thermalHalf_eq :
    (thermalHalfSemigroupHS n q hp2.le hp3 w lam hlam β hβ v).toContinuousLinearMap =
      thermalSemigroup (n+1) q hp2.le hp3 w lam hlam (β/2) (half_pos hβ) v := by
  let s := periodicSpectralDecomp (n+1) q hp2.le hp3 v w lam hlam
  apply s.basis.ext_continuousLinearMap
  intro i
  exact (thermalHalfSemigroupHS_eigen n q hp2.le hp3 w lam hlam β hβ v i).trans
    (thermalSemigroup_eigen (n+1) q hp2.le hp3 w lam hlam (β/2) (half_pos hβ) v i).symm

private theorem thermalCenteredExpectation
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) (c : ℝ) :
    let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v
    let s := Γ.spec
    let U := thermalPotential (n+1) q hp2.le hp3 f
    HasSum (fun i => Real.exp (-(β/2) * s.eigval i)^2 *
      (⟪s.basis i,U (s.eigvec i) - (c : ℂ) • s.basis i⟫_ℂ).re)
      (Γ.partition * ((∫ x, f.val x * Γ.density x ∂lebesgueTorus3) - c)) := by
  intro Γ s U
  obtain ⟨L,hL,he⟩ := thermalExpectation n q hq hp2.le hp3 w lam hlam β hβ v
  have hZ : HasSum (fun i => Real.exp (-β * s.eigval i)) Γ.partition := by
    rw [Γ.partition_eq]
    exact (summable_exp_neg_mul_eigval (n+1) q hp2.le hp3 v w lam hlam hβ).hasSum
  rw [mul_sub,← hL f]
  refine ((he f).sub (hZ.mul_right c)).congr_fun ?_
  intro i
  rw [← thermalEnergy_expect (s.basis i) (U (s.eigvec i)) _ c
    (s.basis.orthonormal.norm_eq_one i) rfl,mul_sub,sq,← Real.exp_add,
    show -(β/2)*s.eigval i + -(β/2)*s.eigval i = -β*s.eigval i by ring]

end ThermalResponse

section StrictResponse

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

private theorem thermalMeanDifference
    (f z : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) :
    let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ
    let D := centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ
    let L := thermalDensityPairing hp2 hp3 f
    L (D z - D v) = (∫ x, f.val x * (Γ z).density x ∂lebesgueTorus3) -
      (∫ x, f.val x * (Γ v).density x ∂lebesgueTorus3) := by
  intro Γ D L
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let C := canonicalGibbsDensityW2p n q hq hp2 hp3 w lam hlam β hβ
  let M := thermalLpPairing hp2.le hp3 f
  have he (y) : M (C y).toLp = ∫ x, f.val x * (Γ y).density x ∂lebesgueTorus3 := by
    rw [thermalLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [canonicalGibbsDensityW2p_ae_eq n q hq hp2 hp3 w lam hlam β hβ y] with x hx
    exact congrArg (f.val x * ·) hx
  rw [← he,← he,← map_sub]
  change M ((D z).toLp - (D v).toLp) = M _
  let a := Lp.const p lebesgueTorus3 (((n+1 : ℕ) : ℝ)/torusVol)
  change M _ = M (((D z).toLp + a) - ((D v).toLp + a))
  rw [add_sub_add_right_eq_sub]

private theorem thermalResponse_trace
    (f z : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) :
    let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ
    let J := H2AsTorus.toL2As (N := n+1) (q := q)
    let c := ∫ x, f.val x * (Γ v).density x ∂lebesgueTorus3
    let U := thermalPotential (n+1) q hp2.le hp3 f - (c : ℂ) • J
    let D := centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ
    let B := thermalHalfSemigroupHS n q hp2.le hp3 w lam hlam β hβ
    let Z := canonicalGibbsPartition n q hq hp2.le hp3 w lam hlam β hβ
    let L := thermalDensityPairing hp2 hp3 f
    ∃ (κ : Type) (d : HilbertBasis κ ℂ (L2AsTorus (n+1) q)),
      HasSum (fun i => (⟪J ((B z).toContinuousLinearMap (d i)),
        U ((B z).toContinuousLinearMap (d i))⟫_ℂ).re) (Z z * L (D z - D v)) := by
  intro Γ J c U D B Z L
  let s := (Γ z).spec
  refine ⟨s.index,s.basis,?_⟩
  rw [thermalMeanDifference n q hq hp2 hp3 w lam hlam β hβ v f z]
  refine (thermalCenteredExpectation n q hq hp2 hp3 w lam hlam β hβ z f c).congr_fun ?_
  intro i
  have h : (B z).toContinuousLinearMap (s.basis i) =
      (Real.exp (-(β/2)*s.eigval i) : ℂ) • s.eigvec i :=
    thermalHalfSemigroupHS_eigen n q hp2.le hp3 w lam hlam β hβ z i
  rw [h]
  exact thermalScaledColumn J (thermalPotential (n+1) q hp2.le hp3 f)
    (s.eigvec i) (s.basis i) (s.basis_eq i).symm _ c

end StrictResponse

section GibbsInjectivity

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

def thermalBKM (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) : ℝ :=
  let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v
  let c := ∫ x, f.val x * Γ.density x ∂lebesgueTorus3
  let U := thermalPotential (n+1) q hp2.le hp3 f
  let Y := fun i => U (Γ.spec.eigvec i) - (c : ℂ) • Γ.spec.basis i
  ∑' i, ∑' j, bkmTerm Γ.spec.basis Γ.weight Y (i,j)

private theorem thermalPairing_response
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) :
    let y := thermalDensityPairing hp2 hp3 f
      (-(fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v f))
    (f ≠ 0 → 0 < y) ∧ y = β * thermalBKM n q hq hp2 hp3 w lam hlam β hβ v f := by
  intro y
  let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v
  let s := periodicSpectralDecomp (n+1) q hp2.le hp3 v w lam hlam
  let J := H2AsTorus.toL2As (N := n+1) (q := q)
  let c := ∫ x, f.val x * Γ.density x ∂lebesgueTorus3
  let U := thermalPotential (n+1) q hp2.le hp3 f
  let D := centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ
  let B := thermalHalfSemigroupHS n q hp2.le hp3 w lam hlam β hβ
  let Z := canonicalGibbsPartition n q hq hp2.le hp3 w lam hlam β hβ
  let L := thermalDensityPairing hp2 hp3 f
  let S := fun z => L (D z - D v)
  let r := fun i => Real.exp (-(β/2) * s.eigval i)
  have hb := (thermalHalfSemigroupHS_analytic n q hp2.le hp3 w lam hlam β hβ v
    (Set.mem_univ _)).differentiableAt
  have hd := (centeredGibbsDensityMap_analytic n q hq hp2 hp3 w lam hlam β hβ v
    (Set.mem_univ _)).differentiableAt
  have hs : HasFDerivAt S (L.comp (fderiv ℝ D v)) v :=
    L.hasFDerivAt.comp v (hd.hasFDerivAt.sub_const (D v))
  have hu (hf : f ≠ 0) : ∃ i, U (s.eigvec i) ≠ (c : ℂ) • s.basis i := by
    by_contra! h
    exact hf (thermalPotential_eq_scalar_imp_zero n q hp2 hp3 w lam hlam v f c h hq)
  have hc : HasSum (fun i => r i ^ 2 * (⟪s.basis i,U (s.eigvec i) - (c : ℂ) • s.basis i⟫_ℂ).re) 0 := by
    have h := thermalCenteredExpectation n q hq hp2 hp3 w lam hlam β hβ v f c
    change HasSum _ (Γ.partition * (c-c)) at h
    rw [sub_self,mul_zero] at h
    exact h
  have ha := thermalHS_fderiv B
    (thermalSemigroup (n+1) q hp2.le hp3 w lam hlam (β/2) (half_pos hβ)) v f hb
    (thermalHalf_eq n q hp2 hp3 w lam hlam β hβ)
  have hresponse (i j) : ⟪s.basis j,J ((fderiv ℝ B v f).toContinuousLinearMap (s.basis i))⟫_ℂ =
      ((-(β/2) * logMean (r i) (r j) : ℝ) : ℂ) * ⟪s.basis j,U (s.eigvec i)⟫_ℂ := by
    rw [ha]
    exact thermalSemigroup_response (n+1) q hp2.le hp3 w lam hlam (β/2) (half_pos hβ) v f i j
  have h := thermalResponseBridge J U s.basis s.eigvec r B Z S v f (β/2) c hb
    (canonicalGibbsPartition_analytic n q hq hp2.le hp3 w lam hlam β hβ v
      (Set.mem_univ _)).differentiableAt hs.differentiableAt
    (show L (D v - D v) = 0 by rw [sub_self,map_zero]) Γ.partition_pos (half_pos hβ)
    (fun _ => Real.exp_pos _) (fun i => (s.basis_eq i).symm)
    (thermalHalfSemigroupHS_eigen n q hp2.le hp3 w lam hlam β hβ v)
    (thermalPotential_symmetric (n+1) q hp2.le hp3 f c)
    (thermalResponse_trace n q hq hp2 hp3 w lam hlam β hβ v f) hresponse hc
  rw [hs.fderiv] at h
  have hy : y = -L (fderiv ℝ D v f) := map_neg L _
  rw [hy]
  refine ⟨fun hf => h.1 (hu hf), h.2.trans ?_⟩
  have hr : (fun i => r i ^ 2 / Z v) = Γ.weight := by
    funext i
    have he : r i ^ 2 = Real.exp (-β * s.eigval i) := by
      unfold r; rw [sq,← Real.exp_add]; congr 1; ring
    exact (congrArg (· / Z v) he).trans (Γ.weight_eq i).symm
  rw [hr,show 2 * (β/2) = β by ring]
  rfl

private theorem thermalPairing_strict
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) (hf : f ≠ 0) :
    0 < thermalDensityPairing hp2 hp3 f
      (-(fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v f)) :=
  (thermalPairing_response n q hq hp2 hp3 w lam hlam β hβ v f).1 hf

theorem thermal_bkm_identity
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) :
    (∫ x, f.val x * (-(fderiv ℝ
      (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v f).val.toLp :
        Torus3 → ℝ) x ∂lebesgueTorus3) = β * thermalBKM n q hq hp2 hp3 w lam hlam β hβ v f := by
  have h := (thermalPairing_response n q hq hp2 hp3 w lam hlam β hβ v f).2
  rw [thermalDensityPairing_apply] at h
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let u := fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v f
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [Lp.coeFn_neg u.val.toLp] with x hx
  exact congrArg (f.val x * ·) hx.symm

theorem thermal_bkm_pairing_pos
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) (hf : f ≠ 0) :
    0 < ∫ x, f.val x * (-(fderiv ℝ
      (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v f).val.toLp :
        Torus3 → ℝ) x ∂lebesgueTorus3 := by
  have h := thermalPairing_strict n q hq hp2 hp3 w lam hlam β hβ v f hf
  rw [thermalDensityPairing_apply] at h
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let u := fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v f
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_neg u.val.toLp] with x hx
  exact congrArg (f.val x * ·) hx

theorem thermal_derivative_injective :
    Function.Injective (fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v) := by
  intro x y h
  by_contra hx
  have hp := thermalPairing_strict n q hq hp2 hp3 w lam hlam β hβ v (x-y) (sub_ne_zero.mpr hx)
  rw [map_sub,h,sub_self,neg_zero,map_zero] at hp
  exact lt_irrefl _ hp

theorem centeredGibbsDensityMap_injective :
    Function.Injective (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) :=
  centeredGibbsDensityMap_injective_of_pairing_pos n q hq hp2 hp3 w lam hlam β hβ
    (thermalPairing_strict n q hq hp2 hp3 w lam hlam β hβ)

theorem canonicalGibbsDensityMap_injective :
    Function.Injective (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) :=
  canonicalGibbsDensityMap_injective_of_centered n q hq hp2 hp3 w lam hlam β hβ
    (centeredGibbsDensityMap_injective n q hq hp2 hp3 w lam hlam β hβ)

end GibbsInjectivity


section ThermalFredholm

theorem thermalUnitIntegral (p : ℝ≥0∞) [Fact (1 ≤ p)] (ht : p ≠ ∞) :
    integralTorus3CLM p ht (Lp.const p lebesgueTorus3 torusVol⁻¹) = 1 := by
  rw [integralTorus3CLM_apply, integral_congr_ae (Lp.coeFn_const p lebesgueTorus3 torusVol⁻¹)]
  simp only [Function.const_apply,integral_const,smul_eq_mul]
  rw [show lebesgueTorus3.real Set.univ = torusVol from lebesgueTorus3CZ_real_univ,
    mul_inv_cancel₀ torusVol_pos.ne']

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

def thermalExtendedDerivative [Fact (1 ≤ p)] :=
  thermalExtension (integralTorus3CLM p (ne_top_of_lt hp3))
    (Lp.const p lebesgueTorus3 torusVol⁻¹) (thermalUnitIntegral p (ne_top_of_lt hp3))
    (negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3))
    (fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v)

def thermalPrincipalPart [Fact (1 ≤ p)] :=
  thermalMultiplier p (2 • (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).contRep hp2)


theorem thermalExtendedDerivative_one [Fact (1 ≤ p)] :
    thermalExtendedDerivative n q hq hp2 hp3 w lam hlam β hβ v
      (Lp.const p lebesgueTorus3 (1 : ℝ)) = 0 := by
  let I := integralTorus3CLM p (ne_top_of_lt hp3)
  let e := Lp.const p lebesgueTorus3 torusVol⁻¹
  let L := negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3)
  let D := centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ
  have he : Lp.const p lebesgueTorus3 (1 : ℝ) = torusVol • e := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const p lebesgueTorus3 (1 : ℝ), Lp.coeFn_smul torusVol e,
      Lp.coeFn_const p lebesgueTorus3 torusVol⁻¹] with x hx hy hz
    exact hx.trans ((mul_inv_cancel₀ torusVol_pos.ne').symm.trans
      ((congrArg (torusVol * ·) hz.symm).trans hy.symm))
  rw [he,map_smul]
  exact (congrArg (torusVol • ·)
    (thermalExtension_constant I e (thermalUnitIntegral p (ne_top_of_lt hp3)) L (fderiv ℝ D v))).trans
      (smul_zero _)

theorem thermalPrincipalPart_bijective [Fact (1 ≤ p)] :
    Function.Bijective (thermalPrincipalPart n q hq hp2 hp3 w lam hlam β hβ v) := by
  apply thermalMultiplier_bijective
  intro x
  let r := (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).contRep hp2
  have hr : 0 < r x := (canonicalGibbsDensity_pos n q hq hp2 hp3 w lam hlam β hβ v).trans_le
    (csInf_le (isCompact_range r.continuous).bddBelow ⟨x,rfl⟩)
  change (2:ℕ) • r x ≠ 0
  rw [two_smul]
  exact (add_pos hr hr).ne'

theorem thermal_derivative_isEquiv_of_compact
    (hi : Function.Injective (fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v))
    (hk : letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
          IsCompactOperator (thermalExtendedDerivative n q hq hp2 hp3 w lam hlam β hβ v -
            thermalPrincipalPart n q hq hp2 hp3 w lam hlam β hβ v)) :
    ∃ e : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3) ≃L[ℝ]
      PeriodicW2p0 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3),
      fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v = e.toContinuousLinearMap := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let T := fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v
  have hb := thermalFredholm_restriction (integralTorus3CLM p (ne_top_of_lt hp3))
    (Lp.const p lebesgueTorus3 torusVol⁻¹) (thermalUnitIntegral p (ne_top_of_lt hp3))
    (negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3))
    T _ (thermalPrincipalPart_bijective n q hq hp2 hp3 w lam hlam β hβ v) hk hi
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2),rfl⟩

end ThermalFredholm


section ColumnTruncation

open TauCeti
open scoped lp

variable {X V Y ι : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Truncation by the input modes converges in the finite-energy Hilbert–Schmidt norm. -/
theorem thermalHS_truncation [DecidableEq ι] (b : HilbertBasis ι ℂ X) (B : ThermalHS X V) :
    ∃ A : ι → ThermalHS X V, HasSum A B ∧
      ∀ i j, (A i).toContinuousLinearMap (b j) =
        if j = i then B.toContinuousLinearMap (b i) else 0 := by
  classical
  let g := (OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge X V
  have hmem (f : ℓ²(ι,V)) : b.columnOperator f ∈ g.finiteSubmodule :=
    (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).mpr (by simp)
  let L : ℓ²(ι,V) →ₗ[ℂ] ThermalHS X V :=
    { toFun := fun f => ⟨b.columnOperator f,hmem f⟩
      map_add' := fun f h => OperatorGauge.Carrier.toContinuousLinearMap_injective
        (map_add b.columnOperator f h)
      map_smul' := fun c f => OperatorGauge.Carrier.toContinuousLinearMap_injective
        (map_smul b.columnOperator c f) }
  let T := L.mkContinuous 1 fun f => by
    rw [one_mul, OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.toReal_gauge_hilbertSchmidt]
    exact (b.hilbertSchmidtNorm_columnOperator f).le
  obtain ⟨f,hf,_⟩ := b.existsUnique_columnOperator_eq (thermalHS_energy B b)
  have he : T f = B := OperatorGauge.Carrier.toContinuousLinearMap_injective hf
  refine ⟨fun i => T (lp.single 2 i (f i)), he ▸ ?_, ?_⟩
  · exact (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f).mapL T
  · intro i j
    change b.columnOperator (lp.single 2 i (f i)) (b j) = _
    rw [HilbertBasis.columnOperator_apply_self,lp.single_apply, b.columnOperator_eq_iff.mp hf i]
    by_cases h : j = i
    · subst j; simp
    · simp [h]

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

theorem thermalTrace_compact (b : HilbertBasis ι ℂ X) (B : ThermalHS X V)
    (Q : ThermalHS X V →L[ℝ] ThermalHS X V →L[ℝ] Y)
    (q : V →L[ℝ] V →L[ℝ] Y)
    (h : ∀ A : ThermalHS X V, HasSum (fun i => q (A.toContinuousLinearMap (b i)) (A.toContinuousLinearMap (b i))) (Q A A))
    (hk : ∀ u, IsCompactOperator (q u + q.flip u)) :
    IsCompactOperator (Q B + Q.flip B) := by
  classical
  obtain ⟨A,hA,ha⟩ := thermalHS_truncation b B
  let T := Q + Q.flip
  have hi (i) : IsCompactOperator (T (A i)) := by
    let U := B.toContinuousLinearMap (b i)
    let J := ((ContinuousLinearMap.apply ℂ V (b i)).comp
      (OperatorGauge.Carrier.toContinuousLinearMapL
        ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge X V))).restrictScalars ℝ
    have he : T (A i) = (q U + q.flip U).comp J := by
      apply ContinuousLinearMap.ext
      intro C
      have hs := ((h (A i + C)).sub (h (A i))).sub (h C)
      have heq (j) : (A i + C).toContinuousLinearMap (b j) =
          (A i).toContinuousLinearMap (b j) + C.toContinuousLinearMap (b j) := rfl
      have cancel (a b c d : Y) : a + b + (c + d) - a - d = c + b := by abel
      simp only [heq,map_add,add_apply,cancel] at hs
      have hj : J C = C.toContinuousLinearMap (b i) :=
        DFunLike.congr_fun (OperatorGauge.Carrier.toContinuousLinearMapL_apply C) (b i)
      simp only [T,add_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply,hj,U]
      have hsum := hs.tsum_eq.symm
      simp only [ha] at hsum
      rw [tsum_eq_single i] at hsum
      · simp only [ite_true] at hsum
        exact hsum
      · intro j hj'
        simp [hj']
    rw [he]
    exact (hk U).comp_clm J
  refine isCompactOperator_of_tendsto (hA.mapL T) (Eventually.of_forall fun s => ?_)
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hi i).add ih

end ColumnTruncation


section CompactExtension

variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem thermalExtension_compact (I : X →L[ℝ] ℝ) (e : X) (he : I e = 1)
    (L : W ≃L[ℝ] I.ker) (T : I.ker →L[ℝ] W) (M : X →L[ℝ] X)
    (R : I.ker →L[ℝ] X) (hR : IsCompactOperator R)
    (h : ∀ x : I.ker, (L (-(T x))).val = M x.val + R x) :
    IsCompactOperator (thermalExtension I e he L T - M) := by
  let P := thermalZeroMean I e he
  have hr : thermalExtension I e he L T - M = R.comp P - I.smulRight (M e) := by
    apply ContinuousLinearMap.ext
    intro x
    change (L (-(T (P x)))).val - M x = R (P x) - I x • M e
    rw [h]
    change M (x - I x • e) + R (P x) - M x = _
    rw [map_sub,map_smul]
    abel
  rw [hr]
  have hc : IsCompactOperator (I.smulRight (M e)) :=
    (isCompactOperator_of_locallyCompactSpace_dom I).clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (M e))
  exact (hR.comp_clm P).sub hc

private theorem thermalMixed_compact {P H Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q R : H →L[ℝ] H →L[ℝ] Y) (B C : H) (A G : P →L[ℝ] H)
    (hQ : ∀ u, IsCompactOperator (Q u + Q.flip u))
    (hR : ∀ u, IsCompactOperator (R u + R.flip u)) :
    ∃ T : P →L[ℝ] Y, IsCompactOperator T ∧ ∀ f,
      T f = thermalBilinearSource Q R (A f) (G f) B C +
        thermalBilinearSource Q R B C (A f) (G f) := by
  let D := fun u => R u + R.flip u - (Q u + Q.flip u)
  have hd (u) : IsCompactOperator (D u) := (hR u).sub (hQ u)
  refine ⟨(Q B + Q.flip B).comp A + (1/2:ℝ) • ((D C).comp A + (D B).comp G),
    ((hQ B).comp_clm A).add ((((hd C).comp_clm A).add ((hd B).comp_clm G)).smul _), ?_⟩
  intro f
  simp only [D,thermalBilinearSource,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,add_apply,sub_apply,smul_apply]
  module

end CompactExtension

section ThermalRemainder

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

theorem thermalRemainder_compact_of_terms [Fact (1 ≤ p)]
    (hPair : ∃ P : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3) →L[ℝ]
      Lp ℝ p lebesgueTorus3, IsCompactOperator P ∧ ∀ f, ⇑(P f) =ᵐ[lebesgueTorus3]
        thermalPairVariation n q hq hp2.le hp3 w lam hlam β hβ v f)
    (hQ : ∀ t A, let Q := thermalSourceKernel n q hp2.le hp3 w lam hlam t v
        IsCompactOperator (Q A + Q.flip A)) :
    IsCompactOperator (thermalExtendedDerivative n q hq hp2 hp3 w lam hlam β hβ v -
      thermalPrincipalPart n q hq hp2 hp3 w lam hlam β hβ v) := by
  let I := integralTorus3CLM p (ne_top_of_lt hp3)
  let L := negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3)
  let D := centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ
  let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v
  let Z := canonicalGibbsPartition n q hq hp2.le hp3 w lam hlam β hβ
  let B := thermalHalfSemigroupHS n q hp2.le hp3 w lam hlam β hβ
  let C := thermalHalfHamiltonianHS n q hp2.le hp3 w lam hlam β hβ
  let Q := fun t => thermalSourceKernel n q hp2.le hp3 w lam hlam t v
  let U := fderiv ℝ (fun z => Real.log (Z z)) v
  let V := U.smulRight Γ.densitySource.val
  let M := thermalPrincipalPart n q hq hp2 hp3 w lam hlam β hβ v
  let r := (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).contRep hp2
  have hr : ⇑r =ᵐ[lebesgueTorus3] Γ.density :=
    ((canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).contRep_ae_eq hp2).trans
      (canonicalGibbsDensityW2p_ae_eq n q hq hp2 hp3 w lam hlam β hβ v)
  obtain ⟨P,hP,hp⟩ := hPair
  obtain ⟨T,hT,ht⟩ := thermalMixed_compact (Q 0) (Q 1) (B v) (C v)
    (fderiv ℝ B v) (fderiv ℝ C v) (hQ 0) (hQ 1)
  have hV : IsCompactOperator V :=
    (isCompactOperator_of_locallyCompactSpace_dom U).clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Γ.densitySource.val)
  let R := P + V - (Z v)⁻¹ • T
  have hR : IsCompactOperator R := (hP.add hV).sub (hT.smul _)
  refine thermalExtension_compact I _ (thermalUnitIntegral p (ne_top_of_lt hp3)) L
    (fderiv ℝ D v) M R hR ?_
  intro f
  apply Lp.ext
  have hv : ⇑(V f) =ᵐ[lebesgueTorus3] fun x => U f * Γ.densitySource.val x :=
    Lp.coeFn_smul (U f) Γ.densitySource.val
  have hM : ⇑(M f.val) =ᵐ[lebesgueTorus3] fun x => 2 * f.val x * Γ.density x := by
    filter_upwards [thermalMultiplier_ae (2 • r) f.val,hr] with x hx hy
    refine hx.trans ?_
    change (2 : ℕ) • r x * f.val x = _
    rw [two_smul,hy]; ring
  have hR' : ⇑(M f.val + R f) =ᵐ[lebesgueTorus3] fun x =>
      2 * f.val x * Γ.density x +
        (thermalPairVariation n q hq hp2.le hp3 w lam hlam β hβ v f x +
          U f * Γ.densitySource.val x - (Z v)⁻¹ * T f x) := by
    filter_upwards [Lp.coeFn_add (M f.val) (R f),Lp.coeFn_sub (P f + V f) ((Z v)⁻¹ • T f),
      Lp.coeFn_add (P f) (V f), Lp.coeFn_smul (Z v)⁻¹ (T f), hM, hp f, hv] with x hx hs ha ht' hm hp' hv'
    refine hx.trans (congrArg₂ (· + ·) hm (hs.trans (congrArg₂ (· - ·)
      (ha.trans (congrArg₂ (· + ·) hp' hv')) ht')))
  refine EventuallyEq.trans ?_ hR'.symm
  filter_upwards [fderiv_negHalfLaplacian_centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam
    β hβ v f] with x hx
  refine hx.trans ?_
  rw [ht f]
  exact (show ∀ a b c d : ℝ, a+b+c-d = a+(b+c-d) from fun a b c d => by ring) _ _ _ _

end ThermalRemainder


/- In a polarized source the real potential can be moved to the fixed column.
The other column then needs only the compact H¹ to L⁴ slice embedding, for
both the wave and its gradients. Pairing with L² gives compactness in L^(4/3).
Interpolation first treats potentials of higher integrability. Continuity in
the potential and closedness of compact operators remove that restriction. -/
section LowExponent

local instance (priority := 5000) thermalH2ModReal (m q : ℕ) : Module ℝ (H2AsTorus m q) :=
  (thermalH2Real m q).toModule

private abbrev ThermalRealLinear (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := V →L[ℝ] Y

private abbrev ThermalRealBilinear (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := V →L[ℝ] V →L[ℝ] Y

local instance thermalFactLow : Fact (1 ≤ (4/3 : ℝ≥0∞)) := ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num⟩
local instance thermalFactFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance thermalHolderLow : ENNReal.HolderTriple 2 4 (4/3) := by
  apply ENNReal.HolderTriple.of_toReal
  norm_num [Real.holderTriple_iff]

private abbrev ThermalLow := Lp ℝ (4/3) lebesgueTorus3

private theorem thermalInnerCross {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : Lp H 2 lebesgueTorus3) :
    ∃ T : Lp H 4 lebesgueTorus3 →L[ℝ] ThermalLow, ∀ v : Lp H 4 lebesgueTorus3,
      ⇑(T v) =ᵐ[lebesgueTorus3] fun x => 2 * (⟪u x,v x⟫_ℂ).re := by
  let := InnerProductSpace.rclikeToReal ℂ H
  let B := (2 : ℝ) • (innerSL ℝ (E := H))
  refine ⟨B.holderL lebesgueTorus3 2 4 (4/3) u, fun v => ?_⟩
  exact B.coeFn_holder (r := 4/3) u v

private theorem thermalInnerCross_test {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : Lp H 2 lebesgueTorus3) (f : ThermalLow)
    (hf : ⇑f =ᵐ[lebesgueTorus3] fun x => 2 * (⟪u x,v x⟫_ℂ).re)
    (j : ThermalMode) :
    let M := modeMultiplication (H := H) lebesgueTorus3 (char3C j.2)
    thermalTest (4/3) j f = j.1 ⟪M u,v⟫_ℂ + j.1 ⟪M v,u⟫_ℂ := by
  intro M
  have hi (a b : Lp H 2 lebesgueTorus3) :
      Integrable (fun x => star (char3C j.2 x) * ⟪a x,b x⟫_ℂ) lebesgueTorus3 := by
    refine (L2.integrable_inner (M a) b).congr ?_
    filter_upwards [modeMultiplication_ae lebesgueTorus3 (char3C j.2) a] with x hx
    rw [hx,inner_smul_left]; rfl
  rw [thermalTest,ContinuousLinearMap.comp_apply,map_physicalFourierMoment,
    ← map_add,modeMul_inner_eq_integral,modeMul_inner_eq_integral,← integral_add (hi u v) (hi v u)]
  refine Eq.trans ?_ (j.1.integral_comp_comm ((hi u v).add (hi v u)))
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  change j.1 (star (char3C j.2 x)) * f x =
    j.1 (star (char3C j.2 x) * ⟪u x,v x⟫_ℂ + star (char3C j.2 x) * ⟪v x,u x⟫_ℂ)
  rw [hx,← mul_add,← inner_conj_symm (v x) (u x),Complex.add_conj,
    mul_comm (star _),← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

private theorem thermalCross_compact (n q : ℕ) (u : L2Torus3N (n+1) q)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (A : V →L[ℂ] H1Torus3N (n+1) q) :
    ∃ T : V →L[ℝ] ThermalLow, IsCompactOperator T ∧ ∀ z (j : ThermalMode),
      let v := H1Torus3N.toL2 (N := n+1) (q := q) (A z)
      let M := thermalModeMultiplier n q j.2
      thermalTest (4/3) j (T z) = j.1 ⟪M u,v⟫_ℂ + j.1 ⟪M v,u⟫_ℂ := by
  let J := H1Torus3N.toL2 (N := n+1) (q := q)
  let W := outerWave n q
  let R := (Lp.ofExponentLEL ℂ (SliceL2 n q) (ν := lebesgueTorus3)
    (by norm_num : (4:ℝ≥0∞) ≤ 6)).comp (firstParticleL6 n q)
  have hR : IsCompactOperator R :=
    compact_lower_six (W.toContinuousLinearMap.comp J)
      ((isCompactOperator_H1Torus3N_to_L2 (n+1) q).clm_comp W.toContinuousLinearMap)
      (firstParticleL6 n q) (firstParticleL6_ae (n := n) (q := q)) (by norm_num)
  obtain ⟨S,hS⟩ := thermalInnerCross (W u)
  refine ⟨S.comp ((R.comp A).restrictScalars ℝ), (hR.comp_clm A).clm_comp S, ?_⟩
  intro z j v M
  have ha : ⇑(R (A z)) =ᵐ[lebesgueTorus3] ⇑(W v) := by
    simp only [R,ContinuousLinearMap.comp_apply,Lp.coeFn_ofExponentLEL]
    exact firstParticleL6_ae (n := n) (q := q) (A z)
  have h := thermalInnerCross_test (W u) (W v) (S (R (A z))) (by
    filter_upwards [ha,hS (R (A z))] with x hx hy
    exact hy.trans (congrArg (fun a => 2 * (⟪W u x,a⟫_ℂ).re) hx)) j
  dsimp only [W] at h
  rw [modeMul_outerWave, modeMul_outerWave, LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map] at h
  exact h

private theorem thermalCompact_sum {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]
    (T : ι → X →L[ℝ] Y) (h : ∀ i, IsCompactOperator (T i)) :
    IsCompactOperator (∑ i, T i : X →L[ℝ] Y) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (h i).add ih

private theorem thermalPolarizedMoment {X V ι κ : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] [Fintype κ]
    (M : X →L[ℂ] X) (J D : V →L[ℂ] X) (d : ι → κ → V →L[ℂ] X)
    (L : ℂ →L[ℝ] ℝ) (N : ℝ) (x y : V)
    (hs : ∀ a b, ⟪M (J a),D b⟫_ℂ = ⟪M (D a),J b⟫_ℂ) :
    let f := fun u => N * (L ⟪M (J u),D u⟫_ℂ + L ⟪M (D u),J u⟫_ℂ -
      ∑ j, ∑ i, L ⟪M (d j i u),d j i u⟫_ℂ)
    f (x+y) - f x - f y =
      N * (2 * (L ⟪M (D x),J y⟫_ℂ + L ⟪M (J y),D x⟫_ℂ) -
        ∑ j, ∑ i, (L ⟪M (d j i x),d j i y⟫_ℂ + L ⟪M (d j i y),d j i x⟫_ℂ)) := by
  intro f
  simp only [f, map_add, inner_add_left,inner_add_right,hs,Finset.sum_add_distrib]
  ring

private theorem thermalMode_symmetric {Ω H : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] [CompactSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : Measure Ω) [IsFiniteMeasure μ]
    (χ : C(Ω,ℂ)) (u v a b : Lp H 2 μ) (c : Ω → ℝ)
    (ha : ⇑a =ᵐ[μ] fun z => (c z : ℂ) • u z)
    (hb : ⇑b =ᵐ[μ] fun z => (c z : ℂ) • v z) :
    ⟪modeMultiplication μ χ u,b⟫_ℂ = ⟪modeMultiplication μ χ a,v⟫_ℂ := by
  rw [modeMul_inner_eq_integral, modeMul_inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [ha,hb] with z hx hy
  rw [hx,hy,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

private theorem thermalSource_low (n q : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)) (E : ℝ)
    (x : H2AsTorus (n+1) q) :
    let g := thermalSourceLp n q hp2 hp3 w lam hlam E v
    ∃ T : ThermalRealLinear (H2AsTorus (n+1) q) ThermalLow, IsCompactOperator T ∧
      ∀ y, ∀ j, thermalTest (4/3) j (T y) = thermalTest p j (g (x+y) - g x - g y) := by
  intro g
  let J := H2AsTorus.toL2 (N := n+1) (q := q)
  let D := thermalEnergyTerm n q hp2 hp3 w lam hlam v E
  let d := thermalGradient n q
  let N : ℝ := (n+1 : ℕ)
  let A := (H2Torus3N.toH1 (N := n+1) (q := q)).comp
    (antisymmetricH2Subspace (n+1) q).toSubmodule.subtypeL
  obtain ⟨F,hF,hf⟩ := thermalCross_compact n q (D x) A
  choose G hG hg using fun k i => thermalCross_compact n q (d k i x)
    (H2AsTorus.d1 (N := n+1) (q := q) k i)
  refine ⟨N • ((2:ℝ) • F - ∑ k, ∑ i, G k i),
    ((hF.smul (2:ℝ)).sub (thermalCompact_sum _ (fun k => thermalCompact_sum (G k) (hG k)))).smul N, ?_⟩
  intro y j
  let M := thermalModeMultiplier n q j.2
  have hsym (a b) : ⟪M (J a),D b⟫_ℂ = ⟪M (D a),J b⟫_ℂ := by
    let _ := thermalBorel (n+1)
    exact thermalMode_symmetric (lebesgueTorus3N (n+1)) (manyCharacter (firstMode j.2))
      (J a) (J b) (D a) (D b) (fun X => E-configurationPotential v.val w.pot lam X)
      (thermalEnergyTerm_ae n q hp2 hp3 w lam hlam v E a)
      (thermalEnergyTerm_ae n q hp2 hp3 w lam hlam v E b)
  simp only [smul_apply,sub_apply,sum_apply,map_smul,map_sub,map_sum,
    smul_eq_mul,hf,hg,g,thermalTest_source]
  exact (thermalPolarizedMoment M J D d j.1 N x y hsym).symm

private theorem thermalTest_transfer {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 1 < p)
    (ht : p ≠ ∞) (hpr : p ≤ r) (f : Lp ℝ p lebesgueTorus3) (g : Lp ℝ r lebesgueTorus3)
    (h : ∀ j, thermalTest p j f = thermalTest r j g) :
    ⇑f =ᵐ[lebesgueTorus3] ⇑g := by
  have he : f = Lp.ofExponentLEL ℝ ℝ hpr g := by
    refine thermalTest_sep hp ht _ _ fun j => ?_
    rw [h]
    simp only [thermalTest,ContinuousLinearMap.comp_apply,map_physicalFourierMoment,
      Lp.coeFn_ofExponentLEL]
  rw [he,Lp.coeFn_ofExponentLEL]

private theorem thermalInterpolate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : 2 ≤ p) (hpr : p < r)
    (T : V →L[ℝ] Lp ℝ p lebesgueTorus3)
    (L : V →L[ℝ] ThermalLow) (hL : IsCompactOperator L)
    (R : V →L[ℝ] Lp ℝ r lebesgueTorus3)
    (hl : ∀ x j, thermalTest (4/3) j (L x) = thermalTest p j (T x))
    (hr : ∀ x j, thermalTest p j (T x) = thermalTest r j (R x)) : IsCompactOperator T := by
  have ha : (1:ℝ≥0∞) < 4/3 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp; norm_num
  have hb : (4:ℝ≥0∞)/3 < 2 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp; norm_num
  obtain ⟨θ,hθ,hh⟩ := TauCeti.exists_inv_eq_of_mem_Ioo (s₀ := 4/3) (s₁ := r)
    (s := p) (by positivity) ⟨hb.trans_le hp,hpr⟩
  exact hL.of_forall_ae_eq_of_interpolation R hθ.1.le hθ.2 hh
    (fun x => (thermalTest_transfer ha (by finiteness) (hb.le.trans hp) _ _ (hl x)).symm)
    (fun x => thermalTest_transfer ((ha.trans hb).trans_le hp) (ne_top_of_lt hpr) hpr.le _ _ (hr x))

private theorem thermalSource_form (n q : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)) (E : ℝ) :
    let g := thermalSourceLp n q hp2 hp3 w lam hlam E v
    ∃ T : ThermalRealBilinear (H2AsTorus (n+1) q) (Lp ℝ p lebesgueTorus3),
      ∀ x, T x x = g x := by
  intro g
  have hf (j) : ThermalForm (L2AsTorus (n+1) q) (fun x => thermalTest p j (g x)) := by
    unfold g
    simp_rw [thermalTest_source]
    exact thermalMoment_form (thermalModeMultiplier n q j.2)
      (H2AsTorus.toL2 (N := n+1) (q := q)) (thermalEnergyTerm n q hp2 hp3 w lam hlam v E)
      (thermalGradient n q) j.1 _
  obtain ⟨T,_,hT⟩ := thermalLiftQuadratic (thermalTest p)
    (thermalTest_sep ((by norm_num : (1:ℝ≥0∞) < 2).trans_le hp2) (ne_top_of_lt hp3))
    g (fun j => (hf j).1)
  exact ⟨T,hT⟩

private theorem thermalSource_transfer (n q : ℕ) {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp2 : 2 ≤ p) (hp3 : p < 3) (hr2 : 2 ≤ r) (hr3 : r < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
    (z : Lp0Torus3 r (one_le_two.trans hr2) (ne_top_of_lt hr3))
    (hv : ⇑v.val =ᵐ[lebesgueTorus3] ⇑z.val) (E : ℝ) (u : H2AsTorus (n+1) q) (j : ThermalMode) :
    thermalTest p j (thermalSourceLp n q hp2 hp3 w lam hlam E v u) =
      thermalTest r j (thermalSourceLp n q hr2 hr3 w lam hlam E z u) := by
  have he : thermalEnergyTerm n q hp2 hp3 w lam hlam v E u =
      thermalEnergyTerm n q hr2 hr3 w lam hlam z E u := by
    apply Lp.ext
    have ha : ∀ᵐ X ∂lebesgueTorus3N (n+1), ∀ i, v.val (X i) = z.val (X i) :=
      ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin (n+1) => lebesgueTorus3) i).ae hv
    filter_upwards [thermalEnergyTerm_ae n q hp2 hp3 w lam hlam v E u,
      thermalEnergyTerm_ae n q hr2 hr3 w lam hlam z E u,ha] with X h1 h2 h
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp only [configurationPotential,h]
  refine (thermalTest_source n q hp2 hp3 w lam hlam E v u j).trans ?_
  refine Eq.trans ?_ (thermalTest_source n q hr2 hr3 w lam hlam E z u j).symm
  let M := thermalModeMultiplier n q j.2
  let U := H2AsTorus.toL2 (N := n+1) (q := q) u
  exact congrArg (fun a => ((n+1 : ℕ) : ℝ) * (j.1 ⟪M U,a⟫_ℂ + j.1 ⟪M a,U⟫_ℂ -
    ∑ k, ∑ i, j.1 ⟪M (thermalGradient n q k i u),thermalGradient n q k i u⟫_ℂ)) he

private theorem thermalHigh_approx {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (ht : p ≠ ∞) (hr : r ≠ ∞)
    (v : Lp0Torus3 p Fact.out ht) :
    v ∈ closure {z : Lp0Torus3 p Fact.out ht | ∃ y : Lp0Torus3 r Fact.out hr,
      ⇑z.val =ᵐ[lebesgueTorus3] ⇑y.val} := by
  let I := integralTorus3CLM p ht
  let J := integralTorus3CLM r hr
  let e := Lp.const p lebesgueTorus3 torusVol⁻¹
  let d := Lp.const r lebesgueTorus3 torusVol⁻¹
  let P := thermalZeroMean I e (thermalUnitIntegral p ht)
  let R := thermalZeroMean J d (thermalUnitIntegral r hr)
  have hv : P v.val = v := by
    apply Subtype.ext
    change v.val - I v.val • e = v.val
    rw [show I v.val = 0 from v.property,zero_smul,sub_zero]
  have h := (ContinuousMap.toLp_denseRange ℝ lebesgueTorus3 ℝ ht) v.val
  rw [← hv]
  refine closure_mono ?_ (mem_closure_image P.continuous.continuousAt h)
  rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
  let a := ContinuousMap.toLp p lebesgueTorus3 ℝ f
  let b := ContinuousMap.toLp r lebesgueTorus3 ℝ f
  have hab : ⇑a =ᵐ[lebesgueTorus3] ⇑b :=
    (ContinuousMap.coeFn_toLp (p := p) lebesgueTorus3 (𝕜 := ℝ) f).trans
      (ContinuousMap.coeFn_toLp (p := r) lebesgueTorus3 (𝕜 := ℝ) f).symm
  have he : ⇑e =ᵐ[lebesgueTorus3] ⇑d := (Lp.coeFn_const p lebesgueTorus3 torusVol⁻¹).trans
    (Lp.coeFn_const r lebesgueTorus3 torusVol⁻¹).symm
  have hij : I a = J b := by
    rw [integralTorus3CLM_apply,integralTorus3CLM_apply]
    exact integral_congr_ae hab
  refine ⟨R b, ?_⟩
  change ⇑(a - I a • e) =ᵐ[lebesgueTorus3] ⇑(b - J b • d)
  rw [hij]
  filter_upwards [Lp.coeFn_sub a (J b • e),Lp.coeFn_sub b (J b • d),
    Lp.coeFn_smul (J b) e,Lp.coeFn_smul (J b) d,hab,he] with x h₁ h₂ h₃ h₄ h₅ h₆
  exact h₁.trans ((congrArg₂ (· - ·) h₅ (h₃.trans ((congrArg (J b • ·) h₆).trans h₄.symm))).trans h₂.symm)

private theorem thermalCross_diag {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Q : V →L[ℝ] V →L[ℝ] Y)
    {g : V → Y} (h : ∀ z, Q z z = g z) (x y : V) :
    (Q x + Q.flip x) y = g (x+y) - g x - g y := by
  simp only [← h,map_add,add_apply,ContinuousLinearMap.flip_apply]
  abel

private theorem thermalInterpolate_diag {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp2 : 2 ≤ p) (hpr : p < r)
    (A : ThermalRealBilinear V (Lp ℝ p lebesgueTorus3))
    (D : ThermalRealBilinear V (Lp ℝ r lebesgueTorus3))
    {g : V → Lp ℝ p lebesgueTorus3} {k : V → Lp ℝ r lebesgueTorus3}
    (hA : ∀ y, A y y = g y) (hD : ∀ y, D y y = k y) (x : V)
    (T : ThermalRealLinear V ThermalLow) (hT : IsCompactOperator T)
    (ht : ∀ y j, thermalTest (4/3) j (T y) = thermalTest p j (g (x+y) - g x - g y))
    (he : ∀ u j, thermalTest p j (g u) = thermalTest r j (k u)) :
    IsCompactOperator (A x + A.flip x) := by
  refine thermalInterpolate hp2 hpr _ T hT (D x + D.flip x) ?_ ?_
  · intro y j
    exact (ht y j).trans (congrArg (thermalTest p j) (thermalCross_diag A hA x y).symm)
  · intro y j
    refine (congrArg (thermalTest p j) (thermalCross_diag A hA x y)).trans ?_
    refine Eq.trans ?_ (congrArg (thermalTest r j) (thermalCross_diag D hD x y).symm)
    simp only [map_sub,he]

private theorem thermalSource_compact_high (n q : ℕ) {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp2 : 2 ≤ p) (hpr : p < r) (hr3 : r < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt (hpr.trans hr3)))
    (z : Lp0Torus3 r (one_le_two.trans (hp2.trans hpr.le)) (ne_top_of_lt hr3))
    (hv : ⇑v.val =ᵐ[lebesgueTorus3] ⇑z.val) (E : ℝ) :
    ∀ B, let Q := thermalSourceKernel n q hp2 (hpr.trans hr3) w lam hlam E v
      IsCompactOperator (Q B + Q.flip B) := by
  intro B Q
  have hp3 := hpr.trans hr3
  have hr2 := hp2.trans hpr.le
  obtain ⟨A,hA⟩ := thermalSource_form n q hp2 hp3 w lam hlam v E
  obtain ⟨D,hD⟩ := thermalSource_form n q hr2 hr3 w lam hlam z E
  let s := periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam
  refine thermalTrace_compact s.basis B Q A ?_ ?_
  · intro F
    simp_rw [hA]
    exact (thermalSource_trace n q hp2 hp3 w lam hlam E).choose_spec.2.2 v F s.basis
  · intro x
    obtain ⟨T,hT,ht⟩ := thermalSource_low n q hp2 hp3 w lam hlam v E x
    exact thermalInterpolate_diag (V := H2AsTorus (n+1) q) hp2 hpr A D hA hD x T hT ht
      (thermalSource_transfer n q hp2 hp3 hr2 hr3 w lam hlam v z hv E)

private theorem thermalSource_compact (n q : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)) (E : ℝ) :
    ∀ B, let Q := thermalSourceKernel n q hp2 hp3 w lam hlam E v
      IsCompactOperator (Q B + Q.flip B) := by
  intro B
  let Q := thermalSourceKernel n q hp2 hp3 w lam hlam E
  have hc : Continuous Q := continuous_iff_continuousAt.mpr fun x =>
    ((thermalSource_trace n q hp2 hp3 w lam hlam E).choose_spec.1 x (Set.mem_univ _)).continuousAt
  have ht : Continuous (fun z => Q z B + (Q z).flip B) :=
    (hc.clm_apply continuous_const).add
      ((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp hc |>.clm_apply continuous_const)
  obtain ⟨r,hpr,hr3⟩ := exists_between hp3
  let : Fact (1 ≤ r) := ⟨(one_le_two.trans hp2).trans hpr.le⟩
  refine closure_minimal ?_ (isClosed_setOfPred_isCompactOperator.preimage ht)
    (thermalHigh_approx (ne_top_of_lt hp3) (ne_top_of_lt hr3) v)
  rintro x ⟨z,hz⟩
  exact thermalSource_compact_high n q hp2 hpr hr3 w lam hlam x z hz E B

end LowExponent


section BoundedDirections

private theorem thermalClamp_best (u a M : ℝ) (ha : |a| ≤ M) :
    |min M (max (-M) u) - u| ≤ |u-a| := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  rcases le_total u (-M) with h|h
  · rw [max_eq_left h,min_eq_right (h₁.trans h₂),abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (h.trans h₁))]
    linarith
  rw [max_eq_right h]
  rcases le_total u M with hu|hu
  · rw [min_eq_right hu,sub_self,abs_zero]
    exact abs_nonneg _
  rw [min_eq_left hu,abs_of_nonpos (sub_nonpos.mpr hu),
    abs_of_nonneg (sub_nonneg.mpr (h₂.trans hu))]
  linarith

theorem thermalBoundedDirections {p : ℝ≥0∞} {hp : 1 ≤ p} {ht : p ≠ ∞}
    (f : Lp0Torus3 p hp ht) :
    ∃ g : ℕ → Lp0Torus3 p hp ht, Tendsto g atTop (𝓝 f) ∧
      ∀ m, MemLp (⇑(g m).val) ∞ lebesgueTorus3 ∧
        ∃ c : ℝ, ∀ᵐ x ∂lebesgueTorus3, (g m).val x =
          min (m:ℝ) (max (-(m:ℝ)) (f.val x)) - c := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let F := fun (m : ℕ) (x : Torus3) => min (m:ℝ) (max (-(m:ℝ)) (f.val x))
  have hF (m x) : |F m x| ≤ m := abs_le.mpr
    ⟨le_min (by linarith [Nat.cast_nonneg (α := ℝ) m]) (le_max_left ..),min_le_left ..⟩
  have hm (m) : MemLp (F m) p lebesgueTorus3 :=
    MemLp.of_bound (aestronglyMeasurable_const.inf
      (aestronglyMeasurable_const.sup (Lp.aestronglyMeasurable f.val))) m
        (Eventually.of_forall fun x => hF m x)
  let u := fun m => (hm m).toLp (F m)
  have hu : Tendsto u atTop (𝓝 f.val) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp
      ((ContinuousMap.toLp_denseRange ℝ lebesgueTorus3 ℝ ht) f.val) ε hε
    obtain ⟨M,hM⟩ := exists_nat_gt ‖a‖
    refine ⟨M,fun m h => ?_⟩
    rw [dist_eq_norm] at ha ⊢
    refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) ha
    filter_upwards [Lp.coeFn_sub (u m) f.val, (hm m).coeFn_toLp,
      Lp.coeFn_sub f.val (ContinuousMap.toLp p lebesgueTorus3 ℝ a),
      ContinuousMap.coeFn_toLp (p := p) lebesgueTorus3 (𝕜 := ℝ) a] with x h₁ h₂ h₃ h₄
    rw [h₁,h₃,Pi.sub_apply,Pi.sub_apply,h₄]
    change ‖u m x - f.val x‖ ≤ _
    change u m x = _ at h₂
    rw [h₂]
    exact thermalClamp_best _ _ _ ((a.norm_coe_le_norm x).trans (hM.le.trans (Nat.cast_le.mpr h)))
  let I := integralTorus3CLM p ht
  let e := Lp.const p lebesgueTorus3 torusVol⁻¹
  let P := thermalZeroMean I e (thermalUnitIntegral p ht)
  have hP : P f.val = f := by
    apply Subtype.ext
    change f.val - I f.val • e = f.val
    rw [show I f.val = 0 from f.property,zero_smul,sub_zero]
  refine ⟨P ∘ u, hP ▸ (P.continuous.tendsto _).comp hu, fun m => ?_⟩
  let c := I (u m) * torusVol⁻¹
  have he : ∀ᵐ x ∂lebesgueTorus3, (P (u m)).val x = F m x - c := by
    filter_upwards [Lp.coeFn_sub (u m) (I (u m) • e), Lp.coeFn_smul (I (u m)) e,
      Lp.coeFn_const p lebesgueTorus3 torusVol⁻¹, (hm m).coeFn_toLp] with x hx hy hz hw
    exact hx.trans (congrArg₂ (· - ·) hw (hy.trans (congrArg (I (u m) * ·) hz)))
  refine ⟨MemLp.of_bound (Lp.aestronglyMeasurable _) (m + |c|) ?_,c,he⟩
  filter_upwards [he] with x hx
  change ‖(P (u m)).val x‖ ≤ _
  rw [hx]
  exact (norm_sub_le _ _).trans (add_le_add_left (hF m x) _)

end BoundedDirections

section BKMContinuity

private theorem thermalCovariance_bound {X V P ι : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : HilbertBasis ι ℂ X) (s : ι → ℝ) (ψ : ι → V)
    (J : V →L[ℂ] X) (U : ThermalOperatorFamily P X V) (L : P →L[ℝ] ℝ)
    (hs : ∀ i, 0 < s i) (hψ : ∀ i, J (ψ i) = b i)
    (hsym : ∀ f x y, ⟪J x,(U f - (L f : ℂ) • J) y⟫_ℂ =
      ⟪(U f - (L f : ℂ) • J) x,J y⟫_ℂ)
    (hmem : Summable fun i => s i * ‖ψ i‖^2) :
    ∃ C : ℝ, ∀ f, let Y := fun i => U f (ψ i) - (L f : ℂ) • b i
      0 ≤ (∑' i, ∑' j, bkmTerm b s Y (i,j)) ∧
      (∑' i, ∑' j, bkmTerm b s Y (i,j)) ≤ C * ‖f‖^2 := by
  let K := ‖U‖ + ‖L‖ * ‖J‖
  refine ⟨K^2 * ∑' i, s i * ‖ψ i‖^2,fun f => ?_⟩
  intro Y
  have he (i j) : ‖⟪b i,Y j⟫_ℂ‖ = ‖⟪b j,Y i⟫_ℂ‖ := by
    have h := hsym f (ψ i) (ψ j)
    simp only [sub_apply,smul_apply,hψ] at h
    unfold Y
    rw [h,norm_inner_symm]
  have hb (i) : s i * ‖Y i‖^2 ≤ (K^2 * ‖f‖^2) * (s i * ‖ψ i‖^2) := by
    have hy : ‖Y i‖ ≤ K * ‖f‖ * ‖ψ i‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Complex.norm_real,← hψ i]
      refine (add_le_add (((U f).le_opNorm (ψ i)).trans (mul_le_mul_of_nonneg_right (U.le_opNorm f) (norm_nonneg _))) (mul_le_mul (L.le_opNorm f) (J.le_opNorm _)
        (norm_nonneg _) (by positivity))).trans_eq ?_
      unfold K; ring
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (hs i).le).trans_eq ?_
    ring
  have hu := hmem.mul_left (K^2 * ‖f‖^2)
  have hv := hu.of_nonneg_of_le (fun i => mul_nonneg (hs i).le (sq_nonneg _)) hb
  obtain ⟨h,h'⟩ := thermal_bkm_summable b s Y hs he hv
  rw [← h.tsum_prod]
  refine ⟨tsum_nonneg fun _ => mul_nonneg (logMean_pos_le (hs _) (hs _)).1.le
    (sq_nonneg _), h'.trans ((hv.tsum_le_tsum hb hu).trans_eq ?_)⟩
  rw [tsum_mul_left,mul_right_comm]

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

theorem thermal_bkm_bound :
    ∃ C : ℝ, ∀ f, 0 ≤ thermalBKM n q hq hp2 hp3 w lam hlam β hβ v f ∧
      thermalBKM n q hq hp2 hp3 w lam hlam β hβ v f ≤ C * ‖f‖^2 := by
  let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v
  obtain ⟨L,hL,_⟩ := thermalExpectation n q hq hp2.le hp3 w lam hlam β hβ v
  have hw (i) : 0 < Γ.weight i := by rw [Γ.weight_eq]; exact div_pos (Real.exp_pos _) Γ.partition_pos
  obtain ⟨C,hC⟩ := thermalCovariance_bound Γ.spec.basis Γ.weight Γ.spec.eigvec
    (H2AsTorus.toL2As (N := n+1) (q := q)) (thermalPotential (n+1) q hp2.le hp3) L
    hw (fun i => (Γ.spec.basis_eq i).symm)
    (fun f => thermalPotential_symmetric (n+1) q hp2.le hp3 f (L f)) (canonicalGibbs_H2_summable Γ)
  refine ⟨C,fun f => ?_⟩
  have h := hC f
  rw [hL f] at h
  exact h

theorem thermal_bkm_truncation_limit
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) :
    let Q := thermalBKM n q hq hp2 hp3 w lam hlam β hβ v
    ∃ g : ℕ → Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3),
      (∀ m, MemLp (⇑(g m).val) ∞ lebesgueTorus3 ∧
        ∃ c : ℝ, ∀ᵐ x ∂lebesgueTorus3, (g m).val x =
          min (m:ℝ) (max (-(m:ℝ)) (f.val x)) - c) ∧
      Tendsto g atTop (𝓝 f) ∧ Tendsto (fun m => Q (g m - f)) atTop (𝓝 0) ∧
      Tendsto (fun m => Q (g m)) atTop (𝓝 (Q f)) := by
  intro Q
  obtain ⟨g,hg,hm⟩ := thermalBoundedDirections f
  obtain ⟨C,hC⟩ := thermal_bkm_bound n q hq hp2 hp3 w lam hlam β hβ v
  refine ⟨g,hm,hg,?_,?_⟩
  · refine squeeze_zero (fun m => (hC _).1) (fun m => (hC _).2) ?_
    simpa using (((hg.sub_const f).norm.pow 2).const_mul C)
  · let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
    let D := fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v
    let hp := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp2
    let ht := ne_top_of_lt hp3
    let A := (W2pAmbient.valueL p).comp
      ((PeriodicW2pSubmodule p hp ht).subtypeL.comp (PeriodicW2p0Submodule p hp ht).subtypeL)
    let B := thermalLpPairing hp2.le hp3
    have hc : Continuous Q := by
      have he : Q = fun x => β⁻¹ * B x (A (-D x)) := by
        funext x
        change Q x = β⁻¹ • (B x (A (-D x)))
        apply (eq_inv_smul_iff₀ hβ.ne').mpr
        exact (thermalPairing_response n q hq hp2 hp3 w lam hlam β hβ v x).2.symm
      rw [he]
      exact continuous_const.mul (B.continuous.clm_apply (A.continuous.comp D.continuous.neg))
    exact (hc.tendsto f).comp hg

end BKMContinuity

section GibbsLine

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

theorem thermalLogPartition_line_strict
    (f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) (hf : f ≠ 0) :
    let Z := canonicalGibbsPartition n q hq hp2.le hp3 w lam hlam β hβ
    let φ := fun t : ℝ => Real.log (Z (v+t • f))
    (∀ t, 0 < deriv (deriv φ) t) ∧ deriv φ 0 < deriv φ 1 := by
  intro Z φ
  let u := fun t : ℝ => v + t • f
  let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ
  let D := centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ
  let L := thermalDensityPairing hp2 hp3 f
  let c := ∫ x, f.val x * (Γ v).density x ∂lebesgueTorus3
  have hu (t : ℝ) : HasDerivAt u f t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const f).const_add v)
  have hφ : deriv φ = fun t => -β * (L (D (u t) - D v) + c) := by
    funext t
    have hd := (canonicalGibbsPartition_analytic n q hq hp2.le hp3 w lam hlam β hβ
      (u t) (Set.mem_univ _)).differentiableAt
    have hlog : DifferentiableAt ℝ (fun x => Real.log (Z x)) (u t) :=
      hd.log (canonicalGibbsPartition_pos n q hq hp2.le hp3 w lam hlam β hβ (u t)).ne'
    refine (hlog.hasFDerivAt.comp_hasDerivAt t (hu t)).deriv.trans ?_
    refine (fderiv_log_canonicalGibbsPartition n q hq hp2.le hp3 w lam hlam β hβ (u t) f).trans ?_
    rw [thermalMeanDifference n q hq hp2 hp3 w lam hlam β hβ v f (u t)]
    exact congrArg (-β * ·) (sub_add_cancel _ c).symm
  have hpos (t) : 0 < deriv (deriv φ) t := by
    have hD := (centeredGibbsDensityMap_analytic n q hq hp2 hp3 w lam hlam β hβ
      (u t) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hu t)
    have hL : HasDerivAt (fun y => L (D (u y) - D v)) (L (fderiv ℝ D (u t) f)) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hD.sub_const (D v))
    rw [hφ, ((hL.add_const c).const_mul (-β)).deriv,neg_mul,← mul_neg,← map_neg]
    exact mul_pos hβ (thermalPairing_strict n q hq hp2 hp3 w lam hlam β hβ (u t) f hf)
  exact ⟨hpos,strictMono_of_deriv_pos hpos zero_lt_one⟩

end GibbsLine

/- The pair kernel is Hilbert–Schmidt on L² by Bessel's inequality on each
slice. Its L² to L³ bound gives compactness into Lᵖ for p strictly below 3. -/
section PairKernel

local instance thermalThree : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
local instance thermalThreeHalf : Fact (1 ≤ (3:ℝ≥0∞)/2) := ⟨by
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num⟩

private abbrev ThermalL2 := Lp ℝ 2 lebesgueTorus3
private abbrev ThermalL3 := Lp ℝ 3 lebesgueTorus3

private theorem thermalKernel_inner (x : ThermalL2) {g : Torus3 → ℝ}
    (hg : MemLp g 2 lebesgueTorus3) :
    (∫ y, x y * g y ∂lebesgueTorus3) = ⟪hg.toLp g,x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with y hy
  rw [Real.inner_apply,hy,mul_comm]

private theorem thermalReal_norm_sq (x : ThermalL2) :
    (∫ z, (x z)^2 ∂lebesgueTorus3) = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

private theorem thermalKernel_HS {K : Torus3 × Torus3 → ℝ}
    (hk : MemLp K 2 (lebesgueTorus3.prod lebesgueTorus3))
    (T : ThermalL2 →L[ℝ] ThermalL2)
    (h : ∀ f, ⇑(T f) =ᵐ[lebesgueTorus3] fun x => ∫ y, f y * K (x,y) ∂lebesgueTorus3) :
    IsCompactOperator T := by
  classical
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ ThermalL2
  have hi := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  apply ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b)
  apply (T.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr
  apply summable_of_sum_le (c := ∫ x, ∫ y, ‖K (x,y)‖^2 ∂lebesgueTorus3 ∂lebesgueTorus3)
    (fun _ => sq_nonneg _)
  intro s
  have hi' (i) : Integrable (fun x => (T (b i) x)^2) lebesgueTorus3 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (T (b i)))).mp (Lp.memLp _)
  simp_rw [← thermalReal_norm_sq]
  rw [← integral_finsetSum s (fun i _ => hi' i)]
  refine integral_mono_ae (integrable_finsetSum s (fun i _ => hi' i)) hi.integral_prod_left ?_
  filter_upwards [hk.ae_memLp_prod_right,ae_all_iff.mpr (fun i : s => h (b i))] with x hx ht
  let z := hx.toLp (fun y => K (x,y))
  have he : (∫ y, ‖K (x,y)‖^2 ∂lebesgueTorus3) = ‖z‖^2 := by
    rw [← thermalReal_norm_sq]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with y hy
    simp only [Real.norm_eq_abs,sq_abs,z,hy]
  change (∑ i ∈ s, (T (b i) x)^2) ≤ ∫ y, ‖K (x,y)‖^2 ∂lebesgueTorus3
  rw [he]
  have hb : HasSum (fun i => ⟪z,b i⟫_ℝ ^ 2) (‖z‖^2) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (b.hasSum_inner_mul_inner z z).congr_fun fun i => by rw [sq,real_inner_comm (b i) z]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
    ((hb.summable.sum_le_tsum s (fun i _ => sq_nonneg _)).trans_eq hb.tsum_eq)
  intro i hi₀
  exact congrArg (· ^ 2) ((ht ⟨i,hi₀⟩).trans (thermalKernel_inner (b i) hx))

private theorem thermalKernel_operator (K : Torus3 × Torus3 → ℝ)
    (hk : MemLp K 3 (lebesgueTorus3.prod lebesgueTorus3)) :
    ∃ T : ThermalL2 →L[ℝ] ThermalL3,
      (∀ f, ⇑(T f) =ᵐ[lebesgueTorus3] fun x => ∫ y, f y * K (x,y) ∂lebesgueTorus3) ∧
      ‖T‖ ≤ ‖Lp.ofExponentLEL ℝ ℝ (ν := lebesgueTorus3)
        (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num :
          (3:ℝ≥0∞)/2 ≤ 2)‖ * (eLpNorm K 3 (lebesgueTorus3.prod lebesgueTorus3)).toReal := by
  have hr : (3:ℝ≥0∞)/2 ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num
  let L := Lp.ofExponentLEL ℝ ℝ (ν := lebesgueTorus3) hr
  let F := fun (f : ThermalL2) (x : Torus3) => ∫ y, f y * K (x,y) ∂lebesgueTorus3
  let a := eLpNorm K 3 (lebesgueTorus3.prod lebesgueTorus3)
  have hb (f) : eLpNorm (F f) 3 lebesgueTorus3 ≤ eLpNorm (⇑f) (3/2) lebesgueTorus3 * a :=
    pairContraction_bound (K := K) (A := fun z => f z.2) hk (Lp.aestronglyMeasurable f).comp_snd
      (fun _ => le_rfl)
  have hf (f : ThermalL2) : MemLp (F f) 3 lebesgueTorus3 :=
    (hb f).trans_lt (ENNReal.mul_lt_top ((Lp.memLp f).mono_exponent hr).eLpNorm_lt_top
      hk.eLpNorm_lt_top)
  let G := fun f => (hf f).toLp (F f)
  have he (f) : ⇑(G f) =ᵐ[lebesgueTorus3] F f := (hf f).coeFn_toLp
  have h2 := (hk.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)).ae_memLp_prod_right
  let A : ThermalL2 →ₗ[ℝ] ThermalL3 :=
    { toFun := G
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [he (f+g),he f,he g,Lp.coeFn_add (G f) (G g),h2] with x h₀ h₁ h₂ h₃ hx
        rw [h₀,h₃,Pi.add_apply,h₁,h₂]
        unfold F
        rw [thermalKernel_inner _ hx,thermalKernel_inner _ hx,thermalKernel_inner _ hx,inner_add_right]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [he (c • f),he f,Lp.coeFn_smul c (G f),h2] with x h₀ h₁ h₂ hx
        rw [RingHom.id_apply,h₀,h₂,Pi.smul_apply,h₁]
        unfold F
        rw [thermalKernel_inner _ hx,thermalKernel_inner _ hx,inner_smul_right]
        rfl }
  have hA (f) : ‖A f‖ ≤ ‖L‖ * a.toReal * ‖f‖ := by
    change ‖(hf f).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top
      ((Lp.memLp f).mono_exponent hr).eLpNorm_lt_top.ne hk.eLpNorm_lt_top.ne) (hb f)).trans ?_
    rw [ENNReal.toReal_mul,mul_right_comm ‖L‖]
    have h := L.le_opNorm f
    simp only [L,Lp.norm_def,Lp.coeFn_ofExponentLEL] at h
    exact mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg
  exact ⟨A.mkContinuous _ hA, he, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩

private theorem thermalKernel_lower (K : Torus3 × Torus3 → ℝ)
    (hk : MemLp K 3 (lebesgueTorus3.prod lebesgueTorus3))
    (T : ThermalL2 →L[ℝ] ThermalL3)
    (h : ∀ f, ⇑(T f) =ᵐ[lebesgueTorus3] fun x => ∫ y, f y * K (x,y) ∂lebesgueTorus3)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp3 : p < 3) :
    IsCompactOperator ((Lp.ofExponentLEL ℝ ℝ hp3.le).comp T) := by
  have h23 : (2:ℝ≥0∞) ≤ 3 := by norm_num
  have ht : IsCompactOperator ((Lp.ofExponentLEL ℝ ℝ h23).comp T) := by
    refine thermalKernel_HS (hk.mono_exponent h23) _ ?_
    intro f
    simp only [ContinuousLinearMap.comp_apply,Lp.coeFn_ofExponentLEL]
    exact h f
  obtain ⟨θ,hθ,hh⟩ := TauCeti.exists_inv_eq_of_mem_Ioo (s₀ := 2) (s₁ := 3)
    (s := p) (by norm_num) ⟨hp2,hp3⟩
  refine ht.of_forall_ae_eq_of_interpolation T hθ.1.le hθ.2 hh ?_ ?_ <;>
    intro f <;> simp only [ContinuousLinearMap.comp_apply,Lp.coeFn_ofExponentLEL] <;> exact .rfl


private theorem thermalKernelSeries {X ι : Type} [Countable ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp3 : p < 3)
    (R : X →L[ℝ] ThermalL2) (K : ι → Torus3 × Torus3 → ℝ)
    (s m : ι → ℝ) (hn : ∀ i, 0 ≤ s i) (hm : ∀ i, 0 ≤ m i)
    (hsum : Summable fun i => s i * m i ^ 2)
    (d : ℝ≥0∞) (hd : d ≠ ∞)
    (hk : ∀ i, MemLp (K i) 3 (lebesgueTorus3.prod lebesgueTorus3) ∧
      eLpNorm (K i) 3 (lebesgueTorus3.prod lebesgueTorus3) ≤ d * ENNReal.ofReal (m i)^2) :
    ∃ P : X →L[ℝ] Lp ℝ p lebesgueTorus3, IsCompactOperator P ∧
      ∀ f, ⇑(P f) =ᵐ[lebesgueTorus3] fun x => ∑' i, 2 * s i *
        ∫ y, R f y * K i (x,y) ∂lebesgueTorus3 := by
  choose T hT hb using fun i => thermalKernel_operator (K i) (hk i).1
  let L := Lp.ofExponentLEL ℝ ℝ (ν := lebesgueTorus3) hp3.le
  let A := fun i => (2 * s i) • (L.comp (T i)).comp R
  have hi (i) : IsCompactOperator (A i) :=
    ((thermalKernel_lower (K i) (hk i).1 (T i) (hT i) hp2 hp3).comp_clm R).smul (2 * s i)
  have hr : (3:ℝ≥0∞)/2 ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num
  let C := ‖Lp.ofExponentLEL ℝ ℝ (ν := lebesgueTorus3) hr‖
  let D := d.toReal
  have hs : Summable (fun i => ‖A i‖) := by
    refine (hsum.mul_left (2 * ‖L‖ * C * D * ‖R‖)).of_nonneg_of_le
      (fun i => (A i).opNorm_nonneg) ?_
    intro i
    have hw := hn i
    have hu : ‖T i‖ ≤ C * (D * m i^2) := by
      refine (hb i).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hd
        (ENNReal.pow_lt_top (a := ENNReal.ofReal (m i)) ENNReal.ofReal_lt_top (n := 2)).ne) (hk i).2
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hm i)] at h
      exact h
    unfold A
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (by norm_num) hw)]
    refine (mul_le_mul_of_nonneg_left (((L.comp (T i)).opNorm_comp_le R).trans
      (mul_le_mul_of_nonneg_right ((L.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (norm_nonneg _)))
      (mul_nonneg (by norm_num) hw)).trans_eq ?_
    ring
  refine ⟨∑' i, A i, ?_, ?_⟩
  · refine isCompactOperator_of_tendsto hs.of_norm.hasSum (Eventually.of_forall fun s => ?_)
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | @insert i s his ih =>
      rw [Finset.sum_insert his]
      exact (hi i).add ih
  intro f
  have hf : Summable fun i => ‖A i f‖ :=
    (hs.mul_right ‖f‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (A i).le_opNorm _)
  have he (i) : ⇑(A i f) =ᵐ[lebesgueTorus3] fun x =>
      2 * s i * ∫ y, R f y * K i (x,y) ∂lebesgueTorus3 := by
    filter_upwards [Lp.coeFn_smul (2 * s i) (L (T i (R f))), hT i (R f)] with x hx hy
    refine hx.trans (congrArg (fun a : ℝ => 2 * s i * a) ?_)
    simp only [L,Lp.coeFn_ofExponentLEL]
    exact hy
  have hv := thermalSource_ae_sum _ _ _ hf he
    (hs.of_norm.hasSum.mapL (ContinuousLinearMap.apply ℝ (Lp ℝ p lebesgueTorus3) f))
  exact hv.mono fun _ h => h.tsum_eq.symm

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

theorem thermalPairVariation_compact [Fact (1 ≤ p)] :
    ∃ P : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3) →L[ℝ]
      Lp ℝ p lebesgueTorus3, IsCompactOperator P ∧ ∀ f, ⇑(P f) =ᵐ[lebesgueTorus3]
        thermalPairVariation n q hq hp2.le hp3 w lam hlam β hβ v f := by
  let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v
  let K := fun i => periodicPairDensity (N := n+1) (q := q)
    (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec i))
  have hk (i) := periodicPairDensity_memLp3 (N := n+1) (q := q) (Γ.spec.eigvec i)
  let R := (Lp.ofExponentLEL ℝ ℝ (ν := lebesgueTorus3) hp2.le).comp
    (Lp0Submodule p (ne_top_of_lt hp3)).subtypeL
  have hn (i) : 0 ≤ Γ.weight i := by
    rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  obtain ⟨P,hP,h⟩ := thermalKernelSeries hp2 hp3 R K Γ.weight (fun i => ‖Γ.spec.eigvec i‖)
    hn (fun _ => norm_nonneg _) (canonicalGibbs_H2_summable Γ) (periodicPairDensityBound (n+1))
    (periodicPairDensityBound_lt_top (n+1)).ne (fun i => by simpa only [ofReal_norm] using hk i)
  refine ⟨P,hP,fun f => ?_⟩
  have he : ⇑(R f) = ⇑f.val := Lp.coeFn_ofExponentLEL (𝕜 := ℝ) hp2.le f.val
  have hh := h f
  simp only [he] at hh
  exact hh

end PairKernel

section ThermalInverse

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

theorem thermal_derivative_compact_perturbation :
    letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
    IsCompactOperator (thermalExtendedDerivative n q hq hp2 hp3 w lam hlam β hβ v -
      thermalPrincipalPart n q hq hp2 hp3 w lam hlam β hβ v) := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  exact thermalRemainder_compact_of_terms n q hq hp2 hp3 w lam hlam β hβ v
    (thermalPairVariation_compact n q hq hp2 hp3 w lam hlam β hβ v)
    (thermalSource_compact n q hp2.le hp3 w lam hlam v)

theorem thermal_derivative_isEquiv :
    ∃ e : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3) ≃L[ℝ]
      PeriodicW2p0 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3),
      fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v = e.toContinuousLinearMap :=
  thermal_derivative_isEquiv_of_compact n q hq hp2 hp3 w lam hlam β hβ v
    (thermal_derivative_injective n q hq hp2 hp3 w lam hlam β hβ v)
    (thermal_derivative_compact_perturbation n q hq hp2 hp3 w lam hlam β hβ v)

theorem isOpen_range_centeredGibbsDensityMap :
    IsOpen (Set.range (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ)) :=
  isOpen_range_centeredGibbsDensityMap_of_isEquiv n q hq hp2 hp3 w lam hlam β hβ
    (thermal_derivative_isEquiv n q hq hp2 hp3 w lam hlam β hβ)

end ThermalInverse

end FormalChemPDE.Periodic

