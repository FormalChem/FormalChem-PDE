/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.SobolevTorus3
public import FormalChemPDE.Periodic.CalderonZygmundTorus3
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.Convex.Uniform.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
public import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
public import Mathlib.Analysis.InnerProductSpace.Convex
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

structure PeriodicEnsemble (n q : ℕ) where
  index : Type
  [countable : Countable index]
  weight : index → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  weight_tsum : ∑' a, weight a = 1
  state : index → H1AsTorus (n + 1) q
  orthonormal : Orthonormal ℂ (fun a => H1AsTorus.toL2As (N := n+1) (q := q) (state a))
  kinetic_summable : Summable (fun a => weight a * H1AsTorus.kineticEnergy (state a))

attribute [instance] PeriodicEnsemble.countable

variable {n q : ℕ}

def ensembleDensity (Γ : PeriodicEnsemble n q) (x : Torus3) : ℝ :=
  ∑' a, Γ.weight a * periodicDensity (H1AsTorus.toL2As (N := n+1) (q := q) (Γ.state a)) x

def ensembleKinetic (Γ : PeriodicEnsemble n q) : ℝ :=
  ∑' a, Γ.weight a * H1AsTorus.kineticEnergy (Γ.state a)

def pairInteractionEnergy {N : ℕ} (w : Torus3 → ℝ) (u : H1AsTorus N q) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ∫ X, w (X i - X j) *
    ‖H1AsTorus.toL2 (N := N) (q := q) u X‖ ^ 2 ∂lebesgueTorus3N N

def ensembleInteraction (w : Torus3 → ℝ) (Γ : PeriodicEnsemble n q) : ℝ :=
  ∑' a, Γ.weight a * pairInteractionEnergy w (Γ.state a)

def vonNeumannEntropy (Γ : PeriodicEnsemble n q) : ℝ :=
  ∑' a, Real.negMulLog (Γ.weight a)

def gibbsFreeEnergy (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ) (invTemp : ℝ≥0)
    (σ : Lp ℝ 2 lebesgueTorus3) : EReal :=
  sInf {E | ∃ Γ : PeriodicEnsemble n q,
    ensembleDensity Γ =ᵐ[lebesgueTorus3] (σ : Torus3 → ℝ) ∧
    E = ((ensembleKinetic Γ + lam * ensembleInteraction w Γ -
      (invTemp : ℝ) * vonNeumannEntropy Γ : ℝ) : EReal)}

abbrev liebFunctional (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ) :=
  gibbsFreeEnergy n q w lam 0

def InGibbsSubdiff (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ) (invTemp : ℝ≥0)
    (ρ g : Lp ℝ 2 lebesgueTorus3) : Prop :=
  gibbsFreeEnergy n q w lam invTemp ρ ≠ ⊤ ∧
    ∀ σ, gibbsFreeEnergy n q w lam invTemp ρ + (⟪g, σ - ρ⟫_ℝ : EReal) ≤
      gibbsFreeEnergy n q w lam invTemp σ

abbrev InLiebSubdiff (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ) :=
  InGibbsSubdiff n q w lam 0

theorem gibbsFreeEnergy_eq_top_of_not_representable (n q : ℕ) (w : Torus3 → ℝ)
    (lam : ℝ) (invTemp : ℝ≥0) (σ : Lp ℝ 2 lebesgueTorus3)
    (hσ : ¬ ∃ Γ : PeriodicEnsemble n q, ensembleDensity Γ =ᵐ[lebesgueTorus3] σ) :
    gibbsFreeEnergy n q w lam invTemp σ = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨Γ, hΓ, _⟩
  exact (hσ ⟨Γ, hΓ⟩).elim

theorem gibbsFreeEnergy_le_trial (w : Torus3 → ℝ) (lam : ℝ) (t : ℝ≥0)
    {σ : Lp ℝ 2 lebesgueTorus3} (Γ : PeriodicEnsemble n q)
    (hΓ : ensembleDensity Γ =ᵐ[lebesgueTorus3] σ) :
    gibbsFreeEnergy n q w lam t σ ≤ ((ensembleKinetic Γ + lam * ensembleInteraction w Γ -
      (t : ℝ) * vonNeumannEntropy Γ : ℝ) : EReal) :=
  sInf_le ⟨Γ, hΓ, rfl⟩

structure SpectralBundle (n q : ℕ) (R C_w : ℝ) (d_w : ℕ) where
  index : Type
  [nonempty : Nonempty index]
  [decEq : DecidableEq index]
  [countable : Countable index]
  eigval : index → ℝ
  eigvec : index → H2AsTorus (n + 1) q
  orthonormal : Orthonormal ℂ (fun a => H2AsTorus.toL2As (N := n+1) (q := q) (eigvec a))
  bddBelow : BddBelow (Set.range eigval)
  finite_below : ∀ t : ℝ, {a : index | eigval a ≤ t}.Finite
  weyl_counting : ∀ t : ℝ,
    (Nat.card {a : index | eigval a ≤ t} : ℝ) ≤ C_w * (1 + R + max t 0) ^ d_w
  eigvec_H2_bound : ∀ a, ‖eigvec a‖ ≤ C_w * (1 + R + |eigval a|) ^ d_w

attribute [instance] SpectralBundle.nonempty SpectralBundle.decEq SpectralBundle.countable

def gibbsWeightOfBundle {R C_w : ℝ} {d_w : ℕ} (B : SpectralBundle n q R C_w d_w)
    (β : ℝ) (_hβ : 0 < β) (a : B.index) : ℝ :=
  Real.exp (-β * B.eigval a) / ∑' b, Real.exp (-β * B.eigval b)

set_option maxHeartbeats 1500000 in
theorem gibbs_shifted_hardy_estimates (w : AdmissiblePairInteraction) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ u : PeriodicH1 ℂ,
      Integrable (fun x => (w.pot x - w.lowerBound)^2 * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, (w.pot x - w.lowerBound)^2 * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤
        a^2 * (‖u.toL2‖^2 + ∑ i, ‖u.d1 i‖^2) := by
  rcases w.isCoulombOrL3 with he | h3
  · obtain ⟨a, ha, h⟩ := periodic_hardy_coulomb_estimates w.lowerBound
    refine ⟨a, ha, fun u => ?_⟩
    obtain ⟨hi, hb⟩ := h _ _ u.hasWeakPeriodicDeriv
    let U := lebesgueToHaarSingle ℂ u.toL2
    let F := fun x => (w.pot x - w.lowerBound)^2 * ‖u.toL2 x‖^2
    let G := fun x => (periodicCoulombGreen x - w.lowerBound)^2 * ‖U x‖^2
    have hv : 1 ≤ torusVol := by
      unfold torusVol
      exact one_le_pow₀ (by linarith [Real.two_le_pi])
    have hU : ⇑U =ᵐ[lebesgueTorus3] fun x => Real.sqrt torusVol • u.toL2 x :=
      Measure.ae_smul_measure (lebesgueToHaarSingle_ae u.toL2) _
    have hFG : F ≤ᵐ[lebesgueTorus3] G := by
      filter_upwards [he, hU] with x hx hUx
      dsimp only [F, G]
      rw [hx, hUx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt torusVol_pos.le]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hv) (sq_nonneg _)
    have hF : Integrable F lebesgueTorus3 := by
      apply hi.mono' (((w.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u.toL2).norm.pow _))
      filter_upwards [hFG] with x hx
      exact (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).le.trans hx
    exact ⟨hF, (integral_mono_ae hF hi hFG).trans (by simpa only [LinearIsometryEquiv.norm_map] using hb)⟩
  · have hW : MemLp (fun x => w.pot x - w.lowerBound) 3 lebesgueTorus3 :=
      h3.sub (memLp_const _)
    let W : Lp ℝ 3 lebesgueTorus3 := hW.toLp _
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    let _ : ENNReal.HolderTriple 3 6 2 := by
      apply ENNReal.HolderTriple.of_toReal
      norm_num [Real.holderTriple_iff]
    refine ⟨‖W‖ * ‖singleParticleL6‖, mul_nonneg (norm_nonneg _) (norm_nonneg _),
      fun u => ?_⟩
    let U : Lp ℂ 2 lebesgueTorus3 := W • singleParticleL6 u
    have hU : (fun x : Torus3 => ‖U x‖^2) =ᵐ[lebesgueTorus3]
        fun x => (w.pot x - w.lowerBound)^2 * ‖u.toL2 x‖^2 := by
      filter_upwards [Lp.coeFn_lpSMul (p := 3) (q := 6) (r := 2) W (singleParticleL6 u), hW.coeFn_toLp,
        singleParticleL6_ae u] with x hx hw hu
      change U x = W x • singleParticleL6 u x at hx
      change W x = w.pot x - w.lowerBound at hw
      rw [hx, hw, hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine ⟨((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)).congr hU, ?_⟩
    rw [← integral_congr_ae hU]
    have heq := L2.inner_def (𝕜 := ℂ) U U
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at heq
    rw [show (∫ x, ‖U x‖^2 ∂lebesgueTorus3) = ‖U‖^2 from Complex.ofReal_injective heq.symm]
    have hnorm : ‖u‖^2 = ‖u.toL2‖^2 + ∑ i, ‖u.d1 i‖^2 :=
      (WithLp.prod_norm_sq_eq_of_L2 u.val).trans (congrArg (_ + ·) (PiLp.norm_sq_eq_of_L2 _ u.val.snd))
    rw [← hnorm, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc ‖U‖ ≤ ‖W‖ * ‖singleParticleL6 u‖ := Lp.norm_smul_le (p := 3) (q := 6) (r := 2) W _
      _ ≤ ‖W‖ * (‖singleParticleL6‖ * ‖u‖) := by gcongr; exact singleParticleL6.le_opNorm u
      _ = _ := (mul_assoc ..).symm


theorem gibbs_pair_hardy_bound (w : AdmissiblePairInteraction) : HasPeriodicHardyBound w.pot := by
  obtain ⟨a,ha,h⟩ := gibbs_shifted_hardy_estimates w
  exact ⟨w.measurable,w.even,w.lowerBound,a,ha,w.ae_ge,h⟩

private def shellMajorant (d : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 3)^d * Real.exp (-r * j)

private theorem summable_shellMajorant (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Summable (shellMajorant d r) := by
  have h := ((summable_nat_add_iff 3).mpr (Real.summable_pow_mul_exp_neg_nat_mul d hr)).mul_left
    (Real.exp (3*r))
  apply h.congr
  intro j
  simp only [Nat.cast_add, Nat.cast_ofNat, shellMajorant]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private def spectralMoment (E : ℝ) (s : ℕ) (r : ℝ) : ℝ :=
  (2 + max E 0)^s * Real.exp (-r * max E 0)

private theorem spectralMoment_sum {R C : ℝ} {d : ℕ} (B : SpectralBundle n q R C d)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (s : ℕ) {r : ℝ} (hr : 0 < r) :
    Summable (fun a => spectralMoment (B.eigval a) s r) ∧
      ∑' a, spectralMoment (B.eigval a) s r ≤
        (C * (1+R)^d) * ∑' j, shellMajorant (d+s) r j := by
  classical
  let f := fun a => spectralMoment (B.eigval a) s r
  let bin := fun a => ⌊max (B.eigval a) 0⌋₊
  let shell := fun j : ℕ => bin ⁻¹' {j}
  have hf (a) : 0 ≤ f a := by dsimp [f, spectralMoment]; positivity
  have hbin {j} (a : shell j) : bin a.val = j := a.property
  have hbounds {j} (a : shell j) :
      (j : ℝ) ≤ max (B.eigval a.val) 0 ∧ max (B.eigval a.val) 0 < (j:ℝ)+1 := by
    have h1 := Nat.floor_le (le_max_right (B.eigval a.val) (0:ℝ))
    have h2 := Nat.lt_floor_add_one (max (B.eigval a.val) 0)
    simpa only [← hbin a, bin] using And.intro h1 h2
  have hsub (j : ℕ) : shell j ⊆ {a | B.eigval a ≤ (j:ℝ)+1} :=
    fun a ha => (le_max_left _ _).trans (hbounds (⟨a, ha⟩ : shell j)).2.le
  have hfinite (j : ℕ) : (shell j).Finite := (B.finite_below _).subset (hsub j)
  have hg (j : ℕ) : ∑' a : shell j, f a.val ≤
      (C * (1+R)^d) * shellMajorant (d+s) r j := by
    let := (hfinite j).fintype
    let := (B.finite_below ((j:ℝ)+1)).fintype
    have hc : (Nat.card (shell j) : ℝ) ≤ C * ((1+R)*((j:ℝ)+3))^d := by
      calc (Nat.card (shell j) : ℝ) ≤ (Nat.card {a | B.eigval a ≤ (j:ℝ)+1} : ℝ) := by
            exact_mod_cast Nat.card_le_card_of_injective (Set.inclusion (hsub j)) (Set.inclusion_injective _)
        _ ≤ C * (1+R+max ((j:ℝ)+1) 0)^d := B.weyl_counting _
        _ ≤ _ := by
          rw [max_eq_left (by positivity)]
          gcongr
          nlinarith [mul_nonneg hR (Nat.cast_nonneg (α := ℝ) j)]
    let m := ((j:ℝ)+3)^s * Real.exp (-r * j)
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hterm (a : shell j) : f a.val ≤ m := by
      dsimp [f, spectralMoment, m]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [(hbounds a).2]) _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hbounds a).1 (neg_nonpos.mpr hr.le)))
        (Real.exp_pos _).le (by positivity)
    calc ∑' a : shell j, f a.val ≤ ∑ a : shell j, m := by
            rw [tsum_fintype]; exact Finset.sum_le_sum fun a _ => hterm a
      _ = (Nat.card (shell j) : ℝ) * m := by simp [Nat.card_eq_fintype_card]
      _ ≤ (C * ((1+R)*((j:ℝ)+3))^d) * m := mul_le_mul_of_nonneg_right hc hm
      _ = _ := by simp only [m, shellMajorant, pow_add, mul_pow]; ring
  have hm := (summable_shellMajorant (d+s) hr).mul_left (C * (1+R)^d)
  have hs := hm.of_nonneg_of_le (fun j => tsum_nonneg fun a : shell j => hf a.val) hg
  have hsum : Summable f := by
    apply (summable_partition (s := shell) hf (fun a => ⟨bin a, rfl, fun _ h => h.symm⟩)).mpr
    exact ⟨fun j => by let := (hfinite j).fintype; exact (hasSum_fintype _).summable, hs⟩
  refine ⟨hsum, ?_⟩
  calc ∑' a, f a = ∑' j, ∑' a : shell j, f a.val := (hsum.hasSum.tsum_fiberwise bin).tsum_eq.symm
    _ ≤ _ := (hs.tsum_le_tsum hg hm).trans_eq (tsum_mul_left ..)


theorem SpectralBundle.partition_summable {R C : ℝ} {d : ℕ}
    (B : SpectralBundle n q R C d) (hR : 0 ≤ R) (hC : 0 ≤ C) {β : ℝ} (hβ : 0 < β)
    {c : ℝ} (hc : 0 ≤ c) (hlo : ∀ a, -c ≤ B.eigval a) :
    Summable (fun a => Real.exp (-β * B.eigval a)) := by
  have h := ((spectralMoment_sum B hR hC 0 hβ).1).mul_left (Real.exp (β*c))
  apply h.of_nonneg_of_le (fun a => (Real.exp_pos _).le)
  intro a
  simp only [spectralMoment, pow_zero, one_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rcases le_total 0 (B.eigval a) with ha | ha
  · rw [max_eq_left ha]
    linarith [mul_nonneg hβ.le hc]
  · rw [max_eq_right ha, mul_zero, add_zero]
    nlinarith [mul_nonneg hβ.le (show 0 ≤ B.eigval a + c by linarith [hlo a])]

set_option maxHeartbeats 2500000 in
theorem thermal_spectral_tail_8A6 (n q : ℕ) {C_w β₀ C₃ : ℝ} (d_w : ℕ)
    (hCw : 0 < C_w) (hβ0 : 0 < β₀) (hC3 : 0 ≤ C₃) :
    ∃ (C : ℝ) (d' : ℕ), 0 < C ∧
      ∀ {R β L : ℝ} (_hR : 0 ≤ R) (hβ : β₀ ≤ β) (_hL : C₃ + 1 ≤ L)
        (B : SpectralBundle n q R C_w d_w)
        (_hE0_ge : ∀ a, -C₃ ≤ B.eigval a)
        (_hE0_le : ∃ a₀ : B.index, B.eigval a₀ ≤ C₃) (x : Torus3),
        ∑' a : {a : B.index // L < B.eigval a},
          gibbsWeightOfBundle B β (hβ0.trans_le hβ) a.val * (1 + (B.eigval a.val)^2) *
            ‖sliceH2 (B.eigvec a.val).val x‖^2 ≤ C * (1+R)^d' * Real.exp (-β₀*L/2) := by
  let r := β₀/2
  have hr : 0 < r := half_pos hβ0
  let s := 2 + 2*d_w
  let D := ‖embedding_H2_C0L2 n q‖
  have hD : 0 ≤ D := (embedding_H2_C0L2 n q).opNorm_nonneg
  let K := Real.exp (β₀*C₃) * (D*C_w)^2
  let A := ∑' j, shellMajorant (d_w+s) r j
  have hK : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hA : 0 ≤ A := tsum_nonneg (fun j => by dsimp [shellMajorant]; positivity)
  refine ⟨1+K*C_w*A, 2*d_w+d_w, by positivity, ?_⟩
  intro R β L hR hβ hL B hlo hhi x
  obtain ⟨a₀, ha₀⟩ := hhi
  have hβ' := hβ0.trans_le hβ
  have hz := B.partition_summable hR hCw.le hβ' hC3 hlo
  let Z := ∑' a, Real.exp (-β * B.eigval a)
  have hZ : Real.exp (-β*C₃) ≤ Z :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha₀ (neg_nonpos.mpr hβ'.le))).trans
      (hz.le_tsum a₀ fun _ _ => (Real.exp_pos _).le)
  let P := K * (1+R)^(2*d_w) * Real.exp (-β₀*L/2)
  have hP : 0 ≤ P := by exact mul_nonneg (mul_nonneg hK (pow_nonneg (by linarith) _)) (Real.exp_pos _).le
  let term := fun a : {a : B.index // L < B.eigval a} =>
    gibbsWeightOfBundle B β hβ' a.val * (1+(B.eigval a.val)^2) * ‖sliceH2 (B.eigvec a.val).val x‖^2
  have ht (a) : 0 ≤ term a := mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le
    (tsum_nonneg fun _ => (Real.exp_pos _).le)) (by positivity)) (sq_nonneg _)
  have hterm (a) : term a ≤ P * spectralMoment (B.eigval a.val) s r := by
    let E := B.eigval a.val
    have he : L < E := a.property
    have he0 : 0 ≤ E := by linarith
    have hw : gibbsWeightOfBundle B β hβ' a.val ≤
        Real.exp (β₀*C₃) * Real.exp (-β₀*L/2) * Real.exp (-r*E) := by
      calc Real.exp (-β*E) / Z ≤ Real.exp (-β*E) / Real.exp (-β*C₃) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ
        _ = Real.exp (-β*(E-C₃)) := by rw [← Real.exp_sub]; congr 1; ring
        _ ≤ Real.exp (-β₀*(E-C₃)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (neg_le_neg hβ) (by linarith)
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          dsimp [r]; nlinarith [mul_nonneg hβ0.le (sub_nonneg.mpr he.le)]
    have hslice : ‖sliceH2 (B.eigvec a.val).val x‖ ≤ (D*C_w) * (1+R)^d_w * (2+E)^d_w := by
      have hbase : 1+R+|E| ≤ (1+R)*(2+E) := by rw [abs_of_nonneg he0]; nlinarith [mul_nonneg hR he0]
      calc ‖sliceH2 (B.eigvec a.val).val x‖ ≤ ‖embedding_H2_C0L2 n q (B.eigvec a.val).val‖ :=
            ContinuousMap.norm_coe_le_norm _ x
        _ ≤ D * ‖B.eigvec a.val‖ := (embedding_H2_C0L2 n q).le_opNorm _
        _ ≤ D * (C_w * (1+R+|E|)^d_w) :=
          mul_le_mul_of_nonneg_left (B.eigvec_H2_bound _) hD
        _ ≤ D * (C_w * ((1+R)*(2+E))^d_w) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    change gibbsWeightOfBundle B β hβ' a.val * (1+E^2) * _ ≤ P * spectralMoment E s r
    calc _ ≤ ((Real.exp (β₀*C₃) * Real.exp (-β₀*L/2) * Real.exp (-r*E)) *
              (2+E)^2) * ((D*C_w)*(1+R)^d_w*(2+E)^d_w)^2 :=
            mul_le_mul (mul_le_mul hw (by nlinarith) (by positivity) (by positivity))
              (pow_le_pow_left₀ (norm_nonneg _) hslice 2) (sq_nonneg _) (by positivity)
      _ = _ := by
        simp only [P, K, spectralMoment, max_eq_left he0, s, pow_add, Nat.mul_comm 2 d_w, pow_mul, mul_pow]
        ring
  obtain ⟨hm, htotal⟩ := spectralMoment_sum B hR hCw.le s hr
  let S := {a : B.index | L < B.eigval a}
  have hM := (hm.subtype (· ∈ S)).mul_left P
  calc ∑' a, term a ≤ ∑' a : S, P * spectralMoment (B.eigval a.val) s r :=
        (hM.of_nonneg_of_le ht hterm).tsum_le_tsum hterm hM
    _ ≤ P * ∑' a, spectralMoment (B.eigval a) s r := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hm.tsum_subtype_le _ S
          (fun _ => by dsimp [spectralMoment]; positivity)) hP
    _ ≤ P * ((C_w * (1+R)^d_w) * A) := mul_le_mul_of_nonneg_left htotal hP
    _ ≤ _ := by
      dsimp only [P]
      rw [pow_add]
      nlinarith [show 0 ≤ (1+R)^(2*d_w)*(1+R)^d_w*Real.exp (-β₀*L/2) by positivity]


theorem exists_log_cutoff_8A6 (n q : ℕ) {C_w β₀ C₃ : ℝ} (d_w : ℕ)
    (hCw : 0 < C_w) (hβ0 : 0 < β₀) (hC3 : 0 ≤ C₃) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {R β : ℝ} (_hR : 0 ≤ R) (hβ : β₀ ≤ β)
      (B : SpectralBundle n q R C_w d_w)
      (_hlo : ∀ a, -C₃ ≤ B.eigval a) (_hhi : ∃ a₀ : B.index, B.eigval a₀ ≤ C₃)
      (x : Torus3), let L := C₁ + C₂ * Real.log (2 + R)
      ∑' a : {a : B.index // L < B.eigval a},
        gibbsWeightOfBundle B β (hβ0.trans_le hβ) a.val * (1 + (B.eigval a.val)^2) *
          ‖sliceH2 (B.eigvec a.val).val x‖^2 ≤ 1 := by
  obtain ⟨C, d, hC, ht⟩ := thermal_spectral_tail_8A6 n q d_w hCw hβ0 hC3
  let c₁ := C₃+1+2*Real.log (1+C)/β₀
  let c₂ := 2*((d:ℝ)+1)/β₀
  have hlog : 0 ≤ Real.log (1+C) := Real.log_nonneg (by linarith)
  have h1 : C₃+1 ≤ c₁ := le_add_of_nonneg_right (by positivity)
  have h2 : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨c₁, c₂, by linarith, h2, ?_⟩
  intro R β hR hβ B hlo hhi x
  let L := c₁+c₂ * Real.log (2+R)
  have hl2 : 0 ≤ Real.log (2+R) := Real.log_nonneg (by linarith)
  have hL : C₃+1 ≤ L := h1.trans (le_add_of_nonneg_right (mul_nonneg h2.le hl2))
  apply (ht hR hβ hL B hlo hhi x).trans
  have hlogC : Real.log C ≤ Real.log (1+C) := Real.log_le_log hC (by linarith)
  have hlogR : Real.log (1+R) ≤ Real.log (2+R) := Real.log_le_log (by linarith) (by linarith)
  have hLβ : β₀*L/2 = β₀*(C₃+1)/2 + Real.log (1+C) + ((d:ℝ)+1)*Real.log (2+R) := by
    dsimp [L, c₁, c₂]; field_simp
  have hle : Real.log C + (d:ℝ)*Real.log (1+R) ≤ β₀*L/2 := by
    rw [hLβ]
    nlinarith [mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg d), mul_nonneg hβ0.le hC3]
  have he : C*(1+R)^d = Real.exp (Real.log C + (d:ℝ)*Real.log (1+R)) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hC, Real.exp_log (by linarith)]
  rw [he, ← Real.exp_add, Real.exp_le_one_iff]
  linarith

abbrev SlaterCircle := AddCircle (2 * Real.pi)

def slaterCoordinates : Torus3 ≃ᵐ SlaterCircle × (Fin 2 → SlaterCircle) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => SlaterCircle) 0

private theorem slaterCoordinates_preserving :
    MeasurePreserving slaterCoordinates lebesgueTorus3 (volume.prod volume) := by
  change MeasurePreserving _ lebesgueTorus3CZ _
  rw [← volume_eq_lebesgueTorus3CZ]
  exact volume_preserving_piFinSuccAbove (fun _ => SlaterCircle) 0

/-- Marginal mass in the last two coordinates in physical Lebesgue normalization. -/
def slaterMarginal (σ : Torus3 → ℝ) (t : AddCircle (2*Real.pi)) : ℝ :=
  ∫ y : Fin 2 → AddCircle (2*Real.pi), σ (slaterCoordinates.symm (t, y))

def slaterPrimitive (n : ℕ) (σ : Torus3 → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..s, (2*Real.pi / (n+1 : ℕ)) * slaterMarginal σ t

def slaterPhase (n : ℕ) (σ : Torus3 → ℝ) (x : Torus3) : ℝ :=
  slaterPrimitive n σ ((AddCircle.measurableEquivIoc (2*Real.pi) 0 (x 0)).val)

def slaterOrbital (n : ℕ) (σ : Torus3 → ℝ) (l : Fin (n+1)) (x : Torus3) : ℂ :=
  (Real.sqrt (σ x / (n+1 : ℕ)) : ℂ) *
    Complex.exp (((l.val : ℝ) * slaterPhase n σ x : ℝ) * Complex.I)

/-- The normalized spatial Slater determinant for one spin component. -/
def spatialSlater {N : ℕ} (φ : Fin N → Torus3 → ℂ) (X : Torus3N N) : ℂ :=
  (Real.sqrt (N.factorial:ℝ) : ℂ)⁻¹ * Matrix.det (fun i j : Fin N => φ i (X j))

/-- Normalized spin-polarized determinant in position and spin coordinates. -/
def slaterDeterminant (n q : ℕ) (hq : 0 < q) (σ : Torus3 → ℝ) (X : Torus3N (n+1))
    (spin : Fin (n+1) → Fin q) : ℂ :=
  if ∀ j, spin j = ⟨0, hq⟩ then
    spatialSlater (slaterOrbital n σ) X
  else 0

theorem slaterTrial_density_eq (n : ℕ) (σ : Torus3 → ℝ) (x : Torus3) (hx : 0 ≤ σ x) :
    ∑ l : Fin (n+1), ‖slaterOrbital n σ l x‖^2 = σ x := by
  simp only [slaterOrbital, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg hx (Nat.cast_nonneg _)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp




theorem PeriodicEnsemble.summable_weight (Γ : PeriodicEnsemble n q) : Summable Γ.weight := by
  by_contra h
  simpa [tsum_eq_zero_of_not_summable h] using Γ.weight_tsum

theorem ensembleKinetic_nonneg (Γ : PeriodicEnsemble n q) : 0 ≤ ensembleKinetic Γ :=
  tsum_nonneg fun a => mul_nonneg (Γ.weight_nonneg a) (by unfold H1AsTorus.kineticEnergy; positivity)

theorem vonNeumannEntropy_nonneg (Γ : PeriodicEnsemble n q) : 0 ≤ vonNeumannEntropy Γ := by
  refine tsum_nonneg fun a => Real.negMulLog_nonneg (Γ.weight_nonneg a) ?_
  rw [← Γ.weight_tsum]
  exact Γ.summable_weight.le_tsum a (fun j _ => Γ.weight_nonneg j)

private theorem potential_ae_lower_pair (w : AdmissiblePairInteraction) {n : ℕ}
    (i j : Fin (n+1)) (hij : j ≠ i) :
    ∀ᵐ X ∂lebesgueTorus3N (n+1), w.lowerBound ≤ w.pot (X i - X j) := by
  cases n with
  | zero => exact (hij (Fin.ext (by omega))).elim
  | succ n =>
    have : lebesgueTorus3.IsAddRightInvariant := by
      change lebesgueTorus3CZ.IsAddRightInvariant
      rw [← volume_eq_lebesgueTorus3CZ]
      infer_instance
    have h1 := (quasiMeasurePreserving_sub_of_right_invariant lebesgueTorus3 lebesgueTorus3).ae w.ae_ge
    have h2 := (Measure.quasiMeasurePreserving_fst (ν := lebesgueTorus3N n)).ae h1
    have h3 := (measurePreserving_torusSplitPair i j hij).quasiMeasurePreserving.ae h2
    have hidx : i.succAbove ((finSuccAboveEquiv i).symm ⟨j, hij⟩) = j :=
      congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨j, hij⟩)
    filter_upwards [h3] with X hX
    change w.lowerBound ≤ w.pot (X i - X (i.succAbove _)) at hX
    rwa [hidx] at hX

private theorem ensembleInteraction_lower (w : AdmissiblePairInteraction) (Γ : PeriodicEnsemble n q) :
    (∑ i : Fin (n+1), ∑ _j ∈ Finset.Ioi i, min w.lowerBound 0) ≤ ensembleInteraction w.pot Γ := by
  let m := min w.lowerBound 0
  let b := ∑ i : Fin (n+1), ∑ _j ∈ Finset.Ioi i, m
  have hm : m ≤ 0 := min_le_right .. 
  have hb : b ≤ 0 := Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => hm
  have h Γa (ha : ‖H1AsTorus.toL2As (N := n+1) (q := q) Γa‖ = 1) :
      b ≤ pairInteractionEnergy w.pot Γa := by
    let u := H1AsTorus.toL2 (N := n+1) (q := q) Γa
    have hu : ‖u‖ = 1 := ha
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    have hnorm := L2.inner_def (𝕜 := ℂ) u u
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at hnorm
    have hmass : ∫ X, ‖u X‖^2 ∂lebesgueTorus3N (n+1) = 1 := by
      rw [show (∫ X, ‖u X‖^2 ∂lebesgueTorus3N (n+1)) = ‖u‖^2 from
        Complex.ofReal_injective hnorm.symm, hu, one_pow]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j hj
    let f := fun X => w.pot (X i - X j) * ‖u X‖^2
    change m ≤ ∫ X, f X ∂lebesgueTorus3N (n+1)
    by_cases hf : Integrable f (lebesgueTorus3N (n+1))
    · calc m = ∫ X, m * ‖u X‖^2 ∂lebesgueTorus3N (n+1) := by rw [integral_const_mul, hmass, mul_one]
        _ ≤ _ := by
          apply integral_mono_ae (hi.const_mul m) hf
          filter_upwards [potential_ae_lower_pair w i j (Finset.mem_Ioi.mp hj).ne'] with X hX
          exact mul_le_mul_of_nonneg_right ((min_le_left ..).trans hX) (sq_nonneg _)
    · rw [integral_undef hf]; exact hm
  by_cases hs : Summable (fun a => Γ.weight a * pairInteractionEnergy w.pot (Γ.state a))
  · have hs' := Γ.summable_weight.mul_right b
    calc b = ∑' a, Γ.weight a * b := by rw [tsum_mul_right, Γ.weight_tsum, one_mul]
      _ ≤ _ := hs'.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left
        (h _ (Γ.orthonormal.norm_eq_one a)) (Γ.weight_nonneg a)) hs
  · exact hb.trans_eq (tsum_eq_zero_of_not_summable hs).symm

theorem liebFunctional_bddBelow (n q : ℕ) (w : AdmissiblePairInteraction) {lam : ℝ}
    (hlam : 0 ≤ lam) : ∃ c₀ : ℝ, ∀ σ : Lp ℝ 2 lebesgueTorus3,
      (c₀ : EReal) ≤ liebFunctional n q w.pot lam σ := by
  refine ⟨lam * (∑ i : Fin (n+1), ∑ _j ∈ Finset.Ioi i, min w.lowerBound 0), fun σ => ?_⟩
  apply le_sInf
  rintro _ ⟨Γ, _, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  simp only [NNReal.coe_zero, zero_mul, sub_zero]
  exact (mul_le_mul_of_nonneg_left (ensembleInteraction_lower w Γ) hlam).trans
    (le_add_of_nonneg_left (ensembleKinetic_nonneg Γ))

theorem ensembleDensity_integral (Γ : PeriodicEnsemble n q) :
    ∫ x, ensembleDensity Γ x ∂lebesgueTorus3 = (n+1 : ℕ) := by
  let v := fun a => H1AsTorus.toL2As (N := n+1) (q := q) (Γ.state a)
  let F := fun a x => Γ.weight a * periodicDensity (v a) x
  have hi (a) : Integrable (F a) lebesgueTorus3 := by
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v a).toL2)).mp (Lp.memLp (v a).toL2)
    have h' := (measurePreserving_torusSplit (n := n) 0).symm.integrable_comp_of_integrable h
    exact (h'.integral_prod_left.const_mul _).const_mul _
  have hmass (a) : (∫ x, F a x ∂lebesgueTorus3) = Γ.weight a * (n+1 : ℕ) := by
    rw [show F a = fun x => Γ.weight a * periodicDensity (v a) x from rfl, integral_const_mul,
      periodicDensity_integral, show ‖v a‖ = 1 from Γ.orthonormal.norm_eq_one a, one_pow, mul_one]
  have hpos (a x) : 0 ≤ F a x := mul_nonneg (Γ.weight_nonneg a)
    (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  have hs : Summable (fun a => ∫ x, ‖F a x‖ ∂lebesgueTorus3) := by
    simpa only [Real.norm_of_nonneg (hpos _ _), hmass] using Γ.summable_weight.mul_right ((n+1 : ℕ) : ℝ)
  change (∫ x, ∑' a, F a x ∂lebesgueTorus3) = _
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp only [hmass, tsum_mul_right, Γ.weight_tsum, one_mul]


theorem summable_freeOccupationWeights (n q : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun occ : {s : Finset ((Fin 3 → ℤ) × Fin q) // s.card = n+1} =>
      Real.exp (-t * (∑ k ∈ occ.val, freqSq k.1) / 2)) := by
  let r := t/4
  have hr : 0 < r := by dsimp [r]; positivity
  let f := fun k : Fin 3 → ℤ => Real.exp (-t * freqSq k / 2)
  have hf : Summable f := by
    apply (summable_inverse_freqSq_sq.mul_left ((Real.exp r / r)^2)).of_nonneg_of_le
      (fun k => (Real.exp_pos _).le)
    intro k
    let E := freqSq k
    have hE : 0 ≤ E := freqSq_nonneg _
    have h : Real.exp (-r*E) ≤ (Real.exp r/r) * (1+E)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), le_div_iff₀ hr]
      have hh : r*(1+E) ≤ Real.exp (r*(1+E)) := by linarith [Real.add_one_le_exp (r*(1+E))]
      have hh' := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-r*E)).le
      rw [← Real.exp_add, show -r*E+r*(1+E)=r by ring] at hh'
      linarith only [hh']
    have hs := pow_le_pow_left₀ (Real.exp_pos _).le h 2
    rw [mul_pow, ← Real.exp_nat_mul] at hs
    convert hs using 1
    dsimp [f, E, r]; congr 1; ring
  let g := fun k : (Fin 3 → ℤ) × Fin q => f k.1
  have hg : Summable g := by
    apply (summable_prod_of_nonneg (fun k => (Real.exp_pos _).le)).mpr
    refine ⟨fun k => (hasSum_fintype _).summable, ?_⟩
    simpa only [g, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hf.mul_left (q:ℝ)
  have hnorm : Summable (fun k => ‖g k‖) := by
    exact hg.norm
  apply ((summable_finsetProd_of_summable_norm hnorm).subtype (fun s => s.card = n+1)).congr
  intro occ
  change ∏ k ∈ occ.val, Real.exp (-t * freqSq k.1 / 2) = _
  rw [← Real.exp_sum]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]


private theorem slaterMarginal_integrable {σ : Torus3 → ℝ} (hσ : Integrable σ lebesgueTorus3) :
    Integrable (slaterMarginal σ) volume :=
  (slaterCoordinates_preserving.symm.integrable_comp_of_integrable hσ).integral_prod_left

private theorem slaterMarginal_integral {σ : Torus3 → ℝ} (hσ : Integrable σ lebesgueTorus3) :
    ∫ z, slaterMarginal σ z = ∫ x, σ x ∂lebesgueTorus3 := by
  have hi := slaterCoordinates_preserving.symm.integrable_comp_of_integrable hσ
  exact (integral_prod _ hi).symm.trans (slaterCoordinates_preserving.symm.integral_comp' σ)

private theorem slaterSpeed_integrable (n : ℕ) {σ : Torus3 → ℝ} (hσ : Integrable σ lebesgueTorus3) :
    IntervalIntegrable (fun t : ℝ => (2*Real.pi / (n+1 : ℕ)) * slaterMarginal σ t)
      volume 0 (2*Real.pi) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
  have h := (AddCircle.measurePreserving_mk (2*Real.pi) 0).integrable_comp_of_integrable
    ((slaterMarginal_integrable hσ).const_mul (2*Real.pi / (n+1 : ℕ)))
  rw [zero_add] at h
  exact h

private theorem slaterPrimitive_period (n : ℕ) {σ : Torus3 → ℝ} (hσ : Integrable σ lebesgueTorus3)
    (hmass : ∫ x, σ x ∂lebesgueTorus3 = (n+1 : ℕ)) :
    slaterPrimitive n σ (2*Real.pi) = 2*Real.pi := by
  rw [slaterPrimitive, intervalIntegral.integral_const_mul]
  have h := AddCircle.intervalIntegral_preimage (2*Real.pi) 0 (slaterMarginal σ)
  simp only [zero_add] at h
  rw [h, slaterMarginal_integral hσ, hmass]
  field_simp

theorem slaterPhase_measurable (n : ℕ) {σ : Torus3 → ℝ} (hσ : Integrable σ lebesgueTorus3) :
    Measurable (slaterPhase n σ) := by
  let I := Set.Ioc (0:ℝ) (0+2*Real.pi)
  have hp := (slaterSpeed_integrable n hσ).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) Set.left_mem_uIcc
  have hi : I ⊆ Set.uIcc 0 (2*Real.pi) := by
    rw [Set.uIcc_of_le (by positivity)]
    intro t ht
    exact ⟨ht.1.le, by simpa using ht.2⟩
  have hc : Continuous (fun y : I => slaterPrimitive n σ y.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hp.continuousOn.mono hi)
  exact hc.measurable.comp ((AddCircle.measurableEquivIoc (2*Real.pi) 0).measurable.comp (measurable_pi_apply 0))

private theorem slaterPhase_substitution (n : ℕ) {σ : Torus3 → ℝ}
    (hi : Integrable σ lebesgueTorus3) (hn : ∀ x, 0 ≤ σ x)
    (hmass : ∫ x, σ x ∂lebesgueTorus3 = (n+1 : ℕ)) (g : ℝ → ℂ) (hg : Continuous g)
    (hg1 : ∀ t, ‖g t‖ ≤ 1) :
    (∫ x, ((2*Real.pi / (n+1 : ℕ)) * σ x) • g (slaterPhase n σ x) ∂lebesgueTorus3) =
      ∫ t in (0:ℝ)..(2*Real.pi), g t := by
  let p := 2*Real.pi
  let c := p / (n+1 : ℕ)
  let θ := slaterPrimitive n σ
  let speed := fun t : ℝ => c * slaterMarginal σ t
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hc : 0 ≤ c := div_nonneg hp (Nat.cast_nonneg _)
  have hs : IntervalIntegrable speed volume 0 p := slaterSpeed_integrable n hi
  have hs0 (t) : 0 ≤ speed t := mul_nonneg hc (integral_nonneg fun _ => hn _)
  have ht : AbsolutelyContinuousOnInterval θ 0 p :=
    hs.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
  have hmono : MonotoneOn θ (Set.Icc 0 p) := by
    intro a ha b hb hab
    exact intervalIntegral.integral_mono_interval le_rfl ha.1 hab (.of_forall hs0)
      (hs.mono_set (by rw [Set.uIcc_of_le hb.1, Set.uIcc_of_le hp]; exact Set.Icc_subset_Icc le_rfl hb.2))
  let F := fun x => (c * σ x) • g (slaterPhase n σ x)
  have hF : Integrable F lebesgueTorus3 := by
    apply (hi.const_mul c).mono' ((hi.const_mul c).aestronglyMeasurable.smul
      (hg.measurable.comp (slaterPhase_measurable n hi)).aestronglyMeasurable)
    exact .of_forall fun x => by
      change ‖(c * σ x) • g (slaterPhase n σ x)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc (hn _))]
      exact mul_le_of_le_one_right (mul_nonneg hc (hn _)) (hg1 _)
  let G := fun z : SlaterCircle =>
    (c * slaterMarginal σ z) • g (θ ((AddCircle.measurableEquivIoc p 0 z).val))
  have hslice (z : SlaterCircle) : (∫ y, F (slaterCoordinates.symm (z,y))) = G z := by
    have hz (y : Fin 2 → SlaterCircle) : (slaterCoordinates.symm (z,y)) 0 = z := by
      change (Fin.insertNth (α := fun _ : Fin 3 => SlaterCircle) 0 z y) 0 = z
      simp
    simp only [F, slaterPhase, hz, G, integral_smul_const, integral_const_mul, slaterMarginal, θ, p]
  have hchart : ∫ x, F x ∂lebesgueTorus3 = ∫ z : SlaterCircle, G z := by
    apply (slaterCoordinates_preserving.symm.integral_comp' F).symm.trans
    apply (integral_prod _ (slaterCoordinates_preserving.symm.integrable_comp_of_integrable hF)).trans
    exact integral_congr_ae (.of_forall hslice)
  change (∫ x, F x ∂lebesgueTorus3) = _
  rw [hchart, ← AddCircle.intervalIntegral_preimage p 0 G, zero_add]
  have h0 : θ 0 = 0 := intervalIntegral.integral_same
  have hper : θ p = p := slaterPrimitive_period n hi hmass
  calc (∫ t in (0:ℝ)..p, G t) = ∫ t in (0:ℝ)..p, deriv θ t • g (θ t) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hs] with t hd ht'
        rw [Set.uIoc_of_le hp] at ht'
        have hrep : (AddCircle.measurableEquivIoc p 0 (t : SlaterCircle)).val = t :=
          congrArg Subtype.val (AddCircle.equivIoc_coe_eq (by simpa using ht'))
        have hder : deriv θ t = speed t := (hd ((Set.Icc_subset_uIcc) ⟨ht'.1.le, ht'.2⟩) 0
          Set.left_mem_uIcc).deriv
        simp only [G, hrep, hder, speed]
    _ = ∫ t in (0:ℝ)..p, g t := by
        simpa only [h0, hper] using ht.integral_deriv_smul_comp_of_monotoneOn hp hmono
          (hg.intervalIntegrable (θ 0) (θ p))


theorem slaterOrbital_memLp (n : ℕ) {σ : Torus3 → ℝ} (hm : Measurable σ)
    (hi : Integrable σ lebesgueTorus3) (hn : ∀ x, 0 ≤ σ x) (l : Fin (n+1)) :
    MemLp (slaterOrbital n σ l) 2 lebesgueTorus3 := by
  have hp := slaterPhase_measurable n hi
  have hφ : Measurable (slaterOrbital n σ l) := by unfold slaterOrbital; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).mpr
  simpa only [slaterOrbital, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hn _) (Nat.cast_nonneg _))] using
      hi.div_const ((n+1 : ℕ) : ℝ)

private theorem slaterOrbital_inner (n : ℕ) {σ : Torus3 → ℝ} (hn : ∀ x, 0 ≤ σ x)
    (i j : Fin (n+1)) (x : Torus3) :
    ((2*Real.pi : ℝ) : ℂ) * ⟪slaterOrbital n σ i x, slaterOrbital n σ j x⟫_ℂ =
      ((2*Real.pi/(n+1 : ℕ))*σ x) • Complex.exp (((j.val : ℂ)-i.val)*Complex.I*slaterPhase n σ x) := by
  let A := Real.sqrt (σ x / ((n:ℝ)+1))
  let θ := slaterPhase n σ x
  have hA : (A:ℂ)*(A:ℂ) = ((σ x / ((n:ℝ)+1) : ℝ) : ℂ) := by
    dsimp only [A]
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (div_nonneg (hn x) (by positivity))]
  rw [RCLike.inner_apply]
  unfold slaterOrbital
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Complex.real_smul]
  push_cast
  change _ * (A * Complex.exp ((j.val:ℂ)*θ*Complex.I) *
    (A * Complex.exp ((i.val:ℂ)*θ* -Complex.I))) = _
  rw [show A * Complex.exp ((j.val:ℂ)*θ*Complex.I) *
      (A * Complex.exp ((i.val:ℂ)*θ* -Complex.I)) =
    ((A:ℂ)*A) * (Complex.exp ((j.val:ℂ)*θ*Complex.I) * Complex.exp ((i.val:ℂ)*θ* -Complex.I)) by ring,
    hA, ← Complex.exp_add]
  push_cast
  dsimp [θ]
  rw [show (j.val:ℂ)*slaterPhase n σ x*Complex.I + (i.val:ℂ)*slaterPhase n σ x*(-Complex.I) =
    ((j.val:ℂ)-i.val)*Complex.I*slaterPhase n σ x by ring]
  ring

theorem slaterTrial_orthonormal (n : ℕ) {σ : Torus3 → ℝ} (hm : Measurable σ)
    (hi : Integrable σ lebesgueTorus3) (hn : ∀ x, 0 ≤ σ x)
    (hmass : ∫ x, σ x ∂lebesgueTorus3 = (n+1 : ℕ)) :
    Orthonormal ℂ (fun l => (slaterOrbital_memLp n hm hi hn l).toLp _) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  let k : ℤ := (j.val:ℤ) - i.val
  let g := fun t : ℝ => Complex.exp ((k:ℂ)*Complex.I*t)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hnorm (t) : ‖g t‖ ≤ 1 := by
    have harg : (k:ℂ)*Complex.I*t = (((k:ℝ)*t:ℝ) : ℂ)*Complex.I := by push_cast; ring
    change ‖Complex.exp ((k:ℂ)*Complex.I*t)‖ ≤ 1
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h := slaterPhase_substitution n hi hn hmass g hg hnorm
  rw [L2.inner_def]
  let F := fun x => ⟪slaterOrbital n σ i x, slaterOrbital n σ j x⟫_ℂ
  have hrep : (∫ x, ⟪(slaterOrbital_memLp n hm hi hn i).toLp _ x,
        (slaterOrbital_memLp n hm hi hn j).toLp _ x⟫_ℂ ∂lebesgueTorus3) = ∫ x, F x ∂lebesgueTorus3 := by
    apply integral_congr_ae
    filter_upwards [(slaterOrbital_memLp n hm hi hn i).coeFn_toLp,
      (slaterOrbital_memLp n hm hi hn j).coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [hrep]
  have hscaled : ((2*Real.pi : ℝ) : ℂ) * (∫ x, F x ∂lebesgueTorus3) = ∫ t in (0:ℝ)..(2*Real.pi), g t := by
    rw [← integral_const_mul, ← h]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    simpa only [F, g, k, Int.cast_sub, Int.cast_natCast] using (slaterOrbital_inner n hn i j x)
  have hp : ((2*Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (2*Real.pi:ℝ) ≠ 0 by positivity)
  apply mul_left_cancel₀ hp
  rw [hscaled]
  split_ifs with hij
  · subst j
    simp [g, k]
  · have hk : k ≠ 0 := by
      intro h
      apply hij
      apply Fin.ext
      exact_mod_cast (sub_eq_zero.mp h).symm
    have hk' : (k:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hk']
    have harg : (k:ℂ)*Complex.I*((2*Real.pi:ℝ):ℂ) = (k:ℂ)*(2*Real.pi*Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]; simp


abbrev freeParseval (N q : ℕ) :=
  (lebesgueToHaarL2Equiv N q).trans (parsevalEquivTorus3N N q)

def freeMode {N q : ℕ} (k : TorusMode N) (s : Fin N → Fin q) : L2Torus3N N q :=
  (freeParseval N q).symm (spinModeVector (k,s))

/-- Trace of the antisymmetric projection on the fixed ordered spatial Fourier mode. -/
def freeModeMultiplicity (N q : ℕ) (k : TorusMode N) : ℝ :=
  ∑ s : Fin N → Fin q, ‖(antisymmetricL2TorusSubspace ℂ N q).toSubmodule.orthogonalProjectionOnto
    (freeMode k s)‖ ^ 2

private theorem freeModeMultiplicity_le (N q : ℕ) (k : TorusMode N) :
    freeModeMultiplicity N q k ≤ Fintype.card (Fin N → Fin q) := by
  let V := (antisymmetricL2TorusSubspace ℂ N q).toSubmodule
  have hn (s : Fin N → Fin q) : ‖freeMode k s‖ = 1 := by
    rw [freeMode, LinearIsometryEquiv.norm_map, ← spinModeBasis_apply]
    exact (spinModeBasis N q).orthonormal.norm_eq_one _
  calc freeModeMultiplicity N q k ≤ ∑ s : Fin N → Fin q, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro s _
          have h := (V.norm_orthogonalProjectionOnto_apply_le (freeMode k s)).trans_eq (hn s)
          simpa only [one_pow] using (pow_le_pow_left₀ (norm_nonneg _) h 2)
    _ = _ := by simp

private theorem freeModeMultiplicity_bessel {N q : ℕ} {ι : Type} (v : ι → L2AsTorus N q)
    (hv : Orthonormal ℂ v) (s : Finset ι) (k : TorusMode N) :
    ∑ a ∈ s, ‖physicalFourierCoeff k (v a).val‖ ^ 2 ≤ freeModeMultiplicity N q k := by
  let V := (antisymmetricL2TorusSubspace ℂ N q).toSubmodule
  have hinner (a : ι) (spin : Fin N → Fin q) :
      ‖⟪v a, V.orthogonalProjectionOnto (freeMode k spin)⟫_ℂ‖ =
        ‖(physicalFourierCoeff k (v a).val) spin‖ := by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm]
    change ‖⟪(freeParseval N q).symm (spinModeVector (k,spin)), (v a).val⟫_ℂ‖ = _
    rw [← (freeParseval N q).inner_map_map, LinearIsometryEquiv.apply_symm_apply, inner_spinModeVector]
    rfl
  simp_rw [PiLp.norm_sq_eq_of_L2 _ (physicalFourierCoeff k (v _).val)]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro spin _
  simpa only [hinner] using (hv.sum_inner_products_le (s := s) (V.orthogonalProjectionOnto (freeMode k spin)))

private theorem summable_freeHeat (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun k : TorusMode N => Real.exp (-t * torusFreqSq k / 2) := by
  let m := 2*N+1
  let r := t / 2
  have hr : 0 < r := half_pos ht
  have h := H2As_to_L2As_singular_summable N 0 (r := (m:ℝ)) (by dsimp [m]; push_cast; linarith)
  apply (h.mul_left (Real.exp r * (m.factorial:ℝ) / r^m)).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro k
  let E := torusFreqSq k
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => freqSq_nonneg _
  have he : 0 < 1+E := by linarith
  have hpow := Real.pow_div_factorial_le_exp _ (mul_nonneg hr.le he.le) m
  change Real.exp (-t*E/2) ≤ _ * (1+E)^(-(m:ℝ))
  rw [Real.rpow_neg he.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos he _), le_div_iff₀ (pow_pos hr _)]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), mul_pow] at hpow
  have hh := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-r*E)).le
  rw [← mul_assoc (Real.exp (-r*E)) (Real.exp _) _, ← Real.exp_add, show -r*E+r*(1+E)=r by ring] at hh
  rw [show -t*E/2 = -r*E by dsimp [r]; ring]
  linarith only [hh]

private theorem summable_projectedHeat (N q : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun k : TorusMode N => Real.exp (-t * torusFreqSq k / 2) * freeModeMultiplicity N q k := by
  apply ((summable_freeHeat N ht).mul_right (Fintype.card (Fin N → Fin q):ℝ)).of_nonneg_of_le
  · intro k
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro k
    exact mul_le_mul_of_nonneg_left (freeModeMultiplicity_le N q k) (Real.exp_pos _).le

set_option maxHeartbeats 1600000 in
private theorem freeKinetic_spectral_mean {N q : ℕ} (u : H1AsTorus N q) :
    HasSum (fun k => (torusFreqSq k / 2) * ‖physicalFourierCoeff k (H1AsTorus.toL2 (N := N) (q := q) u)‖ ^ 2)
      (H1AsTorus.kineticEnergy u) := by
  let v := H1AsTorus.toL2 (N := N) (q := q) u
  have h1 := (H1Torus3N.hasSum_norm u.val).sub (hasSum_physicalFourierCoeff_sq v)
  have h := h1.mul_left (1/2:ℝ)
  have hd : ‖u.val‖^2 = ‖v‖^2 + ∑ a : Fin N × Fin 3, ‖H1AsTorus.d1 (q := q) a.1 a.2 u‖^2 := by
    change ‖u.val.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl
  rw [hd, add_sub_cancel_left, Fintype.sum_prod_type] at h
  apply h.congr_fun
  intro k
  change torusFreqSq k / 2 * ‖physicalFourierCoeff k v‖ ^ 2 =
    1/2 * ((1 + torusFreqSq k) * ‖physicalFourierCoeff k v‖^2 - ‖physicalFourierCoeff k v‖^2)
  ring

set_option maxHeartbeats 1600000 in
private theorem gibbs_freeHeat_sum {t : ℝ} (ht : 0 < t) (Γ : PeriodicEnsemble n q) :
    let Z := ∑' k : TorusMode (n+1), Real.exp (-t*torusFreqSq k/2) * freeModeMultiplicity (n+1) q k
    Summable (fun a => Real.exp (-t*H1AsTorus.kineticEnergy (Γ.state a))) ∧
      ∑' a, Real.exp (-t*H1AsTorus.kineticEnergy (Γ.state a)) ≤ Z := by
  classical
  let N := n+1
  let ψ := fun a => H1AsTorus.toL2As (N := n+1) (q := q) (Γ.state a)
  let e := fun a => H1AsTorus.kineticEnergy (Γ.state a)
  let E := fun k : TorusMode N => torusFreqSq k / 2
  let p := fun a (k : TorusMode N) => ‖physicalFourierCoeff k (ψ a).val‖^2
  let g := fun k => Real.exp (-t*E k)
  have hE (k) : 0 ≤ E k := div_nonneg (Finset.sum_nonneg fun _ _ => freqSq_nonneg _) (by norm_num)
  have hmass (a) : HasSum (p a) 1 := by
    have h := hasSum_physicalFourierCoeff_sq (ψ a).val
    simpa only [show ‖(ψ a).val‖ = 1 from Γ.orthonormal.norm_eq_one a, one_pow] using h
  have henergy (a) : HasSum (fun k => E k * p a k) (e a) := freeKinetic_spectral_mean _
  have hgp (a) : Summable (fun k => g k * p a k) := by
    apply (hmass a).summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    intro k
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hE k)))
  have hj (a) : Real.exp (-t*e a) ≤ ∑' k, g k * p a k := by
    let A := Real.exp (-t*e a)
    have hl := ((hmass a).mul_left (1+t*e a)).sub ((henergy a).mul_left t)
    have htang : HasSum (fun k => A * (((1+t*e a)*p a k) - t*(E k*p a k))) A := by
      convert hl.mul_left A using 1
      ring
    apply hasSum_le _ htang (hgp a).hasSum
    intro k
    have htan := Real.add_one_le_exp (t*e a - t*E k)
    have hleft := mul_le_mul_of_nonneg_left htan (Real.exp_pos (-t*e a)).le
    rw [← Real.exp_add, show -t*e a+(t*e a-t*E k) = -t*E k by ring] at hleft
    change Real.exp (-t*e a) * _ ≤ Real.exp (-t*E k) * p a k
    calc _ = (Real.exp (-t*e a) * (t*e a - t*E k+1)) * p a k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hleft (sq_nonneg _)
  have hz := summable_projectedHeat N q ht
  have hfin (s : Finset Γ.index) : ∑ a ∈ s, Real.exp (-t*e a) ≤
      ∑' k : TorusMode N, Real.exp (-t*torusFreqSq k/2)*freeModeMultiplicity N q k := by
    have hsp := hasSum_sum (s := s) (fun a _ => (hgp a).hasSum)
    refine (Finset.sum_le_sum fun a _ => hj a).trans (hasSum_le (fun k => ?_) hsp hz.hasSum)
    rw [← Finset.mul_sum]
    dsimp only [g, E]
    rw [show -t*(torusFreqSq k/2) = -t*torusFreqSq k/2 by ring]
    exact mul_le_mul_of_nonneg_left (freeModeMultiplicity_bessel ψ Γ.orthonormal s k) (Real.exp_pos _).le
  exact ⟨summable_of_sum_le (fun a => (Real.exp_pos _).le) hfin,
    Real.tsum_le_of_sum_le (fun a => (Real.exp_pos _).le) hfin⟩

/-- Logarithm of the physical free heat trace restricted to antisymmetric states.
The Fourier diagonal of the trace includes the antisymmetric projection on both position and spin. -/
def freePartitionLog (n q : ℕ) (t : ℝ) : ℝ :=
  Real.log (∑' k : TorusMode (n+1), Real.exp (-t*torusFreqSq k/2) * freeModeMultiplicity (n+1) q k)

theorem entropy_le_kinetic_add_const (n q : ℕ) {β₀ : ℝ} (hβ0 : 0 < β₀) (Γ : PeriodicEnsemble n q) :
    vonNeumannEntropy Γ ≤ (β₀/2) * ensembleKinetic Γ + freePartitionLog n q (β₀/2) := by
  let t := β₀/2
  let E := fun a => H1AsTorus.kineticEnergy (Γ.state a)
  let z := fun a => Real.exp (-t*E a)
  let Z := ∑' k : TorusMode (n+1), Real.exp (-t*torusFreqSq k/2) * freeModeMultiplicity (n+1) q k
  obtain ⟨hz, hzle⟩ := gibbs_freeHeat_sum (half_pos hβ0) Γ
  have hne : Nonempty Γ.index := by
    by_contra! h
    let _ : IsEmpty Γ.index := h
    simpa using Γ.weight_tsum
  have hZ : 0 < Z :=
    ((Real.exp_pos _).trans_le (hz.le_tsum hne.some (fun _ _ => (Real.exp_pos _).le))).trans_le hzle
  have hw := Γ.summable_weight
  let B := fun a => (t*(Γ.weight a*E a) + Γ.weight a*Real.log Z) + z a / Z - Γ.weight a
  have hB : HasSum B (t*ensembleKinetic Γ + Real.log Z + (∑' a, z a)/Z - 1) := by
    have hw' : HasSum Γ.weight 1 := hw.hasSum_iff.mpr Γ.weight_tsum
    have h := (((Γ.kinetic_summable.hasSum.mul_left t).add (hw'.mul_right (Real.log Z))).add
      (hz.hasSum.mul_right Z⁻¹)).sub hw'
    change Summable z at hz
    dsimp only [B, ensembleKinetic, z, E, t] at *
    simpa only [one_mul, div_eq_mul_inv] using h
  have hterm (a) : Real.negMulLog (Γ.weight a) ≤ B a := by
    let w := Γ.weight a
    have hw0 : 0 ≤ w := Γ.weight_nonneg a
    have hq : 0 < z a/Z := div_pos (Real.exp_pos _) hZ
    change Real.negMulLog w ≤ t*(w*E a) + w*Real.log Z + z a/Z - w
    rcases hw0.eq_or_lt with h0 | hpos
    · simp [← h0, hq.le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hq hpos)
      rw [Real.log_div hq.ne' hpos.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne',
        show Real.log (z a) = -t*E a from Real.log_exp _] at hlog
      have hb := mul_le_mul_of_nonneg_right hlog hpos.le
      rw [sub_mul (z a / Z / w) 1, div_mul_cancel₀ _ hpos.ne', one_mul] at hb
      unfold Real.negMulLog
      linarith
  have hpos (a) : 0 ≤ Real.negMulLog (Γ.weight a) := Real.negMulLog_nonneg (Γ.weight_nonneg a)
    ((hw.le_tsum _ (fun i _ => Γ.weight_nonneg i)).trans_eq Γ.weight_tsum)
  have h := hasSum_le hterm (hB.summable.of_nonneg_of_le hpos hterm).hasSum hB
  have hc : (∑' a, z a)/Z ≤ 1 := (div_le_one hZ).mpr hzle
  change (∑' a, Real.negMulLog (Γ.weight a)) ≤ t * ensembleKinetic Γ + Real.log Z
  linarith only [h, hc]

theorem gibbs_freeEnergy_kinetic_lower (n q : ℕ) {β₀ : ℝ} (hβ0 : 0 < β₀)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (t : ℝ≥0), (t:ℝ) ≤ β₀⁻¹ → ∀ Γ : PeriodicEnsemble n q,
      ensembleKinetic Γ / 2 - C₀ ≤
        ensembleKinetic Γ + lam * ensembleInteraction w.shifted Γ - (t:ℝ) * vonNeumannEntropy Γ := by
  let z := freePartitionLog n q (β₀/2)
  refine ⟨β₀⁻¹ * max z 0, mul_nonneg (inv_nonneg.mpr hβ0.le) (le_max_right ..), ?_⟩
  intro t ht Γ
  have hs := entropy_le_kinetic_add_const n q hβ0 Γ
  have he := mul_le_mul_of_nonneg_left hs t.coe_nonneg
  have hT : (t:ℝ)*β₀ ≤ 1 := (le_div_iff₀ hβ0).mp (by simpa only [one_div] using ht)
  have hW : 0 ≤ ensembleInteraction w.shifted Γ := by
    apply tsum_nonneg
    intro a
    exact mul_nonneg (Γ.weight_nonneg a) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      integral_nonneg_of_ae ((potential_ae_lower_pair w i j (Finset.mem_Ioi.mp hj).ne').mono
        fun X hX => mul_nonneg (sub_nonneg.mpr hX) (sq_nonneg _)))
  have hc : (t:ℝ)*z ≤ β₀⁻¹*max z 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) t.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right ht (le_max_right ..))
  change (t:ℝ)*vonNeumannEntropy Γ ≤ (t:ℝ)*(β₀/2 * ensembleKinetic Γ + z) at he
  nlinarith [mul_nonneg hlam hW, mul_nonneg (sub_nonneg.mpr hT) (ensembleKinetic_nonneg Γ)]


private def tensorOrbitals {ι : Type} {m : ℕ} (φ : ι → Torus3 → ℂ) (l : Fin m → ι)
    (X : Torus3N m) : ℂ := ∏ j, φ (l j) (X j)

private theorem tensorOrbitals_memLp {ι : Type} {m : ℕ} {φ : ι → Torus3 → ℂ}
    (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3) (l : Fin m → ι) :
    MemLp (tensorOrbitals φ l) 2 (lebesgueTorus3N m) := by
  have hmeas : Measurable (tensorOrbitals φ l) := Finset.measurable_prod _ fun i _ =>
    (hφ _).comp (measurable_pi_apply i)
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  simp only [tensorOrbitals, norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ => lebesgueTorus3) (fun i =>
    (memLp_two_iff_integrable_sq_norm (hφ _).aestronglyMeasurable).mp (hi (l i)))

private theorem tensorOrbitals_orthonormal {ι : Type} [DecidableEq ι] (m : ℕ)
    {φ : ι → Torus3 → ℂ} (hφ : ∀ i, Measurable (φ i))
    (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3) (ho : Orthonormal ℂ (fun i => (hi i).toLp _)) :
    Orthonormal ℂ (fun l : Fin m → ι => (tensorOrbitals_memLp hφ hi l).toLp _) := by
  classical
  rw [orthonormal_iff_ite]
  intro l r
  rw [L2.inner_def]
  have hrep : (∫ X, ⟪(tensorOrbitals_memLp hφ hi l).toLp _ X,
      (tensorOrbitals_memLp hφ hi r).toLp _ X⟫_ℂ ∂lebesgueTorus3N m) =
      ∫ X, ∏ i, ⟪φ (l i) (X i), φ (r i) (X i)⟫_ℂ ∂lebesgueTorus3N m := by
    apply integral_congr_ae
    filter_upwards [(tensorOrbitals_memLp hφ hi l).coeFn_toLp, (tensorOrbitals_memLp hφ hi r).coeFn_toLp] with X hl hr
    simp only [hl, hr, tensorOrbitals, RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
  rw [hrep, lebesgueTorus3N, integral_fintype_prod_eq_prod (fun i x => ⟪φ (l i) x, φ (r i) x⟫_ℂ)]
  have hcoord (a b : ι) : (∫ x, ⟪φ a x, φ b x⟫_ℂ ∂lebesgueTorus3) = if a=b then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp ho, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hi a).coeFn_toLp, (hi b).coeFn_toLp] with x h₁ h₂ using by rw [h₁, h₂]
  simp_rw [hcoord]
  by_cases heq : l = r
  · simp [heq]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp heq
    rw [ite_eq_right heq]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem spectatorTuple_injective (n : ℕ) :
    Function.Injective (fun π : Equiv.Perm (Fin (n+1)) => fun i : Fin n => π i.succ) := by
  intro π τ h
  have hh (j : Fin n) := congrFun h j
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => hh j) i
  by_contra hn
  obtain ⟨k, hk⟩ := τ.surjective (π 0)
  refine Fin.cases (motive := fun k => τ k = π 0 → False) (fun he => hn he.symm) (fun j he => ?_) k hk
  exact Fin.succ_ne_zero j (π.injective ((hh j).trans he))

private def slaterSign {N : ℕ} (π : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)

private theorem slaterSign_norm {N : ℕ} (π : Equiv.Perm (Fin N)) : ‖slaterSign π‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [slaterSign, h]

private theorem spatialSlater_expansion {N : ℕ} (φ : Fin N → Torus3 → ℂ) (X : Torus3N N) :
    spatialSlater φ X = ∑ π : Equiv.Perm (Fin N),
      ((Real.sqrt (N.factorial:ℝ) : ℂ)⁻¹ * slaterSign π) * tensorOrbitals φ π X := by
  unfold spatialSlater
  rw [Matrix.det_apply' (fun i j : Fin N => φ i (X j))]
  simp only [ Finset.mul_sum, tensorOrbitals, slaterSign, mul_assoc]

private theorem spatialSlater_memLp {N : ℕ} {φ : Fin N → Torus3 → ℂ}
    (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3) :
    MemLp (spatialSlater φ) 2 (lebesgueTorus3N N) := by
  simp_rw [funext (spatialSlater_expansion φ)]
  exact memLp_finsetSum Finset.univ (fun (π : Equiv.Perm (Fin N)) _ =>
    (tensorOrbitals_memLp hφ hi (π : Fin N → Fin N)).const_mul _)

private theorem norm_sq_integral_of_toLp {α : Type} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℂ 2 μ) : (∫ x, ‖v x‖^2 ∂μ) = ‖v‖^2 := by
  have h := L2.inner_def (𝕜 := ℂ) v v
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  exact Complex.ofReal_injective h.symm

private theorem orthonormal_family_sum_sq {α κ : Type} [MeasurableSpace α] {μ : Measure α} [Fintype κ]
    (φ : κ → α → ℂ) (hi : ∀ i, MemLp (φ i) 2 μ)
    (ho : Orthonormal ℂ (fun i => (hi i).toLp _)) (c : κ → ℂ) :
    (∫ x, ‖∑ a, c a * φ a x‖^2 ∂μ) = ∑ a, ‖c a‖^2 := by
  let v := fun a => (hi a).toLp _
  let V := ∑ a, c a • v a
  have hV : ⇑V =ᵐ[μ] fun x => ∑ a, c a * φ a x := by
    have h' (a) : ⇑(c a • v a) =ᵐ[μ] fun x => c a * φ a x := by
      filter_upwards [Lp.coeFn_smul (c a) (v a), (hi a).coeFn_toLp] with x h₁ h₂
      exact h₁.trans (congrArg (c a * ·) h₂)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun a => c a • v a), ae_all_iff.mpr h'] with x hx hall
    exact hx.trans (Finset.sum_congr rfl fun a _ => hall a)
  calc _ = ∫ x, ‖V x‖^2 ∂μ := integral_congr_ae (hV.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h.symm)
    _ = ‖V‖^2 := norm_sq_integral_of_toLp V
    _ = _ := by
      have h := ho.inner_sum c c Finset.univ
      rw [inner_self_eq_norm_sq_to_K] at h
      simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, ← Complex.ofReal_sum, ← RCLike.ofReal_pow] at h
      exact Complex.ofReal_injective h

private theorem orthonormal_tensor_sum_sq {m : ℕ} {ι κ : Type} [Fintype κ]
    (φ : ι → Torus3 → ℂ) (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3)
    (ho : Orthonormal ℂ (fun i => (hi i).toLp _))
    (l : κ → Fin m → ι) (hl : Function.Injective l) (c : κ → ℂ) :
    (∫ X, ‖∑ a, c a * tensorOrbitals φ (l a) X‖^2 ∂lebesgueTorus3N m) = ∑ a, ‖c a‖^2 := by
  classical
  exact orthonormal_family_sum_sq (fun a => tensorOrbitals φ (l a))
    (fun a => tensorOrbitals_memLp hφ hi (l a)) ((tensorOrbitals_orthonormal m hφ hi ho).comp l hl) c

private theorem spatialSlater_slice_sq {n : ℕ} {φ : Fin (n+1) → Torus3 → ℂ}
    (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3)
    (ho : Orthonormal ℂ (fun i => (hi i).toLp _)) (x : Torus3) {d : ℝ}
    (hd : ∀ i, ‖φ i x‖^2 = d) :
    ∫ Y, ‖spatialSlater φ (Fin.cons x Y)‖^2 ∂lebesgueTorus3N n = d := by
  let A := (Real.sqrt ((n+1).factorial:ℝ) : ℂ)⁻¹
  let c := fun π : Equiv.Perm (Fin (n+1)) => A * slaterSign π * φ (π 0) x
  let l := fun π : Equiv.Perm (Fin (n+1)) => fun i : Fin n => π i.succ
  have hexp (Y : Torus3N n) : spatialSlater φ (Fin.cons x Y) = ∑ π, c π * tensorOrbitals φ (l π) Y := by
    rw [spatialSlater_expansion]
    apply Finset.sum_congr rfl
    intro π _
    simp only [c, A, l, tensorOrbitals, Fin.prod_univ_succ (fun j : Fin (n+1) => φ (π j) (Fin.cons (α := fun _ : Fin (n+1) => Torus3) x Y j)),
      Fin.cons_zero, Fin.cons_succ, mul_assoc]
  simp_rw [hexp]
  rw [orthonormal_tensor_sum_sq φ hφ hi ho l (spectatorTuple_injective n) c]
  have hA : ‖A‖^2 = ((n+1).factorial:ℝ)⁻¹ := by
    simp only [A, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [c, norm_mul, mul_pow, slaterSign_norm, mul_one, hd, hA, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem spatialSlater_perm {N : ℕ} (φ : Fin N → Torus3 → ℂ) (π : Equiv.Perm (Fin N))
    (X : Torus3N N) : spatialSlater φ (X ∘ π) = slaterSign π * spatialSlater φ X := by
  let M : Matrix (Fin N) (Fin N) ℂ := fun i j => φ i (X j)
  change _ * (M.submatrix id π).det = _ * (_ * M.det)
  rw [Matrix.det_permute']
  dsimp only [slaterSign]
  ring

def spinSlaterWave {N q : ℕ} (hq : 0 < q) (φ : Fin N → Torus3 → ℂ)
    (X : Torus3N N) : SpinSpace N q :=
  EuclideanSpace.single (fun _ => ⟨0,hq⟩) (spatialSlater φ X)

private theorem spinSlaterWave_norm {N q : ℕ} (hq : 0 < q) (φ : Fin N → Torus3 → ℂ)
    (X : Torus3N N) : ‖spinSlaterWave hq φ X‖ = ‖spatialSlater φ X‖ :=
  PiLp.norm_single 2 _ _ _

theorem spinSlater_memLp {N q : ℕ} (hq : 0 < q) {φ : Fin N → Torus3 → ℂ}
    (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3) :
    MemLp (spinSlaterWave hq φ) 2 (lebesgueTorus3N N) :=
by
  convert (spatialSlater_memLp hφ hi).continuousLinearMap_comp
    ((PiLp.singleLI (𝕜 := ℂ) 2 (fun _ : Fin N → Fin q => ℂ) (fun _ => ⟨0,hq⟩)).toContinuousLinearMap) using 1
  funext X
  exact (PiLp.singleLI_apply ..).symm

theorem spinSlater_mem_antisymmetric {N q : ℕ} (hq : 0 < q) {φ : Fin N → Torus3 → ℂ}
    (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3) :
    (spinSlater_memLp hq hφ hi).toLp _ ∈ antisymmetricL2TorusSubspace ℂ N q := by
  classical
  let u := (spinSlater_memLp hq hφ hi).toLp _
  have hu : ⇑u =ᵐ[lebesgueTorus3N N] spinSlaterWave hq φ := (spinSlater_memLp hq hφ hi).coeFn_toLp
  simp only [antisymmetricL2TorusSubspace, ClosedSubmodule.mem_iInf]
  intro π
  apply sub_eq_zero.mpr
  let S := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (π.arrowCongr (Equiv.refl (Fin q)))
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => Torus3) π.symm
  let he := measurePreserving_piCongrLeft (fun _ : Fin N => lebesgueTorus3) π.symm
  let v := Lp.compMeasurePreserving e he u
  change S.toContinuousLinearMap.compLpL 2 _ v = slaterSign π • u
  apply Lp.ext
  filter_upwards [S.toContinuousLinearMap.coeFn_compLpL v, Lp.coeFn_compMeasurePreserving u he,
    he.quasiMeasurePreserving.ae hu, Lp.coeFn_smul (slaterSign π) u, hu] with X hs hv heq hs' hX
  refine hs.trans (Eq.trans ?_ hs'.symm)
  change S (v X) = slaterSign π • u X
  change v X = u (e X) at hv
  change u (e X) = spinSlaterWave hq φ (e X) at heq
  rw [hv, heq, hX]
  have hπ : e X = X ∘ π := by
    funext j
    obtain ⟨a, rfl⟩ := π.symm.surjective j
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [hπ]
  ext spin
  let s₀ : Fin N → Fin q := fun _ => ⟨0,hq⟩
  change (spinSlaterWave hq φ (X ∘ π)) ((π.arrowCongr (Equiv.refl (Fin q))).symm spin) =
    slaterSign π * (spinSlaterWave hq φ X) spin
  simp only [spinSlaterWave, PiLp.single_apply, spatialSlater_perm]
  by_cases hspin : spin = s₀
  · subst spin
    have hfix : (π.arrowCongr (Equiv.refl (Fin q))).symm s₀ = s₀ := rfl
    rw [ite_eq_left hfix, ite_eq_left rfl]
  · have hne : (π.arrowCongr (Equiv.refl (Fin q))).symm spin ≠ s₀ := by
      intro h
      apply hspin
      exact (π.arrowCongr (Equiv.refl (Fin q))).symm.injective h
    rw [ite_eq_right hne, ite_eq_right hspin, mul_zero]

def slaterTrialL2State (n q : ℕ) (hq : 0 < q) {σ : Torus3 → ℝ} (hm : Measurable σ)
    (hi : Integrable σ lebesgueTorus3) (hn : ∀ x, 0 ≤ σ x) : L2AsTorus (n+1) q := by
  let φ := slaterOrbital n σ
  have hφ (l) : Measurable (φ l) := by
    have hp := slaterPhase_measurable n hi
    change Measurable (slaterOrbital n σ l)
    unfold slaterOrbital
    fun_prop
  exact ⟨(spinSlater_memLp hq hφ (slaterOrbital_memLp n hm hi hn)).toLp _,
    spinSlater_mem_antisymmetric hq hφ (slaterOrbital_memLp n hm hi hn)⟩

theorem slaterTrialL2State_density (n q : ℕ) (hq : 0 < q) {σ : Torus3 → ℝ} (hm : Measurable σ)
    (hi : Integrable σ lebesgueTorus3) (hn : ∀ x, 0 ≤ σ x) (hmass : ∫ x, σ x ∂lebesgueTorus3 = (n+1:ℕ)) :
    periodicDensity (slaterTrialL2State n q hq hm hi hn) =ᵐ[lebesgueTorus3] σ := by
  let φ := slaterOrbital n σ
  have hφ (l) : Measurable (φ l) := by
    have hp := slaterPhase_measurable n hi
    change Measurable (slaterOrbital n σ l)
    unfold slaterOrbital
    fun_prop
  let ψ := slaterTrialL2State n q hq hm hi hn
  have hre : ⇑ψ.toL2 =ᵐ[lebesgueTorus3N (n+1)] spinSlaterWave hq φ :=
    (spinSlater_memLp hq hφ (slaterOrbital_memLp n hm hi hn)).coeFn_toLp
  have hs := (measurePreserving_torusSplit (n := n) 0).symm.quasiMeasurePreserving.ae hre
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with x hx
  have hd (l) : ‖φ l x‖^2 = σ x / (n+1:ℕ) := by
    simp only [φ, slaterOrbital, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hn x) (Nat.cast_nonneg _))]
  change ((n+1:ℕ):ℝ) * (∫ Y, ‖ψ.toL2 ((torusSplit 0).symm (x,Y))‖^2 ∂lebesgueTorus3N n) = σ x
  have hrep : (∫ Y, ‖ψ.toL2 ((torusSplit 0).symm (x,Y))‖^2 ∂lebesgueTorus3N n) =
      ∫ Y, ‖spatialSlater φ (Fin.cons x Y)‖^2 ∂lebesgueTorus3N n := by
    apply integral_congr_ae
    filter_upwards [hx] with Y hY
    change ψ.toL2 ((torusSplit 0).symm (x,Y)) = spinSlaterWave hq φ ((torusSplit 0).symm (x,Y)) at hY
    rw [hY, spinSlaterWave_norm]
    change ‖spatialSlater φ (Fin.insertNth (α := fun _ : Fin (n+1) => Torus3) 0 x Y)‖^2 = _
    rw [Fin.insertNth_zero']
  rw [hrep, spatialSlater_slice_sq hφ (slaterOrbital_memLp n hm hi hn) (slaterTrial_orthonormal n hm hi hn hmass) x hd]
  field_simp


theorem slaterTrialL2State_norm (n q : ℕ) (hq : 0 < q) {σ : Torus3 → ℝ} (hm : Measurable σ)
    (hi : Integrable σ lebesgueTorus3) (hn : ∀ x, 0 ≤ σ x) (hmass : ∫ x, σ x ∂lebesgueTorus3 = (n+1:ℕ)) :
    ‖slaterTrialL2State n q hq hm hi hn‖ = 1 := by
  let u := slaterTrialL2State n q hq hm hi hn
  have h := integral_congr_ae (slaterTrialL2State_density n q hq hm hi hn hmass)
  rw [periodicDensity_integral, hmass] at h
  change ((n+1:ℕ):ℝ)*‖u‖^2 = ((n+1:ℕ):ℝ) at h
  have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hsq : ‖u‖^2 = 1 := mul_left_cancel₀ hp.ne' (h.trans (mul_one _).symm)
  nlinarith [norm_nonneg u]

theorem spinSlaterWave_apply (n q : ℕ) (hq : 0 < q) (σ : Torus3 → ℝ) (X : Torus3N (n+1))
    (s : Fin (n+1) → Fin q) :
    spinSlaterWave hq (slaterOrbital n σ) X s = slaterDeterminant n q hq σ X s := by
  simp only [spinSlaterWave, EuclideanSpace.single, PiLp.single_apply, slaterDeterminant, funext_iff]

def PeriodicEnsemble.pure {n q : ℕ} (u : H1AsTorus (n+1) q)
    (hu : ‖H1AsTorus.toL2As (N := n+1) (q := q) u‖ = 1) : PeriodicEnsemble n q where
  index := Unit
  weight := fun _ => 1
  weight_nonneg := fun _ => zero_le_one
  weight_tsum := by simp
  state := fun _ => u
  orthonormal := ⟨fun _ => hu, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  kinetic_summable := (hasSum_fintype _).summable

theorem gibbsFreeEnergy_lt_top_iff_representable (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ)
    (t : ℝ≥0) (σ : Lp ℝ 2 lebesgueTorus3) :
    gibbsFreeEnergy n q w lam t σ < ⊤ ↔ ∃ Γ : PeriodicEnsemble n q, ensembleDensity Γ =ᵐ[lebesgueTorus3] σ := by
  constructor
  · intro h
    by_contra hn
    exact h.ne (gibbsFreeEnergy_eq_top_of_not_representable n q w lam t σ hn)
  · rintro ⟨Γ, hΓ⟩
    exact (gibbsFreeEnergy_le_trial w lam t Γ hΓ).trans_lt (EReal.coe_lt_top _)

theorem gibbsFreeEnergy_eq_top_of_mass_ne (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ)
    (t : ℝ≥0) (σ : Lp ℝ 2 lebesgueTorus3) (hσ : (∫ x, σ x ∂lebesgueTorus3) ≠ (n+1 : ℕ)) :
    gibbsFreeEnergy n q w lam t σ = ⊤ := by
  apply gibbsFreeEnergy_eq_top_of_not_representable
  rintro ⟨Γ, hΓ⟩
  exact hσ ((integral_congr_ae hΓ.symm).trans (ensembleDensity_integral Γ))

theorem gibbsFreeEnergy_le_pure (w : Torus3 → ℝ) (lam : ℝ) (t : ℝ≥0)
    {σ : Lp ℝ 2 lebesgueTorus3} (u : H1AsTorus (n+1) q)
    (hu : ‖H1AsTorus.toL2As (N := n+1) (q := q) u‖ = 1)
    (hσ : periodicDensity (H1AsTorus.toL2As (N := n+1) (q := q) u) =ᵐ[lebesgueTorus3] σ) :
    gibbsFreeEnergy n q w lam t σ ≤ ((H1AsTorus.kineticEnergy u + lam*pairInteractionEnergy w u : ℝ) : EReal) := by
  let Γ := PeriodicEnsemble.pure u hu
  have hd : ensembleDensity Γ =ᵐ[lebesgueTorus3] σ := by
    refine Filter.EventuallyEq.trans (.of_forall fun x => ?_) hσ
    change (∑' _a : Unit, (1:ℝ) * periodicDensity (H1AsTorus.toL2As (N := n+1) (q := q) u) x) = _
    simp
  simpa [Γ, PeriodicEnsemble.pure, ensembleKinetic, ensembleInteraction, vonNeumannEntropy] using
    gibbsFreeEnergy_le_trial w lam t Γ hd


open scoped Topology

private theorem torusInvariant : lebesgueTorus3.IsAddRightInvariant := by
  change lebesgueTorus3CZ.IsAddRightInvariant
  rw [← volume_eq_lebesgueTorus3CZ]; infer_instance

private theorem manyTorusInvariant (N : ℕ) : (lebesgueTorus3N N).IsAddRightInvariant := by
  let := torusInvariant
  unfold lebesgueTorus3N
  infer_instance

private def translateMany {N q : ℕ} (h : Torus3N N) : L2Torus3N N q →ₗᵢ[ℂ] L2Torus3N N q :=
  let _ := manyTorusInvariant N
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right (lebesgueTorus3N N) h)

private theorem translateMany_ae {N q : ℕ} (h : Torus3N N) (v : L2Torus3N N q) :
    ⇑(translateMany h v) =ᵐ[lebesgueTorus3N N] fun X => v (X+h) :=
  let _ := manyTorusInvariant N
  Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right (lebesgueTorus3N N) h)

private theorem freeMode_ae {N q : ℕ} (k : TorusMode N) (s : Fin N → Fin q) :
    ⇑(freeMode k s) =ᵐ[lebesgueTorus3N N] fun X =>
      (Real.sqrt (torusVol^N))⁻¹ • (characterN k X • EuclideanSpace.single s (1:ℂ)) := by
  let u := freeMode k s
  have hu : lebesgueToHaarL2Equiv N q u = (parsevalEquivTorus3N N q).symm (spinModeVector (k,s)) := by
    exact (lebesgueToHaarL2Equiv N q).apply_symm_apply _
  have hac : ae (lebesgueTorus3N N) ≤ ae (haarTorus3N N) := by
    rw [lebesgueTorus3N_eq_smul_haarTorus3N]
    exact fun _ h => Measure.ae_smul_measure h _
  apply Filter.Eventually.filter_mono hac
  have h := lebesgueToHaarL2Equiv_ae u
  rw [hu] at h
  filter_upwards [h, parsevalN_single_ae k (EuclideanSpace.single s (1:ℂ))] with X hx hy
  change u X = _
  change ((parsevalEquivTorus3N N q).symm (spinModeVector (k,s))) X = _ at hy
  rw [← hy, hx, inv_smul_smul₀ (ne_of_gt (Real.sqrt_pos.mpr (pow_pos torusVol_pos _)))]

private theorem char3_add_arg (k : Fin 3 → ℤ) (x h : Torus3) :
    char3 k (x+h) = char3 k x * char3 k h := by
  simp [char3, fourier_apply, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem characterN_add {N : ℕ} (k : TorusMode N) (X h : Torus3N N) :
    characterN k (X+h) = characterN k X * characterN k h := by
  simp only [characterN, Pi.add_apply, char3_add_arg, Finset.prod_mul_distrib]

private theorem translateMany_freeMode {N q : ℕ} (h : Torus3N N) (k : TorusMode N) (s : Fin N → Fin q) :
    translateMany h (freeMode k s) = characterN k h • freeMode k s := by
  let := manyTorusInvariant N
  let e := freeMode k s
  apply Lp.ext
  filter_upwards [translateMany_ae h e, Lp.coeFn_smul (characterN k h) e, freeMode_ae k s,
    (measurePreserving_add_right (lebesgueTorus3N N) h).quasiMeasurePreserving.ae (freeMode_ae k s)]
    with X ht hs he hshift
  refine ht.trans (Eq.trans ?_ hs.symm)
  change e (X+h) = characterN k h • e X
  rw [show e (X+h) = _ from hshift, show e X = _ from he, characterN_add, mul_smul,
    smul_comm (characterN k X) (characterN k h), smul_comm (characterN k h) ((Real.sqrt (torusVol^N))⁻¹)]

private theorem freeMode_inner {N q : ℕ} (k : TorusMode N) (s : Fin N → Fin q) (u : L2Torus3N N q) :
    ⟪freeMode k s, u⟫_ℂ = physicalFourierCoeff k u s := by
  rw [← (freeParseval N q).inner_map_map]
  change ⟪(freeParseval N q) ((freeParseval N q).symm (spinModeVector (k,s))), _⟫_ℂ = _
  rw [LinearIsometryEquiv.apply_symm_apply, inner_spinModeVector]
  rfl

private theorem physicalFourierCoeff_translate {N q : ℕ} (h : Torus3N N) (k : TorusMode N)
    (u : L2Torus3N N q) :
    physicalFourierCoeff k (translateMany h u) = characterN k h • physicalFourierCoeff k u := by
  ext s
  have ht := (translateMany (q := q) h).inner_map_map (freeMode k s) u
  rw [translateMany_freeMode, inner_smul_left, freeMode_inner, freeMode_inner] at ht
  have hn : ‖characterN k h‖ = 1 := by simp [characterN, norm_prod, norm_char3]
  change physicalFourierCoeff k (translateMany h u) s = characterN k h * physicalFourierCoeff k u s
  rw [← ht, ← mul_assoc, Complex.mul_conj, ← Complex.sq_norm, hn]
  simp

private def coordStep {N : ℕ} (a : Fin N × Fin 3) (t : ℝ) : Torus3N N :=
  Pi.single a.1 (Pi.single a.2 (t : SlaterCircle))

private theorem characterN_coordStep {N : ℕ} (a : Fin N × Fin 3) (k : TorusMode N) (t : ℝ) :
    characterN k (coordStep a t) = fourier (k a.1 a.2) (t : SlaterCircle) := by
  classical
  unfold characterN
  rw [Finset.prod_eq_single a.1]
  · simp only [coordStep, Pi.single_eq_same, char3]
    rw [Finset.prod_eq_single a.2]
    · rw [Pi.single_eq_same]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  · intro i _ hi; simp [coordStep, Pi.single_eq_of_ne hi, char3]
  · simp

private theorem slope_fourier_limit (l : ℤ) :
    Filter.Tendsto (fun t : ℝ => t⁻¹ • (fourier l (t : SlaterCircle) - 1))
      (nhdsWithin 0 {0}ᶜ) (nhds (Complex.I * (l:ℂ))) := by
  have h := (hasDerivAt_fourier (2*Real.pi) l 0).tendsto_slope_zero
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at h
  convert h using 2
  push_cast
  field_simp

private theorem finite_free_derivative_le {N q : ℕ} (u : L2Torus3N N q)
    (a : Fin N × Fin 3) {b : ℝ}
    (h : ∀ t : ℝ, t ≠ 0 → ‖translateMany (coordStep a t) u - u‖^2 ≤ t^2*b)
    (S : Finset (TorusMode N)) :
    ∑ k ∈ S, ‖(Complex.I*(k a.1 a.2:ℂ)) • physicalFourierCoeff k u‖^2 ≤ b := by
  let c := fun k => physicalFourierCoeff k u
  let f := fun t : ℝ => (t⁻¹ : ℂ) • (translateMany (coordStep a t) u - u)
  have hcoef (k t) : physicalFourierCoeff k (f t) =
      (t⁻¹ • (fourier (k a.1 a.2) (t:SlaterCircle) - 1)) • c k := by
    simp only [f, map_smul, map_sub, physicalFourierCoeff_translate, characterN_coordStep,
      Complex.real_smul, mul_smul, sub_smul, one_smul, c, Complex.ofReal_inv]
  have hlim (k) : Filter.Tendsto (fun t => ‖physicalFourierCoeff k (f t)‖^2)
      (nhdsWithin 0 {0}ᶜ) (nhds (‖(Complex.I*(k a.1 a.2:ℂ)) • c k‖^2)) := by
    simp only [hcoef]
    exact ((slope_fourier_limit _).smul_const (c k)).norm.pow 2
  apply le_of_tendsto (tendsto_finsetSum S (fun k _ => hlim k))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  refine ((hasSum_physicalFourierCoeff_sq (f t)).summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans
    ((hasSum_physicalFourierCoeff_sq (f t)).tsum_eq.le.trans ?_)
  have hpos : 0 < t^2 := sq_pos_of_ne_zero ht'
  simp only [f, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
  rw [inv_mul_le_iff₀ hpos]
  exact h t ht'

private theorem exists_periodicH1_of_difference_bound {N q : ℕ} (u : L2AsTorus N q)
    (b : Fin N × Fin 3 → ℝ)
    (h : ∀ a (t : ℝ), t ≠ 0 → ‖translateMany (coordStep a t) u.val - u.val‖^2 ≤ t^2*b a) :
    ∃ v : H1AsTorus N q, H1AsTorus.toL2As (N := N) (q := q) v = u ∧
      ∀ a : Fin N × Fin 3, ‖H1AsTorus.d1 (q := q) a.1 a.2 v‖^2 ≤ b a := by
  let c := fun a : Fin N × Fin 3 => fun k : TorusMode N =>
    (Complex.I*(k a.1 a.2:ℂ)) • physicalFourierCoeff k u.val
  have hsum (a) : Summable (fun k => ‖c a k‖^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (finite_free_derivative_le _ a (h a))
  let C := fun a => (⟨c a, (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum a)⟩ : SpinModes N q)
  let d := fun a => (freeParseval N q).symm (C a)
  let jet := WithLp.toLp 2 (u.val, WithLp.toLp 2 d)
  have hj : jet ∈ firstDerivativeGraph (physicalFourierCoeff (N := N) (q := q))
      (fun k (a : Fin N × Fin 3) => (Complex.I*(k a.1 a.2:ℂ)) • physicalFourierCoeff k) := by
    simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf]
    intro k a
    apply sub_eq_zero.mpr
    change (freeParseval N q (d a)) k = c a k
    rw [show freeParseval N q (d a) = C a from (freeParseval N q).apply_symm_apply _]
  let v : H1AsTorus N q := ⟨⟨jet, hj⟩, u.property⟩
  refine ⟨v, Subtype.ext rfl, fun a => ?_⟩
  change ‖(freeParseval N q).symm (C a)‖^2 ≤ b a
  rw [LinearIsometryEquiv.norm_map]
  have hE := lp.hasSum_norm (p := 2) (by norm_num) (C a)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hE
  exact hasSum_le_of_sum_le hE (finite_free_derivative_le _ a (h a))

private def translateSingle (h : Torus3) : Lp ℂ 2 lebesgueTorus3 →ₗᵢ[ℂ] Lp ℂ 2 lebesgueTorus3 :=
  let _ := torusInvariant
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right lebesgueTorus3 h)

private theorem translateSingle_ae (h : Torus3) (v : Lp ℂ 2 lebesgueTorus3) :
    ⇑(translateSingle h v) =ᵐ[lebesgueTorus3] fun x => v (x+h) :=
  let _ := torusInvariant
  Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right lebesgueTorus3 h)

private def scalarMode (k : Fin 3 → ℤ) : Lp ℂ 2 lebesgueTorus3 :=
  singlePhysicalParseval.symm (lp.single 2 k 1)

private theorem scalarMode_ae (k : Fin 3 → ℤ) :
    ⇑(scalarMode k) =ᵐ[lebesgueTorus3] fun x => ((Real.sqrt torusVol)⁻¹:ℝ) • char3 k x := by
  have hu : lebesgueToHaarSingle ℂ (scalarMode k) = smulCharLp k 1 := by
    change (lebesgueToHaarSingle ℂ) ((lebesgueToHaarSingle ℂ).symm _) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact parsevalEquivTorus3_symm_single ..
  apply Measure.ae_smul_measure
  have h := lebesgueToHaarSingle_ae (scalarMode k)
  rw [hu] at h
  filter_upwards [h, coeFn_smulCharLp k (1:ℂ)] with x hx hy
  simp only [smul_eq_mul, mul_one] at hy
  rw [← hy, hx, inv_smul_smul₀ (ne_of_gt (Real.sqrt_pos.mpr torusVol_pos))]

private theorem scalarMode_inner (k : Fin 3 → ℤ) (u : Lp ℂ 2 lebesgueTorus3) :
    ⟪scalarMode k, u⟫_ℂ = singlePhysicalParseval u k := by
  rw [← singlePhysicalParseval.inner_map_map, scalarMode, LinearIsometryEquiv.apply_symm_apply, lp.inner_single_left]
  simp

private theorem singlePhysicalParseval_translate (h : Torus3) (u : Lp ℂ 2 lebesgueTorus3) (k : Fin 3 → ℤ) :
    singlePhysicalParseval (translateSingle h u) k = char3 k h * singlePhysicalParseval u k := by
  let := torusInvariant
  have hm : translateSingle h (scalarMode k) = char3 k h • scalarMode k := by
    apply Lp.ext
    filter_upwards [translateSingle_ae h (scalarMode k), scalarMode_ae k, Lp.coeFn_smul (char3 k h) (scalarMode k),
      (measurePreserving_add_right lebesgueTorus3 h).quasiMeasurePreserving.ae (scalarMode_ae k)] with x ht he hs hshift
    refine ht.trans (Eq.trans ?_ hs.symm)
    change scalarMode k (x+h) = char3 k h * scalarMode k x
    change scalarMode k (x+h) = _ at hshift
    rw [hshift, he, char3_add_arg]; simp only [Complex.real_smul]; ring
  have hh := (translateSingle h).inner_map_map (scalarMode k) u
  rw [hm, inner_smul_left, scalarMode_inner, scalarMode_inner] at hh
  rw [← hh, ← mul_assoc, Complex.mul_conj, ← Complex.sq_norm, norm_char3]
  simp

set_option maxHeartbeats 1000000 in
private theorem single_translate_norm_le (u : PeriodicH1 ℂ) (i : Fin 3) (t : ℝ) :
    ‖translateSingle (Pi.single i (t : SlaterCircle)) u.toL2 - u.toL2‖^2 ≤ t^2 * ‖u.d1 i‖^2 := by
  let h : Torus3 := Pi.single i (t : SlaterCircle)
  let v := translateSingle h u.toL2 - u.toL2
  have hc (k : Fin 3 → ℤ) : char3 k h = fourier (k i) (t : SlaterCircle) := by
    unfold char3
    rw [Finset.prod_eq_single i]
    · simp [h]
    · intro j _ hj; simp [h, Pi.single_eq_of_ne hj]
    · simp
  have hdiff (k : Fin 3 → ℤ) : singlePhysicalParseval v k = (char3 k h - 1)*singlePhysicalParseval u.toL2 k := by
    simp only [v, map_sub, lp.coeFn_sub, Pi.sub_apply, singlePhysicalParseval_translate, sub_mul, one_mul]
  have hd (k : Fin 3 → ℤ) : singlePhysicalParseval (u.d1 i) k = (Complex.I*(k i:ℂ))*singlePhysicalParseval u.toL2 k := by
    have hder := (fourierCoeff3_hasWeakPeriodicDeriv.mp (u.hasWeakPeriodicDeriv i)) k
    rw [← parsevalEquivTorus3_apply, ← parsevalEquivTorus3_apply] at hder
    exact hder
  apply hasSum_le _ (singleFourier_hasSum v) ((singleFourier_hasSum (u.d1 i)).mul_left (t^2))
  intro k
  have harg : fourier (k i) (t : SlaterCircle) = Complex.exp (Complex.I * (((k i:ℝ)*t:ℝ):ℂ)) := by
    rw [fourier_coe_apply]; congr 1; push_cast; field_simp
  have hn := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (k i:ℝ)*t)
  rw [hdiff, hc, harg, hd, norm_mul, mul_pow, norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hn' := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [norm_mul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hn'
  simp only [Complex.norm_intCast, mul_pow, sq_abs]
  calc _ ≤ (((k i:ℝ)^2*t^2) * ‖singlePhysicalParseval u.toL2 k‖^2) := mul_le_mul_of_nonneg_right hn' (sq_nonneg _)
    _ = _ := by ring

private theorem slaterPrimitive_increment (n : ℕ) {σ : Torus3 → ℝ}
    (hi : Integrable σ lebesgueTorus3) (hn : ∀ x, 0 ≤ σ x) (hmass : ∫ x, σ x ∂lebesgueTorus3 = (n+1:ℕ))
    {M : ℝ} (hb : ∀ x, σ x ≤ M) :
    (∀ s, slaterPrimitive n σ (s + 2*Real.pi) = slaterPrimitive n σ s + 2*Real.pi) ∧
    ∀ s t, |slaterPrimitive n σ (s+t)-slaterPrimitive n σ s| ≤ (torusVol*M/(n+1:ℕ))*|t| := by
  let T := 2*Real.pi
  let θ := slaterPrimitive n σ
  let c := T / ((n+1:ℕ):ℝ)
  let f := fun t : ℝ => c * slaterMarginal σ t
  let B := torusVol*M/((n+1:ℕ):ℝ)
  have hp : 0 < T := by dsimp [T]; positivity
  have hc : 0 ≤ c := div_nonneg hp.le (Nat.cast_nonneg _)
  have hper : Function.Periodic f T := by
    intro z
    change c * slaterMarginal σ ((z+T:ℝ):SlaterCircle) = _
    simp [f, T]
  have hfi := hper.intervalIntegrable₀ hp.ne' (slaterSpeed_integrable n hi)
  have hθper (s) : θ (s+T) = θ s + T := by
    have h := hper.intervalIntegral_add_eq_add 0 s hfi
    simp only [zero_add] at h
    exact h.trans (congrArg (θ s + ·) (slaterPrimitive_period n hi hmass))
  have hμ : (volume : Measure (Fin 2 → SlaterCircle)).real Set.univ = T^2 := by
    rw [measureReal_def, volume_pi, Measure.pi_univ]
    simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi by positivity), T]
  have hspeed (s) : ‖f s‖ ≤ B := by
    have hm0 : 0 ≤ slaterMarginal σ s := integral_nonneg (fun _ => hn _)
    rw [Real.norm_of_nonneg (mul_nonneg hc hm0)]
    have hm : slaterMarginal σ s ≤ T^2*M := by
      have h := integral_mono_of_nonneg (μ := (volume : Measure (Fin 2 → SlaterCircle)))
        (.of_forall fun y => hn (slaterCoordinates.symm ((s:SlaterCircle),y))) (integrable_const M)
        (.of_forall fun _ => hb _)
      simpa only [slaterMarginal, integral_const, smul_eq_mul, hμ] using h
    calc f s ≤ c*(T^2*M) := mul_le_mul_of_nonneg_left hm hc
      _ = B := by dsimp [B, c, T, torusVol]; ring
  have hθ (s t : ℝ) : |θ (s+t)-θ s| ≤ B*|t| := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hfi 0 s) (hfi s (s+t))
    have heq : θ (s+t)-θ s = ∫ u in s..s+t, f u := by
      change θ s + (∫ u in s..s+t, f u) = θ (s+t) at hadd
      linarith only [hadd]
    rw [heq, ← Real.norm_eq_abs]
    simpa only [add_sub_cancel_left] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s+t) (fun u _ => hspeed u)
  exact ⟨hθper,hθ⟩

private def phaseExp (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

private theorem phaseExp_sub_le (a b : ℝ) : ‖phaseExp a - phaseExp b‖ ≤ |a-b| := by
  have he : phaseExp a - phaseExp b = phaseExp b * (Complex.exp (Complex.I * ((a-b:ℝ):ℂ)) - 1) := by
    rw [mul_sub, mul_one]
    simp only [phaseExp, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [he, norm_mul, show ‖phaseExp b‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem phaseExp_add_period (l : ℕ) (s : ℝ) :
    phaseExp (l*(s+2*Real.pi)) = phaseExp (l*s) := by
  unfold phaseExp
  push_cast
  rw [show (l:ℂ)*(s+2*Real.pi)*Complex.I = (l:ℂ)*s*Complex.I + (l:ℂ)*(2*Real.pi*Complex.I) by ring, Complex.exp_add]
  have h := Complex.exp_int_mul_two_pi_mul_I (l:ℤ)
  simpa only [Int.cast_natCast] using congrArg (Complex.exp ((l:ℂ)*s*Complex.I) * ·) h |>.trans (mul_one _)

private def phaseCoord (z : SlaterCircle) : ℝ := (AddCircle.measurableEquivIoc (2*Real.pi) 0 z).val

private theorem phaseCoord_lift {g : ℝ → ℂ} (hg : Function.Periodic g (2*Real.pi))
    (z : SlaterCircle) : g (phaseCoord z) = hg.lift z :=
  (hg.lift_coe (phaseCoord z)).symm.trans (congrArg hg.lift (show (phaseCoord z : SlaterCircle) = z from AddCircle.coe_equivIoc))

private theorem slater_phase_factor_bound (n : ℕ) {σ : Torus3 → ℝ}
    (hi : Integrable σ lebesgueTorus3) (hn : ∀ x, 0 ≤ σ x) (hmass : ∫ x, σ x ∂lebesgueTorus3 = (n+1:ℕ))
    {M : ℝ} (_hM : 0 ≤ M) (hb : ∀ x, σ x ≤ M) (l : Fin (n+1)) (x : Torus3) (i : Fin 3) (t : ℝ) :
    let η := fun y : Torus3 => Complex.exp ((((l.val:ℝ)*slaterPhase n σ y : ℝ):ℂ) * Complex.I)
    ‖η (x+Pi.single i (t:SlaterCircle)) - η x‖ ≤
      (if i = 0 then (l.val:ℝ)*(torusVol*M/(n+1:ℕ)) else 0) * |t| := by
  let θ := slaterPrimitive n σ
  let g := fun s : ℝ => phaseExp ((l.val:ℝ)*θ s)
  obtain ⟨hper,hlip⟩ := slaterPrimitive_increment n hi hn hmass hb
  have hg : Function.Periodic g (2*Real.pi) := by
    intro s
    change phaseExp ((l.val:ℝ)*slaterPrimitive n σ (s+2*Real.pi)) = _
    rw [hper]; exact phaseExp_add_period _ _
  have hη (y : Torus3) : Complex.exp ((((l.val:ℝ)*slaterPhase n σ y:ℝ):ℂ)*Complex.I) =
      g (phaseCoord (y 0)) := by simp only [g, phaseExp, θ, phaseCoord, slaterPhase]
  dsimp only
  simp only [hη]
  by_cases he : i=0
  · subst i
    simp only [Pi.add_apply, Pi.single_eq_same]
    let s := phaseCoord (x 0)
    have hs : (s:SlaterCircle) = x 0 := AddCircle.coe_equivIoc
    have hf : g (phaseCoord (x 0 + (t:SlaterCircle))) = g (s+t) :=
      (phaseCoord_lift hg _).trans ((congrArg hg.lift (show x 0 + (t:SlaterCircle) = ((s+t:ℝ):SlaterCircle)
        by rw [AddCircle.coe_add, hs])).trans (hg.lift_coe _))
    rw [hf]
    refine (phaseExp_sub_le ((l.val:ℝ)*θ (s+t)) ((l.val:ℝ)*θ s)).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hlip s t) (Nat.cast_nonneg _)).trans_eq (mul_assoc ..).symm
  · simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm he), add_zero, sub_self, norm_zero, ite_eq_right he, zero_mul, le_refl]

private theorem shifted_orbital_sq {N c a b L : ℝ} (hN : 0 < N) (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b)
    (A B : ℂ) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : ‖A-B‖ ≤ L) :
    ‖(Real.sqrt (a/N) : ℂ)*A - (Real.sqrt (b/N) : ℂ)*B‖^2 ≤
      (a-b)^2/(4*N*c) + ((a+b)/(2*N))*L^2 := by
  let u := Real.sqrt (a/N)
  let v := Real.sqrt (b/N)
  let m := Real.sqrt (c/N)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hmu : m ≤ u := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ha hN.le)
  have hmv : m ≤ v := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hb hN.le)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hu2 : u^2 = a/N := Real.sq_sqrt (div_nonneg (hc.le.trans ha) hN.le)
  have hv2 : v^2 = b/N := Real.sq_sqrt (div_nonneg (hc.le.trans hb) hN.le)
  have hpow : (2*m)^2 ≤ (u+v)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hm2 : m^2 = c/N := Real.sq_sqrt (div_nonneg hc.le hN.le)
  have hs : (u-v)^2 ≤ (a-b)^2/(4*N*c) := by
    have hp := mul_le_mul_of_nonneg_right hpow (sq_nonneg (u-v))
    rw [show (u+v)^2*(u-v)^2 = (u^2-v^2)^2 by ring, hu2, hv2, mul_pow, hm2] at hp
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp [hN.ne'] at hp
    linarith only [hp]
  have huv : u*v ≤ (a+b)/(2*N) := by
    have he : (a+b)/(2*N) = (u^2+v^2)/2 := by rw [hu2, hv2]; ring
    rw [he]; nlinarith [sq_nonneg (u-v)]
  have hp : ‖u • A - v • B‖^2 = (u-v)^2 + u*v*‖A-B‖^2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, hA, hB,
      Real.norm_of_nonneg hu, Real.norm_of_nonneg hv, real_inner_smul_left, real_inner_smul_right]
    ring
  change ‖u • A - v • B‖^2 ≤ _
  rw [hp]
  exact add_le_add hs (mul_le_mul huv (pow_le_pow_left₀ (norm_nonneg _) hAB 2) (sq_nonneg _) (div_nonneg (add_nonneg (hc.le.trans ha) (hc.le.trans hb)) (by positivity)))

private theorem orbital_shift_kinetic_bound (n : ℕ) {σ : Torus3 → ℝ} (u : PeriodicH1 ℂ)
    (hu : ⇑u.toL2 =ᵐ[lebesgueTorus3] fun x => (σ x:ℂ)) (_hm : Measurable σ)
    (hi : Integrable σ lebesgueTorus3) (hmass : ∫ x, σ x ∂lebesgueTorus3 = (n+1:ℕ))
    {c M : ℝ} (hc : 0 < c) (hlo : ∀ x, c ≤ σ x) (hhi : ∀ x, σ x ≤ M)
    (l : Fin (n+1)) (i : Fin 3) (t : ℝ) :
    let N : ℝ := (n+1:ℕ)
    let L := if i=0 then (l.val:ℝ)*(torusVol*M/N) else 0
    (∫ x, ‖slaterOrbital n σ l (x+Pi.single i (t:SlaterCircle)) - slaterOrbital n σ l x‖^2 ∂lebesgueTorus3) ≤
      t^2 * (‖u.d1 i‖^2/(4*N*c) + L^2) := by
  let := torusInvariant
  let N : ℝ := (n+1:ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  let shift : Torus3 := Pi.single i (t:SlaterCircle)
  let L := if i=0 then (l.val:ℝ)*(torusVol*M/N) else 0
  have hM : 0 ≤ M := (hc.le.trans (hlo 0)).trans (hhi 0)
  let v := translateSingle shift u.toL2 - u.toL2
  have hpres := measurePreserving_add_right lebesgueTorus3 shift
  have hrep : ⇑v =ᵐ[lebesgueTorus3] fun x => ((σ (x+shift)-σ x:ℝ):ℂ) := by
    filter_upwards [Lp.coeFn_sub (translateSingle shift u.toL2) u.toL2, translateSingle_ae shift u.toL2,
      hpres.quasiMeasurePreserving.ae hu, hu] with x hx hy hz hw
    exact hx.trans (by change translateSingle shift u.toL2 x - u.toL2 x = _; rw [hy, hw]; push_cast; rw [hz])
  have hd : (fun x => ‖v x‖^2) =ᵐ[lebesgueTorus3] fun x => (σ (x+shift)-σ x)^2 := by
    filter_upwards [hrep] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)).congr hd
  have hsi : Integrable (fun x => σ (x+shift)) lebesgueTorus3 := hpres.integrable_comp_of_integrable hi
  have hadd : Integrable (fun x => σ (x+shift)+σ x) lebesgueTorus3 := hsi.add hi
  let η := fun y => Complex.exp ((((l.val:ℝ)*slaterPhase n σ y:ℝ):ℂ)*Complex.I)
  have hη (y) : ‖η y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hnonneg (y) := hc.le.trans (hlo y)
  have hbound (x) := shifted_orbital_sq hN hc (hlo (x+shift)) (hlo x)
    (η (x+shift)) (η x) (hη _) (hη _)
    (slater_phase_factor_bound n hi hnonneg hmass hM hhi l x i t)
  have hI := integral_mono_of_nonneg (μ := lebesgueTorus3) (.of_forall fun _ => sq_nonneg _)
    ((hsq.div_const (4*N*c)).add ((hadd.div_const (2*N)).mul_const ((L*|t|)^2))) (.of_forall hbound)
  simp only [Pi.add_apply] at hI
  rw [integral_add (hsq.div_const _) ((hadd.div_const _).mul_const _), integral_div, integral_mul_const,
    integral_div, integral_add hsi hi] at hI
  have hshiftmass : (∫ x, σ (x+shift) ∂lebesgueTorus3) = _ := (hpres.integral_comp (MeasurableEquiv.addRight shift).measurableEmbedding σ).trans hmass
  rw [hshiftmass, hmass, ← integral_congr_ae hd, norm_sq_integral_of_toLp, mul_pow, sq_abs] at hI
  have hT := single_translate_norm_le u i t
  change ‖v‖^2 ≤ t^2 * ‖u.d1 i‖^2 at hT
  refine hI.trans ?_
  change ‖v‖^2/(4*N*c) + (N+N)/(2*N)*(L^2*t^2) ≤ t^2*(‖u.d1 i‖^2/(4*N*c)+L^2)
  rw [show (N+N)/(2*N) = 1 by field_simp; ring, one_mul]
  have h' := div_le_div_of_nonneg_right hT (show 0 ≤ 4*N*c by positivity)
  calc _ ≤ t^2*‖u.d1 i‖^2/(4*N*c) + L^2*t^2 := add_le_add h' le_rfl
       _ = t^2*(‖u.d1 i‖^2/(4*N*c)+L^2) := by ring

private theorem omitTuple_injective {n : ℕ} (j : Fin (n+1)) :
    Function.Injective (fun π : Equiv.Perm (Fin (n+1)) => fun a => π (j.succAbove a)) := by
  intro π τ h
  have hne (i : Fin (n+1)) (hi : i ≠ j) : π i = τ i := by
    obtain ⟨b,hb⟩ := (finSuccAboveEquiv j).surjective ⟨i,hi⟩
    have hbi : j.succAbove b = i := congrArg Subtype.val hb
    rw [← hbi]; exact congrFun h b
  apply Equiv.ext
  intro i
  by_cases hi : i = j
  · subst i
    obtain ⟨b,hb⟩ := τ.surjective (π j)
    by_cases hh : b = j
    · simpa [hh] using hb.symm
    · exact (hh (π.injective ((hne b hh).trans hb))).elim
  · exact hne i hi

private theorem spatialSlater_shift_slice {n : ℕ} {φ : Fin (n+1) → Torus3 → ℂ}
    (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3)
    (ho : Orthonormal ℂ (fun i => (hi i).toLp _)) (j : Fin (n+1)) (x h : Torus3) :
    (∫ Y, ‖spatialSlater φ (j.insertNth (x+h) Y) - spatialSlater φ (j.insertNth x Y)‖^2 ∂lebesgueTorus3N n) =
      ∑ π : Equiv.Perm (Fin (n+1)), ((n+1).factorial:ℝ)⁻¹ * ‖φ (π j) (x+h) - φ (π j) x‖^2 := by
  let A := (Real.sqrt ((n+1).factorial:ℝ) : ℂ)⁻¹
  let u := fun (π : Equiv.Perm (Fin (n+1))) => fun a => π (j.succAbove a)
  let c := fun (π : Equiv.Perm (Fin (n+1))) (z : Torus3) => A * slaterSign π * φ (π j) z
  have hexp (z : Torus3) (Y : Torus3N n) : spatialSlater φ (j.insertNth z Y) =
      ∑ π, c π z * tensorOrbitals φ (u π) Y := by
    rw [spatialSlater_expansion]
    apply Finset.sum_congr rfl
    intro π _
    rw [tensorOrbitals, Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c, u, A, tensorOrbitals, mul_assoc]
  simp_rw [hexp, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [orthonormal_tensor_sum_sq φ hφ hi ho u (omitTuple_injective j)]
  apply Finset.sum_congr rfl
  intro π _
  simp only [c, ← mul_sub, norm_mul, mul_pow, slaterSign_norm, mul_one, A, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem slater_det_translation_energy {n q : ℕ} (hq : 0 < q) {φ : Fin (n+1) → Torus3 → ℂ}
    (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3)
    (ho : Orthonormal ℂ (fun i => (hi i).toLp _))
    (ψ : L2AsTorus (n+1) q) (hψ : ⇑ψ.val =ᵐ[lebesgueTorus3N (n+1)] spinSlaterWave hq φ)
    (j : Fin (n+1)) (i : Fin 3) (t : ℝ) :
    ‖translateMany (coordStep (j,i) t) ψ.val - ψ.val‖^2 =
      ∑ π : Equiv.Perm (Fin (n+1)), ((n+1).factorial:ℝ)⁻¹ *
        ∫ x, ‖φ (π j) (x + Pi.single i (t:SlaterCircle)) - φ (π j) x‖^2 ∂lebesgueTorus3 := by
  let := manyTorusInvariant (n+1)
  let := torusInvariant
  let h : Torus3 := Pi.single i (t:SlaterCircle)
  let H := coordStep (j,i) t
  let v := translateMany H ψ.val - ψ.val
  have hI := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hnorm : ‖v‖^2 = ∫ X, ‖v X‖^2 ∂lebesgueTorus3N (n+1) := by
    have hh := L2.inner_def (𝕜 := ℂ) v v
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at hh
    exact Complex.ofReal_injective hh
  have hrep : (fun X => ‖v X‖^2) =ᵐ[lebesgueTorus3N (n+1)]
      fun X => ‖spatialSlater φ (X+H) - spatialSlater φ X‖^2 := by
    filter_upwards [Lp.coeFn_sub (translateMany H ψ.val) ψ.val, translateMany_ae H ψ.val, hψ,
      (measurePreserving_add_right (lebesgueTorus3N (n+1)) H).quasiMeasurePreserving.ae hψ] with X hX ht h0 h1
    have heq : v X = spinSlaterWave hq φ (X+H) - spinSlaterWave hq φ X := by
      refine hX.trans ?_
      change translateMany H ψ.val X - ψ.val X = _
      rw [ht, h0, show ψ.val (X+H) = _ from h1]
    rw [heq]
    let L := PiLp.singleLI (𝕜 := ℂ) 2 (fun _ : Fin (n+1) → Fin q => ℂ) (fun _ => ⟨0,hq⟩)
    have hs (Z) : spinSlaterWave hq φ Z = L (spatialSlater φ Z) := (PiLp.singleLI_apply ..).symm
    simp only [hs, ← map_sub, L.norm_map]
  let F := fun X => ‖spatialSlater φ (X+H) - spatialSlater φ X‖^2
  have hs := (measurePreserving_torusSplit (n := n) j).symm
  have hprod : ∫ X, F X ∂lebesgueTorus3N (n+1) =
      ∫ x, ∫ Y, F ((torusSplit j).symm (x,Y)) ∂lebesgueTorus3N n ∂lebesgueTorus3 :=
    (hs.integral_comp' F).symm.trans (integral_prod _ (hs.integrable_comp_of_integrable (hI.congr hrep)))
  change ‖v‖^2 = _
  rw [hnorm, integral_congr_ae hrep, hprod]
  have hsplit (x : Torus3) (Y : Torus3N n) :
      (torusSplit j).symm (x,Y) + H = j.insertNth (x+h) Y := by
    change j.insertNth (α := fun _ : Fin (n+1) => Torus3) x Y + Pi.single j h = j.insertNth (α := fun _ : Fin (n+1) => Torus3) (x+h) Y
    funext a
    refine j.succAboveCases ?_ (fun b => ?_) a
    · simp
    · simp
  have hexp (x : Torus3) : (∫ Y, F ((torusSplit j).symm (x,Y)) ∂lebesgueTorus3N n) =
      ∑ π : Equiv.Perm (Fin (n+1)), ((n+1).factorial:ℝ)⁻¹ * ‖φ (π j) (x+h)-φ (π j) x‖^2 := by
    simp only [F, hsplit]
    exact spatialSlater_shift_slice hφ hi ho j x h
  simp_rw [hexp]
  have hdiff (a) : MemLp (fun x => φ a (x+h) - φ a x) 2 lebesgueTorus3 :=
    ((hi a).comp_measurePreserving (measurePreserving_add_right lebesgueTorus3 h)).sub (hi a)
  rw [integral_finsetSum _ (fun π _ => (((memLp_two_iff_integrable_sq_norm (hdiff (π j)).aestronglyMeasurable).mp
    (hdiff (π j))).const_mul _))]
  simp only [integral_const_mul, h]

/-- A positive bounded physical density with its first-order Sobolev representative. -/
structure SlaterDensity (n : ℕ) where
  density : Torus3 → ℝ
  measurable : Measurable density
  sobolev : PeriodicH1 ℂ
  sobolev_ae : ⇑sobolev.toL2 =ᵐ[lebesgueTorus3] fun x => (density x : ℂ)
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  lower_le : ∀ x, lower ≤ density x
  le_upper : ∀ x, density x ≤ upper
  mass : ∫ x, density x ∂lebesgueTorus3 = (n+1 : ℕ)

theorem SlaterDensity.nonneg (σ : SlaterDensity n) (x : Torus3) : 0 ≤ σ.density x :=
  σ.lower_pos.le.trans (σ.lower_le x)

theorem SlaterDensity.integrable (σ : SlaterDensity n) : Integrable σ.density lebesgueTorus3 :=
  (integrable_const σ.upper).mono' σ.measurable.aestronglyMeasurable (.of_forall fun x =>
    (Real.norm_of_nonneg (σ.nonneg x)).le.trans (σ.le_upper x))

def slaterKineticBound {n : ℕ} (σ : SlaterDensity n) : ℝ :=
  (∑ i : Fin 3, ‖σ.sobolev.d1 i‖^2)/(8*σ.lower) +
    (1/2:ℝ) * ∑ l : Fin (n+1), (l.val:ℝ)^2 * (torusVol*σ.upper/(n+1:ℕ))^2

private def slaterSlotBound {n : ℕ} (σ : SlaterDensity n) (l : Fin (n+1)) (i : Fin 3) : ℝ :=
  ‖σ.sobolev.d1 i‖^2 / (4*((n+1:ℕ):ℝ)*σ.lower) +
    (if i=0 then (l.val:ℝ)*(torusVol*σ.upper/(n+1:ℕ)) else 0)^2

private def slaterDerivativeBound {n : ℕ} (σ : SlaterDensity n) (a : Fin (n+1) × Fin 3) : ℝ :=
  ∑ π : Equiv.Perm (Fin (n+1)), ((n+1).factorial:ℝ)⁻¹ * slaterSlotBound σ (π a.1) a.2

private theorem slater_sum_derivativeBound {n : ℕ} (σ : SlaterDensity n) :
    (1/2:ℝ) * ∑ j : Fin (n+1), ∑ i : Fin 3, slaterDerivativeBound σ (j,i) = slaterKineticBound σ := by
  classical
  let N : ℝ := (n+1:ℕ)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  let G := ∑ i : Fin 3, ‖σ.sobolev.d1 i‖^2
  let B := torusVol*σ.upper/N
  have hslot (l : Fin (n+1)) :
      ∑ i : Fin 3, slaterSlotBound σ l i = G/(4*N*σ.lower) + (l.val:ℝ)^2*B^2 := by
    simp only [slaterSlotBound, Finset.sum_add_distrib, ← Finset.sum_div, ite_pow, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_pow, G, B, N]
  have hsum (π : Equiv.Perm (Fin (n+1))) :
      ∑ j, ∑ i : Fin 3, slaterSlotBound σ (π j) i = G / (4*σ.lower) + ∑ l : Fin (n+1), (l.val:ℝ)^2*B^2 := by
    simp only [hslot, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ j, ((π j).val:ℝ)^2*B^2 = ∑ j : Fin (n+1), (j.val:ℝ)^2*B^2 from
      Equiv.sum_comp π (fun j => (j.val:ℝ)^2*B^2)]
    change N * _ + _ = _
    congr 1; field_simp
  have hprod (a : Fin (n+1) × Fin 3 → Equiv.Perm (Fin (n+1)) → ℝ) :
      ∑ j, ∑ i, ∑ π, a (j,i) π = ∑ π, ∑ j, ∑ i, a (j,i) π := by
    calc _ = ∑ j, ∑ π, ∑ i, a (j,i) π := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [slaterDerivativeBound]
  rw [hprod (fun a π => ((n+1).factorial:ℝ)⁻¹ * slaterSlotBound σ (π a.1) a.2)]
  simp only [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  change 1/2 * (_ * (_ * (G/(4*σ.lower) + ∑ l : Fin (n+1), (l.val:ℝ)^2*B^2))) =
    G/(8*σ.lower) + 1/2*(∑ l : Fin (n+1), (l.val:ℝ)^2*B^2)
  rw [inv_mul_cancel_left₀ (by positivity : ((n+1).factorial:ℝ) ≠ 0)]
  ring

set_option maxHeartbeats 1200000 in
theorem exists_slaterTrialState (q : ℕ) (hq : 0 < q) (σ : SlaterDensity n) :
    ∃ v : H1AsTorus (n+1) q,
      H1AsTorus.toL2As (N := n+1) (q := q) v =
        slaterTrialL2State n q hq σ.measurable σ.integrable σ.nonneg ∧
      v.kineticEnergy ≤ slaterKineticBound σ := by
  let φ := slaterOrbital n σ.density
  have hm (l) : Measurable (φ l) := by
    have hσ := σ.measurable
    have hp := slaterPhase_measurable n σ.integrable
    change Measurable (slaterOrbital n σ.density l)
    unfold slaterOrbital; fun_prop
  let hi := slaterOrbital_memLp n σ.measurable σ.integrable σ.nonneg
  let ψ := slaterTrialL2State n q hq σ.measurable σ.integrable σ.nonneg
  have hrep : ⇑ψ.val =ᵐ[lebesgueTorus3N (n+1)] spinSlaterWave hq φ := (spinSlater_memLp hq hm hi).coeFn_toLp
  have ho := slaterTrial_orthonormal n σ.measurable σ.integrable σ.nonneg σ.mass
  have hdiff (a : Fin (n+1) × Fin 3) (t : ℝ) :
      ‖translateMany (coordStep a t) ψ.val - ψ.val‖^2 ≤ t^2*slaterDerivativeBound σ a := by
    rcases a with ⟨j,i⟩
    rw [slater_det_translation_energy hq hm hi ho ψ hrep j i t, slaterDerivativeBound, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro π _
    have h := orbital_shift_kinetic_bound n σ.sobolev σ.sobolev_ae σ.measurable σ.integrable σ.mass
      σ.lower_pos σ.lower_le σ.le_upper (π j) i t
    change _ ≤ t^2 * slaterSlotBound σ (π j) i at h
    calc _ ≤ ((n+1).factorial:ℝ)⁻¹ * (t^2*slaterSlotBound σ (π j) i) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  obtain ⟨v, hv, hd⟩ := exists_periodicH1_of_difference_bound ψ (slaterDerivativeBound σ) (fun a t _ => hdiff a t)
  refine ⟨v, hv, ?_⟩
  rw [← slater_sum_derivativeBound σ, H1AsTorus.kineticEnergy]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hd (j,i)) (by norm_num)

def slaterTrialState (q : ℕ) (hq : 0 < q) (σ : SlaterDensity n) : H1AsTorus (n+1) q :=
  (exists_slaterTrialState q hq σ).choose

theorem slaterTrialState_toL2As (q : ℕ) (hq : 0 < q) (σ : SlaterDensity n) :
    H1AsTorus.toL2As (N := n+1) (q := q) (slaterTrialState q hq σ) =
    slaterTrialL2State n q hq σ.measurable σ.integrable σ.nonneg :=
  (exists_slaterTrialState q hq σ).choose_spec.1

theorem slaterTrialState_density_eq (q : ℕ) (hq : 0 < q) (σ : SlaterDensity n) :
    periodicDensity (H1AsTorus.toL2As (N := n+1) (q := q) (slaterTrialState q hq σ)) =ᵐ[lebesgueTorus3] σ.density := by
  rw [slaterTrialState_toL2As]
  exact slaterTrialL2State_density n q hq σ.measurable σ.integrable σ.nonneg σ.mass

theorem slaterTrial_kinetic_le (q : ℕ) (hq : 0 < q) (σ : SlaterDensity n) :
    (slaterTrialState q hq σ).kineticEnergy ≤ slaterKineticBound σ :=
  (exists_slaterTrialState q hq σ).choose_spec.2

private def physicalSingleH1OfHaarH2 (z : PeriodicH2 ℂ) : PeriodicH1 ℂ := by
  let A := (lebesgueToHaarSingle ℂ).symm
  let C : ℂ := Real.sqrt torusVol
  let u := A (C • z.toL2)
  let d := fun i => A (C • z.d1 i)
  refine ⟨WithLp.toLp 2 (u, WithLp.toLp 2 d), ?_⟩
  simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf]
  intro k i
  apply sub_eq_zero.mpr
  have h := fourierCoeff3_hasWeakPeriodicDeriv.mp (z.hasDeriv1 i) k
  rw [← parsevalEquivTorus3_apply, ← parsevalEquivTorus3_apply] at h
  change parsevalEquivTorus3 ℂ ((lebesgueToHaarSingle ℂ) (d i)) k =
    (Complex.I*(k i:ℂ)) • parsevalEquivTorus3 ℂ ((lebesgueToHaarSingle ℂ) u) k
  simp only [d, u, A, LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, h, smul_comm C]

private theorem physicalSingleH1OfHaarH2_ae (z : PeriodicH2 ℂ) :
    ⇑(physicalSingleH1OfHaarH2 z).toL2 =ᵐ[lebesgueTorus3] ⇑z.toL2 := by
  let u := (physicalSingleH1OfHaarH2 z).toL2
  let C : ℂ := Real.sqrt torusVol
  have he : lebesgueToHaarSingle ℂ u = C • z.toL2 := (lebesgueToHaarSingle ℂ).apply_symm_apply _
  have h := lebesgueToHaarSingle_ae u
  rw [he] at h
  apply Measure.ae_smul_measure
  filter_upwards [h, Lp.coeFn_smul C z.toL2] with x hx hy
  apply mul_left_cancel₀ (show C ≠ 0 by dsimp [C]; exact_mod_cast (Real.sqrt_pos.mpr torusVol_pos).ne')
  exact hx.symm.trans hy

private def slaterDensityOfCone {n : ℕ} {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) : SlaterDensity n where
  density := ρ.contRep hp2
  measurable := (ρ.contRep hp2).continuous.measurable
  sobolev := physicalSingleH1OfHaarH2 (ρ.toComplexH2 hp2.le)
  sobolev_ae := by
    refine (physicalSingleH1OfHaarH2_ae _).trans ?_
    filter_upwards [Measure.ae_smul_measure (coeFn_complexHaarL2OfLp hp2.le ρ.toLp) (ENNReal.ofReal torusVol),
      ρ.contRep_ae_eq hp2] with x hx hy
    exact hx.trans (congrArg Complex.ofReal hy.symm)
  lower := sInf (Set.range (ρ.contRep hp2))
  lower_pos := hρ.2
  upper := ‖ρ.contRep hp2‖
  lower_le := fun x => csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩
  le_upper := fun x => (le_abs_self _).trans ((ρ.contRep hp2).norm_coe_le_norm x)
  mass := (integral_congr_ae (ρ.contRep_ae_eq hp2)).trans hρ.1

theorem liebFunctional_proper (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) :
    liebFunctional n q w.pot lam (toL2Lp ρ.toLp hp2.le) < ⊤ := by
  let σ := slaterDensityOfCone hp2 hp3 ρ hρ
  let u := slaterTrialState q hq σ
  have hu : ‖H1AsTorus.toL2As (N := n+1) (q := q) u‖ = 1 := by
    rw [show H1AsTorus.toL2As (N := n+1) (q := q) u = _ from slaterTrialState_toL2As q hq σ]
    exact slaterTrialL2State_norm n q hq σ.measurable σ.integrable σ.nonneg σ.mass
  have hσ : ⇑(toL2Lp ρ.toLp hp2.le) =ᵐ[lebesgueTorus3] ⇑ρ.toLp :=
    ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp
  have hρ' : σ.density =ᵐ[lebesgueTorus3] (toL2Lp ρ.toLp hp2.le : Torus3 → ℝ) :=
    (ρ.contRep_ae_eq hp2).trans hσ.symm
  exact (gibbsFreeEnergy_le_pure w.pot lam 0 u hu ((slaterTrialState_density_eq q hq σ).trans hρ')).trans_lt
    (EReal.coe_lt_top _)


private theorem spatialSlater_slice_bound {n : ℕ} (φ : Fin (n+1) → Torus3 → ℂ)
    (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3)
    (ho : Orthonormal ℂ (fun i => (hi i).toLp _))
    (j : Fin (n+1)) (Y : Torus3N n) (x : Torus3) :
    ‖spatialSlater φ (j.insertNth x Y)‖^2 ≤ (∑ l, ‖φ l x‖^2) *
      ∫ z, ‖spatialSlater φ (j.insertNth z Y)‖^2 ∂lebesgueTorus3 := by
  let C := (Real.sqrt ((n+1).factorial:ℝ) : ℂ)⁻¹
  let b := fun l : Fin (n+1) => C * (-1:ℂ)^(l.val+j.val) *
    Matrix.det (fun a z : Fin n => φ (l.succAbove a) (Y z))
  have hexp (z : Torus3) : spatialSlater φ (j.insertNth z Y) = ∑ l, b l * φ l z := by
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun l s =>
      φ l (j.insertNth (α := fun _ : Fin (n+1) => Torus3) z Y s)
    change C*A.det = _
    rw [Matrix.det_succ_column A j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hminor : A.submatrix l.succAbove j.succAbove = fun a k => φ (l.succAbove a) (Y k) := by
      ext a k
      change φ (l.succAbove a) (j.insertNth (α := fun _ : Fin (n+1) => Torus3) z Y (j.succAbove k)) = _
      rw [Fin.insertNth_apply_succAbove]
    rw [hminor]
    simp only [A, Fin.insertNth_apply_same, b]
    ring
  simp_rw [hexp]
  rw [orthonormal_family_sum_sq φ hi ho b]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => ‖b l‖) (fun l => ‖φ l x‖)
  calc ‖∑ l, b l * φ l x‖^2 ≤ (∑ l, ‖b l * φ l x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
    _ ≤ _ := by simpa only [norm_mul, mul_comm (∑ l, ‖b l‖^2)] using h

private theorem spatialSlater_pair_le {n : ℕ} (φ : Fin (n+1) → Torus3 → ℂ)
    (hφ : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3)
    (ho : Orthonormal ℂ (fun i => (hi i).toLp _))
    (hmass : (∫ X, ‖spatialSlater φ X‖^2 ∂lebesgueTorus3N (n+1)) = 1)
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ x, ∑ l, ‖φ l x‖^2 ≤ M)
    (w : Torus3 → ℝ) (hw : Measurable w) (hwi : Integrable w lebesgueTorus3)
    (j k : Fin (n+1)) (hkj : k ≠ j) :
    (∫ X, w (X j - X k) * ‖spatialSlater φ X‖^2 ∂lebesgueTorus3N (n+1)) ≤
      M*(∫ z, |w z| ∂lebesgueTorus3) := by
  let := torusInvariant
  let μ := lebesgueTorus3
  let ν := lebesgueTorus3N n
  let b := (finSuccAboveEquiv j).symm ⟨k,hkj⟩
  have hb : j.succAbove b = k := congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨k,hkj⟩)
  let H := fun p : Torus3 × Torus3N n => ‖spatialSlater φ ((torusSplit j).symm p)‖^2
  let g := fun Y => ∫ x, H (x,Y) ∂μ
  let I := ∫ x, |w x| ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hs := (measurePreserving_torusSplit (n := n) j).symm
  have hH : Integrable H (μ.prod ν) := hs.integrable_comp_of_integrable
    ((memLp_two_iff_integrable_sq_norm (spatialSlater_memLp hφ hi).aestronglyMeasurable).mp
      (spatialSlater_memLp hφ hi))
  have hg : Integrable g ν := hH.integral_prod_right
  have hg0 (Y) : 0 ≤ g Y := integral_nonneg (fun _ => sq_nonneg _)
  have hg1 : ∫ Y, g Y ∂ν = 1 :=
    (integral_prod_symm H hH).symm.trans ((hs.integral_comp' _).trans hmass)
  have hHx (x Y) : H (x,Y) ≤ M*g Y := (spatialSlater_slice_bound φ hi ho j Y x).trans
    (mul_le_mul_of_nonneg_right (hcap x) (hg0 Y))
  let W := fun p : Torus3 × Torus3N n => w (p.1 - p.2 b)
  let G := fun p : Torus3 × Torus3N n => |W p| *(M*g p.2)
  have hmW : Measurable W := hw.comp (measurable_fst.sub ((measurable_pi_apply b).comp measurable_snd))
  have hG0 (p) : 0 ≤ G p := mul_nonneg (abs_nonneg _) (mul_nonneg hM (hg0 _))
  have hmG : AEStronglyMeasurable G (μ.prod ν) := (continuous_abs.measurable.comp hmW).aestronglyMeasurable.mul
    (aestronglyMeasurable_const.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hgy (Y) : (∫ x, G (x,Y) ∂μ) = (I*M)*g Y := by
    change (∫ x, |w (x-Y b)| *(M*g Y) ∂μ) = _
    rw [integral_mul_const]
    have hwI : (∫ x, |w (x-Y b)| ∂μ) = I :=
      (measurePreserving_sub_right μ (Y b)).integral_comp (MeasurableEquiv.subRight _).measurableEmbedding (fun z => |w z|)
    rw [hwI, mul_assoc]
  have hG : Integrable G (μ.prod ν) := by
    apply (integrable_prod_iff' hmG).mpr
    refine ⟨.of_forall fun Y => ?_, ?_⟩
    · change Integrable (fun x => |w (x-Y b)| * (M*g Y)) μ
      exact ((measurePreserving_sub_right μ (Y b)).integrable_comp_of_integrable hwi.abs).mul_const (M*g Y)
    · simpa only [Real.norm_of_nonneg (hG0 _), hgy] using hg.const_mul (I*M)
  have hdom (p) : ‖W p * H p‖ ≤ G p := by
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ H p from sq_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hHx p.1 p.2) (abs_nonneg _)
  have hF : Integrable (fun p => W p * H p) (μ.prod ν) :=
    hG.mono' (hmW.aestronglyMeasurable.mul hH.aestronglyMeasurable) (.of_forall hdom)
  have hcoords (p : Torus3 × Torus3N n) : ((torusSplit j).symm p) j = p.1 ∧ ((torusSplit j).symm p) k = p.2 b := by
    change j.insertNth (α := fun _ : Fin (n+1) => Torus3) p.1 p.2 j = _ ∧
      j.insertNth (α := fun _ : Fin (n+1) => Torus3) p.1 p.2 k = _
    exact ⟨j.insertNth_apply_same .., hb ▸ j.insertNth_apply_succAbove ..⟩
  rw [← hs.integral_comp' (fun X => w (X j-X k)*‖spatialSlater φ X‖^2)]
  calc _ = ∫ p, W p*H p ∂μ.prod ν := integral_congr_ae (.of_forall fun p => by
            simp only [(hcoords p).1, (hcoords p).2, W, H])
    _ ≤ ∫ p, G p ∂μ.prod ν := integral_mono hF hG fun p => (le_abs_self _).trans (hdom p)
    _ = _ := by rw [integral_prod_symm G hG]; simp only [hgy, integral_const_mul, hg1, mul_one, mul_comm I M, I, μ]

private theorem torus_pair_count (N : ℕ) :
    ∑ i : Fin N, (Finset.Ioi i).card = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ]
    simp only [Fin.card_Ioi, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
      Fin.val_succ, Nat.choose_one_right] at *
    congr 1
    convert ih using 1
    apply Finset.sum_congr rfl
    intro j _
    omega

private theorem sum_pair_const (N : ℕ) (v : ℝ) :
    (∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, v) = (N.choose 2:ℝ)*v := by
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, torus_pair_count]

theorem slaterTrial_pair_L1_le (q : ℕ) (hq : 0 < q) (σ : SlaterDensity n)
    (w : Torus3 → ℝ) (hw : Measurable w) (hwi : Integrable w lebesgueTorus3) :
    pairInteractionEnergy w (slaterTrialState q hq σ) ≤
      ((n+1).choose 2:ℝ) * (σ.upper * ∫ x, |w x| ∂lebesgueTorus3) := by
  let φ := slaterOrbital n σ.density
  have hm (l) : Measurable (φ l) := by
    have hσ := σ.measurable
    have hp := slaterPhase_measurable n σ.integrable
    change Measurable (slaterOrbital n σ.density l)
    unfold slaterOrbital; fun_prop
  let hi := slaterOrbital_memLp n σ.measurable σ.integrable σ.nonneg
  let ψ := slaterTrialL2State n q hq σ.measurable σ.integrable σ.nonneg
  have hψ : ⇑ψ.val =ᵐ[lebesgueTorus3N (n+1)] spinSlaterWave hq φ := (spinSlater_memLp hq hm hi).coeFn_toLp
  have heq : H1AsTorus.toL2 (N := n+1) (q := q) (slaterTrialState q hq σ) = ψ.val :=
    congrArg Subtype.val (slaterTrialState_toL2As q hq σ)
  have hnorm : (fun X => ‖ψ.val X‖^2) =ᵐ[lebesgueTorus3N (n+1)] fun X => ‖spatialSlater φ X‖^2 :=
    hψ.mono fun X hx => congrArg (·^2) ((congrArg norm hx).trans (spinSlaterWave_norm hq φ X))
  have hψn : ‖ψ.val‖ = 1 := slaterTrialL2State_norm n q hq σ.measurable σ.integrable σ.nonneg σ.mass
  have hmass : (∫ X, ‖spatialSlater φ X‖^2 ∂lebesgueTorus3N (n+1)) = 1 := by
    rw [← integral_congr_ae hnorm]
    have hh := L2.inner_def (𝕜 := ℂ) ψ.val ψ.val
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at hh
    exact (show (∫ X, ‖ψ.val X‖^2 ∂lebesgueTorus3N (n+1)) = ‖ψ.val‖^2 from Complex.ofReal_injective hh.symm).trans
      (by rw [hψn, one_pow])
  have hM := (σ.nonneg 0).trans (σ.le_upper 0)
  have hcap (x) : ∑ i, ‖φ i x‖^2 ≤ σ.upper := (slaterTrial_density_eq n _ x (σ.nonneg x)).le.trans (σ.le_upper x)
  rw [← sum_pair_const, pairInteractionEnergy]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k hk
  rw [heq]
  apply Eq.trans_le (integral_congr_ae (hnorm.mono (fun X hx =>
    congrArg (w (X j-X k) * ·) hx)))
  exact spatialSlater_pair_le φ hm hi (slaterTrial_orthonormal n σ.measurable σ.integrable σ.nonneg σ.mass)
    hmass hM hcap w hw hwi j k (Finset.mem_Ioi.mp hk).ne'

private theorem slater_upper_le_kinetic (n : ℕ) (σ : SlaterDensity (n+1)) :
    σ.upper ≤ (2/torusVol)*Real.sqrt (1+2*slaterKineticBound σ) := by
  let B := torusVol*σ.upper/((n+1+1:ℕ):ℝ)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg torusVol_pos.le ((σ.nonneg 0).trans (σ.le_upper 0))) (Nat.cast_nonneg _)
  have hsum : ((n+1:ℕ):ℝ)^2*B^2 ≤ ∑ l : Fin (n+1+1), (l.val:ℝ)^2*B^2 :=
    Finset.single_le_sum (f := fun l : Fin (n+1+1) => (l.val:ℝ)^2*B^2)
      (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ (Fin.last (n+1)))
  have hgrad : 0 ≤ (∑ i, ‖σ.sobolev.d1 i‖^2)/(8*σ.lower) := div_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) σ.lower_pos.le)
  have hsq : (((n+1:ℕ):ℝ)*B)^2 ≤ 1+2*slaterKineticBound σ := by
    rw [mul_pow]
    change _ ≤ 1+2*((∑ i, ‖σ.sobolev.d1 i‖^2)/(8*σ.lower)+(1/2:ℝ)*∑ l : Fin (n+1+1), (l.val:ℝ)^2*B^2)
    linarith only [hsum, hgrad]
  have hsqrt := (Real.le_sqrt (mul_nonneg (Nat.cast_nonneg _) hB) (by linarith [sq_nonneg (((n+1:ℕ):ℝ)*B)])).mpr hsq
  have hmul : torusVol*σ.upper = ((n+1+1:ℕ):ℝ)*B := by dsimp [B]; field_simp
  have hn : ((n+1+1:ℕ):ℝ) ≤ 2*((n+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_mul_eq_mul_div, le_div_iff₀ torusVol_pos]
  nlinarith only [hmul, hsqrt, mul_le_mul_of_nonneg_right hn hB]

/-- The choice of Hardy constant is uniform in particle number and in the density. -/
theorem slaterTrial_interaction_le (w : AdmissiblePairInteraction) :
    ∃ a_w : ℝ, 0 ≤ a_w ∧
      (∀ u : PeriodicH1 ℂ, Integrable (fun x => (w.shifted x)^2 * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
        (∫ x, (w.shifted x)^2 * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤
          a_w^2 * (‖u.toL2‖^2 + ∑ i, ‖u.d1 i‖^2)) ∧
      ∀ (n q : ℕ) (hq : 0 < q) (σ : SlaterDensity n) {lam : ℝ}, 0 ≤ lam →
        lam * pairInteractionEnergy w.shifted (slaterTrialState q hq σ) ≤
          (((n+1).choose 2 : ℝ) * lam * a_w) * Real.sqrt (1+2*slaterKineticBound σ) := by
  obtain ⟨a, ha, hHardy⟩ := gibbs_shifted_hardy_estimates w
  have hw : Measurable w.shifted := w.measurable.sub measurable_const
  have hwi : Integrable w.shifted lebesgueTorus3 :=
    ((w.pot_memLp (r := 1) le_rfl (by norm_num)).integrable le_rfl).sub (integrable_const _)
  let I := ∫ x, |w.shifted x| ∂lebesgueTorus3
  let A := max a ((2/torusVol)*I)
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have haA : a ≤ A := le_max_left .. 
  refine ⟨A, ha.trans haA, fun u => ⟨(hHardy u).1, (hHardy u).2.trans ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haA 2)
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  intro n q hq σ lam hlam
  have h := slaterTrial_pair_L1_le q hq σ w.shifted hw hwi
  have hc := mul_le_mul_of_nonneg_left h hlam
  cases n with
  | zero => simpa using hc
  | succ n =>
    let d := Real.sqrt (1+2*slaterKineticBound σ)
    have hu : σ.upper*I ≤ A*d :=
      calc _ ≤ (2/torusVol*d)*I := mul_le_mul_of_nonneg_right (slater_upper_le_kinetic n σ) hI
           _ = ((2/torusVol)*I)*d := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)
    calc _ ≤ lam * (((n+1+1).choose 2:ℝ)*(σ.upper*I)) := hc
      _ ≤ lam * (((n+1+1).choose 2:ℝ)*(A*d)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hlam
      _ = _ := by ring


private theorem intrinsic_kinetic_lower (n q : ℕ) (w : AdmissiblePairInteraction) {lam β₀ : ℝ}
    (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) :
    ∃ b : ℝ, ∀ (t : ℝ≥0), (t:ℝ) ≤ β₀⁻¹ → ∀ Γ : PeriodicEnsemble n q,
      ensembleKinetic Γ / 2 + b ≤
        ensembleKinetic Γ + lam*ensembleInteraction w.pot Γ - (t:ℝ)*vonNeumannEntropy Γ := by
  let m := ∑ i : Fin (n+1), ∑ _j ∈ Finset.Ioi i, min w.lowerBound 0
  let z := freePartitionLog n q (β₀/2)
  refine ⟨lam*m - β₀⁻¹*max z 0, fun t ht Γ => ?_⟩
  have he := mul_le_mul_of_nonneg_left (entropy_le_kinetic_add_const n q hβ0 Γ) t.coe_nonneg
  have hT : (t:ℝ)*β₀ ≤ 1 := (le_div_iff₀ hβ0).mp (by simpa only [one_div] using ht)
  have hc : (t:ℝ)*z ≤ β₀⁻¹*max z 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) t.coe_nonneg).trans (mul_le_mul_of_nonneg_right ht (le_max_right ..))
  have hw' : lam*m ≤ lam*ensembleInteraction w.pot Γ := mul_le_mul_of_nonneg_left (ensembleInteraction_lower w Γ) hlam
  change (t:ℝ)*vonNeumannEntropy Γ ≤ (t:ℝ)*(β₀/2*ensembleKinetic Γ+z) at he
  nlinarith only [he, hc, hw', mul_nonneg (sub_nonneg.mpr hT) (ensembleKinetic_nonneg Γ)]

theorem gibbsFreeEnergy_bddBelow (n q : ℕ) (w : AdmissiblePairInteraction) {lam β₀ : ℝ}
    (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) :
    ∃ b : ℝ, ∀ (t : ℝ≥0), (t:ℝ) ≤ β₀⁻¹ → ∀ σ : Lp ℝ 2 lebesgueTorus3,
      (b:EReal) ≤ gibbsFreeEnergy n q w.pot lam t σ := by
  obtain ⟨b, hb⟩ := intrinsic_kinetic_lower n q w hlam hβ0
  refine ⟨b, fun t ht σ => le_sInf ?_⟩
  rintro _ ⟨Γ, _, rfl⟩
  exact EReal.coe_le_coe_iff.mpr ((le_add_of_nonneg_left (div_nonneg (ensembleKinetic_nonneg Γ) (by norm_num))).trans (hb t ht Γ))

private theorem gibbs_le_slater (q : ℕ) (hq : 0 < q) (w : AdmissiblePairInteraction) {lam : ℝ}
    (hlam : 0 ≤ lam) (t : ℝ≥0) (σ : SlaterDensity n) {f : Lp ℝ 2 lebesgueTorus3}
    (hf : σ.density =ᵐ[lebesgueTorus3] f) :
    gibbsFreeEnergy n q w.pot lam t f ≤
      ((slaterKineticBound σ + lam*(((n+1).choose 2:ℝ)*(σ.upper * ∫ x, |w.pot x| ∂lebesgueTorus3)) : ℝ) : EReal) := by
  let u := slaterTrialState q hq σ
  have hn : ‖H1AsTorus.toL2As (N := n+1) (q := q) u‖ = 1 := by
    rw [show H1AsTorus.toL2As (N := n+1) (q := q) u = _ from slaterTrialState_toL2As q hq σ]
    exact slaterTrialL2State_norm n q hq σ.measurable σ.integrable σ.nonneg σ.mass
  exact (gibbsFreeEnergy_le_pure w.pot lam t u hn ((slaterTrialState_density_eq q hq σ).trans hf)).trans
    (EReal.coe_le_coe_iff.mpr <| add_le_add (slaterTrial_kinetic_le q hq σ) (mul_le_mul_of_nonneg_left
      (slaterTrial_pair_L1_le q hq σ w.pot w.measurable ((w.pot_memLp (r:=1) le_rfl (by norm_num)).integrable le_rfl)) hlam))

private def densityGradientMap {p : ℝ≥0∞} {hp1 : 1 < p} {ht : p ≠ ⊤}
    (hp2 : 2 ≤ p) (i : Fin 3) : PeriodicW2p p hp1 ht →L[ℝ] Lp ℂ 2 lebesgueTorus3 := by
  let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact Complex.ofRealCLM.compLpL 2 lebesgueTorus3 ∘L Lp.ofExponentLEL ℝ ℝ hp2 ∘L
    W2pAmbient.firstL p i ∘L (PeriodicW2pSubmodule p hp1 ht).subtypeL

private theorem densityGradientMap_eq {n : ℕ} {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) (i : Fin 3) :
    (slaterDensityOfCone hp2 hp3 ρ hρ).sobolev.d1 i = densityGradientMap hp2.le i ρ := by
  let _ : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let u := (slaterDensityOfCone hp2 hp3 ρ hρ).sobolev.d1 i
  let C : ℂ := Real.sqrt torusVol
  have he : lebesgueToHaarSingle ℂ u = C • complexHaarL2OfLp hp2.le (ρ.d1 i) :=
    (lebesgueToHaarSingle ℂ).apply_symm_apply _
  have h := lebesgueToHaarSingle_ae u
  rw [he] at h
  have hval : ⇑u =ᵐ[lebesgueTorus3] fun x => (ρ.d1 i x:ℂ) := by
    apply Measure.ae_smul_measure
    filter_upwards [h, Lp.coeFn_smul C (complexHaarL2OfLp hp2.le (ρ.d1 i)),
      coeFn_complexHaarL2OfLp hp2.le (ρ.d1 i)] with x hx hy hz
    apply mul_left_cancel₀ (show C ≠ 0 by dsimp [C]; exact_mod_cast (Real.sqrt_pos.mpr torusVol_pos).ne')
    exact hx.symm.trans (hy.trans (congrArg (C * ·) hz))
  apply Lp.ext
  apply hval.trans
  change (fun x => (ρ.d1 i x:ℂ)) =ᵐ[lebesgueTorus3] ⇑(Complex.ofRealCLM.compLpL 2 lebesgueTorus3
    (Lp.ofExponentLEL ℝ ℝ hp2.le (ρ.d1 i)))
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (Lp.ofExponentLEL ℝ ℝ hp2.le (ρ.d1 i))] with x hx
  simpa only [Lp.coeFn_ofExponentLEL, Complex.ofRealCLM_apply] using hx.symm

private theorem gibbs_cone_upper (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam M c : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ B : ℝ, ∀ (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
      (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)), ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
      ∀ t : ℝ≥0, gibbsFreeEnergy n q w.pot lam t (toL2Lp ρ.toLp hp2.le) ≤ (B:EReal) := by
  let h1 : (1:ℝ≥0∞) < p := lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2
  let ht := ne_top_of_lt hp3
  let K := ‖PeriodicW2p.contRepCLM (hp1 := h1) (hptop := ht) hp2‖ * M
  let g := fun i => ‖densityGradientMap (hp1 := h1) (ht := ht) hp2.le i‖ * M
  let N : ℝ := (n+1:ℕ)
  let I := ∫ x, |w.pot x| ∂lebesgueTorus3
  let D := (∑ i, (g i)^2)/(8*c) + (1/2:ℝ)*∑ l : Fin (n+1), (l.val:ℝ)^2*(torusVol*K/N)^2
  have hK : 0 ≤ K := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hM
  refine ⟨D + lam*(((n+1).choose 2:ℝ)*(K*I)), fun ρ hρ hρM hρc t => ?_⟩
  let σ := slaterDensityOfCone hp2 hp3 ρ hρ
  have hu : σ.upper ≤ K := ((PeriodicW2p.contRepCLM hp2).le_opNorm ρ).trans
    (mul_le_mul_of_nonneg_left hρM (ContinuousLinearMap.opNorm_nonneg _))
  have hU := (σ.nonneg 0).trans (σ.le_upper 0)
  have hgrad (i) : ‖σ.sobolev.d1 i‖ ≤ g i := by
    rw [densityGradientMap_eq hp2 hp3 ρ hρ i]
    exact ((densityGradientMap hp2.le i).le_opNorm ρ).trans
      (mul_le_mul_of_nonneg_left hρM (ContinuousLinearMap.opNorm_nonneg _))
  have hD : slaterKineticBound σ ≤ D := by
    have hlow : c ≤ σ.lower := hρc
    apply add_le_add
    · apply div_le_div₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgrad i) 2) (by positivity)
      exact mul_le_mul_of_nonneg_left hlow (by norm_num)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply pow_le_pow_left₀ (div_nonneg (mul_nonneg torusVol_pos.le hU) (Nat.cast_nonneg _))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu torusVol_pos.le) (Nat.cast_nonneg _)
  have hf : σ.density =ᵐ[lebesgueTorus3] ⇑(toL2Lp ρ.toLp hp2.le) :=
    (ρ.contRep_ae_eq hp2).trans (((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp).symm
  exact (gibbs_le_slater q hq w hlam t σ hf).trans (EReal.coe_le_coe_iff.mpr (add_le_add hD
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
      (integral_nonneg fun _ => abs_nonneg _)) (Nat.cast_nonneg _)) hlam)))

private theorem real_potential_test (n q : ℕ) (w : Torus3 → ℝ) (lam : ℝ) (t : ℝ≥0)
    {ρ g η : Lp ℝ 2 lebesgueTorus3} (hsub : InGibbsSubdiff n q w lam t ρ g)
    {b B : ℝ} (hlo : (b:EReal) ≤ gibbsFreeEnergy n q w lam t ρ)
    (hhi : gibbsFreeEnergy n q w lam t η ≤ (B:EReal)) :
    b + ⟪g, η-ρ⟫_ℝ ≤ B := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add]
  exact (add_le_add hlo le_rfl).trans ((hsub.2 η).trans hhi)

theorem gibbs_potential_pairing_bound (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ}
    (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) (hM : 0 < M) (hc : 0 < c) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (t : ℝ≥0) (_hT : (t:ℝ) ≤ β₀⁻¹)
        (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) (_hρM : ‖ρ‖ ≤ M)
        (_hρc : c ≤ sInf (Set.range (ρ.contRep hp2)))
        (_hs : InGibbsSubdiff n q w.pot lam t (toL2Lp ρ.toLp hp2.le) (-toL2Lp v.val hp2.le)),
        |∫ x, v.val x * ρ.toLp x ∂lebesgueTorus3| ≤ C₂ := by
  let h1 : (1:ℝ≥0∞) < p := lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2
  let ht := ne_top_of_lt hp3
  let _ : Fact ((1:ℝ≥0∞) ≤ p) := ⟨h1.le⟩
  let X := PeriodicW2p p h1 ht
  let N : ℝ := (n+1:ℕ)
  let r := N/torusVol
  have hr : 0 < r := div_pos (by dsimp [N]; positivity) torusVol_pos
  let θ := c/(2*r)
  have hθ : 0 < θ := div_pos hc (by positivity)
  have hθr : θ*r = c/2 := by dsimp [θ]; field_simp
  let bar : X := constW2p r
  let U : X →L[ℝ] Lp ℝ p lebesgueTorus3 := (W2pAmbient.valueL p).comp (PeriodicW2pSubmodule p h1 ht).subtypeL
  let J := (Lp.ofExponentLEL ℝ ℝ hp2.le).comp U
  have hJ (u : X) : J u = toL2Lp u.toLp hp2.le := by
    apply Lp.ext
    have he : ⇑(toL2Lp u.toLp hp2.le) =ᵐ[lebesgueTorus3] ⇑u.toLp :=
      ((Lp.memLp u.toLp).mono_exponent hp2.le).coeFn_toLp
    exact (Filter.EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp2.le (U u))).trans he.symm
  let mass := (integralTorus3CLM p ht).comp U
  have hmass (u : X) : mass u = ∫ x, u.toLp x ∂lebesgueTorus3 := integralTorus3CLM_apply p ht (U u)
  have hbar : ⇑bar.toLp =ᵐ[lebesgueTorus3] fun _ => r := Lp.coeFn_const p lebesgueTorus3 r
  have hbr : (bar.contRep hp2 : Torus3 → ℝ) = fun _ => r := by
    have : lebesgueTorus3.IsOpenPosMeasure := by
      change lebesgueTorus3CZ.IsOpenPosMeasure
      rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
    exact Measure.eq_of_ae_eq ((bar.contRep_ae_eq hp2).trans hbar) (bar.contRep hp2).continuous continuous_const
  have hvol : lebesgueTorus3.real Set.univ = torusVol := by simp [measureReal_def, lebesgueTorus3, torusVol_pos.le]
  have hmassbar : mass bar = N := by
    rw [hmass, integral_congr_ae hbar, integral_const, hvol, smul_eq_mul]
    dsimp [r]; field_simp [torusVol_pos.ne']
  have hbarLower : sInf (Set.range (bar.contRep hp2)) = r := by rw [hbr]; simp
  have hbarCone : bar ∈ DensityConeWPlus p hp2 hp3 (n+1) :=
    ⟨(hmass bar).symm.trans hmassbar, hbarLower.symm ▸ hr⟩
  let m := (1+θ)*M + θ*‖bar‖ + ‖bar‖
  let c' := min (c/2) r
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hc' : 0 < c' := lt_min (half_pos hc) hr
  obtain ⟨b,hb⟩ := gibbsFreeEnergy_bddBelow n q w hlam hβ0
  obtain ⟨B,hB⟩ := gibbs_cone_upper n q hq hp2 hp3 w hlam hm hc'
  refine ⟨|B-b| + |B-b|/θ, by positivity, ?_⟩
  intro v t hT ρ hρ hρM hρc hsub
  let v' := toL2Lp v.val hp2.le
  have hv : ⇑v' =ᵐ[lebesgueTorus3] ⇑v.val := ((Lp.memLp v.val).mono_exponent hp2.le).coeFn_toLp
  have hv0 : (∫ x, v' x ∂lebesgueTorus3) = 0 := by
    rw [integral_congr_ae hv, ← integralTorus3CLM_apply p ht]
    exact v.property
  have hJbar : ⇑(J bar) =ᵐ[lebesgueTorus3] fun _ => r :=
    (Filter.EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp2.le (U bar))).trans hbar
  have hmid : ⟪v', J bar⟫_ℝ = 0 := by
    rw [L2.inner_def]
    calc _ = ∫ x, r * v' x ∂lebesgueTorus3 := integral_congr_ae (hJbar.mono fun x hx => by simp [hx, RCLike.inner_apply])
      _ = 0 := by rw [integral_const_mul, hv0, mul_zero]
  let η : X := (1+θ) • ρ - θ • bar
  have hetaM : ‖η‖ ≤ m := by
    have hh := norm_sub_le ((1+θ) • ρ) (θ • bar)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1+θ), Real.norm_of_nonneg hθ.le] at hh
    calc ‖η‖ ≤ (1+θ)*‖ρ‖ + θ*‖bar‖ := hh
         _ ≤ (1+θ)*M + θ*‖bar‖ := add_le_add (mul_le_mul_of_nonneg_left hρM (by linarith)) le_rfl
         _ ≤ m := le_add_of_nonneg_right (norm_nonneg bar)
  have heval (x : Torus3) : η.contRep hp2 x = (1+θ)*ρ.contRep hp2 x - θ*r := by
    rw [← PeriodicW2p.contRepCLM_apply]
    simp only [η, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, PeriodicW2p.contRepCLM_apply,
      smul_eq_mul, congrFun hbr x]
  have hetaC : c/2 ≤ sInf (Set.range (η.contRep hp2)) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have hx := hρc.trans (csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩)
    rw [heval, hθr]
    nlinarith [mul_nonneg hθ.le (hc.le.trans hx)]
  have hetaCone : η ∈ DensityConeWPlus p hp2 hp3 (n+1) := by
    constructor
    · rw [← hmass, show mass η = (1+θ)*mass ρ - θ*mass bar by simp [η], hmassbar, hmass ρ, hρ.1]
      change (1+θ)*N-θ*N = N
      ring
    · exact (half_pos hc).trans_le hetaC
  have hlow := hb t hT (toL2Lp ρ.toLp hp2.le)
  have hbarM : ‖bar‖ ≤ m := by dsimp [m]; linarith [mul_nonneg (show 0 ≤ 1+θ by linarith) hM.le, mul_nonneg hθ.le (norm_nonneg bar)]
  have hhi := real_potential_test n q w.pot lam t hsub hlow (hB bar hbarCone hbarM
    ((min_le_right ..).trans_eq hbarLower.symm) t)
  have hlo := real_potential_test n q w.pot lam t hsub hlow (hB η hetaCone hetaM ((min_le_left ..).trans hetaC) t)
  rw [← hJ ρ, ← hJ bar] at hhi
  rw [← hJ ρ, ← hJ η, show J η = (1+θ) • J ρ - θ • J bar by simp [η]] at hlo
  change b + ⟪-v', J bar-J ρ⟫_ℝ ≤ B at hhi
  simp only [inner_neg_left, inner_sub_right, hmid] at hhi
  change b + ⟪-v', ((1+θ) • J ρ - θ • J bar) - J ρ⟫_ℝ ≤ B at hlo
  simp only [inner_neg_left, inner_sub_right, real_inner_smul_right, hmid, mul_zero] at hlo
  have hpair : ⟪v',J ρ⟫_ℝ = ∫ x, v.val x * ρ.toLp x ∂lebesgueTorus3 := by
    rw [L2.inner_def]
    have hρ' : ⇑(J ρ) = ⇑ρ.toLp := Lp.coeFn_ofExponentLEL hp2.le (U ρ)
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp only [RCLike.inner_apply, RCLike.conj_to_real, hx, hρ', mul_comm]
  rw [← hpair]
  apply abs_le.mpr
  have hneg : -⟪v',J ρ⟫_ℝ ≤ |B-b|/θ := (le_div_iff₀ hθ).mpr (by linarith [le_abs_self (B-b)])
  constructor <;> linarith [abs_nonneg (B-b), div_nonneg (abs_nonneg (B-b)) hθ.le, le_abs_self (B-b)]

/-- A minimizing ensemble must attain the constrained energy at its own density. -/
def IsGibbsConstrainedMinimizer (w : Torus3 → ℝ) (lam : ℝ) (t : ℝ≥0)
    (ρ : Lp ℝ 2 lebesgueTorus3) (Γ : PeriodicEnsemble n q) : Prop :=
  ensembleDensity Γ =ᵐ[lebesgueTorus3] ρ ∧
    ((ensembleKinetic Γ + lam*ensembleInteraction w Γ - (t:ℝ)*vonNeumannEntropy Γ : ℝ) : EReal) =
      gibbsFreeEnergy n q w lam t ρ

theorem gibbs_kinetic_entropy_bounds (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 < β₀)
    (hM : 0 < M) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), (t:ℝ) ≤ β₀⁻¹ →
      ∀ (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) → ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
      ∀ Γ : PeriodicEnsemble n q, IsGibbsConstrainedMinimizer w.pot lam t (toL2Lp ρ.toLp hp2.le) Γ →
        ensembleKinetic Γ ≤ C ∧ vonNeumannEntropy Γ ≤ C := by
  obtain ⟨b, hb⟩ := intrinsic_kinetic_lower n q w hlam hβ0
  obtain ⟨B, hB⟩ := gibbs_cone_upper n q hq hp2 hp3 w hlam hM.le hc
  let T := 2*(B-b)
  let C := max 0 (max T (β₀/2*T + freePartitionLog n q (β₀/2)))
  refine ⟨C, le_max_left .., ?_⟩
  intro t ht ρ hρ hρM hρc Γ hΓ
  have hcost := EReal.coe_le_coe_iff.mp (hΓ.2.trans_le (hB ρ hρ hρM hρc t))
  have hT : ensembleKinetic Γ ≤ T := by dsimp [T]; linarith only [hb t ht Γ, hcost]
  have hS := (entropy_le_kinetic_add_const n q hβ0 Γ).trans
    (add_le_add (mul_le_mul_of_nonneg_left hT (half_pos hβ0).le) le_rfl)
  exact ⟨hT.trans ((le_max_left ..).trans (le_max_right ..)), hS.trans ((le_max_right ..).trans (le_max_right ..))⟩


private def modeH1 (k : Fin 3 → ℤ) : PeriodicH1 ℂ := by
  let u := (Real.sqrt torusVol:ℂ) • scalarMode k
  let d := fun i => (Complex.I*(k i:ℂ)) • u
  refine ⟨WithLp.toLp 2 (u, WithLp.toLp 2 d), ?_⟩
  simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf]
  intro m i
  apply sub_eq_zero.mpr
  change singlePhysicalParseval (d i) m = (Complex.I*(m i:ℂ)) • singlePhysicalParseval u m
  simp only [d, u, map_smul, scalarMode, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases hm : k=m
  · subst m; rfl
  · simp [lp.single_apply, Ne.symm hm]

private theorem modeH1_ae (k : Fin 3 → ℤ) :
    ⇑(modeH1 k).toL2 =ᵐ[lebesgueTorus3] char3 k := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt torusVol:ℂ) (scalarMode k), scalarMode_ae k] with x hx hk
  refine hx.trans ?_
  change (Real.sqrt torusVol:ℂ) * scalarMode k x = _
  rw [hk, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (by
    exact_mod_cast (Real.sqrt_pos.mpr torusVol_pos).ne'), one_mul]

private theorem modeH1_d1_ae (k : Fin 3 → ℤ) (i : Fin 3) :
    ⇑((modeH1 k).d1 i) =ᵐ[lebesgueTorus3] fun x => (Complex.I*(k i:ℂ))*char3 k x := by
  filter_upwards [Lp.coeFn_smul (Complex.I*(k i:ℂ)) (modeH1 k).toL2, modeH1_ae k] with x hx hk
  exact hx.trans (congrArg ((Complex.I*(k i:ℂ))*·) hk)

private theorem singlePolynomial_hardy {ι : Type} [Countable ι] (s : Finset ι) (K : ι → Fin 3 → ℤ) (v : ι → ℂ)
    {w : Torus3 → ℝ} {A : ℝ} (hw : ∀ u : PeriodicH1 ℂ,
      Integrable (fun x => (w x)^2 * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, (w x)^2 * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤ A^2*(‖u.toL2‖^2+∑ i, ‖u.d1 i‖^2))
    (y : Torus3) :
    let F := fun x => ∑ z ∈ s, v z * char3 (K z) x
    let D := fun i x => ∑ z ∈ s, (Complex.I*(K z i:ℂ))*(v z*char3 (K z) x)
    (∫ x, (w (x-y))^2 * ‖F x‖^2 ∂lebesgueTorus3) ≤
      A^2*((∫ x, ‖F x‖^2 ∂lebesgueTorus3) + ∑ i, ∫ x, ‖D i x‖^2 ∂lebesgueTorus3) := by
  let := torusInvariant
  let b := fun z => v z * char3 (K z) y
  let u : PeriodicH1 ℂ := ∑ z ∈ s, b z • modeH1 (K z)
  let F := fun x => ∑ z ∈ s, v z * char3 (K z) x
  let D := fun i x => ∑ z ∈ s, (Complex.I*(K z i:ℂ))*(v z*char3 (K z) x)
  have hv : ⇑u.toL2 =ᵐ[lebesgueTorus3] fun x => F (x+y) := by
    simp only [u, map_sum, map_smul]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (fun z => Lp.coeFn_smul (b z) (modeH1 (K z)).toL2),
      ae_all_iff.mpr (fun z => modeH1_ae (K z))] with x hs hs'
    apply Finset.sum_congr rfl
    intro z _
    have hx' := hs' z
    refine (hs z).trans ?_
    change b z * (modeH1 (K z)).toL2 x = v z * char3 (K z) (x+y)
    rw [hx', char3_add_arg]; dsimp [b]; ring
  have hd (i) : ⇑(u.d1 i) =ᵐ[lebesgueTorus3] fun x => D i (x+y) := by
    simp only [u, map_sum, map_smul]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (fun z => Lp.coeFn_smul (b z) ((modeH1 (K z)).d1 i)),
      ae_all_iff.mpr (fun z => modeH1_d1_ae (K z) i)] with x hs hs'
    apply Finset.sum_congr rfl
    intro z _
    have hx' := hs' z
    refine (hs z).trans ?_
    change b z * (modeH1 (K z)).d1 i x = _
    rw [hx', char3_add_arg]; dsimp [b]; ring
  have hnorm (v : Lp ℂ 2 lebesgueTorus3) (f : Torus3 → ℂ) (hf : ⇑v =ᵐ[lebesgueTorus3] fun x => f (x+y)) :
      ‖v‖^2 = ∫ x, ‖f x‖^2 ∂lebesgueTorus3 :=
    (norm_sq_integral_of_toLp v).symm.trans ((integral_congr_ae (hf.mono fun _ hx =>
      congrArg (fun z : ℂ => ‖z‖^2) hx)).trans (integral_add_right_eq_self (fun x => ‖f x‖^2) y))
  have hb := (hw u).2
  rw [hnorm _ _ hv] at hb
  simp_rw [hnorm _ _ (hd _)] at hb
  apply Eq.trans_le _ hb
  rw [← integral_add_right_eq_self (fun x => w (x-y)^2 * ‖F x‖^2) y]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  simp only [add_sub_cancel_right, hx]

private theorem manyPoly_integral_sq {N q : ℕ} (S : Finset (TorusMode N)) (c : TorusMode N → SpinSpace N q) :
    (∫ X, ‖manyPoly S c X‖^2 ∂haarTorus3N N) = ∑ k ∈ S, ‖c k‖^2 := by
  classical
  let E := parsevalEquivTorus3N N q
  let f := fun k => E.symm (lp.single 2 k (c k))
  let u := ∑ k ∈ S, f k
  have hu : ⇑u =ᵐ[haarTorus3N N] manyPoly S c := by
    refine (Lp.coeFn_fun_finsetSum S f).trans ?_
    filter_upwards [ae_all_iff.mpr (fun k => parsevalN_single_ae k (c k))] with X hX
    exact Finset.sum_congr rfl (fun k _ => hX k)
  have h1 : (∫ X, ‖manyPoly S c X‖^2 ∂haarTorus3N N) = ‖u‖^2 := by
    have hh := L2.inner_def (𝕜 := ℂ) u u
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at hh
    exact (integral_congr_ae (hu.mono fun _ hx => congrArg (fun z : SpinSpace N q => ‖z‖^2) hx.symm)).trans
      (show (∫ X, ‖u X‖^2 ∂haarTorus3N N) = ‖u‖^2 from Complex.ofReal_injective hh.symm)
  rw [h1, ← E.norm_map u]
  have hinner : ⟪E u, E u⟫_ℂ = ((∑ k ∈ S, ‖c k‖^2 : ℝ):ℂ) := by
    simp only [u, f, map_sum, LinearIsometryEquiv.apply_symm_apply, sum_inner, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [inner_sum]
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [lp.inner_single_left, lp.single_apply_self, inner_self_eq_norm_sq_to_K]; norm_cast
    · intro l _ hl
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (Ne.symm hl), inner_zero_right]
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hinner
  exact Complex.ofReal_injective hinner

private def torusCoordDifference {n : ℕ} (j : Fin (n+1)) (τ : Torus3N n → Torus3) (X : Torus3N (n+1)) : Torus3 :=
  X j - τ ((torusSplit j) X).2

private theorem torusCoord_integrable {n : ℕ} {f : Torus3 → ℝ} (hm : Measurable f)
    (hf : Integrable f lebesgueTorus3) (j : Fin (n+1)) (τ : Torus3N n → Torus3) (hτ : Measurable τ) :
    Integrable (fun X => f (torusCoordDifference j τ X)) (lebesgueTorus3N (n+1)) := by
  let := torusInvariant
  let μ := lebesgueTorus3
  let ν := lebesgueTorus3N n
  let F := fun p : Torus3 × Torus3N n => f (p.1-τ p.2)
  have hF : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' (hm.comp (measurable_fst.sub (hτ.comp measurable_snd))).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun Y => (measurePreserving_sub_right μ (τ Y)).integrable_comp_of_integrable hf, ?_⟩
    have hinner (Y : Torus3N n) : (∫ x, ‖f (x-τ Y)‖ ∂μ) = ∫ x, ‖f x‖ ∂μ :=
      (measurePreserving_sub_right μ (τ Y)).integral_comp (MeasurableEquiv.subRight _).measurableEmbedding (fun z => ‖f z‖)
    change Integrable (fun Y => ∫ x, ‖f (x-τ Y)‖ ∂μ) ν
    exact (integrable_const (μ := ν) (∫ x, ‖f x‖ ∂μ)).congr (.of_forall fun Y => (hinner Y).symm)
  have h := (measurePreserving_torusSplit (n := n) j).integrable_comp_of_integrable hF
  apply h.congr
  exact .rfl

private theorem polynomial_spin_slice {n q : ℕ} (S : Finset (TorusMode (n+1)))
    (c : TorusMode (n+1) → SpinSpace (n+1) q) (j : Fin (n+1)) (Y : Torus3N n)
    (s : Fin (n+1) → Fin q) (x : Torus3) :
    (manyPoly S c (j.insertNth x Y)) s =
      ∑ k ∈ S, ((∏ r, char3 (k (j.succAbove r)) (Y r)) * c k s) * char3 (k j) x := by
  unfold manyPoly
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [characterN, Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

set_option maxHeartbeats 1000000 in
private theorem polynomial_coord_hardy {n q : ℕ} (S : Finset (TorusMode (n+1)))
    (c : TorusMode (n+1) → SpinSpace (n+1) q) {w : Torus3 → ℝ} {A : ℝ}
    (hm : Measurable w) (hi : Integrable (fun x => w x ^ 2) lebesgueTorus3)
    (hw : ∀ u : PeriodicH1 ℂ, Integrable (fun x => (w x)^2 * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, (w x)^2 * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤ A^2*(‖u.toL2‖^2+∑ i, ‖u.d1 i‖^2))
    (j : Fin (n+1)) (τ : Torus3N n → Torus3) (hτ : Measurable τ) :
    let P := manyPoly S c
    let D := fun i => manyPoly S (fun m => (Complex.I*(m j i:ℂ)) • c m)
    (∫ X, w (torusCoordDifference j τ X)^2 * ‖P X‖^2 ∂lebesgueTorus3N (n+1)) ≤
      A^2 * ((∫ X, ‖P X‖^2 ∂lebesgueTorus3N (n+1)) + ∑ i : Fin 3, ∫ X, ‖D i X‖^2 ∂lebesgueTorus3N (n+1)) := by
  let μ := lebesgueTorus3
  let ν := lebesgueTorus3N n
  let e := torusSplit j
  let P := manyPoly S c
  let D := fun i => manyPoly S (fun m => (Complex.I*(m j i:ℂ)) • c m)
  let W := fun X : Torus3N (n+1) => w (torusCoordDifference j τ X)^2
  let ι := Fin (n+1) → Fin q
  let F := fun X => W X*‖P X‖^2
  let H := fun X => ‖P X‖^2 + ∑ i : Fin 3, ‖D i X‖^2
  have hcP : Continuous P := continuous_manyPoly _ _
  have hcD (i) : Continuous (D i) := continuous_manyPoly _ _
  have hcH : Continuous H := hcP.norm.pow 2 |>.add (continuous_finsetSum _ (fun i _ => (hcD i).norm.pow 2))
  have hiH : Integrable H (lebesgueTorus3N (n+1)) := hcH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPmax (X) : ‖‖P X‖^2‖ ≤ ‖(⟨P,hcP⟩ : C(_, _))‖^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm ⟨_,hcP⟩ X) _
  have hiF : Integrable F (lebesgueTorus3N (n+1)) := (torusCoord_integrable (hm.pow_const 2) hi j τ hτ).mul_bdd
    (hcP.norm.pow 2).aestronglyMeasurable (.of_forall hPmax)
  have bound (Y : Torus3N n) : (∫ x, F (e.symm (x,Y)) ∂μ) ≤ A^2 * ∫ x, H (e.symm (x,Y)) ∂μ := by
    let f := fun (s : ι) (x : Torus3) => P (j.insertNth x Y) s
    let d := fun i (s : ι) (x : Torus3) => D i (j.insertNth x Y) s
    have hs (s : ι) : (∫ x, w (x-τ Y)^2 * ‖f s x‖^2 ∂μ) ≤
        A^2*((∫ x, ‖f s x‖^2 ∂μ) + ∑ i, ∫ x, ‖d i s x‖^2 ∂μ) := by
      let a := fun m : TorusMode (n+1) => (∏ r, char3 (m (j.succAbove r)) (Y r)) * c m s
      have h := singlePolynomial_hardy S (fun m => m j) a hw (τ Y)
      dsimp only at h
      have hf (x) : f s x = ∑ m ∈ S, a m * char3 (m j) x := polynomial_spin_slice .. 
      have hd (i x) : d i s x = ∑ m ∈ S, (Complex.I*(m j i:ℂ))*(a m*char3 (m j) x) := by
        rw [show d i s x = _ from polynomial_spin_slice S (fun m => (Complex.I*(m j i:ℂ)) • c m) j Y s x]
        apply Finset.sum_congr rfl
        intro m _
        change _ * ((Complex.I*(m j i:ℂ))*c m s) * _ = _
        dsimp [a]; ring
      simp only [hf, hd]
      exact h
    have hpos (x) : W (e.symm (x,Y)) = w (x-τ Y)^2 := by
      simp only [W, torusCoordDifference, e, MeasurableEquiv.apply_symm_apply]
      change w (j.insertNth (α := fun _ : Fin (n+1) => Torus3) x Y j - τ Y)^2 = _
      rw [Fin.insertNth_apply_same]
    have hx (x) : F (e.symm (x,Y)) = ∑ s, w (x-τ Y)^2*‖f s x‖^2 := by
      dsimp only [F]
      rw [hpos, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; rfl
    have hH (x) : H (e.symm (x,Y)) = (∑ s, ‖f s x‖^2) + ∑ s, ∑ i : Fin 3, ‖d i s x‖^2 := by
      simp only [H, PiLp.norm_sq_eq_of_L2]
      rw [Finset.sum_comm (s := Finset.univ (α := ι))]
      rfl
    have hins : Continuous (fun x : Torus3 => j.insertNth (α := fun _ : Fin (n+1) => Torus3) x Y) := by
      apply continuous_pi
      intro m
      refine j.succAboveCases ?_ (fun a => ?_) m
      · simp only [Fin.insertNth_apply_same]; exact continuous_id
      · simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
    have hfcont (s : ι) : Continuous (f s) := (PiLp.continuous_apply 2 _ s).comp (hcP.comp hins)
    have hdcont (i) (s : ι) : Continuous (d i s) := (PiLp.continuous_apply 2 _ s).comp ((hcD i).comp hins)
    have hfi (s : ι) : Integrable (fun x => ‖f s x‖^2) μ :=
      ((hfcont s).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdi (i) (s : ι) : Integrable (fun x => ‖d i s x‖^2) μ :=
      ((hdcont i s).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let := torusInvariant
    have hwsi : Integrable (fun x => w (x-τ Y)^2) μ := (measurePreserving_sub_right μ (τ Y)).integrable_comp_of_integrable hi
    have hfwi (s : ι) : Integrable (fun x => w (x-τ Y)^2 * ‖f s x‖^2) μ :=
      hwsi.mul_bdd ((hfcont s).norm.pow 2).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm ⟨_,hfcont s⟩ x) _)
    simp_rw [hx, hH]
    rw [integral_finsetSum _ (fun s _ => hfwi s), integral_add (integrable_finsetSum _ (fun s _ => hfi s))
      (integrable_finsetSum _ (fun s _ => integrable_finsetSum _ fun i _ => hdi i s))]
    simp_rw [integral_finsetSum _ (fun s _ => hfi s), integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun i _ => hdi i s),
      integral_finsetSum _ (fun i _ => hdi i _)]
    exact (Finset.sum_le_sum fun s _ => hs s).trans_eq (by rw [← Finset.mul_sum, Finset.sum_add_distrib])
  have hsplit := (measurePreserving_torusSplit (n := n) j).symm
  have hiF' := hsplit.integrable_comp_of_integrable hiF
  have hiH' := hsplit.integrable_comp_of_integrable hiH
  have h := integral_mono hiF'.integral_prod_right (hiH'.integral_prod_right.const_mul (A^2)) bound
  rw [integral_const_mul, ← integral_prod_symm _ hiF', ← integral_prod_symm _ hiH'] at h
  have heF := hsplit.integral_comp' F
  have heH := hsplit.integral_comp' H
  change (∫ z, F (e.symm z) ∂μ.prod ν) ≤ A^2 * (∫ z, H (e.symm z) ∂μ.prod ν) at h
  rw [heF, heH] at h
  have hPD (i) : Integrable (fun X => ‖D i X‖^2) (lebesgueTorus3N (n+1)) :=
    ((hcD i).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP : Integrable (fun X => ‖P X‖^2) (lebesgueTorus3N (n+1)) := (hcP.norm.pow 2).integrable_of_hasCompactSupport (μ := lebesgueTorus3N (n+1)) (HasCompactSupport.of_compactSpace _)
  have hsum : Integrable (fun X => ∑ i, ‖D i X‖^2) (lebesgueTorus3N (n+1)) := integrable_finsetSum _ fun i _ => hPD i
  change (∫ X, F X ∂lebesgueTorus3N (n+1)) ≤ A^2 * ∫ X, (‖P X‖^2 + ∑ i, ‖D i X‖^2) ∂lebesgueTorus3N (n+1) at h
  rw [integral_add hP hsum, integral_finsetSum _ (fun i _ => hPD i)] at h
  exact h

private theorem physical_poly_norm {N q : ℕ} (S : Finset (TorusMode N)) (c : TorusMode N → SpinSpace N q) :
    (∫ X, ‖manyPoly S (fun k => (Real.sqrt (torusVol^N))⁻¹ • c k) X‖^2 ∂lebesgueTorus3N N) =
      ∑ k ∈ S, ‖c k‖^2 := by
  have hV := pow_pos torusVol_pos N
  rw [lebesgueTorus3N_eq_smul_haarTorus3N, integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal torusVol_pos.le, manyPoly_integral_sq]
  have he (k) : ‖(Real.sqrt (torusVol^N))⁻¹ • c k‖^2 = (torusVol^N)⁻¹ * ‖c k‖^2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hV.le]
  simp only [he, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]

private theorem bounded_positive_integral_limit {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {g : ℕ → α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f μ) (hp : 0 ≤ᵐ[μ] f)
    (hg : ∀ i, Integrable (g i) μ) (hg0 : ∀ i, 0 ≤ᵐ[μ] g i)
    (hl : ∀ᵐ x ∂μ, Filter.Tendsto (fun i => g i x) Filter.atTop (nhds (f x)))
    (hb : ∀ i, ∫ x, g i x ∂μ ≤ C) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  have hB : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal C := calc
    _ = ∫⁻ x, Filter.liminf (fun i => ENNReal.ofReal (g i x)) Filter.atTop ∂μ :=
      lintegral_congr_ae (hl.mono fun _ hx => ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le' fun i => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hg i).aemeasurable
    _ ≤ _ := Filter.liminf_le_of_frequently_le' (.of_forall fun i =>
      (ofReal_integral_eq_lintegral_ofReal (hg i) (hg0 i)).symm.le.trans (ENNReal.ofReal_le_ofReal (hb i)))
  have hi : Integrable f μ := ⟨hf,(hasFiniteIntegral_iff_ofReal hp).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).mp ((ofReal_integral_eq_lintegral_ofReal hi hp).le.trans hB)⟩

set_option maxHeartbeats 1600000 in
private theorem manybody_coord_hardy {n q : ℕ} (u : H1AsTorus (n+1) q) {w : Torus3 → ℝ} {A : ℝ}
    (hm : Measurable w) (hi : Integrable (fun x => w x^2) lebesgueTorus3)
    (hw : ∀ v : PeriodicH1 ℂ, Integrable (fun x => (w x)^2 * ‖v.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, (w x)^2 * ‖v.toL2 x‖^2 ∂lebesgueTorus3) ≤ A^2*(‖v.toL2‖^2+∑ i, ‖v.d1 i‖^2))
    (j : Fin (n+1)) (τ : Torus3N n → Torus3) (hτ : Measurable τ) :
    let v := H1AsTorus.toL2 (N := n+1) (q := q) u
    Integrable (fun X => w (torusCoordDifference j τ X)^2*‖v X‖^2) (lebesgueTorus3N (n+1)) ∧
      (∫ X, w (torusCoordDifference j τ X)^2 * ‖v X‖^2 ∂lebesgueTorus3N (n+1)) ≤
        A^2*(‖v‖^2+∑ i : Fin 3, ‖H1AsTorus.d1 (q := q) j i u‖^2) := by
  let N := n+1
  let v := H1AsTorus.toL2 (q := q) u
  let z := lebesgueToHaarL2Equiv N q v
  let c := fun m => physicalFourierCoeff m v
  let d := fun i => H1AsTorus.d1 (q := q) j i u
  let V := Real.sqrt (torusVol^N)
  have hV : 0 < V := Real.sqrt_pos.mpr (pow_pos torusVol_pos _)
  let P := fun S => manyPoly S (fun m => V⁻¹ • c m)
  let W := fun X : Torus3N N => w (torusCoordDifference j τ X)^2
  have hW : Integrable W (lebesgueTorus3N N) := torusCoord_integrable (hm.pow_const 2) hi j τ hτ
  have hcont (S) : Continuous (P S) := continuous_manyPoly _ _
  have hint (S) : Integrable (fun X => W X * ‖P S X‖^2) (lebesgueTorus3N N) :=
    hW.mul_bdd ((hcont S).norm.pow 2).aestronglyMeasurable (.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm ⟨_,hcont S⟩ X) _)
  have henergy (S : Finset (TorusMode N)) : (∫ X, W X * ‖P S X‖^2 ∂lebesgueTorus3N N) ≤
      A^2*(‖v‖^2+∑ i, ‖d i‖^2) := by
    have h := polynomial_coord_hardy S (fun m => V⁻¹ • c m) hm hi hw j τ hτ
    dsimp only at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)) (sq_nonneg _))
    · rw [physical_poly_norm]
      exact (hasSum_physicalFourierCoeff_sq v).summable.sum_le_tsum S (fun _ _ => sq_nonneg _) |>.trans_eq
        (hasSum_physicalFourierCoeff_sq v).tsum_eq
    · have he (m : TorusMode N) : (Complex.I*(m j i:ℂ)) • (V⁻¹ • c m) =
          V⁻¹ • physicalFourierCoeff m (d i) := by
        rw [show physicalFourierCoeff m (d i) = (Complex.I*(m j i:ℂ)) • c m from u.val.fourierCoeff_d1 (j,i) m, smul_comm]
      simp_rw [he]
      rw [physical_poly_norm]
      exact ((hasSum_physicalFourierCoeff_sq (d i)).summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq
        (hasSum_physicalFourierCoeff_sq (d i)).tsum_eq
  obtain ⟨S,hS⟩ := manyPoly_approx_ae z
  have hlim : ∀ᵐ X ∂lebesgueTorus3N N, Filter.Tendsto (fun b => P (S b) X) Filter.atTop (nhds (v X)) := by
    have hac : ae (lebesgueTorus3N N) ≤ ae (haarTorus3N N) := by
      rw [lebesgueTorus3N_eq_smul_haarTorus3N]; exact fun _ h => Measure.ae_smul_measure h _
    apply Filter.Eventually.filter_mono hac
    filter_upwards [hS, lebesgueToHaarL2Equiv_ae v] with X hx hy
    change Filter.Tendsto (fun b => manyPoly (S b) c X) _ (nhds (z X)) at hx
    change z X = V • v X at hy
    have H := hx.const_smul (V⁻¹)
    rw [hy, inv_smul_smul₀ hV.ne'] at H
    apply H.congr
    intro b
    simp only [P, manyPoly, Finset.smul_sum, smul_comm (V⁻¹)]
    rfl
  apply bounded_positive_integral_limit (g := fun b X => W X*‖P (S b) X‖^2)
    (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (hW.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable v).norm.pow 2))
    (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun b => hint (S b))
    (fun _ => .of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hlim.mono fun _ hx => (hx.norm.pow 2).const_mul _) (fun b => henergy (S b))

private theorem manybody_pair_hardy {n q : ℕ} (u : H1AsTorus (n+1) q) {w : Torus3 → ℝ} {A : ℝ}
    (hm : Measurable w) (hi : Integrable (fun x => w x^2) lebesgueTorus3)
    (hw : ∀ v : PeriodicH1 ℂ, Integrable (fun x => (w x)^2 * ‖v.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, (w x)^2 * ‖v.toL2 x‖^2 ∂lebesgueTorus3) ≤ A^2*(‖v.toL2‖^2+∑ i, ‖v.d1 i‖^2))
    (j k : Fin (n+1)) (hk : k ≠ j) :
    let v := H1AsTorus.toL2 (N := n+1) (q := q) u
    Integrable (fun X => w (X j-X k)^2*‖v X‖^2) (lebesgueTorus3N (n+1)) ∧
      (∫ X, w (X j-X k)^2 * ‖v X‖^2 ∂lebesgueTorus3N (n+1)) ≤
        A^2*(‖v‖^2+∑ i : Fin 3, ‖H1AsTorus.d1 (q := q) j i u‖^2) := by
  let b := (finSuccAboveEquiv j).symm ⟨k,hk⟩
  have hb : j.succAbove b = k := congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨k,hk⟩)
  have he (X : Torus3N (n+1)) : torusCoordDifference j (fun Y => Y b) X = X j-X k := by
    change X j-X (j.succAbove b) = _; rw [hb]
  simpa only [he] using manybody_coord_hardy u hm hi hw j (fun Y => Y b) (measurable_pi_apply b)

set_option maxHeartbeats 2000000 in
private theorem uniform_ensemble_interaction (n q : ℕ) (w : AdmissiblePairInteraction) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Γ : PeriodicEnsemble n q,
      ensembleInteraction w.pot Γ ≤ C*(1+ensembleKinetic Γ) := by
  obtain ⟨a, ha, hHardy⟩ := gibbs_shifted_hardy_estimates w
  have hW : MemLp w.shifted 2 lebesgueTorus3 :=
    (w.pot_memLp (r := 2) (by norm_num) (by norm_num)).sub (memLp_const _)
  have hWi : Integrable (fun x => w.shifted x^2) lebesgueTorus3 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  let A := 1 + |w.lowerBound| + 2*a^2
  let C := ((n+1).choose 2:ℝ)*A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hA
  refine ⟨C,hC,fun Γ => ?_⟩
  have hstate (b) : pairInteractionEnergy w.pot (Γ.state b) ≤ C*(1+H1AsTorus.kineticEnergy (Γ.state b)) := by
    let u := Γ.state b
    let v := H1AsTorus.toL2 (N := n+1) (q := q) u
    have hv : ‖v‖ = 1 := Γ.orthonormal.norm_eq_one b
    let E := H1AsTorus.kineticEnergy u
    have hE : 0 ≤ E := by dsimp [E,H1AsTorus.kineticEnergy]; positivity
    have hvi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    have hv1 : ∫ X, ‖v X‖^2 ∂lebesgueTorus3N (n+1) = 1 := by
      have hh := L2.inner_def (𝕜 := ℂ) v v
      simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at hh
      exact (show (∫ X, ‖v X‖^2 ∂lebesgueTorus3N (n+1)) = ‖v‖^2 from Complex.ofReal_injective hh.symm).trans
        (by rw [hv, one_pow])
    change pairInteractionEnergy w.pot u ≤ (((n+1).choose 2:ℝ)*A)*(1+E)
    rw [mul_assoc, ← sum_pair_const, pairInteractionEnergy]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k hk
    have hh := manybody_pair_hardy u (w := w.shifted) (w.measurable.sub measurable_const) hWi
      hHardy j k (Finset.mem_Ioi.mp hk).ne'
    let G := fun X : Torus3N (n+1) => w.shifted (X j-X k)^2 * ‖v X‖^2
    have hG : Integrable G (lebesgueTorus3N (n+1)) := hh.1
    have hgrad : ∑ i : Fin 3, ‖H1AsTorus.d1 (q := q) j i u‖^2 ≤ 2*E := by
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin (n+1) => ∑ i : Fin 3, ‖H1AsTorus.d1 (q := q) j i u‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      dsimp only [E, H1AsTorus.kineticEnergy]
      linarith only [h]
    have hGb : ∫ X, G X ∂lebesgueTorus3N (n+1) ≤ a^2*(1+2*E) := by
      apply hh.2.trans
      rw [show ‖H1AsTorus.toL2 (N:=n+1) (q:=q) u‖ = 1 from hv, one_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hgrad 1) (sq_nonneg _)
    let F := fun X : Torus3N (n+1) => w.pot (X j-X k)*‖v X‖^2
    let D := 1+|w.lowerBound|
    have hdom (X : Torus3N (n+1)) : F X ≤ D*‖v X‖^2 + G X := by
      rw [show D*‖v X‖^2+G X = (D+w.shifted (X j-X k)^2)*‖v X‖^2 by dsimp [G]; ring]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp only [D, AdmissiblePairInteraction.shifted]
      nlinarith [le_abs_self w.lowerBound, sq_nonneg (w.pot (X j-X k)-w.lowerBound-1/2)]
    change (∫ X, F X ∂lebesgueTorus3N (n+1)) ≤ A*(1+E)
    by_cases hF : Integrable F (lebesgueTorus3N (n+1))
    · have hle := integral_mono hF ((hvi.const_mul D).add hG) hdom
      simp only [Pi.add_apply] at hle
      rw [integral_add (hvi.const_mul D) hG, integral_const_mul, hv1, mul_one] at hle
      dsimp only [D, A] at *
      nlinarith only [hle,hGb,hE,mul_nonneg (abs_nonneg w.lowerBound) hE,sq_nonneg a]
    · rw [integral_undef hF]; positivity
  let F := fun b => Γ.weight b * pairInteractionEnergy w.pot (Γ.state b)
  have hb : HasSum (fun b => C*(Γ.weight b + Γ.weight b*H1AsTorus.kineticEnergy (Γ.state b))) (C*(1+ensembleKinetic Γ)) :=
    ((Γ.summable_weight.hasSum_iff.mpr Γ.weight_tsum).add Γ.kinetic_summable.hasSum).mul_left C
  by_cases hF : Summable F
  · apply hasSum_le _ hF.hasSum hb
    intro b
    calc F b ≤ Γ.weight b*(C*(1+H1AsTorus.kineticEnergy (Γ.state b))) :=
            mul_le_mul_of_nonneg_left (hstate b) (Γ.weight_nonneg b)
      _ = _ := by ring
  · rw [show ensembleInteraction w.pot Γ = 0 from tsum_eq_zero_of_not_summable hF]
    exact mul_nonneg hC (by linarith [ensembleKinetic_nonneg Γ])

theorem gibbs_kinetic_entropy_interaction_bounds (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 < β₀)
    (hM : 0 < M) (hc : 0 < c) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (invTemp : ℝ≥0), (invTemp:ℝ) ≤ β₀⁻¹ →
      ∀ (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
        ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) → ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
        ∀ Γ : PeriodicEnsemble n q, IsGibbsConstrainedMinimizer w.pot lam invTemp (toL2Lp ρ.toLp hp2.le) Γ →
          ensembleKinetic Γ ≤ C₁ ∧ vonNeumannEntropy Γ ≤ C₁ ∧ ensembleInteraction w.pot Γ ≤ C₁ := by
  obtain ⟨B,hB,hKE⟩ := gibbs_kinetic_entropy_bounds n q hq hp2 hp3 w hlam hβ0 hM hc
  obtain ⟨A,hA,hW⟩ := uniform_ensemble_interaction n q w
  refine ⟨max B (A*(1+B)), hB.trans (le_max_left ..), ?_⟩
  intro t ht ρ hρ hρM hρc Γ hΓ
  obtain ⟨hK,hS⟩ := hKE t ht ρ hρ hρM hρc Γ hΓ
  exact ⟨hK.trans (le_max_left ..), hS.trans (le_max_left ..),
    ((hW Γ).trans (mul_le_mul_of_nonneg_left (add_le_add_right hK 1) hA)).trans (le_max_right ..)⟩


local instance : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private def singleParticleL4 : PeriodicH1 ℂ →L[ℂ] Lp ℂ 4 lebesgueTorus3 :=
  singleParticleLp (r:=4) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem scalar_potential_hardy (v : Lp ℝ 2 lebesgueTorus3) :
    ∃ K : ℝ, K = ‖singleParticleL4‖^2 ∧
    ∀ u : PeriodicH1 ℂ, Integrable (fun x => |v x| * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, |v x| * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤ ‖v‖*K*(‖u.toL2‖^2+∑ i, ‖u.d1 i‖^2) := by
  let _ : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal; norm_num [Real.holderTriple_iff]
  let T := singleParticleL4
  refine ⟨‖T‖^2, rfl, fun u => ?_⟩
  let f := T u
  let g := (Lp.memLp f).norm.toLp _
  let z : Lp ℝ 2 lebesgueTorus3 := g • g
  let h := (Lp.memLp v).norm.toLp _
  have hf : ⇑f =ᵐ[lebesgueTorus3] ⇑u.toL2 := by
    change ⇑(Lp.ofExponentLEL ℂ ℂ (show (4:ℝ≥0∞) ≤ 6 by norm_num) (singleParticleL6 u)) =ᵐ[lebesgueTorus3] _
    rw [Lp.coeFn_ofExponentLEL]; exact singleParticleL6_ae _
  have hz : ⇑z =ᵐ[lebesgueTorus3] fun x => ‖u.toL2 x‖^2 := by
    filter_upwards [Lp.coeFn_lpSMul (p:=4) (q:=4) (r:=2) g g, (Lp.memLp f).norm.coeFn_toLp, hf] with x hx hg hfu
    exact hx.trans (by change g x*g x = _; rw [show g x = ‖f x‖ from hg, hfu, sq])
  have hh : ⇑h =ᵐ[lebesgueTorus3] fun x => |v x| := (Lp.memLp v).norm.coeFn_toLp
  have hi := L2.integrable_inner (𝕜 := ℝ) h z
  have he : (fun x => ⟪h x,z x⟫_ℝ) =ᵐ[lebesgueTorus3] fun x => |v x| *‖u.toL2 x‖^2 := by
    filter_upwards [hh,hz] with x hx hx'
    change z x * h x = _
    rw [hx, hx', mul_comm]
  refine ⟨hi.congr he, ?_⟩
  have hgN : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp, eLpNorm_norm (⇑f) (Lp.aestronglyMeasurable f)]
  have hhN : ‖h‖ = ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp v).norm.coeFn_toLp, eLpNorm_norm (⇑v) (Lp.aestronglyMeasurable v)]
  have hzn : ‖z‖ ≤ ‖T‖^2 * ‖u‖^2 := by
    calc ‖z‖ ≤ ‖g‖*‖g‖ := Lp.norm_smul_le (p:=4) (q:=4) (r:=2) g g
      _ = ‖f‖^2 := by rw [hgN, sq]
      _ ≤ (‖T‖*‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2
      _ = _ := mul_pow .. 
  have hnorm : ‖u‖^2 = ‖u.toL2‖^2 + ∑ i, ‖u.d1 i‖^2 :=
    (WithLp.prod_norm_sq_eq_of_L2 u.val).trans (congrArg (_ + ·) (PiLp.norm_sq_eq_of_L2 _ u.val.snd))
  rw [← integral_congr_ae he, ← L2.inner_def, ← hnorm, mul_assoc]
  exact (real_inner_le_norm h z).trans ((mul_le_mul_of_nonneg_left hzn (norm_nonneg h)).trans_eq (by rw [hhN]))

set_option maxHeartbeats 1500000 in
private theorem external_form_bound {n q : ℕ} (u : H1AsTorus (n+1) q) (v : Lp ℝ 2 lebesgueTorus3) (j : Fin (n+1)) :
    let ψ := H1AsTorus.toL2 (N := n+1) (q := q) u
    let E := ‖ψ‖^2 + ∑ i, ‖H1AsTorus.d1 (q:=q) j i u‖^2
    Integrable (fun X => |v (X j)| * ‖ψ X‖^2) (lebesgueTorus3N (n+1)) ∧
      (∫ X, |v (X j)| * ‖ψ X‖^2 ∂lebesgueTorus3N (n+1)) ≤
        ‖v‖ * (‖singleParticleL4‖^2 * E) := by
  let K := ‖singleParticleL4‖^2
  let A := Real.sqrt (‖v‖*K)
  have hA : A^2 = ‖v‖ * K := Real.sq_sqrt (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  let w := fun x => Real.sqrt |v x|
  have hm : Measurable w := Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp (Lp.stronglyMeasurable v).measurable)
  have he (x) : (w x)^2 = |v x| := Real.sq_sqrt (abs_nonneg _)
  have hi : Integrable (fun x => (w x)^2) lebesgueTorus3 := by
    simpa only [he] using ((Lp.memLp v).integrable (by norm_num)).abs
  obtain ⟨_,rfl,h⟩ := scalar_potential_hardy v
  have hw (f : PeriodicH1 ℂ) : Integrable (fun x => (w x)^2*‖f.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, (w x)^2*‖f.toL2 x‖^2 ∂lebesgueTorus3) ≤ A^2*(‖f.toL2‖^2+∑ i, ‖f.d1 i‖^2) := by
    simpa only [he,hA,K] using h f
  have h' := manybody_coord_hardy u hm hi hw j (fun _ => 0) measurable_const
  simpa only [torusCoordDifference, sub_zero, he, hA, K, mul_assoc] using h'

private theorem perm_norm_ae {N q : ℕ} (u : L2AsTorus N q) (π : Equiv.Perm (Fin N)) :
    ∀ᵐ X ∂lebesgueTorus3N N, ‖u.toL2 (X ∘ π)‖ = ‖u.toL2 X‖ := by
  let S := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (π.arrowCongr (Equiv.refl (Fin q)))
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => Torus3) π.symm
  let he := measurePreserving_piCongrLeft (fun _ : Fin N => lebesgueTorus3) π.symm
  let v := Lp.compMeasurePreserving e he u.toL2
  have hh := u.property
  simp only [antisymmetricL2TorusSubspace, ClosedSubmodule.mem_iInf] at hh
  have h : S.toContinuousLinearMap.compLpL 2 _ v = slaterSign π • u.toL2 := sub_eq_zero.mp (hh π)
  filter_upwards [S.toContinuousLinearMap.coeFn_compLpL v, Lp.coeFn_compMeasurePreserving u.toL2 he,
    Lp.coeFn_smul (slaterSign π) u.toL2] with X hx hy hz
  rw [h] at hx
  change v X = u.toL2 (e X) at hy
  have heX : e X = X ∘ π := by
    funext j
    obtain ⟨a,rfl⟩ := π.symm.surjective j
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  calc ‖u.toL2 (X ∘ π)‖ = ‖v X‖ := by rw [hy,heX]
       _ = ‖S (v X)‖ := (S.norm_map _).symm
       _ = ‖slaterSign π • u.toL2 X‖ := congrArg norm (hx.symm.trans hz)
       _ = _ := by rw [norm_smul,slaterSign_norm,one_mul]

private theorem marginal_coordinate_swap {n q : ℕ} (u : L2AsTorus (n+1) q) (j : Fin (n+1)) (f : Torus3 → ℝ) :
    (∫ X, f (X j) * ‖u.toL2 X‖^2 ∂lebesgueTorus3N (n+1)) =
      ∫ X, f (X 0) * ‖u.toL2 X‖^2 ∂lebesgueTorus3N (n+1) := by
  let π := Equiv.swap (0 : Fin (n+1)) j
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => Torus3) π.symm
  let he := measurePreserving_piCongrLeft (fun _ : Fin (n+1) => lebesgueTorus3) π.symm
  let F := fun X : Torus3N (n+1) => f (X 0) * ‖u.toL2 X‖^2
  change _ = ∫ X, F X ∂lebesgueTorus3N (n+1)
  apply Eq.trans _ (show (∫ X, F (e X) ∂lebesgueTorus3N (n+1)) = ∫ X, F X ∂lebesgueTorus3N (n+1) from he.integral_comp' F)
  apply integral_congr_ae
  filter_upwards [perm_norm_ae u π] with X hx
  have heX : e X = X ∘ π := by
    funext k
    obtain ⟨a,rfl⟩ := π.symm.surjective k
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  change _ = F (e X)
  simp [F, heX, hx, Function.comp_apply, π, Equiv.swap_apply_left]

private def marginalAtZero {n q : ℕ} (u : L2AsTorus (n+1) q) (x : Torus3) : ℝ :=
  ∫ Y, ‖u.toL2 ((torusSplit 0).symm (x,Y))‖^2 ∂lebesgueTorus3N n

private theorem marginal_pairing {n q : ℕ} (u : L2AsTorus (n+1) q) (f : Torus3 → ℝ)
    (hi : Integrable (fun X : Torus3N (n+1) => f (X 0)*‖u.toL2 X‖^2) (lebesgueTorus3N (n+1))) :
    Integrable (fun x => f x*marginalAtZero u x) lebesgueTorus3 ∧
      (∫ x, f x*marginalAtZero u x ∂lebesgueTorus3) =
        ∫ X, f (X 0)*‖u.toL2 X‖^2 ∂lebesgueTorus3N (n+1) := by
  let F := fun X : Torus3N (n+1) => f (X 0)*‖u.toL2 X‖^2
  let e := (torusSplit (n:=n) 0).symm
  have hp := (measurePreserving_torusSplit (n:=n) 0).symm
  have h := hp.integrable_comp_of_integrable hi
  have he (x : Torus3) (Y : Torus3N n) : e (x,Y) 0 = x := by
    change Fin.insertNth (α:=fun _ : Fin (n+1) => Torus3) 0 x Y 0 = x
    rw [Fin.insertNth_apply_same]
  have hfun : (fun x => f x*marginalAtZero u x) =
      fun x => ∫ Y, F (e (x,Y)) ∂lebesgueTorus3N n := by
    funext x
    simp only [F, he, integral_const_mul, marginalAtZero, e]
  refine ⟨hfun ▸ h.integral_prod_left, ?_⟩
  rw [hfun]
  exact (integral_prod _ h).symm.trans (hp.integral_comp' F)

private theorem marginal_memLp_of_bound {n q : ℕ} (u : L2AsTorus (n+1) q) {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ v : Lp ℝ 2 lebesgueTorus3, Integrable (fun X : Torus3N (n+1) => |v (X 0)| *‖u.toL2 X‖^2) (lebesgueTorus3N (n+1)) ∧
       (∫ X, |v (X 0)| *‖u.toL2 X‖^2 ∂lebesgueTorus3N (n+1)) ≤ ‖v‖*K) :
    MemLp (marginalAtZero u) 2 lebesgueTorus3 := by
  let g := marginalAtZero u
  have hpos (x) : 0 ≤ g x := integral_nonneg fun _ => sq_nonneg _
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.toL2)).mp (Lp.memLp u.toL2)
  have hg : Integrable g lebesgueTorus3 := ((measurePreserving_torusSplit (n:=n) 0).symm.integrable_comp_of_integrable hi).integral_prod_left
  let f (m : ℕ) (x : Torus3) := min (g x) (m:ℝ)
  have hp (m x) : 0 ≤ f m x := le_min (hpos _) (Nat.cast_nonneg _)
  have hf (m) : MemLp (f m) 2 lebesgueTorus3 := by
    apply (memLp_top_of_bound ((hg.aemeasurable.min aemeasurable_const).aestronglyMeasurable) (m:ℝ) _).mono_exponent (p := 2) le_top
    exact .of_forall fun x => (Real.norm_of_nonneg (hp m x)).le.trans (min_le_right ..)
  have hhf (m) : Integrable (fun x => f m x ^ 2) lebesgueTorus3 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm (hf m).aestronglyMeasurable).mp (hf m)
  have hb (m) : ∫ x, f m x^2 ∂lebesgueTorus3 ≤ K^2 := by
    let v := (hf m).toLp _
    have hv : ⇑v =ᵐ[lebesgueTorus3] f m := (hf m).coeFn_toLp
    have hn : ∫ x, f m x^2 ∂lebesgueTorus3 = ‖v‖^2 := by
      have h := L2.inner_def (𝕜 := ℝ) v v
      rw [real_inner_self_eq_norm_sq] at h
      refine (integral_congr_ae (hv.mono fun x hx => ?_)).trans h.symm
      rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    have h := marginal_pairing u (fun x => |v x|) (hh v).1
    have hle : (∫ x, f m x^2 ∂lebesgueTorus3) ≤ ‖v‖*K := calc
      _ ≤ ∫ x, |v x| *g x ∂lebesgueTorus3 := by
        apply integral_mono_ae (hhf m) h.1
        filter_upwards [hv] with x hx
        rw [hx, abs_of_nonneg (hp _ _), sq]
        exact mul_le_mul_of_nonneg_left (min_le_left ..) (hp _ _)
      _ ≤ _ := h.2.le.trans (hh v).2
    rw [hn] at hle ⊢
    have hb : ‖v‖ ≤ K := by
      by_contra! hlt
      exact (not_lt_of_ge hle) (by nlinarith only [mul_pos (lt_of_le_of_lt hK hlt) (sub_pos.mpr hlt)])
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hlim (x) : Filter.Tendsto (fun m => f m x ^2) Filter.atTop (nhds (g x^2)) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop (⌈g x⌉₊)] with m hm
    rw [show f m x = g x from min_eq_left (Nat.ceil_le.mp hm)]
  have hint := (bounded_positive_integral_limit (sq_nonneg K) (hg.aestronglyMeasurable.pow 2)
    (.of_forall fun _ => sq_nonneg _) hhf (fun _ => .of_forall fun _ => sq_nonneg _) (.of_forall hlim) hb).1
  change Integrable (fun x => g x^2) lebesgueTorus3 at hint
  apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
  simpa only [Real.norm_eq_abs, sq_abs] using hint
set_option maxHeartbeats 1600000 in
theorem periodicDensity_H1_memLp (u : H1AsTorus (n+1) q) :
    MemLp (periodicDensity (H1AsTorus.toL2As (N:=n+1) (q:=q) u)) 2 lebesgueTorus3 := by
  let ψ := H1AsTorus.toL2As (N:=n+1) (q:=q) u
  let E := ‖ψ.toL2‖^2 + ∑ i, ‖H1AsTorus.d1 (q:=q) 0 i u‖^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have h := marginal_memLp_of_bound ψ (mul_nonneg (sq_nonneg ‖singleParticleL4‖) hE) (fun v => external_form_bound u v 0)
  exact h.const_mul ((n+1:ℕ):ℝ)

set_option maxHeartbeats 1600000 in
private theorem form_density_pairing (u : H1AsTorus (n+1) q) (v : Lp ℝ 2 lebesgueTorus3) (w : Torus3 → ℝ)
    (lam : ℝ) {σ : Lp ℝ 2 lebesgueTorus3} (hσ : periodicDensity (H1AsTorus.toL2As (N:=n+1) (q:=q) u) =ᵐ[lebesgueTorus3] σ) :
    (periodicForm v w lam u u).re = H1AsTorus.kineticEnergy u + ⟪v,σ⟫_ℝ + lam * pairInteractionEnergy w u := by
  let ψ := H1AsTorus.toL2As (N:=n+1) (q:=q) u
  let F := fun j (X : Torus3N (n+1)) => v (X j)*‖ψ.toL2 X‖^2
  have hi : Integrable (F 0) (lebesgueTorus3N (n+1)) := by
    apply (external_form_bound (n:=n) (q:=q) u v 0).1.mono'
    · exact ((Lp.stronglyMeasurable v).measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable ψ.toL2).norm.pow 2)
    · exact .of_forall fun X => by
        change ‖v (X 0)*‖ψ.toL2 X‖^2‖ ≤ |v (X 0)| * ‖ψ.toL2 X‖^2
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖ψ.toL2 X‖)]
  have hpair := (marginal_pairing ψ (⇑v) hi).2
  have hsum : (∑ j, ∫ X, F j X ∂lebesgueTorus3N (n+1)) = ⟪v,σ⟫_ℝ := by
    rw [L2.inner_def]
    calc
      _ = ∑ _j : Fin (n+1), ∫ X, F 0 X ∂lebesgueTorus3N (n+1) :=
        Finset.sum_congr rfl fun j _ => marginal_coordinate_swap ψ j v
      _ = ((n+1:ℕ):ℝ) * (∫ x, v x*marginalAtZero ψ x ∂lebesgueTorus3) := by rw [hpair]; simp [F,nsmul_eq_mul]
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hσ] with x hx
        change ((n+1:ℕ):ℝ)*marginalAtZero ψ x = σ x at hx
        change _ = σ x * v x
        rw [← hx]; ring
  have he : periodicForm v w lam u u =
      ((H1AsTorus.kineticEnergy u + ⟪v,σ⟫_ℝ + lam*pairInteractionEnergy w u:ℝ):ℂ) := by
    rw [← hsum]
    have hcast (f : Torus3N (n+1) → ℝ) (z : L2Torus3N (n+1) q) :
        (∫ X, (f X:ℂ) * ⟪z X,z X⟫_ℂ ∂lebesgueTorus3N (n+1)) =
          ((∫ X, f X*‖z X‖^2 ∂lebesgueTorus3N (n+1):ℝ):ℂ) := by
      simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
      exact (integral_congr_ae (.of_forall fun X => (Complex.ofReal_mul (f X) (‖z X‖^2)).symm)).trans
        (integral_ofReal (𝕜:=ℂ) (μ:=lebesgueTorus3N (n+1)) (f := fun X => f X * ‖z X‖^2))
    let z := H1AsTorus.toL2 (N:=n+1) (q:=q) u
    have hx (j : Fin (n+1)) := hcast (fun X => v (X j)) z
    have hp (j k : Fin (n+1)) := hcast (fun X => w (X j-X k)) z
    have hext : (∑ j, ∫ X, (v (X j):ℂ) * ⟪z X,z X⟫_ℂ ∂lebesgueTorus3N (n+1)) =
        ∑ j : Fin (n+1), ((∫ X, F j X ∂lebesgueTorus3N (n+1):ℝ):ℂ) :=
      Finset.sum_congr rfl (fun j _ => hx j)
    have hint : (∑ j : Fin (n+1), ∑ k ∈ Finset.Ioi j, ∫ X, (w (X j-X k):ℂ) * ⟪z X,z X⟫_ℂ ∂lebesgueTorus3N (n+1)) =
        ∑ j : Fin (n+1), ∑ k ∈ Finset.Ioi j, ((∫ X, w (X j-X k)*‖z X‖^2 ∂lebesgueTorus3N (n+1):ℝ):ℂ) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => hp j k))
    unfold periodicForm
    rw [hext,hint]
    simp only [ H1AsTorus.kineticEnergy, pairInteractionEnergy, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rfl
  rw [he, Complex.ofReal_re]

private def uniformSlaterDensity (n : ℕ) : SlaterDensity n := by
  let r : ℝ := ((n+1:ℕ):ℝ)/torusVol
  have hr : 0 < r := div_pos (by positivity) torusVol_pos
  let u : PeriodicH1 ℂ := (r:ℂ) • modeH1 0
  refine ⟨fun _ => r, measurable_const, u, ?_, r, hr, r, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
  · change ⇑((r:ℂ) • (modeH1 0).toL2) =ᵐ[lebesgueTorus3] _
    filter_upwards [Lp.coeFn_smul (r:ℂ) (modeH1 0).toL2, modeH1_ae 0] with x hx hx'
    simpa [hx',char3] using hx
  · have hvol : lebesgueTorus3.real Set.univ = torusVol := by simp [measureReal_def, lebesgueTorus3, torusVol_pos.le]
    rw [integral_const,hvol,smul_eq_mul]
    dsimp [r]; field_simp [torusVol_pos.ne']

theorem gibbs_ground_energy_bound (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ}
    (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) (hM : 0 < M) (hc : 0 < c) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (invTemp : ℝ≥0) (_hT : (invTemp:ℝ) ≤ β₀⁻¹)
        (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) (_hρM : ‖ρ‖ ≤ M)
        (_hρc : c ≤ sInf (Set.range (ρ.contRep hp2)))
        (_hs : InGibbsSubdiff n q w.pot lam invTemp (toL2Lp ρ.toLp hp2.le) (-toL2Lp v.val hp2.le)),
        |periodicGroundEnergy (n+1) q (toL2Lp v.val hp2.le) w.pot lam| ≤ C₃ := by
  obtain ⟨b,hb⟩ := gibbsFreeEnergy_bddBelow n q w hlam hβ0
  obtain ⟨C₂,hC₂,hP⟩ := gibbs_potential_pairing_bound n q hq hp2 hp3 w hlam hβ0 hM hc
  let δ := uniformSlaterDensity n
  let s := slaterTrialState q hq δ
  let U := H1AsTorus.kineticEnergy s + lam * pairInteractionEnergy w.pot s
  have hn : ‖H1AsTorus.toL2As (N:=n+1) (q:=q) s‖ = 1 := by
    rw [show H1AsTorus.toL2As (N:=n+1) (q:=q) s = _ from slaterTrialState_toL2As q hq δ]
    exact slaterTrialL2State_norm n q hq δ.measurable δ.integrable δ.nonneg δ.mass
  refine ⟨max |U| |b-C₂|, (abs_nonneg _).trans (le_max_left ..), ?_⟩
  intro v t ht ρ hρ hρM hρc hs
  let _ : Fact ((1:ℝ≥0∞) ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let V := toL2Lp v.val hp2.le
  let r := toL2Lp ρ.toLp hp2.le
  have hv : ⇑V =ᵐ[lebesgueTorus3] ⇑v.val := ((Lp.memLp v.val).mono_exponent hp2.le).coeFn_toLp
  have hr : ⇑r =ᵐ[lebesgueTorus3] ⇑ρ.toLp := ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp
  have hvr : ⟪V,r⟫_ℝ = ∫ x, v.val x * ρ.toLp x ∂lebesgueTorus3 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv,hr] with x hx hy
    change r x * V x = _
    rw [hx,hy,mul_comm]
  have hB := (abs_le.mp (hP v t ht ρ hρ hρM hρc hs)).1
  rw [← hvr] at hB
  let A := {E : ℝ | ∃ u : H1AsTorus (n+1) q, ‖H1AsTorus.toL2As (N:=n+1) (q:=q) u‖ = 1 ∧ E = (periodicForm V w.pot lam u u).re}
  have hl : b-C₂ ∈ lowerBounds A := by
    rintro _ ⟨u,hu,rfl⟩
    let mem := periodicDensity_H1_memLp u
    let σ := mem.toLp _
    have hσ := mem.coeFn_toLp.symm
    have htest := real_potential_test n q w.pot lam t hs (hb t ht r) (gibbsFreeEnergy_le_pure w.pot lam t u hu hσ)
    change b + ⟪-V, σ-r⟫_ℝ ≤ _ at htest
    rw [inner_neg_left,inner_sub_right] at htest
    rw [form_density_pairing u V w.pot lam hσ]
    linarith
  have hupper : (periodicForm V w.pot lam s s).re = U := by
    let r₀ := ((n+1:ℕ):ℝ)/torusVol
    let σ := Lp.const 2 lebesgueTorus3 r₀
    have ha : ⇑σ =ᵐ[lebesgueTorus3] fun _ => r₀ := Lp.coeFn_const 2 lebesgueTorus3 r₀
    have hd : periodicDensity (H1AsTorus.toL2As (N:=n+1) (q:=q) s) =ᵐ[lebesgueTorus3] σ :=
      (slaterTrialState_density_eq q hq δ).trans ha.symm
    have hzero : ∫ x, V x ∂lebesgueTorus3 = 0 := by
      rw [integral_congr_ae hv, ← integralTorus3CLM_apply p (ne_top_of_lt hp3)]
      exact v.property
    have hvs : ⟪V,σ⟫_ℝ = 0 := by
      rw [L2.inner_def]
      calc _ = ∫ x, r₀*V x ∂lebesgueTorus3 := integral_congr_ae (ha.mono fun x hx => by
                change σ x*V x = _; rw [hx])
           _ = 0 := by rw [integral_const_mul,hzero,mul_zero]
    rw [form_density_pairing s V w.pot lam hd,hvs,add_zero]
  have hU : U ∈ A := ⟨s,hn,hupper.symm⟩
  change |sInf A| ≤ _
  apply abs_le.mpr
  constructor
  · have h := le_csInf ⟨_,hU⟩ hl
    linarith only [h, neg_abs_le (b-C₂), le_max_right |U| |b-C₂|]
  · exact (csInf_le ⟨_,hl⟩ hU).trans ((le_abs_self U).trans (le_max_left ..))


def spectatorMode (n : ℕ) (j : Fin (n+1)) : Lp ℂ 2 lebesgueTorus3 :=
  singlePhysicalParseval.symm (lp.single 2 (Pi.single (0 : Fin 3) (j.val:ℤ)) 1)

def spectatorPlaneWaveSpace (n : ℕ) : Submodule ℂ (Lp ℂ 2 lebesgueTorus3) :=
  Submodule.span ℂ (Set.range (spectatorMode n))

private theorem spectatorMode_orthonormal (n : ℕ) : Orthonormal ℂ (spectatorMode n) := by
  rw [orthonormal_iff_ite]
  intro i j
  let k (l : Fin (n+1)) := Pi.single (M:=fun _ : Fin 3 => ℤ) 0 (l.val:ℤ)
  have hk : Function.Injective k := by
    intro a b hab
    have h := congrFun hab 0
    simp only [k,Pi.single_eq_same] at h
    exact Fin.ext (by exact_mod_cast h)
  change ⟪scalarMode (k i), scalarMode (k j)⟫_ℂ = _
  rw [scalarMode_inner]
  simp only [scalarMode,LinearIsometryEquiv.apply_symm_apply,lp.single_apply]
  by_cases h : i=j
  · simp [h]
  · simp [h,hk.ne h]

theorem spectatorPlaneWaveSpace_finrank (n : ℕ) :
    Module.finrank ℂ (spectatorPlaneWaveSpace n) = n+1 :=
  (finrank_span_eq_card (spectatorMode_orthonormal n).linearIndependent).trans (Fintype.card_fin _)

theorem exists_orthonormal_planeWave_spectators (n : ℕ) (φ : PeriodicH1 ℂ) :
    ∃ ξ : Fin n → Lp ℂ 2 lebesgueTorus3, Orthonormal ℂ ξ ∧
      ∀ j, ξ j ∈ spectatorPlaneWaveSpace n ∧ ⟪φ.toL2, ξ j⟫_ℂ = 0 := by
  let P := spectatorPlaneWaveSpace n
  let _ : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let f := (innerSL ℂ φ.toL2).toLinearMap.comp P.subtype
  let K := LinearMap.ker f
  have hr := f.finrank_range_add_finrank_ker
  have hp : Module.finrank ℂ P = n+1 := spectatorPlaneWaveSpace_finrank n
  have hc := f.range.finrank_le
  rw [Module.finrank_self] at hc
  have hn : n ≤ Module.finrank ℂ K := by dsimp only [K]; omega
  let b := stdOrthonormalBasis ℂ K
  let a := fun j : Fin n => b (Fin.castLE hn j)
  have h := b.orthonormal.comp (Fin.castLE hn) (Fin.castLE_injective hn)
  refine ⟨fun j => ((a j).val.val), (h.comp_linearIsometry K.subtypeₗᵢ).comp_linearIsometry P.subtypeₗᵢ, ?_⟩
  exact fun j => ⟨(a j).val.property,(a j).property⟩

private theorem averaged_perm_coordinate (n : ℕ) (f : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    ((n+1:ℕ):ℝ) * (∑ π : Equiv.Perm (Fin (n+1)), ((n+1).factorial:ℝ)⁻¹ * f (π j)) = ∑ l, f l := by
  let A := ((n+1).factorial:ℝ)⁻¹
  have h (k : Fin (n+1)) : (∑ π : Equiv.Perm (Fin (n+1)), A * f (π k)) = ∑ π : Equiv.Perm (Fin (n+1)), A * f (π j) := by
    simpa only [Equiv.coe_mulRight,Equiv.Perm.mul_apply,Equiv.swap_apply_left] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k)) (fun π : Equiv.Perm (Fin (n+1)) => A * f (π j))
  calc _ = ∑ k : Fin (n+1), ∑ π : Equiv.Perm (Fin (n+1)), A*f (π k) := by
             simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,A]
       _ = ∑ π : Equiv.Perm (Fin (n+1)), A * ∑ l, f l := by
             rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun π _ => by rw [← Finset.mul_sum, Equiv.sum_comp π f]
       _ = _ := by
             simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,A]
             rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private theorem generalSlater_slice {n : ℕ} {φ : Fin (n+1) → Torus3 → ℂ}
    (hm : ∀ i, Measurable (φ i)) (hi : ∀ i, MemLp (φ i) 2 lebesgueTorus3)
    (ho : Orthonormal ℂ (fun i => (hi i).toLp _)) (j : Fin (n+1)) (x : Torus3) :
    ((n+1:ℕ):ℝ) * (∫ Y, ‖spatialSlater φ (j.insertNth x Y)‖^2 ∂lebesgueTorus3N n) = ∑ l, ‖φ l x‖^2 := by
  let A := (Real.sqrt ((n+1).factorial:ℝ) : ℂ)⁻¹
  let u := fun (π : Equiv.Perm (Fin (n+1))) => fun a => π (j.succAbove a)
  let c := fun (π : Equiv.Perm (Fin (n+1))) => A * slaterSign π * φ (π j) x
  have hexp (Y : Torus3N n) : spatialSlater φ (j.insertNth x Y) = ∑ π, c π * tensorOrbitals φ (u π) Y := by
    rw [spatialSlater_expansion]
    apply Finset.sum_congr rfl
    intro π _
    rw [tensorOrbitals, Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c, u, A, tensorOrbitals, mul_assoc]
  simp_rw [hexp]
  rw [orthonormal_tensor_sum_sq φ hm hi ho u (omitTuple_injective j)]
  simp only [c,norm_mul,mul_pow,slaterSign_norm,mul_one,A,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact averaged_perm_coordinate n (fun l => ‖φ l x‖^2) j

set_option maxHeartbeats 1700000 in
theorem exists_slater_of_orthonormal_H1 (n q : ℕ) (hq : 0 < q) (φ : Fin (n+1) → PeriodicH1 ℂ)
    (hφ : Orthonormal ℂ (fun j => (φ j).toL2)) :
    ∃ u : H1AsTorus (n+1) q, ‖H1AsTorus.toL2As (N:=n+1) (q:=q) u‖ = 1 ∧
      ⇑(H1AsTorus.toL2 (N:=n+1) (q:=q) u) =ᵐ[lebesgueTorus3N (n+1)] spinSlaterWave hq (fun j => ⇑(φ j).toL2) ∧
      periodicDensity (H1AsTorus.toL2As (N:=n+1) (q:=q) u) =ᵐ[lebesgueTorus3] (fun x => ∑ j, ‖(φ j).toL2 x‖^2) ∧
      u.kineticEnergy ≤ (1/2:ℝ)*∑ j, ∑ i : Fin 3, ‖(φ j).d1 i‖^2 := by
  let f := fun j => ⇑(φ j).toL2
  have hm (j) : Measurable (f j) := (Lp.stronglyMeasurable _).measurable
  have hi (j) : MemLp (f j) 2 lebesgueTorus3 := Lp.memLp _
  have ho : Orthonormal ℂ (fun j => (hi j).toLp _) := by simpa only [f,Lp.toLp_coeFn] using hφ
  let ψ : L2AsTorus (n+1) q := ⟨(spinSlater_memLp hq hm hi).toLp _,spinSlater_mem_antisymmetric hq hm hi⟩
  have hrep : ⇑ψ.val =ᵐ[lebesgueTorus3N (n+1)] spinSlaterWave hq f := (spinSlater_memLp hq hm hi).coeFn_toLp
  have hd : periodicDensity ψ =ᵐ[lebesgueTorus3] (fun x => ∑ j, ‖f j x‖^2) := by
    have hs := (measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae hrep
    filter_upwards [Measure.ae_ae_of_ae_prod hs] with x hx
    change ((n+1:ℕ):ℝ)*_ = _
    rw [← generalSlater_slice hm hi ho 0 x]
    congr 1
    apply integral_congr_ae
    filter_upwards [hx] with Y hy
    change ψ.val ((torusSplit 0).symm (x,Y)) = spinSlaterWave hq f ((torusSplit 0).symm (x,Y)) at hy
    exact congrArg (·^2) ((congrArg norm hy).trans (spinSlaterWave_norm hq f _))
  have hn : ‖ψ‖ = 1 := by
    have H := integral_congr_ae hd
    have hh (j) : Integrable (fun x => ‖f j x‖^2) lebesgueTorus3 :=
      (memLp_two_iff_integrable_sq_norm (hi j).aestronglyMeasurable).mp (hi j)
    rw [periodicDensity_integral,integral_finsetSum _ (fun j _ => hh j)] at H
    have h1 (j) : ∫ x, ‖f j x‖^2 ∂lebesgueTorus3 = 1 := by
      exact (norm_sq_integral_of_toLp (φ j).toL2).trans (by rw [hφ.norm_eq_one j, one_pow])
    simp only [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
    have hsq := mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity) (H.trans (mul_one _).symm)
    nlinarith [norm_nonneg ψ]
  let b := fun a : Fin (n+1) × Fin 3 => (∑ j, ‖(φ j).d1 a.2‖^2) / ((n+1:ℕ):ℝ)
  have hdiff (a : Fin (n+1) × Fin 3) (t : ℝ) : ‖translateMany (coordStep a t) ψ.val - ψ.val‖^2 ≤ t^2*b a := by
    obtain ⟨j,i⟩ := a
    rw [slater_det_translation_energy hq hm hi ho ψ hrep j i t]
    have h (l) : (∫ x, ‖f l (x+Pi.single i (t:SlaterCircle))-f l x‖^2 ∂lebesgueTorus3) ≤ t^2*‖(φ l).d1 i‖^2 := by
      let h : Torus3 := Pi.single i (t:SlaterCircle)
      let z := translateSingle h (φ l).toL2 - (φ l).toL2
      have hz : ⇑z =ᵐ[lebesgueTorus3] (fun x => f l (x+h)-f l x) := by
        filter_upwards [Lp.coeFn_sub (translateSingle h (φ l).toL2) (φ l).toL2,translateSingle_ae h (φ l).toL2] with x hx hy
        exact hx.trans (congrArg (·-f l x) hy)
      have he : (∫ x, ‖z x‖^2 ∂lebesgueTorus3) = ‖z‖^2 := by
        have H := L2.inner_def (𝕜:=ℂ) z z
        simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at H
        exact Complex.ofReal_injective H.symm
      exact ((integral_congr_ae (hz.mono fun x hx => congrArg (fun z => ‖z‖^2) hx)).symm.trans he).le.trans (single_translate_norm_le (φ l) i t)
    let A := ((n+1).factorial:ℝ)⁻¹
    calc _ ≤ ∑ π : Equiv.Perm (Fin (n+1)), A*(t^2*‖(φ (π j)).d1 i‖^2) := Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (h _) (by dsimp [A]; positivity)
         _ = t^2*(∑ π : Equiv.Perm (Fin (n+1)), A*‖(φ (π j)).d1 i‖^2) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
         _ = _ := by
           congr 1
           apply (eq_div_iff (by positivity : ((n+1:ℕ):ℝ) ≠ 0)).mpr
           rw [mul_comm]
           exact averaged_perm_coordinate n (fun l => ‖(φ l).d1 i‖^2) j
  obtain ⟨u,hu,hdu⟩ := exists_periodicH1_of_difference_bound ψ b (fun a t _ => hdiff a t)
  refine ⟨u,hu ▸ hn,?_,hu ▸ hd,?_⟩
  · have he : H1AsTorus.toL2 (N:=n+1) (q:=q) u = ψ.val := congrArg Subtype.val hu
    exact he ▸ hrep
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
    calc _ ≤ ∑ j, ∑ i : Fin 3, b (j,i) := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hdu (j,i)
         _ = _ := by
           simp only [b,← Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
           rw [Finset.sum_comm (f:=fun i j => ‖(φ j).d1 i‖^2)]
           field_simp

private theorem spectatorMode_coefficients {n : ℕ} {v : Lp ℂ 2 lebesgueTorus3}
    (hv : v ∈ spectatorPlaneWaveSpace n) (hn : ‖v‖=1) :
    ∃ a : Fin (n+1) → ℂ, (∑ j, a j • spectatorMode n j) = v ∧ ∑ j, ‖a j‖^2 = 1 := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  refine ⟨a,ha,?_⟩
  have h := (spectatorMode_orthonormal n).inner_sum a a Finset.univ
  rw [ha,inner_self_eq_norm_sq_to_K, hn,RCLike.ofReal_one,one_pow] at h
  have h' := congrArg Complex.re h.symm
  simpa only [Complex.re_sum, mul_comm (starRingEnd ℂ _), Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_re,
    Complex.one_re] using h'

private def spectatorFrequency {n : ℕ} (l : Fin (n+1)) : Fin 3 → ℤ := Pi.single 0 (l.val:ℤ)
private def spectatorAmplitude : ℝ := (Real.sqrt torusVol)⁻¹
private def spectatorH1Mode {n : ℕ} (l : Fin (n+1)) : PeriodicH1 ℂ :=
  (spectatorAmplitude:ℂ) • modeH1 (spectatorFrequency l)

private theorem spectatorH1Mode_value {n : ℕ} (l : Fin (n+1)) :
    (spectatorH1Mode l).toL2 = spectatorMode n l := by
  change (spectatorAmplitude:ℂ) • ((Real.sqrt torusVol:ℂ) • scalarMode (spectatorFrequency l)) = _
  rw [smul_smul,show (spectatorAmplitude:ℂ)*(Real.sqrt torusVol:ℂ) = 1 by
    change (((Real.sqrt torusVol)⁻¹:ℝ):ℂ)*_ = _
    rw [Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr torusVol_pos).ne')],one_smul]
  rfl

private def spectatorRepresentative {n : ℕ} (a : Fin (n+1) → ℂ) (x : Torus3) : ℂ :=
  ∑ j, a j * ((spectatorAmplitude:ℂ) * char3 (spectatorFrequency j) x)

private theorem spectatorRepresentative_ae {n : ℕ} (a : Fin (n+1) → ℂ) :
    ⇑(∑ j, a j • spectatorMode n j) =ᵐ[lebesgueTorus3] spectatorRepresentative a := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h (j) : ⇑(a j • spectatorMode n j) =ᵐ[lebesgueTorus3] fun x => a j * ((spectatorAmplitude:ℂ) * char3 (spectatorFrequency j) x) := by
    filter_upwards [Lp.coeFn_smul (a j) (spectatorMode n j), scalarMode_ae (spectatorFrequency j)] with x hx hy
    change scalarMode (spectatorFrequency j) x = _ at hy
    exact hx.trans (congrArg (a j * ·) hy)
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact Finset.sum_congr rfl fun j _ => hx j

private theorem spectatorRepresentative_bound {n : ℕ} (a : Fin (n+1) → ℂ)
    (ha : ∑ j, ‖a j‖^2 = 1) (x : Torus3) : ‖spectatorRepresentative a x‖^2 ≤ ((n+1:ℕ):ℝ)/torusVol := by
  have hA : 0 ≤ spectatorAmplitude := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsq : spectatorAmplitude^2 = torusVol⁻¹ := by rw [spectatorAmplitude,inv_pow,Real.sq_sqrt torusVol_pos.le]
  have hnorm : ‖spectatorRepresentative a x‖ ≤ ∑ j, ‖a j‖*spectatorAmplitude := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul, norm_char3, mul_one, Complex.norm_real, Real.norm_of_nonneg hA]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖) (fun _ => spectatorAmplitude)
  simpa only [ha,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hsq,div_eq_mul_inv] using h

/-- A unit orbital in the spectator space has squared gradient norm at most the largest
squared frequency among the first-coordinate plane waves. -/
theorem spectatorPlaneWave_gradient_bound {n : ℕ} {ξ : Lp ℂ 2 lebesgueTorus3}
    (hξ : ξ ∈ spectatorPlaneWaveSpace n) (hn : ‖ξ‖=1) :
    ∃ u : PeriodicH1 ℂ, u.toL2=ξ ∧ (∑ i : Fin 3, ‖u.d1 i‖^2) ≤ (n:ℝ)^2 := by
  obtain ⟨a,ha,hA⟩ := spectatorMode_coefficients hξ hn
  let u := ∑ j, a j • spectatorH1Mode j
  refine ⟨u,?_,?_⟩
  · change PeriodicH1.toL2 (∑ j, a j • spectatorH1Mode j) = _
    simpa only [map_sum,map_smul,spectatorH1Mode_value] using ha
  have hm (j : Fin (n+1)) (i : Fin 3) : (spectatorH1Mode j).d1 i =
      (Complex.I*(spectatorFrequency j i:ℂ)) • spectatorMode n j := by
    change (spectatorAmplitude:ℂ) • ((Complex.I*(spectatorFrequency j i:ℂ)) • (modeH1 (spectatorFrequency j)).toL2) = _
    rw [smul_comm]
    exact congrArg ((Complex.I*(spectatorFrequency j i:ℂ)) • ·) (spectatorH1Mode_value j)
  have hsq (b : Fin (n+1) → ℂ) : ‖∑ j, b j • spectatorMode n j‖^2 = ∑ j, ‖b j‖^2 := by
    have h := congrArg Complex.re ((spectatorMode_orthonormal n).inner_sum b b Finset.univ)
    calc _ = (⟪∑ j, b j • spectatorMode n j, ∑ j, b j • spectatorMode n j⟫_ℂ).re := @norm_sq_eq_re_inner ℂ _ _ _ _ (∑ j, b j • spectatorMode n j)
         _ = _ := by simpa only [Complex.re_sum, mul_comm (starRingEnd ℂ _), Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_re] using h
  have he (i : Fin 3) : ‖u.d1 i‖^2 = ∑ j, ‖a j‖^2 * (spectatorFrequency j i:ℝ)^2 := by
    simp only [u,map_sum,map_smul,hm,smul_smul,hsq,norm_mul,mul_pow,Complex.norm_I,one_mul,
      Complex.norm_intCast,sq_abs]
  have hk (j : Fin (n+1)) : (∑ i, ‖a j‖^2*(spectatorFrequency j i:ℝ)^2) = ‖a j‖^2*(j.val:ℝ)^2 := by
    rw [Finset.sum_eq_single (0:Fin 3)]
    · simp [spectatorFrequency]
    · intro i _ hi; simp [spectatorFrequency,Pi.single_eq_of_ne hi]
    · simp
  simp only [he]
  rw [Finset.sum_comm]
  simp only [hk]
  calc _ ≤ ∑ j, ‖a j‖^2*(n:ℝ)^2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_of_lt_succ j.isLt) 2) (sq_nonneg _)
       _ = _ := by rw [← Finset.sum_mul,hA,one_mul]

private def spectatorDensityMode {n : ℕ} (j k : Fin (n+1)) : PeriodicH1 ℂ :=
  ((spectatorAmplitude:ℂ)^2) • modeH1 (spectatorFrequency j - spectatorFrequency k)

private theorem spectatorDensityMode_ae {n : ℕ} (j k : Fin (n+1)) :
    ⇑(spectatorDensityMode j k).toL2 =ᵐ[lebesgueTorus3] fun x =>
      ((spectatorAmplitude:ℂ)*char3 (spectatorFrequency j) x) *
        (starRingEnd ℂ) ((spectatorAmplitude:ℂ)*char3 (spectatorFrequency k) x) := by
  let p := spectatorFrequency j
  let q := spectatorFrequency k
  have hc (x : Torus3) : char3 (p-q) x = char3 p x * (starRingEnd ℂ) (char3 q x) := by
    simp only [sub_eq_add_neg, char3, Pi.add_apply, Pi.neg_apply, fourier_add, fourier_neg, Finset.prod_mul_distrib, map_prod]
  change ⇑(((spectatorAmplitude:ℂ)^2) • (modeH1 (p-q)).toL2) =ᵐ[lebesgueTorus3] _
  filter_upwards [Lp.coeFn_smul ((spectatorAmplitude:ℂ)^2) (modeH1 (p-q)).toL2,modeH1_ae (p-q)] with x hx hy
  refine hx.trans ?_
  change (spectatorAmplitude:ℂ)^2*(modeH1 (p-q)).toL2 x = _
  rw [hy,hc,map_mul,Complex.conj_ofReal]
  dsimp only [p,q]; ring

private theorem has_planeWave_sobolev_bounds (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ spectatorPlaneWaveSpace n, ‖ξ‖=1 →
      ∃ (u d : PeriodicH1 ℂ) (f : C(Torus3,ℂ)), u.toL2 = ξ ∧
        ⇑ξ =ᵐ[lebesgueTorus3] f ∧ ⇑d.toL2 =ᵐ[lebesgueTorus3] (fun x => (‖f x‖^2:ℝ)) ∧
        (∀ x, ‖f x‖^2 ≤ ((n+1:ℕ):ℝ)/torusVol) ∧ ‖u‖ ≤ B ∧ ‖d‖ ≤ B := by
  let B₁ := ∑ j : Fin (n+1), ‖spectatorH1Mode j‖
  let B₂ := ∑ j : Fin (n+1), ∑ k : Fin (n+1), ‖spectatorDensityMode j k‖
  refine ⟨max B₁ B₂, (show 0 ≤ B₁ by positivity).trans (le_max_left ..), ?_⟩
  intro ξ hξ hn
  obtain ⟨a,ha,ha1⟩ := spectatorMode_coefficients hξ hn
  have haN (j) : ‖a j‖ ≤ 1 := by
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => ‖a j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [ha1] at h
    nlinarith [sq_nonneg (‖a j‖-1)]
  let u := ∑ j, a j • spectatorH1Mode j
  let b := fun j k => a j * (starRingEnd ℂ) (a k)
  let d := ∑ j, ∑ k, b j k • spectatorDensityMode j k
  let f : C(Torus3,ℂ) := ⟨spectatorRepresentative a, continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.mul (continuous_char3 _))⟩
  refine ⟨u,d,f,?_,?_,?_,spectatorRepresentative_bound a ha1,?_,?_⟩
  · change PeriodicH1.toL2 (∑ j, a j • spectatorH1Mode j) = _
    simpa only [map_sum,map_smul,spectatorH1Mode_value] using ha
  · rw [← ha]; exact spectatorRepresentative_ae a
  · have he : d.toL2 = ∑ j, ∑ k, b j k • (spectatorDensityMode j k).toL2 := by simp only [d,map_sum,map_smul]
    rw [he]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have hc (j k) : ⇑(b j k • (spectatorDensityMode j k).toL2) =ᵐ[lebesgueTorus3] fun x =>
        b j k * (((spectatorAmplitude:ℂ)*char3 (spectatorFrequency j) x) *
          (starRingEnd ℂ) ((spectatorAmplitude:ℂ)*char3 (spectatorFrequency k) x)) := by
      filter_upwards [Lp.coeFn_smul (b j k) (spectatorDensityMode j k).toL2,spectatorDensityMode_ae j k] with x hx hv
      exact hx.trans (congrArg (b j k * ·) hv)
    have hs (j) := Lp.coeFn_fun_finsetSum Finset.univ (fun k => b j k • (spectatorDensityMode j k).toL2)
    filter_upwards [ae_all_iff.mpr hs,ae_all_iff.mpr (fun j => ae_all_iff.mpr (hc j))] with x hx hy
    change _ = ((‖spectatorRepresentative a x‖^2:ℝ):ℂ)
    rw [Complex.sq_norm,← Complex.mul_conj]
    simp only [spectatorRepresentative,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [hx j]
    exact Finset.sum_congr rfl fun k _ => (hy j k).trans (by simp only [b,map_mul]; ring)
  · apply le_trans _ (le_max_left B₁ B₂)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (haN j)
  · apply le_trans _ (le_max_right B₁ B₂)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    change ‖a j*(starRingEnd ℂ) (a k)‖ ≤ 1
    rw [norm_mul,RCLike.norm_conj]; exact (mul_le_mul_of_nonneg_right (haN _) (norm_nonneg _)).trans (by rw [one_mul]; exact haN _)

private theorem bounded_slot_product {n : ℕ} (g : Fin (n+1) → Torus3 → ℝ)
    (hg : ∀ i, Measurable (g i)) (hg0 : ∀ i x, 0≤g i x)
    (hgi : ∀ i, Integrable (g i) lebesgueTorus3) (hgm : ∀ i, ∫ x, g i x ∂lebesgueTorus3=1)
    (j k : Fin (n+1)) (hk : k≠j) {M : ℝ} (hM : 0≤M) (hcap : ∀ᵐ x ∂lebesgueTorus3, g j x ≤ M)
    (w : Torus3 → ℝ) (hw : Measurable w) (hi : Integrable w lebesgueTorus3) :
    let F := fun X : Torus3N (n+1) => |w (X j-X k)| * ∏ i, g i (X i)
    Integrable F (lebesgueTorus3N (n+1)) ∧ (∫ X, F X ∂lebesgueTorus3N (n+1)) ≤ M * ∫ x, |w x| ∂lebesgueTorus3 := by
  let := torusInvariant
  let μ := lebesgueTorus3
  let ν := lebesgueTorus3N n
  let b := (finSuccAboveEquiv j).symm ⟨k,hk⟩
  have hb : j.succAbove b = k := congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨k,hk⟩)
  let H := fun Y : Torus3N n => ∏ a, g (j.succAbove a) (Y a)
  have hH : Integrable H ν := Integrable.fintype_prod (μ := fun _ => μ) (fun a => hgi (j.succAbove a))
  have hH1 : ∫ Y, H Y ∂ν = 1 := by
    change (∫ Y, ∏ a, g (j.succAbove a) (Y a) ∂Measure.pi (fun _ => μ)) = 1
    rw [integral_fintype_prod_eq_prod]; simp only [hgm,Finset.prod_const_one,μ]
  have hH0 (Y) : 0≤H Y := Finset.prod_nonneg fun _ _ => hg0 _ _
  let W := fun p : Torus3 × Torus3N n => |w (p.1 - p.2 b)|
  let G := fun p : Torus3 × Torus3N n => W p * (M*H p.2)
  let I := ∫ x, |w x| ∂μ
  have hmW : Measurable W := continuous_abs.measurable.comp (hw.comp (measurable_fst.sub ((measurable_pi_apply b).comp measurable_snd)))
  have hmG : AEStronglyMeasurable G (μ.prod ν) := hmW.aestronglyMeasurable.mul
    (aestronglyMeasurable_const.mul (hH.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hG0 (p) : 0≤G p := mul_nonneg (abs_nonneg _) (mul_nonneg hM (hH0 _))
  have hgy (Y) : ∫ x, G (x,Y) ∂μ = I*M*H Y := by
    change (∫ x, |w (x-Y b)| * (M*H Y) ∂μ) = _
    rw [integral_mul_const]
    have hwI : (∫ x, |w (x-Y b)| ∂μ) = I := (measurePreserving_sub_right μ (Y b)).integral_comp
      (MeasurableEquiv.subRight _).measurableEmbedding (fun z => |w z|)
    rw [hwI,mul_assoc]
  have hG : Integrable G (μ.prod ν) := by
    apply (integrable_prod_iff' hmG).mpr
    refine ⟨.of_forall fun Y => ?_,?_⟩
    · exact ((measurePreserving_sub_right μ (Y b)).integrable_comp_of_integrable hi.abs).mul_const (M*H Y)
    · simpa only [Real.norm_of_nonneg (hG0 _),hgy] using hH.const_mul (I*M)
  let F := fun X : Torus3N (n+1) => |w (X j-X k)| * ∏ i, g i (X i)
  let e := (torusSplit j).symm
  have hp := (measurePreserving_torusSplit j).symm
  have he (p : Torus3 × Torus3N n) : F (e p) = W p * (g j p.1 * H p.2) := by
    have hj : e p j = p.1 := Fin.insertNth_apply_same (α:=fun _ : Fin (n+1) => Torus3) j p.1 p.2
    have hs (a) : e p (j.succAbove a) = p.2 a := Fin.insertNth_apply_succAbove (α:=fun _ : Fin (n+1) => Torus3) j p.1 p.2 a
    change |w (e p j-e p k)| * (∏ i, g i (e p i)) = _
    rw [Fin.prod_univ_succAbove _ j,hj,← hb,hs b]
    simp only [hs,H,W]
  have hdom : ∀ᵐ p ∂μ.prod ν, ‖F (e p)‖ ≤ G p := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=ν)).ae hcap] with p hx
    rw [he,Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (hg0 ..) (hH0 _)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (hH0 _)) (abs_nonneg _)
  have hf : Measurable F := (continuous_abs.measurable.comp (hw.comp ((measurable_pi_apply j).sub (measurable_pi_apply k)))).mul
    (Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i))
  have hFi := hG.mono' (hf.comp e.measurable).aestronglyMeasurable hdom
  refine ⟨(hp.integrable_comp_emb e.measurableEmbedding).mp hFi,?_⟩
  change (∫ X, F X ∂lebesgueTorus3N (n+1)) ≤ M*I
  calc _ = ∫ p, F (e p) ∂μ.prod ν := (hp.integral_comp' F).symm
       _ ≤ ∫ p, G p ∂μ.prod ν := integral_mono_ae hFi hG (hdom.mono fun p h => (le_abs_self _).trans h)
       _ = _ := by rw [integral_prod_symm G hG]; simp only [hgy, integral_const_mul,hH1,mul_one,mul_comm I M]

set_option maxHeartbeats 1600000 in
private theorem slater_one_unbounded_pair {n q : ℕ} (hq : 0<q) (φ : Fin (n+1) → PeriodicH1 ℂ)
    (hφ : Orthonormal ℂ (fun j => (φ j).toL2)) {M : ℝ} (hM : 0≤M)
    (hcap : ∀ l ≠ (0:Fin (n+1)), ∀ᵐ x ∂lebesgueTorus3, ‖(φ l).toL2 x‖^2 ≤ M)
    (w : AdmissiblePairInteraction) (u : H1AsTorus (n+1) q)
    (hu : ⇑(H1AsTorus.toL2 (N:=n+1) (q:=q) u) =ᵐ[lebesgueTorus3N (n+1)] spinSlaterWave hq (fun j => ⇑(φ j).toL2)) :
    pairInteractionEnergy w.pot u ≤ ((n+1).choose 2:ℝ)*(((n+1).factorial:ℝ)*(M*∫ x, |w.pot x| ∂lebesgueTorus3)) := by
  let f := fun j => ⇑(φ j).toL2
  let I := ∫ x, |w.pot x| ∂lebesgueTorus3
  have hi (l) : Integrable (fun x => ‖f l x‖^2) lebesgueTorus3 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have h1 (l) : (∫ x, ‖f l x‖^2 ∂lebesgueTorus3) = 1 := (norm_sq_integral_of_toLp (φ l).toL2).trans (by rw [hφ.norm_eq_one l,one_pow])
  have hsp (X : Torus3N (n+1)) : ‖spatialSlater f X‖^2 ≤ ∑ π : Equiv.Perm (Fin (n+1)), ∏ a, ‖f (π a) (X a)‖^2 := by
    let A := (Real.sqrt ((n+1).factorial:ℝ) : ℂ)⁻¹
    let z := fun π : Equiv.Perm (Fin (n+1)) => A*slaterSign π*tensorOrbitals f (fun j => π j) X
    change ‖spatialSlater f X‖^2 ≤ _
    rw [spatialSlater_expansion]
    have hv := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ z) 2
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Equiv.Perm (Fin (n+1)) => (1:ℝ)) (fun p => ‖z p‖)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    apply hv.trans (hh.trans_eq ?_)
    have hz (π) : ‖z π‖^2 = ((n+1).factorial:ℝ)⁻¹ * ∏ a, ‖f (π a) (X a)‖^2 := by
      simp only [z,A,tensorOrbitals,norm_mul,mul_pow,slaterSign_norm,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),norm_prod,← Finset.prod_pow]
    simp only [hz,← Finset.mul_sum,← mul_assoc,mul_inv_cancel₀ (by positivity : ((n+1).factorial:ℝ)≠0),one_mul]
  rw [pairInteractionEnergy,← sum_pair_const]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k hk
  let G := fun (π : Equiv.Perm (Fin (n+1))) (X : Torus3N (n+1)) => |w.pot (X j-X k)| * ∏ a, ‖f (π a) (X a)‖^2
  have hw := (w.pot_memLp (r:=1) le_rfl (by norm_num)).integrable le_rfl
  have hG (π) : Integrable (G π) (lebesgueTorus3N (n+1)) ∧ (∫ X, G π X ∂lebesgueTorus3N (n+1)) ≤ M*I := by
    let g := fun a x => ‖f (π a) x‖^2
    have hm (a) : Measurable (g a) := ((Lp.stronglyMeasurable (φ (π a)).toL2).measurable.norm.pow_const 2)
    have hne := (Finset.mem_Ioi.mp hk).ne'
    by_cases hj : π j = 0
    · have hz : π k ≠ 0 := fun h => hne (π.injective (h.trans hj.symm))
      have H := bounded_slot_product g hm (fun _ _ => sq_nonneg _) (fun a => hi (π a)) (fun a => h1 (π a))
        k j hne.symm hM (hcap (π k) hz) w.pot w.measurable hw
      have he (X : Torus3N (n+1)) : w.pot (X k-X j) = w.pot (X j-X k) := by rw [← neg_sub (X j) (X k), w.even]
      simpa only [he,G,g,I] using H
    · exact bounded_slot_product g hm (fun _ _ => sq_nonneg _) (fun a => hi (π a)) (fun a => h1 (π a))
        j k hne hM (hcap (π j) hj) w.pot w.measurable hw
  let ψ := H1AsTorus.toL2 (N:=n+1) (q:=q) u
  let F := fun X : Torus3N (n+1) => w.pot (X j-X k)*‖ψ X‖^2
  have hdom : ∀ᵐ X ∂lebesgueTorus3N (n+1), ‖F X‖ ≤ ∑ π, G π X := by
    filter_upwards [hu] with X hx
    change |w.pot (X j-X k)*‖ψ X‖^2| ≤ _
    change ψ X = spinSlaterWave hq f X at hx
    rw [hx,abs_mul,abs_of_nonneg (sq_nonneg ‖spinSlaterWave hq f X‖),spinSlaterWave_norm]
    exact (mul_le_mul_of_nonneg_left (hsp X) (abs_nonneg _)).trans_eq (Finset.mul_sum ..)
  have hmF : Measurable F := (w.measurable.comp ((measurable_pi_apply j).sub (measurable_pi_apply k))).mul
    ((Lp.stronglyMeasurable ψ).measurable.norm.pow_const 2)
  have hs := integrable_finsetSum Finset.univ (fun π _ => (hG π).1)
  have hFi := hs.mono' hmF.aestronglyMeasurable hdom
  change (∫ X, F X ∂lebesgueTorus3N (n+1)) ≤ _
  calc _ ≤ ∫ X, ∑ π, G π X ∂lebesgueTorus3N (n+1) := integral_mono_ae hFi hs (hdom.mono fun X h => (le_abs_self _).trans h)
       _ = _ := integral_finsetSum _ (fun π _ => (hG π).1)
       _ ≤ ∑ _π : Equiv.Perm (Fin (n+1)), M*I := Finset.sum_le_sum fun π _ => (hG π).2
       _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,I]

private theorem rayleigh_of_gibbs_subdiff {n q : ℕ} (w : Torus3 → ℝ) (lam : ℝ) (t : ℝ≥0)
    (V σ : Lp ℝ 2 lebesgueTorus3) (hs : InGibbsSubdiff n q w lam t σ (-V))
    {b : ℝ} (hb : (b:EReal) ≤ gibbsFreeEnergy n q w lam t σ) (u : H1AsTorus (n+1) q)
    (hu : ‖H1AsTorus.toL2As (N:=n+1) (q:=q) u‖ = 1) :
    periodicGroundEnergy (n+1) q V w lam ≤ (periodicForm V w lam u u).re := by
  unfold periodicGroundEnergy
  apply csInf_le _ (show (periodicForm V w lam u u).re ∈ {E : ℝ | ∃ z : H1AsTorus (n+1) q, ‖H1AsTorus.toL2As (N:=n+1) (q:=q) z‖=1 ∧ E=(periodicForm V w lam z z).re} from ⟨u,hu,rfl⟩)
  refine ⟨b+⟪V,σ⟫_ℝ,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let m := periodicDensity_H1_memLp z
  let η := m.toLp _
  have he := m.coeFn_toLp.symm
  have h := real_potential_test n q w lam t hs hb (gibbsFreeEnergy_le_pure w lam t z hz he)
  change b + ⟪-V,η-σ⟫_ℝ ≤ _ at h
  rw [inner_neg_left,inner_sub_right] at h
  rw [form_density_pairing z V w lam he]
  linarith

set_option maxHeartbeats 2000000 in
private theorem gibbs_spectator_pairing (n q : ℕ) (hq : 0<q) {p : ℝ≥0∞} (hp2 : 2<p) (hp3 : p<3)
    (w : AdmissiblePairInteraction) {lam β₀ M c B : ℝ} (hlam : 0≤lam) (hβ : 0<β₀) (_hM : 0<M) (hc : 0<c) (_hB : 0≤B) :
    ∃ P : ℝ, ∀ (V : Lp ℝ 2 lebesgueTorus3) (_hV : ∫ x, V x ∂lebesgueTorus3 = 0)
      (t : ℝ≥0) (_hT : (t:ℝ)≤β₀⁻¹)
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
      (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) (_hρM : ‖ρ‖≤M)
      (_hρc : c ≤ sInf (Set.range (ρ.contRep hp2))) (_hs : InGibbsSubdiff n q w.pot lam t (toL2Lp ρ.toLp hp2.le) (-V))
      (f : C(Torus3,ℂ)) (d : PeriodicH1 ℂ) (_hd : ⇑d.toL2 =ᵐ[lebesgueTorus3] fun x => (‖f x‖^2 : ℝ))
      (_hN : ∫ x, ‖f x‖^2 ∂lebesgueTorus3 = 1) (_hcap : ∀ x, ‖f x‖^2 ≤ ((n+1:ℕ):ℝ)/torusVol) (_hdB : ‖d‖≤B),
      ∫ x, V x*‖f x‖^2 ∂lebesgueTorus3 ≤ P := by
  let h1 : (1:ℝ≥0∞) < p := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
  let ht := ne_top_of_lt hp3
  let N : ℝ := ((n+1:ℕ):ℝ)
  let r := 1/torusVol
  let τ := c*torusVol/(2*(N+1))
  have hN0 : 0<N := by dsimp [N]; positivity
  have hr : 0<r := one_div_pos.mpr torusVol_pos
  have hτ : 0<τ := by dsimp [τ]; positivity
  have htN : τ*(N/torusVol) ≤ c/2 := by
    rw [show τ*(N/torusVol) = (c/2)*(N/(N+1)) by dsimp [τ]; field_simp [torusVol_pos.ne',show N+1 ≠ 0 by positivity]]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  let b₀ := uniformSlaterDensity 0
  let Q := ‖PeriodicW2p.contRepCLM (hp1:=h1) (hptop:=ht) hp2‖*M + τ*r
  let g := fun i => ‖densityGradientMap (hp1:=h1) (ht:=ht) hp2.le i‖*M +
    τ * (‖PeriodicH1.d1 (H:=ℂ) i‖*B + ‖b₀.sobolev.d1 i‖)
  let D := (∑ i, g i^2)/(8*(c/2))+(1/2:ℝ)*∑ j : Fin (n+1), (j.val:ℝ)^2*(torusVol*Q/N)^2
  let I := ∫ x, |w.pot x| ∂lebesgueTorus3
  let E := D + lam * (((n+1).choose 2 : ℝ)*(Q*I))
  obtain ⟨b,hb⟩ := gibbsFreeEnergy_bddBelow n q w hlam hβ
  refine ⟨(E-b)/τ, ?_⟩
  intro V hV t hT ρ hρ hρM hρc hsub f d hd hnorm hcap hdB
  let s := slaterDensityOfCone hp2 hp3 ρ hρ
  let F := fun x : Torus3 => ‖f x‖^2
  let u := s.sobolev - (τ:ℂ) • (d-b₀.sobolev)
  let η := fun x => s.density x - τ*(F x - r)
  have hf : Continuous F := f.continuous.norm.pow 2
  have hη : Continuous η := (ρ.contRep hp2).continuous.sub (continuous_const.mul (hf.sub continuous_const))
  have hfint : Integrable F lebesgueTorus3 := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hv : lebesgueTorus3.real Set.univ = torusVol := by simp [measureReal_def,lebesgueTorus3,torusVol_pos.le]
  have hconst : (∫ _x : Torus3, r ∂lebesgueTorus3) = 1 := by rw [integral_const,hv,smul_eq_mul]; dsimp [r]; field_simp [torusVol_pos.ne']
  have hmass : (∫ x, η x ∂lebesgueTorus3) = N := by
    change (∫ x, s.density x - τ*(F x-r) ∂lebesgueTorus3) = _
    have hdif : Integrable (fun x => F x-r) lebesgueTorus3 := hfint.sub (integrable_const r)
    have hscale : Integrable (fun x => τ*(F x-r)) lebesgueTorus3 := hdif.const_mul τ
    rw [integral_sub s.integrable hscale,integral_const_mul,integral_sub hfint (integrable_const r),
      show (∫ x, F x ∂lebesgueTorus3)=1 from hnorm,hconst,sub_self,mul_zero,sub_zero,s.mass]
  have ha : ⇑u.toL2 =ᵐ[lebesgueTorus3] fun x => (η x:ℂ) := by
    have hb₀ : ⇑b₀.sobolev.toL2 =ᵐ[lebesgueTorus3] fun _ => (r:ℂ) := by
      simpa only [b₀,uniformSlaterDensity,Nat.zero_add,Nat.cast_one,r] using b₀.sobolev_ae
    have he : u.toL2 = s.sobolev.toL2 - (τ:ℂ) • (d.toL2-b₀.sobolev.toL2) := by simp only [u,map_sub,map_smul]
    rw [he]
    filter_upwards [Lp.coeFn_sub s.sobolev.toL2 ((τ:ℂ) • (d.toL2-b₀.sobolev.toL2)),
      Lp.coeFn_smul (τ:ℂ) (d.toL2-b₀.sobolev.toL2),Lp.coeFn_sub d.toL2 b₀.sobolev.toL2,s.sobolev_ae,hd,hb₀] with x h1 h2 h3 h4 h5 h6
    simp only [h1,Pi.sub_apply,h2,Pi.smul_apply,h3,h4,h5,h6,η,F,Complex.ofReal_sub,Complex.ofReal_mul,smul_eq_mul]
  have hub (x) : s.density x ≤ ‖PeriodicW2p.contRepCLM (hp1:=h1) (hptop:=ht) hp2‖*M :=
    (s.le_upper x).trans (((PeriodicW2p.contRepCLM hp2).le_opNorm ρ).trans (mul_le_mul_of_nonneg_left hρM (ContinuousLinearMap.opNorm_nonneg _)))
  have hlo (x) : c/2 ≤ η x := by
    have hμ : c ≤ s.density x := hρc.trans (s.lower_le x)
    have hfx := mul_le_mul_of_nonneg_left (hcap x) hτ.le
    change c/2 ≤ s.density x - τ*(‖f x‖^2-r)
    nlinarith only [hμ,hfx,htN,mul_nonneg hτ.le hr.le]
  have hhi (x) : η x ≤ Q := by dsimp [η,Q]; nlinarith only [hub x, mul_nonneg hτ.le (show 0≤F x from sq_nonneg _)]
  let z : SlaterDensity n := ⟨η,hη.measurable,u,ha,c/2,half_pos hc,Q,hlo,hhi,hmass⟩
  have hgrad (i) : ‖u.d1 i‖ ≤ g i := by
    have he : u.d1 i = s.sobolev.d1 i - (τ:ℂ) • (d.d1 i - b₀.sobolev.d1 i) := by simp only [u,map_sub,map_smul]
    rw [he]
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · rw [show s.sobolev.d1 i = _ from densityGradientMap_eq hp2 hp3 ρ hρ i]
      exact ((densityGradientMap hp2.le i).le_opNorm ρ).trans (mul_le_mul_of_nonneg_left hρM (ContinuousLinearMap.opNorm_nonneg _))
    · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hτ.le]
      apply mul_le_mul_of_nonneg_left _ hτ.le
      exact (norm_sub_le ..).trans (add_le_add_left (((PeriodicH1.d1 (H:=ℂ) i).le_opNorm d).trans
        (mul_le_mul_of_nonneg_left hdB (ContinuousLinearMap.opNorm_nonneg _))) _)
  have hD : slaterKineticBound z ≤ D := by
    apply add_le_add _ le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgrad i) 2
  let σ : C(Torus3,ℝ) := ⟨η,hη⟩
  let ψ := ContinuousMap.toLp 2 lebesgueTorus3 ℝ σ
  have he : η =ᵐ[lebesgueTorus3] ⇑ψ := (ContinuousMap.coeFn_toLp lebesgueTorus3 (𝕜:=ℝ) σ).symm
  have htest := real_potential_test n q w.pot lam t hsub (hb t hT _) ((gibbs_le_slater q hq w hlam t z he).trans
    (EReal.coe_le_coe_iff.mpr (add_le_add hD (le_rfl : lam*(((n+1).choose 2:ℝ)*(Q*I)) ≤ _))))
  let rρ := toL2Lp ρ.toLp hp2.le
  have hrρ : ⇑rρ =ᵐ[lebesgueTorus3] s.density := ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp.trans (ρ.contRep_ae_eq hp2).symm
  have hpair : ⟪-V,ψ-rρ⟫_ℝ = τ*(∫ x, V x*F x ∂lebesgueTorus3) := by
    have hVF : Integrable (fun x => V x*F x) lebesgueTorus3 :=
      ((Lp.memLp V).integrable (by norm_num)).mul_bdd hf.aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0≤F x from sq_nonneg _)]; exact hcap x)
    have hVr := ((Lp.memLp V).integrable (by norm_num)).mul_const r
    rw [inner_neg_left,L2.inner_def]
    calc _ = -(∫ x, -τ*(V x*F x - V x*r) ∂lebesgueTorus3) := by
                congr 1; apply integral_congr_ae
                filter_upwards [Lp.coeFn_sub ψ rρ,he.symm,hrρ] with x hx hy hz
                change (ψ-rρ) x * V x = _
                rw [hx,Pi.sub_apply,hy,hz]; dsimp only [η]; ring
         _ = _ := by rw [integral_const_mul,integral_sub hVF hVr,integral_mul_const,hV,zero_mul,sub_zero,neg_mul,neg_neg]
  change b+⟪-V,ψ-rρ⟫_ℝ ≤ E at htest
  rw [hpair] at htest
  apply (le_div_iff₀ hτ).mpr
  linarith

set_option maxHeartbeats 1800000 in
private theorem unit_floor_from_spectators (n q : ℕ) (hq : 0<q) (V : Lp ℝ 2 lebesgueTorus3) (w : AdmissiblePairInteraction)
    {lam B C₃ P : ℝ} (hlam : 0≤lam)
    (hground : -C₃ ≤ periodicGroundEnergy (n+1) q V w.pot lam)
    (hRayleigh : ∀ u : H1AsTorus (n+1) q, ‖H1AsTorus.toL2As (N:=n+1) (q:=q) u‖=1 →
      periodicGroundEnergy (n+1) q V w.pot lam ≤ (periodicForm V w.pot lam u u).re)
    (hplanes : ∀ ξ ∈ spectatorPlaneWaveSpace n, ‖ξ‖=1 →
      ∃ u : PeriodicH1 ℂ, u.toL2=ξ ∧ ‖u‖≤B ∧
        (∀ᵐ x ∂lebesgueTorus3, ‖ξ x‖^2 ≤ ((n+1:ℕ):ℝ)/torusVol) ∧
        ∫ x, V x*‖ξ x‖^2 ∂lebesgueTorus3 ≤ P)
    (φ : PeriodicH1 ℂ) (hn : ‖φ.toL2‖=1) :
    -(C₃ + (1/2:ℝ) * n * (∑ i : Fin 3, (‖PeriodicH1.d1 (H:=ℂ) i‖*B)^2) + n*P +
      lam*(((n+1).choose 2:ℝ)*(((n+1).factorial:ℝ)*((((n+1:ℕ):ℝ)/torusVol)*(∫ x, |w.pot x| ∂lebesgueTorus3))))) ≤
      (1/2:ℝ)*(∑ i, ‖φ.d1 i‖^2) + ∫ x, V x*‖φ.toL2 x‖^2 ∂lebesgueTorus3 := by
  obtain ⟨ξ,hξ,horth⟩ := exists_orthonormal_planeWave_spectators n φ
  choose s hs hB hcap hp using (fun j => hplanes (ξ j) (horth j).1 (hξ.norm_eq_one j))
  let a : Fin (n+1) → PeriodicH1 ℂ := Fin.cons φ s
  have h0 : a 0 = φ := Fin.cons_zero ..
  have hsuc (j : Fin n) : a j.succ = s j := Fin.cons_succ ..
  have ho : Orthonormal ℂ (fun j => (a j).toL2) := by
    rw [orthonormal_iff_ite]
    intro j k
    refine Fin.cases ?_ (fun l => ?_) j <;> refine Fin.cases ?_ (fun m => ?_) k
    · simp only [h0,inner_self_eq_norm_sq_to_K,hn,RCLike.ofReal_one,one_pow,ite_true]
    · rw [h0,hsuc,hs,(horth _).2,ite_eq_right (Ne.symm (Fin.succ_ne_zero _))]
    · rw [hsuc,hs,h0,inner_eq_zero_symm.mpr (horth _).2,ite_eq_right (Fin.succ_ne_zero l)]
    · simp only [hsuc,hs,orthonormal_iff_ite.mp hξ,Fin.succ_inj]
  obtain ⟨u,hu,hrep,hden,hkin⟩ := exists_slater_of_orthonormal_H1 n q hq a ho
  let D := fun i : Fin 3 => (‖PeriodicH1.d1 (H:=ℂ) i‖*B)^2
  have hk (j i) : ‖(s j).d1 i‖^2 ≤ D i := pow_le_pow_left₀ (norm_nonneg _) (((PeriodicH1.d1 (H:=ℂ) i).le_opNorm (s j)).trans
    (mul_le_mul_of_nonneg_left (hB _) (ContinuousLinearMap.opNorm_nonneg _))) 2
  have hK : u.kineticEnergy ≤ (1/2:ℝ)*((∑ i, ‖φ.d1 i‖^2)+(n:ℝ)*∑ i, D i) := by
    apply hkin.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Fin.sum_univ_succ]
    simp only [h0,hsuc]
    apply add_le_add_right
    exact (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hk j i).trans_eq (by simp [nsmul_eq_mul])
  let M := ((n+1:ℕ):ℝ)/torusVol
  have hW := slater_one_unbounded_pair hq a ho (show 0≤M by dsimp [M]; positivity) (fun l hl => by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hl
    simpa only [hsuc,hs] using hcap j) w u hrep
  let η := (periodicDensity_H1_memLp u).toLp _
  have he : periodicDensity (H1AsTorus.toL2As (N:=n+1) (q:=q) u) =ᵐ[lebesgueTorus3] η := (periodicDensity_H1_memLp u).coeFn_toLp.symm
  have hI (j) : Integrable (fun x => V x*‖(a j).toL2 x‖^2) lebesgueTorus3 := by
    apply (((scalar_potential_hardy V).choose_spec.2 (a j)).1).mono' (Lp.aestronglyMeasurable V |>.mul ((Lp.aestronglyMeasurable _).norm.pow 2))
    exact .of_forall fun x => by
      change |V x*‖(a j).toL2 x‖^2| ≤ |V x| * ‖(a j).toL2 x‖^2
      rw [abs_mul,abs_of_nonneg (sq_nonneg ‖(a j).toL2 x‖)]
  have hPV : ⟪V,η⟫_ℝ ≤ (∫ x, V x*‖φ.toL2 x‖^2 ∂lebesgueTorus3) + n*P := by
    rw [L2.inner_def]
    calc _ = ∫ x, ∑ j, V x*‖(a j).toL2 x‖^2 ∂lebesgueTorus3 := by
              apply integral_congr_ae
              filter_upwards [he.symm.trans hden] with x hx
              change η x*V x = _
              rw [hx,mul_comm,Finset.mul_sum]
         _ = _ := integral_finsetSum _ (fun j _ => hI j)
         _ ≤ _ := by
           rw [Fin.sum_univ_succ]; simp only [h0,hsuc,hs]
           apply add_le_add_right
           exact (Finset.sum_le_sum fun j _ => hp j).trans_eq (by simp [nsmul_eq_mul])
  have h := hground.trans (hRayleigh u hu)
  rw [form_density_pairing u V w.pot lam he] at h
  have hWi := mul_le_mul_of_nonneg_left hW hlam
  dsimp only [D,M] at *
  linarith only [h,hWi,hK,hPV]

set_option maxHeartbeats 1800000 in
theorem one_body_spectral_floor_8A4
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2:ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ}
    (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) (hM : 0 < M) (hc : 0 < c) :
    ∃ C_h : ℝ, 0 ≤ C_h ∧
      ∀ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (invTemp : ℝ≥0) (_hT : (invTemp:ℝ) ≤ β₀⁻¹)
        (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) (_hρM : ‖ρ‖ ≤ M)
        (_hρc : c ≤ sInf (Set.range (ρ.contRep hp2)))
        (_hsub : InGibbsSubdiff n q w.pot lam invTemp (toL2Lp ρ.toLp hp2.le) (-toL2Lp v.val hp2.le))
        (φ : PeriodicH1 ℂ), -C_h*‖φ.toL2‖^2 ≤
          (1/2:ℝ)*(∑ i : Fin 3, ‖φ.d1 i‖^2) + ∫ x, v.val x*‖φ.toL2 x‖^2 ∂lebesgueTorus3 := by
  have hq' : 0<q := by omega
  obtain ⟨B,hB,hplanes⟩ := has_planeWave_sobolev_bounds n
  obtain ⟨P,hP⟩ := gibbs_spectator_pairing n q hq' hp2 hp3 w hlam hβ0 hM hc hB
  obtain ⟨C₃,_,hC₃⟩ := gibbs_ground_energy_bound n q hq' hp2 hp3 w hlam hβ0 hM hc
  obtain ⟨b,hb⟩ := gibbsFreeEnergy_bddBelow n q w hlam hβ0
  let A := C₃ + (1/2:ℝ)*n*(∑ i : Fin 3, (‖PeriodicH1.d1 (H:=ℂ) i‖*B)^2) + n*P +
    lam*(((n+1).choose 2:ℝ)*(((n+1).factorial:ℝ)*((((n+1:ℕ):ℝ)/torusVol)*(∫ x, |w.pot x| ∂lebesgueTorus3))))
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro v t hT ρ hρ hρM hρc hs φ
  let _ : Fact ((1:ℝ≥0∞) ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let V := toL2Lp v.val hp2.le
  have hv : ⇑V =ᵐ[lebesgueTorus3] ⇑v.val := ((Lp.memLp v.val).mono_exponent hp2.le).coeFn_toLp
  have hV : ∫ x, V x ∂lebesgueTorus3 = 0 := by
    rw [integral_congr_ae hv, ← integralTorus3CLM_apply p (ne_top_of_lt hp3)]
    exact v.property
  have hRay := rayleigh_of_gibbs_subdiff w.pot lam t V _ hs (hb t hT _)
  have hE := (abs_le.mp (hC₃ v t hT ρ hρ hρM hρc hs)).1
  have h ξ (hξ : ξ ∈ spectatorPlaneWaveSpace n) (hn : ‖ξ‖=1) :
      ∃ u : PeriodicH1 ℂ, u.toL2=ξ ∧ ‖u‖≤B ∧
        (∀ᵐ x ∂lebesgueTorus3, ‖ξ x‖^2 ≤ ((n+1:ℕ):ℝ)/torusVol) ∧ ∫ x, V x*‖ξ x‖^2 ∂lebesgueTorus3 ≤ P := by
    obtain ⟨u,d,f,hu,hf,hd,hcap,hBu,hBd⟩ := hplanes ξ hξ hn
    have he : (fun x => ‖ξ x‖^2) =ᵐ[lebesgueTorus3] fun x => ‖f x‖^2 := hf.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx
    have hN : ∫ x, ‖f x‖^2 ∂lebesgueTorus3 = 1 := (integral_congr_ae he.symm).trans ((norm_sq_integral_of_toLp ξ).trans (by rw [hn,one_pow]))
    refine ⟨u,hu,hBu,he.mono (fun x hx => hx.le.trans (hcap x)),?_⟩
    exact (integral_congr_ae (he.mono fun x hx => congrArg (V x * ·) hx)).le.trans (hP V hV t hT ρ hρ hρM hρc hs f d hd hN hcap hBd)
  have hunit ψ (hψ : ‖PeriodicH1.toL2 (H:=ℂ) ψ‖=1) := unit_floor_from_spectators n q hq' V w hlam hE hRay h ψ hψ
  let r := ‖φ.toL2‖
  have hrep : (∫ x, v.val x*‖φ.toL2 x‖^2 ∂lebesgueTorus3) = ∫ x, V x*‖φ.toL2 x‖^2 ∂lebesgueTorus3 :=
    integral_congr_ae (hv.symm.mono fun x hx => congrArg (· * ‖φ.toL2 x‖^2) hx)
  rw [hrep]
  by_cases hz : r=0
  · have hf : φ.toL2 = 0 := norm_eq_zero.mp hz
    have he := Lp.coeFn_zero ℂ 2 lebesgueTorus3
    rw [hf,norm_zero,zero_pow (by decide : 2≠0),mul_zero,show (∫ x, V x*‖(0 : Lp ℂ 2 lebesgueTorus3) x‖^2 ∂lebesgueTorus3)=0 by
      calc _ = ∫ _x : Torus3, (0:ℝ) ∂lebesgueTorus3 := integral_congr_ae (he.mono fun x hx => by
                change (0 : Lp ℂ 2 lebesgueTorus3) x = (0:ℂ) at hx
                rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero])
           _ = 0 := integral_zero _ _,add_zero]
    positivity
  · have hr : 0<r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let ψ := ((r⁻¹:ℝ):ℂ) • φ
    have hψ : ‖ψ.toL2‖=1 := by
      change ‖((r⁻¹:ℝ):ℂ) • φ.toL2‖=1
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),show ‖φ.toL2‖=r from rfl,inv_mul_cancel₀ hz]
    have hφ := hunit ψ hψ
    change -A ≤ (1/2:ℝ)*(∑ i, ‖ψ.d1 i‖^2)+_ at hφ
    have hder (i) : ‖ψ.d1 i‖^2 = r⁻¹^2 * ‖φ.d1 i‖^2 := by
      change ‖((r⁻¹:ℝ):ℂ) • φ.d1 i‖^2 = _
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),mul_pow]
    have hval : ⇑ψ.toL2 =ᵐ[lebesgueTorus3] fun x => ((r⁻¹:ℝ):ℂ)*φ.toL2 x := Lp.coeFn_smul _ _
    have hpot : (∫ x, V x*‖ψ.toL2 x‖^2 ∂lebesgueTorus3) = r⁻¹^2 * ∫ x, V x*‖φ.toL2 x‖^2 ∂lebesgueTorus3 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hval] with x hx
      rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),mul_pow]; ring
    simp only [hder,← Finset.mul_sum,hpot,inv_pow] at hφ
    change -|A| * r^2 ≤ _
    apply (mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self A)) (sq_nonneg r)).trans
    have hx := mul_le_mul_of_nonneg_right hφ (sq_nonneg r)
    calc _ ≤ _ := hx
         _ = _ := by field_simp [hz]

section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 120000

private theorem h1as_zero_of_toL2As_zero {N q : ℕ} {u : H1AsTorus N q}
    (h : H1AsTorus.toL2As (N:=N) (q:=q) u = 0) : u=0 := by
  have he : H1Torus3N.toL2 (N:=N) (q:=q) u.val = 0 := congrArg Subtype.val h
  have H := H1Torus3N.hasSum_norm u.val
  simp only [he,map_zero,norm_zero,zero_pow (by decide : 2≠0),mul_zero] at H
  have hh := H.unique hasSum_zero
  exact norm_eq_zero.mp (by change ‖u.val‖=0; nlinarith only [hh, norm_nonneg u.val])

private theorem schmidt_energy_eq {E Y ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (T : E →L[ℂ] Y) (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ E) (h : Summable (fun i => ‖T (b i)‖^2)) :
    HasSum (fun i => ‖T (c i)‖^2) (∑' i, ‖T (b i)‖^2) := by
  have hE := T.hilbertSchmidtEnergy_indep c b
  have h' := T.hilbertSchmidtEnergy_ne_top_iff_summable c |>.mp (hE ▸ (T.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr h)
  apply h'.hasSum_iff.mpr
  have he d (f : HilbertBasis d ℂ E) (hs : Summable (fun i => ‖T (f i)‖^2)) :
      T.hilbertSchmidtEnergy f = ENNReal.ofReal (∑' i, ‖T (f i)‖^2) := by
    simp_rw [ContinuousLinearMap.hilbertSchmidtEnergy_def,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs).symm
  rw [he _ c h', he _ b h] at hE
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)).mp hE

set_option maxHeartbeats 1400000 in
private theorem h1as_kinetic_le_norm_sq {N q : ℕ} (u : H1AsTorus N q) : 0 ≤ u.kineticEnergy ∧ u.kineticEnergy ≤ ‖u‖^2 := by
  have hn : ‖u‖^2 = ‖H1AsTorus.toL2 (N:=N) (q:=q) u‖^2 + ∑ j : Fin N, ∑ i : Fin 3, ‖H1AsTorus.d1 (q:=q) j i u‖^2 := by
    change ‖u.val.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]; rfl
  rw [hn,H1AsTorus.kineticEnergy]
  have hp : 0≤∑ j : Fin N, ∑ i : Fin 3, ‖H1AsTorus.d1 (q:=q) j i u‖^2 := by positivity
  constructor <;> linarith only [hp,sq_nonneg ‖H1AsTorus.toL2 (N:=N) (q:=q) u‖]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
/-- The Schmidt basis of the inclusion into physical L² gives orthogonal states.
Basis independence of the Hilbert–Schmidt norm preserves every quadratic trace. -/
private theorem exists_ensemble_of_square_summable {n q : ℕ} {ι : Type}
    (u : ι → H1AsTorus (n+1) q) (hs : Summable (fun i => ‖u i‖^2))
    (hm : ∑' i, ‖H1AsTorus.toL2As (N:=n+1) (q:=q) (u i)‖^2 = 1) :
    ∃ Γ : PeriodicEnsemble n q, ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
      (L : H1AsTorus (n+1) q →L[ℂ] Y), HasSum (fun a => Γ.weight a * ‖L (Γ.state a)‖^2) (∑' i, ‖L (u i)‖^2) := by
  classical
  let X := lp (fun _ : ι => ℂ) 2
  let e : HilbertBasis ι ℂ X := ⟨LinearIsometryEquiv.refl ℂ X⟩
  let f : lp (fun _ : ι => H1AsTorus (n+1) q) 2 := ⟨u, (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs)⟩
  let T := e.columnOperator f
  let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
  have hT (i) : T (e i)=u i := e.columnOperator_apply_self f i
  have hcomp := (isCompactOperator_H1As_to_L2As (n+1) q).comp_clm T
  obtain ⟨s,b,_,hb⟩ := IsCompactOperator.exists_hilbertBasis_pairwise_inner_eq_zero (T:=J.comp T) hcomp
  let U := fun a : s => T (b a)
  let r := fun a => ‖J (U a)‖
  have H (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y) :
      HasSum (fun a => ‖L (U a)‖^2) (∑' i, ‖L (u i)‖^2) := by
    have hu : Summable (fun i => ‖L (u i)‖^2) := (hs.mul_left (‖L‖^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2).trans_eq (mul_pow ..))
    have hz : ∀ i, L.comp T (e i) = L (u i) := fun i => congrArg L (hT i)
    have HH := schmidt_energy_eq (L.comp T) e b (by simpa only [hz] using hu)
    simp only [hz] at HH
    exact HH.congr_fun (fun _ => rfl)
  let I := {a : s // r a ≠ 0}
  have hsum : HasSum (fun a : s => r a^2) 1 := hm ▸ H _ J
  have hcount : Countable I := by
    have hc := hsum.summable.countable_support
    change Countable {a : s // r a≠0}
    have hset : {a : s | r a≠0}.Countable := hc.mono (by intro a ha; exact pow_ne_zero _ ha)
    exact hset.to_subtype
  let _ : Countable I := hcount
  let v := fun a : I => ((r a.val)⁻¹:ℂ) • U a.val
  have hnorm (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y) (a : I) :
      r a.val^2 * ‖L (v a)‖^2 = ‖L (U a.val)‖^2 := by
    simp only [v,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (show 0≤r a.val from norm_nonneg _),mul_pow,inv_pow]
    field_simp [a.property]
  have hvan (a : s) (ha : r a=0) : U a=0 := h1as_zero_of_toL2As_zero (norm_eq_zero.mp ha)
  have htrace (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y) :
      HasSum (fun a : I => r a.val^2*‖L (v a)‖^2) (∑' i, ‖L (u i)‖^2) := by
    simp only [hnorm]
    have hsupp : Function.support (fun a => ‖L (U a)‖^2) ⊆ {a | r a≠0} := by
      intro a ha hzero
      exact ha (by simp [hvan a hzero])
    exact (hasSum_subtype_iff_of_support_subset hsupp).mpr (H _ L)
  have hmass : ∑' a : I, r a.val^2 = 1 := by
    have hsupp : Function.support (fun a => r a^2) ⊆ {a | r a≠0} := by
      intro a ha hzero; exact ha (show r a^2=0 by rw [hzero]; norm_num)
    exact (tsum_subtype_eq_of_support_subset hsupp).trans hsum.tsum_eq
  have hON : Orthonormal ℂ (fun a : I => J (v a)) := by
    constructor
    · intro a
      change ‖J (((r a.val)⁻¹:ℂ) • U a.val)‖ = 1
      rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),← show r a.val=‖J (U a.val)‖ from rfl,inv_mul_cancel₀ a.property]
    · intro a b' hab
      have h := hb (Subtype.coe_ne_coe.mpr hab)
      change ⟪J (U a.val),J (U b'.val)⟫_ℂ=0 at h
      simp only [v,map_smul,inner_smul_left,inner_smul_right,h,mul_zero]
  refine ⟨⟨I,fun a => r a.val^2,fun _ => sq_nonneg _,hmass,v,hON,?_⟩,htrace⟩
  apply (htrace _ (ContinuousLinearMap.id ℂ (H1AsTorus (n+1) q))).summable.of_nonneg_of_le
    (fun a => mul_nonneg (sq_nonneg _) (h1as_kinetic_le_norm_sq _).1)
  exact fun a => mul_le_mul_of_nonneg_left (h1as_kinetic_le_norm_sq _).2 (sq_nonneg _)

set_option maxHeartbeats 1400000 in
private theorem quadratic_multiplier {N q : ℕ} (g : Torus3N N → ℝ) (hm : Measurable g) (hg : ∀ X, 0≤g X)
    {C : ℝ} (hC : 0≤C)
    (hb : ∀ u : H1AsTorus N q, let ψ := H1AsTorus.toL2 (N:=N) (q:=q) u
      Integrable (fun X => g X*‖ψ X‖^2) (lebesgueTorus3N N) ∧ (∫ X, g X*‖ψ X‖^2 ∂lebesgueTorus3N N) ≤ C*‖u‖^2) :
    ∃ L : H1AsTorus N q →L[ℂ] L2Torus3N N q, ∀ u, ‖L u‖^2 = ∫ X, g X*‖H1AsTorus.toL2 (N:=N) (q:=q) u X‖^2 ∂lebesgueTorus3N N := by
  let J := H1AsTorus.toL2 (N:=N) (q:=q)
  let f := fun (u : H1AsTorus N q) (X : Torus3N N) => (Real.sqrt (g X):ℂ) • (J u X)
  have hn (u X) : ‖f u X‖^2 = g X * ‖J u X‖^2 := by
    dsimp only [f]; rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hg _)]
  have hi (u) : MemLp (f u) 2 (lebesgueTorus3N N) := by
    apply (memLp_two_iff_integrable_sq_norm ((Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp hm)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable (J u)))).mpr
    change Integrable (fun X => ‖f u X‖^2) (lebesgueTorus3N N)
    simp_rw [hn u]; exact (hb u).1
  let T := fun u => (hi u).toLp _
  have he (u) : ⇑(T u) =ᵐ[lebesgueTorus3N N] f u := (hi u).coeFn_toLp
  have hnorm (u) : ‖T u‖^2 = ∫ X, g X * ‖J u X‖^2 ∂lebesgueTorus3N N := by
    have H := L2.inner_def (𝕜:=ℂ) (T u) (T u)
    simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,integral_ofReal] at H
    exact (Complex.ofReal_injective H).trans (integral_congr_ae ((he u).mono fun X hx => (congrArg (fun z => ‖z‖^2) hx).trans (hn u X)))
  let L : H1AsTorus N q →ₗ[ℂ] L2Torus3N N q := {
    toFun := T
    map_add' := fun u v => by
      apply Lp.ext
      filter_upwards [he (u+v), he u,he v,Lp.coeFn_add (J u) (J v),Lp.coeFn_add (T u) (T v)] with X huv hu hv hJ hT
      simp only [huv,hT,Pi.add_apply,hu,hv,f,map_add,hJ,smul_add]
    map_smul' := fun a u => by
      apply Lp.ext
      filter_upwards [he (a • u),he u,Lp.coeFn_smul a (J u),Lp.coeFn_smul a (T u)] with X hau hu hJ hT
      simp only [RingHom.id_apply,hau,hT,Pi.smul_apply,hu,f,map_smul,hJ,smul_comm (Real.sqrt (g X):ℂ) a] }
  refine ⟨L.mkContinuous (Real.sqrt C) (fun u => ?_),hnorm⟩
  have H := (hnorm u).le.trans (hb u).2
  change ‖T u‖ ≤ Real.sqrt C*‖u‖
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by decide : 2≠0)).mp
  rwa [mul_pow,Real.sq_sqrt hC]

private theorem ensemble_hasSum_H1 (Γ : PeriodicEnsemble n q) :
    HasSum (fun i => Γ.weight i * ‖Γ.state i‖^2) (1+2*ensembleKinetic Γ) := by
  have hw : HasSum Γ.weight 1 := Γ.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  refine (hw.add (Γ.kinetic_summable.hasSum.mul_left 2)).congr_fun ?_
  intro i
  let u := Γ.state i
  have hn : ‖u‖^2 = ‖H1AsTorus.toL2 (N:=n+1) (q:=q) u‖^2 + ∑ j : Fin (n+1), ∑ k : Fin 3, ‖H1AsTorus.d1 (q:=q) j k u‖^2 := by
    change ‖u.val.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]; rfl
  change Γ.weight i * ‖u‖^2 = Γ.weight i + 2*(Γ.weight i * u.kineticEnergy)
  rw [hn,show ‖H1AsTorus.toL2 (N:=n+1) (q:=q) u‖=1 from Γ.orthonormal.norm_eq_one i,H1AsTorus.kineticEnergy,one_pow]
  ring

private theorem ensemble_quadratic_summable (Γ : PeriodicEnsemble n q) {Y : Type} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y) : Summable (fun a => Γ.weight a * ‖L (Γ.state a)‖^2) := by
  refine ((ensemble_hasSum_H1 Γ).summable.mul_left (‖L‖^2)).of_nonneg_of_le
    (fun a => mul_nonneg (Γ.weight_nonneg a) (sq_nonneg _)) (fun a => ?_)
  calc _ ≤ Γ.weight a * (‖L‖*‖Γ.state a‖)^2 := mul_le_mul_of_nonneg_left
             (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2) (Γ.weight_nonneg _)
       _ = _ := by ring

private theorem sqrt_smul_norm_sq {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {a : ℝ} (ha : 0≤a) (x : Y) : ‖(Real.sqrt a:ℂ) • x‖^2 = a*‖x‖^2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt ha]

private theorem mix_ensemble_traces (Γ Δ : PeriodicEnsemble n q) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    ∃ Θ : PeriodicEnsemble n q, ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
      (L : H1AsTorus (n+1) q →L[ℂ] Y),
      (∑' a, Θ.weight a*‖L (Θ.state a)‖^2) =
        t*(∑' a, Γ.weight a*‖L (Γ.state a)‖^2)+(1-t)*(∑' a, Δ.weight a*‖L (Δ.state a)‖^2) := by
  let u : Γ.index ⊕ Δ.index → H1AsTorus (n+1) q := Sum.elim
    (fun a => (Real.sqrt (t*Γ.weight a):ℂ) • Γ.state a)
    (fun a => (Real.sqrt ((1-t)*Δ.weight a):ℂ) • Δ.state a)
  have H {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y) :
      HasSum (fun a => ‖L (u a)‖^2)
        (t*(∑' a, Γ.weight a*‖L (Γ.state a)‖^2)+(1-t)*(∑' a, Δ.weight a*‖L (Δ.state a)‖^2)) := by
    apply HasSum.sum
    · refine ((ensemble_quadratic_summable Γ L).hasSum.mul_left t).congr_fun fun a => ?_
      change ‖L ((Real.sqrt (t*Γ.weight a):ℂ) • Γ.state a)‖^2 = _
      rw [map_smul]
      exact (sqrt_smul_norm_sq (mul_nonneg ht (Γ.weight_nonneg a)) (L (Γ.state a))).trans (mul_assoc ..)
    · refine ((ensemble_quadratic_summable Δ L).hasSum.mul_left (1-t)).congr_fun fun a => ?_
      change ‖L ((Real.sqrt ((1-t)*Δ.weight a):ℂ) • Δ.state a)‖^2 = _
      rw [map_smul]
      exact (sqrt_smul_norm_sq (mul_nonneg (sub_nonneg.mpr ht') (Δ.weight_nonneg a)) (L (Δ.state a))).trans (mul_assoc ..)
  let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
  have hm : ∑' i, ‖J (u i)‖^2 = 1 := by
    rw [(H J).tsum_eq]
    simp only [show ∀ i, ‖J (Γ.state i)‖=1 from Γ.orthonormal.norm_eq_one,
      show ∀ i, ‖J (Δ.state i)‖=1 from Δ.orthonormal.norm_eq_one,one_pow,mul_one,Γ.weight_tsum,Δ.weight_tsum]
    ring
  obtain ⟨Θ,hΘ⟩ := exists_ensemble_of_square_summable u (H (ContinuousLinearMap.id ℂ (H1AsTorus (n+1) q))).summable hm
  exact ⟨Θ,fun Y _ _ L => ((hΘ Y L).tsum_eq).trans (H L).tsum_eq⟩

private theorem ensembleDensity_integrable (Γ : PeriodicEnsemble n q) :
    Integrable (ensembleDensity Γ) lebesgueTorus3 := by
  by_contra h
  have h' := ensembleDensity_integral Γ
  rw [integral_undef h] at h'
  exact (by positivity : 0<((n+1:ℕ):ℝ)).ne h'

private theorem ensemble_set_mass_operator (n q : ℕ) (A : Set Torus3) (hA : MeasurableSet A) :
    ∃ L : H1AsTorus (n+1) q →L[ℂ] L2Torus3N (n+1) q, ∀ Γ : PeriodicEnsemble n q,
      (∫ x in A, ensembleDensity Γ x ∂lebesgueTorus3) = ((n+1:ℕ):ℝ)*(∑' a, Γ.weight a*‖L (Γ.state a)‖^2) := by
  classical
  let χ := A.indicator (fun _ => (1:ℝ))
  let J := H1AsTorus.toL2 (N:=n+1) (q:=q)
  have hχ : Measurable χ := measurable_const.indicator hA
  have h0 (x) : 0≤χ x := by by_cases hx : x∈A <;> simp [χ,hx]
  have h1 (x) : χ x≤1 := by by_cases hx : x∈A <;> simp [χ,hx]
  have hb (u : H1AsTorus (n+1) q) : Integrable (fun X => χ (X 0)*‖J u X‖^2) (lebesgueTorus3N (n+1)) ∧
      (∫ X, χ (X 0)*‖J u X‖^2 ∂lebesgueTorus3N (n+1)) ≤ ‖J‖^2*‖u‖^2 := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (J u))).mp (Lp.memLp _)
    have hd (X : Torus3N (n+1)) : ‖χ (X 0)*‖J u X‖^2‖ ≤ ‖J u X‖^2 := by
      rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (h1 _)
    have hf := hi.mono' ((hχ.comp (measurable_pi_apply 0)).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) (.of_forall hd)
    refine ⟨hf,(integral_mono hf hi (fun X => (le_abs_self _).trans (hd X))).trans ?_⟩
    have he := L2.inner_def (𝕜:=ℂ) (J u) (J u)
    simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,integral_ofReal] at he
    exact (Complex.ofReal_injective he.symm).le.trans ((pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm u) 2).trans_eq (mul_pow ..))
  obtain ⟨L,hL⟩ := quadratic_multiplier (fun X : Torus3N (n+1) => χ (X 0)) (hχ.comp (measurable_pi_apply 0)) (fun X => h0 _) (sq_nonneg ‖J‖) hb
  have hunit (u : H1AsTorus (n+1) q) : (∫ x in A, periodicDensity (H1AsTorus.toL2As (N:=n+1) (q:=q) u) x ∂lebesgueTorus3) =
      ((n+1:ℕ):ℝ)*‖L u‖^2 := by
    let z := H1AsTorus.toL2As (N:=n+1) (q:=q) u
    rw [hL]
    have h := (marginal_pairing z χ (hb u).1).2
    change (∫ x in A, ((n+1:ℕ):ℝ)*marginalAtZero z x ∂lebesgueTorus3) = _
    rw [integral_const_mul]
    congr 1
    apply Eq.trans _ h
    rw [← integral_indicator hA]
    apply integral_congr_ae
    exact .of_forall fun x => by by_cases hx : x∈A <;> simp [χ,hx]
  refine ⟨L,fun Γ => ?_⟩
  let P := fun a => periodicDensity (H1AsTorus.toL2As (N:=n+1) (q:=q) (Γ.state a))
  let F := fun a x => Γ.weight a*P a x
  have hF (a) : Integrable (F a) (lebesgueTorus3.restrict A) := ((periodicDensity_H1_memLp (Γ.state a)).integrable (by norm_num)).integrableOn.const_mul _
  have hn (a x) : 0≤F a x := mul_nonneg (Γ.weight_nonneg a) (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  have hi (a) : (∫ x in A, F a x ∂lebesgueTorus3) = ((n+1:ℕ):ℝ)*(Γ.weight a*‖L (Γ.state a)‖^2) := by
    rw [show F a = fun x => Γ.weight a*P a x from rfl,integral_const_mul,show (∫ x in A, P a x ∂lebesgueTorus3) = _ from hunit (Γ.state a)]; ring
  have hs : Summable (fun a => ∫ x in A, ‖F a x‖ ∂lebesgueTorus3) := by
    simpa only [Real.norm_of_nonneg (hn _ _),hi] using (ensemble_quadratic_summable Γ L).mul_left ((n+1:ℕ):ℝ)
  change (∫ x in A, ∑' a, F a x ∂lebesgueTorus3) = _
  rw [← integral_tsum_of_summable_integral_norm hF hs]; simp only [hi,tsum_mul_left]

private theorem positive_part_integral_bound {α : Type} [MeasurableSpace α] {μ : Measure α} (W f : α → ℝ)
    (hW : Measurable W) (hf : Integrable f μ) (hf0 : ∀ x, 0≤f x)
    (hWf : Integrable (fun x => W x^2*f x) μ) :
    Integrable (fun x => max 0 (W x)*f x) μ ∧
      ∫ x, max 0 (W x)*f x ∂μ ≤ (∫ x, f x ∂μ)+(∫ x, W x^2*f x ∂μ) := by
  have hg : Measurable (fun x => max (0:ℝ) (W x)) := measurable_const.max hW
  have h (x) : ‖max 0 (W x)*f x‖ ≤ f x+W x^2*f x := by
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_left ..) (hf0 _))]
    have hb : max 0 (W x) ≤ 1+W x^2 := max_le (by linarith only [sq_nonneg (W x)]) (by nlinarith only [sq_nonneg (W x-1/2)])
    exact (mul_le_mul_of_nonneg_right hb (hf0 _)).trans_eq (by ring)
  have hi := (hf.add hWf).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) (.of_forall h)
  exact ⟨hi, (integral_mono hi (hf.add hWf) (fun x => (le_abs_self _).trans (h x))).trans_eq (integral_add hf hWf)⟩

private theorem integral_shifted_decomposition {α : Type} [MeasurableSpace α] {μ : Measure α}
    (g f w : α → ℝ) (m : ℝ) (hf : Integrable f μ) (hg : Integrable (fun x => g x*f x) μ)
    (he : ∀ᵐ x ∂μ, w x = g x+m) :
    (∫ x, w x*f x ∂μ) = (∫ x, g x*f x ∂μ) + m*(∫ x, f x ∂μ) := by
  calc _ = ∫ x, g x*f x + m*f x ∂μ := integral_congr_ae (he.mono fun x hx => by rw [hx,add_mul])
       _ = _ := by rw [integral_add hg (hf.const_mul m), integral_const_mul]

set_option maxHeartbeats 3600000 in
private theorem interaction_observable (n q : ℕ) (w : AdmissiblePairInteraction) (j k : Fin (n+1)) (hjk : k≠j) :
    ∃ L : H1AsTorus (n+1) q →L[ℂ] L2Torus3N (n+1) q, ∀ u : H1AsTorus (n+1) q,
      let ψ := H1AsTorus.toL2 (N:=n+1) (q:=q) u
      (∫ X, w.pot (X j-X k)*‖ψ X‖^2 ∂lebesgueTorus3N (n+1)) = ‖L u‖^2 + w.lowerBound*‖ψ‖^2 := by
  obtain ⟨a,_,hH⟩ := gibbs_shifted_hardy_estimates w
  have hW : MemLp w.shifted 2 lebesgueTorus3 :=
    (w.pot_memLp (r:=2) (by norm_num) (by norm_num)).sub (memLp_const _)
  have hI : Integrable (fun x => w.shifted x^2) lebesgueTorus3 := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  let J := H1AsTorus.toL2 (N:=n+1) (q:=q)
  let D := fun i => H1AsTorus.d1 (N:=n+1) (q:=q) j i
  let m := w.lowerBound
  let W := fun X : Torus3N (n+1) => w.shifted (X j-X k)
  let g := fun X => max 0 (W X)
  let C := ‖J‖^2 + a^2*(‖J‖^2 + ∑ i, ‖D i‖^2)
  have hm : Measurable g := measurable_const.max ((w.measurable.sub measurable_const).comp ((measurable_pi_apply j).sub (measurable_pi_apply k)))
  have hpos (X) : 0≤g X := le_max_left .. 
  have he (u) : ∫ X, ‖J u X‖^2 ∂lebesgueTorus3N (n+1) = ‖J u‖^2 := by
    have H := L2.inner_def (𝕜:=ℂ) (J u) (J u)
    simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,integral_ofReal] at H
    exact Complex.ofReal_injective H.symm
  have hi (u : H1AsTorus (n+1) q) : Integrable (fun X => ‖J u X‖^2) (lebesgueTorus3N (n+1)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (J u))).mp (Lp.memLp (J u))
  have hb (u : H1AsTorus (n+1) q) : Integrable (fun X => g X*‖J u X‖^2) (lebesgueTorus3N (n+1)) ∧
      (∫ X, g X*‖J u X‖^2 ∂lebesgueTorus3N (n+1)) ≤ C*‖u‖^2 := by
    have H := manybody_pair_hardy (n:=n) (q:=q) u (w:=w.shifted) (w.measurable.sub measurable_const) hI hH j k hjk
    have hWm : Measurable W := (w.measurable.sub measurable_const).comp ((measurable_pi_apply j).sub (measurable_pi_apply k))
    have HH := positive_part_integral_bound W (fun X => ‖J u X‖^2) hWm (hi u) (fun _ => sq_nonneg _) H.1
    refine ⟨HH.1, HH.2.trans ?_⟩
    have hbase : (∫ X, ‖J u X‖^2 ∂lebesgueTorus3N (n+1)) + (∫ X, W X^2 * ‖J u X‖^2 ∂lebesgueTorus3N (n+1)) ≤
        ‖J u‖^2 + a^2*(‖J u‖^2+∑ i, ‖D i u‖^2) := add_le_add (he u).le H.2
    apply hbase.trans
    have hj := (pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm u) 2).trans_eq (mul_pow ..)
    have hd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (pow_le_pow_left₀ (norm_nonneg _) ((D i).le_opNorm u) 2).trans_eq (mul_pow ..))
    rw [← Finset.sum_mul] at hd
    refine (add_le_add hj (mul_le_mul_of_nonneg_left (add_le_add hj hd) (sq_nonneg _))).trans_eq ?_
    dsimp only [C]; ring
  obtain ⟨L,hL⟩ := quadratic_multiplier (N:=n+1) (q:=q) g hm hpos (show 0≤C by dsimp [C]; positivity) hb
  refine ⟨L,fun u => ?_⟩
  change (∫ X, w.pot (X j-X k)*‖J u X‖^2 ∂lebesgueTorus3N (n+1)) = ‖L u‖^2+m*‖J u‖^2
  have hg : ∀ᵐ X ∂lebesgueTorus3N (n+1), w.pot (X j-X k) = g X+m := by
    filter_upwards [potential_ae_lower_pair w j k hjk] with X hX
    have heq : g X = w.pot (X j-X k)-m := max_eq_right (sub_nonneg.mpr hX)
    rw [heq,sub_add_cancel]
  exact (integral_shifted_decomposition g (fun X => ‖J u X‖^2) (fun X => w.pot (X j-X k)) m (hi u) (hb u).1 hg).trans
    (congrArg₂ (·+·) (hL u).symm (congrArg (m*·) (he u)))

private theorem finite_pair_trace {ι : Type} (N : ℕ) (w : ι → ℝ) (m : ℝ) (P U : ι → Fin N → Fin N → ℝ)
    (hw : HasSum w 1) (h : ∀ a j k, j<k → P a j k=U a j k+m) (hs : ∀ j k, Summable (fun a => w a*U a j k)) :
    (∑' a, w a*(∑ j, ∑ k ∈ Finset.Ioi j, P a j k)) =
       (∑ j, ∑ k ∈ Finset.Ioi j, ∑' a, w a*U a j k)+(N.choose 2:ℝ)*m := by
  let C := (N.choose 2:ℝ)*m
  have htr := hasSum_sum (s:=Finset.univ) (fun j _ => hasSum_sum (s:=Finset.Ioi j) (fun k _ => (hs j k).hasSum))
  have hc : HasSum (fun a => w a*C) C := by simpa only [one_mul] using hw.mul_right C
  apply HasSum.tsum_eq
  refine (htr.add hc).congr_fun ?_
  intro a
  have hstate : (∑ j, ∑ k ∈ Finset.Ioi j, P a j k) = (∑ j, ∑ k ∈ Finset.Ioi j, U a j k)+C := by
    rw [show C=∑ j : Fin N, ∑ _k ∈ Finset.Ioi j, m from (sum_pair_const ..).symm,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => h a j k (Finset.mem_Ioi.mp hk)
  change w a*(∑ j, ∑ k ∈ Finset.Ioi j, P a j k) = (∑ j, ∑ k ∈ Finset.Ioi j, w a*U a j k)+w a*C
  rw [hstate,mul_add]; simp only [Finset.mul_sum]

private theorem ensemble_interaction_observables (n q : ℕ) (w : AdmissiblePairInteraction) :
    ∃ L : Fin (n+1) → Fin (n+1) → H1AsTorus (n+1) q →L[ℂ] L2Torus3N (n+1) q,
      ∀ Γ : PeriodicEnsemble n q, ensembleInteraction w.pot Γ =
        (∑ j, ∑ k ∈ Finset.Ioi j, ∑' a, Γ.weight a * ‖L j k (Γ.state a)‖^2) + ((n+1).choose 2:ℝ)*w.lowerBound := by
  classical
  have hex (j k : Fin (n+1)) : ∃ L : H1AsTorus (n+1) q →L[ℂ] L2Torus3N (n+1) q,
      k ≠ j → ∀ u : H1AsTorus (n+1) q,
        (∫ X, w.pot (X j-X k)*‖H1AsTorus.toL2 (N:=n+1) (q:=q) u X‖^2 ∂lebesgueTorus3N (n+1)) =
          ‖L u‖^2 + w.lowerBound*‖H1AsTorus.toL2 (N:=n+1) (q:=q) u‖^2 := by
    by_cases h : k≠j
    · obtain ⟨L,hL⟩ := interaction_observable n q w j k h
      exact ⟨L,fun _ u => hL u⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose L hL using hex
  refine ⟨L,fun Γ => ?_⟩
  have hpot (a : Γ.index) (j k : Fin (n+1)) (h : k≠j) : (∫ X, w.pot (X j-X k)*‖H1AsTorus.toL2 (N:=n+1) (q:=q) (Γ.state a) X‖^2 ∂lebesgueTorus3N (n+1)) =
      ‖L j k (Γ.state a)‖^2+w.lowerBound := by
    have hs : ‖H1AsTorus.toL2 (N:=n+1) (q:=q) (Γ.state a)‖ = 1 := Γ.orthonormal.norm_eq_one a
    exact (hL j k h (Γ.state a)).trans (congrArg (‖L j k (Γ.state a)‖^2+·) (by rw [hs,one_pow,mul_one]))
  have hw : HasSum Γ.weight 1 := Γ.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  exact finite_pair_trace (n+1) Γ.weight w.lowerBound
    (fun a j k => ∫ X, w.pot (X j-X k)*‖H1AsTorus.toL2 (N:=n+1) (q:=q) (Γ.state a) X‖^2 ∂lebesgueTorus3N (n+1))
    (fun a j k => ‖L j k (Γ.state a)‖^2) hw (fun a j k hk => hpot a j k hk.ne')
    (fun j k => ensemble_quadratic_summable Γ (L j k))

private theorem ensembleKinetic_as_trace (Γ : PeriodicEnsemble n q) :
    ensembleKinetic Γ = (1/2:ℝ)*(∑ j : Fin (n+1), ∑ i : Fin 3, ∑' a, Γ.weight a*‖H1AsTorus.d1 (q:=q) j i (Γ.state a)‖^2) := by
  let D := fun (j : Fin (n+1)) (i : Fin 3) => H1AsTorus.d1 (q:=q) j i
  have H := hasSum_sum (s:=Finset.univ) (fun j _ => hasSum_sum (s:=Finset.univ)
    (fun i _ => (ensemble_quadratic_summable Γ (D j i)).hasSum))
  apply HasSum.tsum_eq
  apply (H.mul_left (1/2:ℝ)).congr_fun
  intro a
  change Γ.weight a*((1/2:ℝ)*∑ j : Fin (n+1), ∑ i : Fin 3, ‖D j i (Γ.state a)‖^2) = (1/2:ℝ)*_
  rw [← mul_assoc, mul_comm (Γ.weight a) (1/2:ℝ),mul_assoc]
  simp only [Finset.mul_sum]

private theorem mix_density_energy (Γ Δ : PeriodicEnsemble n q) {t : ℝ} (ht : 0≤t) (ht' : t≤1)
    (w : AdmissiblePairInteraction) (lam : ℝ) :
    ∃ Θ : PeriodicEnsemble n q,
      ensembleDensity Θ =ᵐ[lebesgueTorus3] (fun x => t*ensembleDensity Γ x+(1-t)*ensembleDensity Δ x) ∧
        ensembleKinetic Θ+lam*ensembleInteraction w.pot Θ =
          t*(ensembleKinetic Γ+lam*ensembleInteraction w.pot Γ)+(1-t)*(ensembleKinetic Δ+lam*ensembleInteraction w.pot Δ) := by
  obtain ⟨Θ,H⟩ := mix_ensemble_traces Γ Δ ht ht'
  refine ⟨Θ,?_,?_⟩
  · apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (ensembleDensity_integrable Θ)
      (((ensembleDensity_integrable Γ).const_mul t).add ((ensembleDensity_integrable Δ).const_mul (1-t)))
    intro A hA _
    obtain ⟨L,hA'⟩ := ensemble_set_mass_operator n q A hA
    change (∫ x in A, ensembleDensity Θ x ∂lebesgueTorus3) = ∫ x in A, t*ensembleDensity Γ x + (1-t)*ensembleDensity Δ x ∂lebesgueTorus3
    rw [integral_add (μ:=lebesgueTorus3.restrict A) (((ensembleDensity_integrable Γ).integrableOn.const_mul t)) (((ensembleDensity_integrable Δ).integrableOn.const_mul (1-t))),
      integral_const_mul,integral_const_mul,hA' Θ,hA' Γ,hA' Δ,H _ L]
    ring
  · obtain ⟨W,hW⟩ := ensemble_interaction_observables n q w
    let T := fun (Γ : PeriodicEnsemble n q) {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y) =>
      ∑' a, Γ.weight a*‖L (Γ.state a)‖^2
    have he {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y) :
        T Θ L = t*T Γ L + (1-t)*T Δ L := H Y L
    let D := fun (j : Fin (n+1)) (i : Fin 3) => H1AsTorus.d1 (q:=q) j i
    have hk (Γ : PeriodicEnsemble n q) : ensembleKinetic Γ = (1/2:ℝ)*(∑ j, ∑ i, T Γ (D j i)) := ensembleKinetic_as_trace Γ
    have hw (Γ : PeriodicEnsemble n q) : ensembleInteraction w.pot Γ = (∑ j, ∑ k ∈ Finset.Ioi j, T Γ (W j k)) +
        ((n+1).choose 2:ℝ)*w.lowerBound := hW Γ
    rw [hk Θ,hk Γ,hk Δ,hw Θ,hw Γ,hw Δ]
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

theorem liebFunctional_convex (n q : ℕ) (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0≤lam)
    (σ₁ σ₂ : Lp ℝ 2 lebesgueTorus3) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    liebFunctional n q w.pot lam (t • σ₁ + (1-t) • σ₂) ≤
      (t:EReal)*liebFunctional n q w.pot lam σ₁ + ((1-t:ℝ):EReal)*liebFunctional n q w.pot lam σ₂ := by
  rcases ht.eq_or_lt with h | h
  · subst t; simp
  rcases ht'.eq_or_lt with h' | h'
  · subst t; simp
  let F := liebFunctional n q w.pot lam
  have hnot (σ) : F σ ≠ ⊥ := by
    obtain ⟨b,hb⟩ := liebFunctional_bddBelow n q w hlam
    exact ((EReal.bot_lt_coe b).trans_le (hb σ)).ne'
  have hmul (σ) (a : ℝ) (ha : 0<a) : (a:EReal)*F σ ≠ ⊥ := by
    by_cases hσ : F σ=⊤
    · rw [hσ,EReal.coe_mul_top_of_pos ha]; exact top_ne_bot
    · rw [← EReal.coe_toReal hσ (hnot σ), ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  change F _ ≤ (t:EReal)*F σ₁ + ((1-t:ℝ):EReal)*F σ₂
  by_cases hh : F σ₁=⊤
  · rw [hh,EReal.coe_mul_top_of_pos h,EReal.top_add_of_ne_bot (hmul _ _ (sub_pos.mpr h'))]; exact le_top
  by_cases hh' : F σ₂=⊤
  · rw [hh',EReal.coe_mul_top_of_pos (sub_pos.mpr h'),EReal.add_top_of_ne_bot (hmul _ _ h)]; exact le_top
  let a := (F σ₁).toReal
  let b := (F σ₂).toReal
  have ha : (a:EReal)=F σ₁ := EReal.coe_toReal hh (hnot _)
  have hb : (b:EReal)=F σ₂ := EReal.coe_toReal hh' (hnot _)
  rw [← ha,← hb,← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add]
  by_contra! hc
  obtain ⟨d,hd,hbad⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  let ε := (d-(t*a+(1-t)*b))/2
  have hε : 0<ε := half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hd))
  have approx (σ : Lp ℝ 2 lebesgueTorus3) (A : ℝ) (hA : F σ < (A:EReal)) :
      ∃ Γ : PeriodicEnsemble n q, ensembleDensity Γ =ᵐ[lebesgueTorus3] σ ∧ ensembleKinetic Γ+lam*ensembleInteraction w.pot Γ < A := by
    obtain ⟨_,⟨Γ,hΓ,rfl⟩,hE⟩ := sInf_lt_iff.mp hA
    exact ⟨Γ,hΓ,EReal.coe_lt_coe_iff.mp (by simpa only [NNReal.coe_zero,zero_mul,sub_zero] using hE)⟩
  obtain ⟨Γ,hΓ,hG⟩ := approx σ₁ (a+ε) (ha ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right a hε))
  obtain ⟨Δ,hΔ,hD⟩ := approx σ₂ (b+ε) (hb ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right b hε))
  obtain ⟨Θ,hΘ,hE⟩ := mix_density_energy Γ Δ ht ht' w lam
  have he : ensembleDensity Θ =ᵐ[lebesgueTorus3] ⇑(t • σ₁ + (1-t) • σ₂) := by
    filter_upwards [hΘ,hΓ,hΔ,Lp.coeFn_add (t • σ₁) ((1-t) • σ₂),Lp.coeFn_smul t σ₁,Lp.coeFn_smul (1-t) σ₂] with x hx h₁ h₂ hh h' h''
    simp only [hx,h₁,h₂,hh,Pi.add_apply,h',h'',Pi.smul_apply,smul_eq_mul]
  have htrial := gibbsFreeEnergy_le_trial w.pot lam 0 Θ he
  simp only [NNReal.coe_zero,zero_mul,sub_zero,hE] at htrial
  apply (not_lt_of_ge ((htrial.trans (EReal.coe_le_coe_iff.mpr ?_))): ¬ (d:EReal)<F _) hbad
  have h1 := mul_le_mul_of_nonneg_left hG.le ht
  have h2 := mul_le_mul_of_nonneg_left hD.le (sub_nonneg.mpr ht')
  dsimp only [ε] at h1 h2
  nlinarith only [h1,h2,EReal.coe_lt_coe_iff.mp hd]

private def freeHeatTraceAtOne (n q : ℕ) : ℝ :=
  ∑' k : TorusMode (n+1), Real.exp (-1*torusFreqSq k/2)*freeModeMultiplicity (n+1) q k

private def ensembleShellSize (n q k : ℕ) : ℕ := ⌈freeHeatTraceAtOne n q / Real.exp (-(k:ℝ))⌉₊

/-- The free heat trace bounds the number of orthogonal states in each kinetic-energy interval. -/
private theorem exists_energy_shell_label (Γ : PeriodicEnsemble n q) :
    ∃ e : Γ.index → ℕ × ℕ, Function.Injective e ∧
      (∀ a, (e a).1=⌈H1AsTorus.kineticEnergy (Γ.state a)⌉₊) ∧
      ∀ a, (e a).2 < ensembleShellSize n q (e a).1 := by
  classical
  let E := fun a => H1AsTorus.kineticEnergy (Γ.state a)
  let k := fun a => ⌈E a⌉₊
  let f := fun a => Real.exp (-(E a))
  have h := gibbs_freeHeat_sum (t:=1) (by norm_num) Γ
  have hs : Summable f := by simpa only [neg_one_mul] using h.1
  have hb : ∑' a, f a ≤ freeHeatTraceAtOne n q := by simpa only [neg_one_mul, freeHeatTraceAtOne,f,E] using h.2
  let S := fun m : ℕ => {a : Γ.index | k a=m}
  have hle (m : ℕ) (a : S m) : Real.exp (-(m:ℝ)) ≤ f a.val := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg ((Nat.ceil_le.mp (show ⌈E a.val⌉₊ ≤ m from a.property.le)))
  have hfin (m : ℕ) : (S m).Finite := by
    have hh := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-(m:ℝ))))
    have h' : {a | ¬ f a < Real.exp (-(m:ℝ))}.Finite := Filter.mem_cofinite.mp hh
    exact h'.subset (fun a ha => not_lt.mpr (hle m ⟨a,ha⟩))
  let (m : ℕ) : Fintype (S m) := (hfin m).fintype
  have hcard (m) : Fintype.card (S m) ≤ ensembleShellSize n q m := by
    have hsub := hs.comp_injective (Subtype.val_injective (p:=fun a => k a=m))
    have hts : ∑' a : S m, f a.val ≤ ∑' a, f a := Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) hsub hs
    have hsmall := Finset.sum_le_sum (s:=Finset.univ) (fun a (_ : a∈Finset.univ) => hle m a)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsmall
    rw [tsum_fintype] at hts
    have hd := (le_div_iff₀ (Real.exp_pos (-(m:ℝ)))).mpr (hsmall.trans (hts.trans hb))
    change Fintype.card (S m) ≤ ⌈freeHeatTraceAtOne n q / Real.exp (-(m:ℝ))⌉₊
    exact Nat.cast_le.mp (hd.trans (Nat.le_ceil _))
  let rank := fun a : Γ.index => (Fintype.equivFin (S (k a)) ⟨a,rfl⟩).val
  refine ⟨fun a => (k a,rank a),?_,fun _ => rfl,fun a => (Fintype.equivFin (S (k a)) ⟨a,rfl⟩).isLt.trans_le (hcard _)⟩
  intro a b he
  have hk := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  change k a = k b at hk
  change rank a = rank b at hr
  let y : S (k a) := ⟨b,hk.symm⟩
  have hcast (m l : ℕ) (e : m=l) (z : S m) : (Fintype.equivFin (S m) z).val =
      (Fintype.equivFin (S l) (e ▸ z)).val := by subst l; rfl
  have hval (m l : ℕ) (e : m=l) (z : S m) : ((e ▸ z : S l) : Γ.index) = z.val := by subst l; rfl
  have hy : rank b = (Fintype.equivFin (S (k a)) y).val := (hcast _ _ hk.symm ⟨b,rfl⟩).trans
    (congrArg (fun z : S (k a) => (Fintype.equivFin _ z).val) (Subtype.ext (hval _ _ hk.symm ⟨b,rfl⟩)))
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext (hr.trans hy)))

private theorem finite_mass_lower {ι κ : Type} [DecidableEq κ] (w E : ι → ℝ) (p : κ → ℝ) (e : ι → κ)
    (he : Function.Injective e) (hw : ∀ i, 0≤w i) (hE : ∀ i, 0≤E i) (hp : ∀ i, p (e i)=w i)
    (hzero : ∀ a ∉ Set.range e, p a=0) (hs : HasSum p 1) {K R : ℝ} (hR : 0<R)
    (hK : HasSum (fun i => w i*E i) K) (S : Finset κ) (hS : ∀ i, E i≤R → e i∈S) :
    1-K/R ≤ ∑ a ∈ S, p a := by
  let G := Function.extend e (fun i => w i*E i) 0
  have hG : HasSum G K := (hasSum_extend_zero he).mpr hK
  let A := fun a => if a∈S then p a else 0
  have ha0 (a) (ha : a∉S) : A a=0 := ite_eq_right ha
  have hsum : (∑ a ∈ S,A a) = ∑ a ∈ S,p a := Finset.sum_congr rfl (fun a ha => ite_eq_left ha)
  have hA : HasSum A (∑ a ∈ S,p a) := hsum ▸ hasSum_sum_of_ne_finset_zero ha0
  have hle (a) : p a ≤ A a+G a*R⁻¹ := by
    by_cases ha : a∈Set.range e
    · obtain ⟨i,rfl⟩ := ha
      have hg : G (e i)=w i*E i := he.extend_apply _ _ _
      by_cases h : e i∈S
      · rw [show A (e i) = p (e i) from ite_eq_left h,hg]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hw _) (hE _)) (inv_nonneg.mpr hR.le))
      · rw [ha0 _ h,hg,hp,zero_add,← div_eq_mul_inv]
        exact (le_div_iff₀ hR).mpr (mul_le_mul_of_nonneg_left (lt_of_not_ge (fun hh => h (hS i hh))).le (hw _))
    · have hg : G a=0 := Function.extend_apply' _ _ _ ha
      have ha' : A a=0 := by dsimp only [A]; simp [hzero a ha]
      rw [hzero a ha,ha',hg,zero_mul,add_zero]
  have hh := hasSum_le hle hs (hA.add (hG.mul_right R⁻¹))
  rw [div_eq_mul_inv]; linarith only [hh]

private theorem ensemble_column_presentation (Γ : PeriodicEnsemble n q) :
    ∃ f : lp (fun _ : ℕ×ℕ => H1AsTorus (n+1) q) 2,
      ‖f‖^2=1+2*ensembleKinetic Γ ∧
      (∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y),
        HasSum (fun a => ‖L (f a)‖^2) (∑' i, Γ.weight i*‖L (Γ.state i)‖^2)) ∧
      ∀ R : ℕ, 0<R →
        let S := (Finset.range (R+1)).biUnion (fun m => (Finset.range (ensembleShellSize n q m)).image (Prod.mk m))
        1-ensembleKinetic Γ/(R:ℝ) ≤ ∑ a ∈ S, ‖H1AsTorus.toL2As (N:=n+1) (q:=q) (f a)‖^2 := by
  classical
  obtain ⟨e,hein,hcut,hslot⟩ := exists_energy_shell_label Γ
  let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
  let v := fun i => (Real.sqrt (Γ.weight i):ℂ) • Γ.state i
  let u : ℕ×ℕ → H1AsTorus (n+1) q := Function.extend e v 0
  have he i : u (e i)=v i := hein.extend_apply _ _ _
  have h0 a (h : a∉Set.range e) : u a=0 := Function.extend_apply' _ _ _ h
  have hnorm i : ‖v i‖^2 = Γ.weight i * ‖Γ.state i‖^2 := sqrt_smul_norm_sq (Γ.weight_nonneg _) _
  have hJ i : ‖J (v i)‖^2 = Γ.weight i := by
    change ‖J ((Real.sqrt (Γ.weight i):ℂ) • Γ.state i)‖^2 = _
    rw [map_smul,sqrt_smul_norm_sq (Γ.weight_nonneg i),show ‖J (Γ.state i)‖=1 from Γ.orthonormal.norm_eq_one i,one_pow,mul_one]
  have liftSum (g : H1AsTorus (n+1) q → ℝ) (hg : g 0=0) {b : ℝ} (hv : HasSum (fun i => g (v i)) b) :
      HasSum (fun a => g (u a)) b := by
    apply ((hasSum_extend_zero hein).mpr hv).congr_fun
    intro a
    by_cases h : a ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h; rw [he,hein.extend_apply]
    · rw [h0 a h,Function.extend_apply' _ _ _ h,hg]; rfl
  have hu := liftSum (fun z => ‖z‖^2) (by simp) ((ensemble_hasSum_H1 Γ).congr_fun hnorm)
  let f : lp (fun _ : ℕ×ℕ => H1AsTorus (n+1) q) 2 := ⟨u,(memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr
    (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hu.summable)⟩
  have hf := lp.hasSum_norm (p:=2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hf
  refine ⟨f,hf.unique hu,?_,?_⟩
  · intro Y _ _ L
    apply liftSum (fun z => ‖L z‖^2) (by simp)
    refine (ensemble_quadratic_summable Γ L).hasSum.congr_fun fun i => ?_
    change ‖L ((Real.sqrt (Γ.weight i):ℂ) • Γ.state i)‖^2 = _
    rw [map_smul]; exact sqrt_smul_norm_sq (Γ.weight_nonneg _) _
  · intro R hR
    let S := (Finset.range (R+1)).biUnion (fun m => (Finset.range (ensembleShellSize n q m)).image (Prod.mk m))
    have hS (i) (h : H1AsTorus.kineticEnergy (Γ.state i) ≤ (R:ℝ)) : e i ∈ S := by
      have hm : (e i).1 < R+1 := by rw [hcut i]; exact Nat.lt_succ_of_le (Nat.ceil_le.mpr h)
      exact Finset.mem_biUnion.mpr ⟨(e i).1,Finset.mem_range.mpr hm,Finset.mem_image.mpr ⟨(e i).2,Finset.mem_range.mpr (hslot i),rfl⟩⟩
    have hsum : HasSum (fun a : ℕ×ℕ => ‖J (u a)‖^2) 1 := liftSum (fun v => ‖J v‖^2) (by simp)
      ((Γ.summable_weight.hasSum_iff.mpr Γ.weight_tsum).congr_fun hJ)
    exact finite_mass_lower Γ.weight (fun i => H1AsTorus.kineticEnergy (Γ.state i)) (fun a => ‖J (u a)‖^2) e hein Γ.weight_nonneg
      (fun i => (h1as_kinetic_le_norm_sq _).1) (fun i => by rw [he,hJ]) (fun a ha => by rw [h0 a ha,map_zero,norm_zero]; norm_num)
      hsum (by exact_mod_cast hR : (0:ℝ)<R) Γ.kinetic_summable.hasSum S hS

private theorem weak_ball_selection {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (f : ℕ → X) {B : ℝ} (h : ∀ k, ‖f k‖ ≤ B) :
    ∃ (g : X) (s : ℕ → ℕ), StrictMono s ∧ Filter.Tendsto (fun k => toWeakSpace ℂ X (f (s k))) Filter.atTop (nhds (toWeakSpace ℂ X g)) := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  let _ : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  have hc := TauCeti.isCompact_toWeakSpace_closedBall (𝕜:=ℂ) (E:=X)
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 B
  have hh (k) : toWeakSpace ℂ X (f k) ∈ toWeakSpace ℂ X '' Metric.closedBall 0 B :=
    ⟨_,show f k ∈ Metric.closedBall 0 B by simpa using h k,rfl⟩
  obtain ⟨_,⟨z,_,rfl⟩,s,hs,hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hc hh
  exact ⟨z,s,hs,hlim⟩

private theorem weak_norm_trace_le {X Y ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (g : ℕ → lp (fun _ : ι => X) 2) (f : lp (fun _ : ι => X) 2)
    (hg : Filter.Tendsto (fun k => toWeakSpace ℂ _ (g k)) Filter.atTop (nhds (toWeakSpace ℂ _ f)))
    (L : X →L[ℂ] Y) {V : ℕ → ℝ} {v : ℝ} (hV : Filter.Tendsto V Filter.atTop (nhds v))
    (h : ∀ k (S : Finset ι), ∑ a ∈ S, ‖L (g k a)‖^2 ≤ V k) :
    ∑' a, ‖L (f a)‖^2 ≤ v := by
  classical
  apply Real.tsum_le_of_sum_le (fun _ => sq_nonneg _)
  intro S
  have he (a : ι) : Filter.Tendsto (fun k => (⟪L (f a),L (g k a)⟫_ℂ).re) Filter.atTop (nhds (‖L (f a)‖^2)) := by
    let A := L.comp (lp.evalCLM ℂ (fun _ : ι => X) 2 a)
    let R := (innerSL ℂ (L (f a))).comp A
    have hc := WeakBilin.eval_continuous (topDualPairing ℂ (lp (fun _ : ι => X) 2)).flip R
    have hh : Filter.Tendsto (fun k => R (g k)) Filter.atTop (nhds (R f)) := (hc.tendsto _).comp hg
    have hf : (R f).re = ‖L (f a)‖^2 := by change (⟪L (f a),L (f a)⟫_ℂ).re = _; rw [inner_self_eq_norm_sq_to_K]; norm_cast
    exact hf ▸ (Complex.continuous_re.tendsto _).comp hh
  have hl := tendsto_finsetSum S (fun a _ => ((he a).const_mul 2).sub_const (‖L (f a)‖^2))
  have hb (k) : (∑ a ∈ S, (2*(⟪L (f a),L (g k a)⟫_ℂ).re - ‖L (f a)‖^2)) ≤ V k := by
    apply (Finset.sum_le_sum ?_).trans (h k S)
    intro a _
    have hz := sq_nonneg ‖L (f a)-L (g k a)‖
    rw [norm_sub_sq (𝕜:=ℂ)] at hz
    change 0 ≤ ‖L (f a)‖^2 - 2*(⟪L (f a),L (g k a)⟫_ℂ).re + ‖L (g k a)‖^2 at hz
    linarith only [hz]
  have H := le_of_tendsto_of_tendsto' hl hV hb
  simpa only [two_mul,add_sub_cancel_right] using H

/-- Compactness gives convergence of each physical column. The kinetic-energy tail bound
preserves total mass when passing to the weak limit of the square-summable columns. -/
private theorem ensemble_limit_columns (n q : ℕ) (Γ : ℕ → PeriodicEnsemble n q) {K : ℝ}
    (hK : ∀ m, ensembleKinetic (Γ m) ≤ K) :
    ∃ (Θ : PeriodicEnsemble n q) (s : ℕ → ℕ), StrictMono s ∧
      ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (L : H1AsTorus (n+1) q →L[ℂ] Y)
        (v : ℕ → ℝ) (a : ℝ) (_hv : Filter.Tendsto v Filter.atTop (nhds a)),
        (∀ k, (∑' i, (Γ (s k)).weight i*‖L ((Γ (s k)).state i)‖^2) ≤ v k) →
        (∑' i, Θ.weight i * ‖L (Θ.state i)‖^2) ≤ a := by
  classical
  choose U hU hT hS using fun m => ensemble_column_presentation (Γ m)
  let X := H1AsTorus (n+1) q
  let Z := lp (fun _ : ℕ×ℕ => X) 2
  have hB (k) : ‖U k‖ ≤ Real.sqrt (1+2*K) := by
    apply Real.le_sqrt_of_sq_le
    rw [hU]; linarith only [hK k]
  obtain ⟨f,s,hs,hweak⟩ := weak_ball_selection U hB
  let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
  have hJs (k) : HasSum (fun i => ‖J (U (s k) i)‖^2) 1 := by
    have h := hT (s k) _ J
    simpa only [show ∀ i, ‖J ((Γ (s k)).state i)‖=1 from (Γ (s k)).orthonormal.norm_eq_one,one_pow,mul_one,(Γ (s k)).weight_tsum] using h
  have hcoord (i : ℕ×ℕ) : Filter.Tendsto (fun k => J (U (s k) i)) Filter.atTop (nhds (J (f i))) := by
    let T := lp.evalCLM ℂ (fun _ : ℕ×ℕ => X) 2 i
    have h := (isCompactOperator_H1As_to_L2As (n+1) q).comp_clm T
    exact (ContinuousLinearMap.isDunfordPettis_def.mp (IsCompactOperator.isDunfordPettis (T:=J.comp T) h)) hweak
  have hsf : Summable (fun i => ‖f i‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.hasSum_norm (p:=2) (by norm_num) f).summable
  have hJf : Summable (fun i => ‖J (f i)‖^2) := (hsf.mul_left (‖J‖^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => (pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm _) 2).trans_eq (mul_pow ..))
  have hup : (∑' i, ‖J (f i)‖^2) ≤ 1 := weak_norm_trace_le (fun k => U (s k)) f hweak J tendsto_const_nhds
    (fun k S => ((hJs k).summable.sum_le_tsum S (fun i _ => sq_nonneg _)).trans_eq (hJs k).tsum_eq)
  have hlow (R : ℕ) (hR : 0<R) : 1-K/(R:ℝ) ≤ ∑' i, ‖J (f i)‖^2 := by
    let T := (Finset.range (R+1)).biUnion (fun m => (Finset.range (ensembleShellSize n q m)).image (Prod.mk m))
    have h (k) : 1-K/(R:ℝ) ≤ ∑ i ∈ T, ‖J (U (s k) i)‖^2 :=
      (sub_le_sub_left (div_le_div_of_nonneg_right (hK (s k)) (Nat.cast_nonneg _)) 1).trans (hS (s k) R hR)
    have hlim := tendsto_finsetSum T (fun i _ => (hcoord i).norm.pow 2)
    exact (ge_of_tendsto' hlim h).trans (hJf.sum_le_tsum T (fun _ _ => sq_nonneg _))
  have hmass : ∑' i, ‖J (f i)‖^2 = 1 := by
    apply le_antisymm hup
    have hlim : Filter.Tendsto (fun k : ℕ => 1 - K/(k:ℝ)) Filter.atTop (nhds (1:ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Filter.Tendsto (fun k : ℕ => K/(k:ℝ)) Filter.atTop (nhds 0))
    exact le_of_tendsto hlim ((Filter.eventually_gt_atTop 0).mono fun i hi => hlow i hi)
  obtain ⟨Θ,hΘ⟩ := exists_ensemble_of_square_summable (fun i => f i) hsf hmass
  refine ⟨Θ,s,hs,fun Y _ _ L v a hva hv => ?_⟩
  rw [(hΘ Y L).tsum_eq]
  apply weak_norm_trace_le (fun k => U (s k)) f hweak L hva
  intro k S
  have H := hT (s k) Y L
  exact (H.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans (H.tsum_eq.le.trans (hv k))

private theorem combine_quadratic_forms {X Z ι κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [Fintype ι] [Fintype κ]
    (D : ι → X →L[ℂ] Z) (W : κ → X →L[ℂ] Z) {c d : ℝ} (hc : 0≤c) (hd : 0≤d) :
    ∃ L : X →L[ℂ] PiLp 2 (fun _ : ι ⊕ κ => Z), ∀ (α : Type) (p : α → ℝ) (u : α → X)
      (_h : ∀ A : X →L[ℂ] Z, Summable (fun a => p a*‖A (u a)‖^2)),
      (∑' a, p a*‖L (u a)‖^2) =
        c*(∑ i, ∑' a, p a*‖D i (u a)‖^2) + d*(∑ j, ∑' a, p a*‖W j (u a)‖^2) := by
  classical
  let A : ι ⊕ κ → X →L[ℂ] Z := Sum.elim (fun i => (Real.sqrt c:ℂ) • D i) (fun j => (Real.sqrt d:ℂ) • W j)
  let L : X →L[ℂ] PiLp 2 (fun _ : ι ⊕ κ => Z) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ⊕ κ => Z)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi A)
  refine ⟨L,fun α p u h => ?_⟩
  have he (a) : ‖L (u a)‖^2 = ∑ i, ‖A i (u a)‖^2 := PiLp.norm_sq_eq_of_L2 _ _
  have H : (∑' a, p a*‖L (u a)‖^2) = ∑ i, ∑' a, p a*‖A i (u a)‖^2 := by
    apply HasSum.tsum_eq
    apply (hasSum_sum (s:=Finset.univ) (fun i _ => (h (A i)).hasSum)).congr_fun
    intro a; rw [he,Finset.mul_sum]
  have hz (R : X →L[ℂ] Z) (b : ℝ) (hb : 0≤b) : (∑' a, p a * ‖(Real.sqrt b:ℂ) • R (u a)‖^2) =
      b*∑' a, p a*‖R (u a)‖^2 := by
    rw [← tsum_mul_left]; apply tsum_congr; intro a; rw [sqrt_smul_norm_sq hb]; ring
  rw [H,Fintype.sum_sum_type]
  change (∑ i, ∑' a, p a * ‖(Real.sqrt c:ℂ) • D i (u a)‖^2)+(∑ j, ∑' a, p a * ‖(Real.sqrt d:ℂ) • W j (u a)‖^2) = _
  simp only [hz _ c hc, hz _ d hd, Finset.mul_sum]
private theorem ensemble_intrinsic_operator (n q : ℕ) (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0≤lam) :
    ∃ (ι : Type) (hι : Fintype ι), letI := hι
      ∃ (L : H1AsTorus (n+1) q →L[ℂ] PiLp 2 (fun _ : ι => L2Torus3N (n+1) q)) (b : ℝ),
      ∀ Γ : PeriodicEnsemble n q, ensembleKinetic Γ+lam*ensembleInteraction w.pot Γ =
        b + ∑' a, Γ.weight a*‖L (Γ.state a)‖^2 := by
  classical
  obtain ⟨W,hW⟩ := ensemble_interaction_observables n q w
  let I := Fin (n+1) × Fin 3
  let P := (j : Fin (n+1)) × {k // k ∈ Finset.Ioi j}
  let D : I → H1AsTorus (n+1) q →L[ℂ] L2Torus3N (n+1) q := fun ji => H1AsTorus.d1 (N:=n+1) (q:=q) ji.1 ji.2
  let A : P → H1AsTorus (n+1) q →L[ℂ] L2Torus3N (n+1) q := fun jk => W jk.1 jk.2.val
  obtain ⟨L,hL⟩ := combine_quadratic_forms D A (by norm_num : 0≤(1/2:ℝ)) hlam
  refine ⟨I ⊕ P,inferInstance,L,lam*(((n+1).choose 2:ℝ)*w.lowerBound),fun Γ => ?_⟩
  rw [hL Γ.index Γ.weight Γ.state (ensemble_quadratic_summable Γ), ensembleKinetic_as_trace, hW]
  have hz (j : Fin (n+1)) : (∑ k : {k // k∈Finset.Ioi j}, ∑' a, Γ.weight a*‖W j k.val (Γ.state a)‖^2) =
      ∑ k ∈ Finset.Ioi j, ∑' a, Γ.weight a*‖W j k (Γ.state a)‖^2 :=
    Finset.sum_coe_sort (Finset.Ioi j) (fun k => ∑' a, Γ.weight a*‖W j k (Γ.state a)‖^2)
  simp only [I,P,D,A,Fintype.sum_prod_type,Fintype.sum_sigma,hz]
  ring

private theorem weak_setIntegral_tendsto {σ : ℕ → Lp ℝ 2 lebesgueTorus3} {ρ : Lp ℝ 2 lebesgueTorus3}
    (h : Filter.Tendsto (fun k => toWeakSpace ℝ _ (σ k)) Filter.atTop (nhds (toWeakSpace ℝ _ ρ))) (A : Set Torus3) (hA : MeasurableSet A) :
    Filter.Tendsto (fun k => ∫ x in A, σ k x ∂lebesgueTorus3) Filter.atTop (nhds (∫ x in A, ρ x ∂lebesgueTorus3)) := by
  let χ : Lp ℝ 2 lebesgueTorus3 := indicatorConstLp 2 hA (measure_ne_top _ _) (1:ℝ)
  let L := innerSL ℝ χ
  have hχ : ⇑χ =ᵐ[lebesgueTorus3] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have he (u : Lp ℝ 2 lebesgueTorus3) : L u = ∫ x in A, u x ∂lebesgueTorus3 := by
    change ⟪χ,u⟫_ℝ = _
    rw [L2.inner_def, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hχ] with x hx
    change u x*χ x = _
    by_cases ha : x∈A <;> simp [hx,ha]
  have hc := WeakBilin.eval_continuous (topDualPairing ℝ (Lp ℝ 2 lebesgueTorus3)).flip L
  have hh : Filter.Tendsto (fun k => L (σ k)) Filter.atTop (nhds (L ρ)) := (hc.tendsto _).comp h
  simpa only [he] using hh

theorem liebFunctional_weakly_lsc (n q : ℕ) (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0≤lam)
    (σ : ℕ → Lp ℝ 2 lebesgueTorus3) (ρ : Lp ℝ 2 lebesgueTorus3)
    (hσ : Filter.Tendsto (fun k => toWeakSpace ℝ _ (σ k)) Filter.atTop (nhds (toWeakSpace ℝ _ ρ))) :
    liebFunctional n q w.pot lam ρ ≤ Filter.liminf (fun k => liebFunctional n q w.pot lam (σ k)) Filter.atTop := by
  classical
  let F := liebFunctional n q w.pot lam
  by_contra! hbad
  obtain ⟨a,ha,hgap⟩ := EReal.lt_iff_exists_real_btwn.mp hbad
  have hfr : ∃ᶠ k in Filter.atTop, F (σ k) < (a:EReal) := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) ha
  choose p hp hpF using Filter.frequently_atTop.mp hfr
  have hpT : Filter.Tendsto p Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono hp Filter.tendsto_id
  have hΓ (k) : ∃ Γ : PeriodicEnsemble n q, ensembleDensity Γ =ᵐ[lebesgueTorus3] σ (p k) ∧
      ensembleKinetic Γ+lam*ensembleInteraction w.pot Γ ≤ a := by
    obtain ⟨_,⟨Γ,hΓ,rfl⟩,hE⟩ := sInf_lt_iff.mp (hpF k)
    exact ⟨Γ,hΓ,(EReal.coe_lt_coe_iff.mp (by simpa only [NNReal.coe_zero,zero_mul,sub_zero] using hE)).le⟩
  choose Γ hρ hE using hΓ
  let m := ∑ j : Fin (n+1), ∑ _k ∈ Finset.Ioi j, min w.lowerBound 0
  have hK (k) : ensembleKinetic (Γ k) ≤ a-lam*m := by
    have h := mul_le_mul_of_nonneg_left (ensembleInteraction_lower w (Γ k)) hlam
    change lam*m ≤ _ at h
    linarith only [h,hE k]
  obtain ⟨Θ,s,hs,H⟩ := ensemble_limit_columns n q Γ hK
  have hweak : Filter.Tendsto (fun k => toWeakSpace ℝ _ (σ (p (s k)))) Filter.atTop (nhds (toWeakSpace ℝ _ ρ)) :=
    (hσ.comp hpT).comp hs.tendsto_atTop
  have hN : (∫ x, ρ x ∂lebesgueTorus3) = (n+1:ℕ) := by
    have hlim := weak_setIntegral_tendsto hweak Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at hlim
    have hval (k) : ∫ x, σ (p (s k)) x ∂lebesgueTorus3 = (n+1:ℕ) := (integral_congr_ae (hρ _).symm).trans (ensembleDensity_integral (Γ _))
    simp only [hval] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hlow (A : Set Torus3) (hA : MeasurableSet A) : (∫ x in A, ensembleDensity Θ x ∂lebesgueTorus3) ≤ ∫ x in A, ρ x ∂lebesgueTorus3 := by
    obtain ⟨L,hL⟩ := ensemble_set_mass_operator n q A hA
    let N : ℝ := ((n+1:ℕ):ℝ)
    have hNpos : 0<N := by dsimp [N]; positivity
    let v := fun k => (∫ x in A, σ (p (s k)) x ∂lebesgueTorus3)/N
    have he (k) : (∑' i, (Γ (s k)).weight i * ‖L ((Γ (s k)).state i)‖^2) ≤ v k := by
      apply (le_div_iff₀ hNpos).mpr
      rw [mul_comm,← hL]
      exact (integral_congr_ae (ae_restrict_of_ae (hρ _))).le
    have h := H _ L v _ ((weak_setIntegral_tendsto hweak A hA).div_const N) he
    rw [hL]
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hNpos).mp h)
  have hρlim : ensembleDensity Θ =ᵐ[lebesgueTorus3] ρ := by
    have hi := (Lp.memLp ρ).integrable (by norm_num)
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (ensembleDensity_integrable Θ) hi
    intro A hA _
    have h₁ := integral_add_compl hA (ensembleDensity_integrable Θ)
    have h₂ := integral_add_compl hA hi
    rw [ensembleDensity_integral] at h₁
    rw [hN] at h₂
    exact le_antisymm (hlow A hA) (by linarith only [h₁,h₂,hlow Aᶜ hA.compl])
  obtain ⟨ι,hι,hL⟩ := ensemble_intrinsic_operator n q w hlam
  let := hι
  obtain ⟨L,b,hE'⟩ := hL
  have hb (k) : (∑' i, (Γ (s k)).weight i*‖L ((Γ (s k)).state i)‖^2) ≤ a-b := by
    have h := hE (s k)
    rw [hE'] at h; linarith
  have he := H _ L (fun _ => a-b) (a-b) tendsto_const_nhds hb
  have hΘ : ensembleKinetic Θ+lam*ensembleInteraction w.pot Θ ≤ a := by rw [hE']; linarith only [he]
  have htrial := gibbsFreeEnergy_le_trial w.pot lam 0 Θ hρlim
  simp only [NNReal.coe_zero,zero_mul,sub_zero] at htrial
  exact (not_lt_of_ge (htrial.trans (EReal.coe_le_coe_iff.mpr hΘ))) hgap

end

end FormalChemPDE.Periodic
