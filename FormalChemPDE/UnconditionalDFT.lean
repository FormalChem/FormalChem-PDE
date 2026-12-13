module

public import FormalChemPDE.UCP.DischargeUCP
public import FormalChemPDE.FeynmanKac.SingletPositivity
public import FormalChemPDE.Periodic.Theorem8B

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace FormalChemPDE

-- Unconditional Pillar A Theorem 4E(1) (stability + true quotient norm for Garrigue potentials)
theorem theorem_4E1_unconditional_garrigue
    {n qSpin : ℕ} (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
    (_hb₁ : MemLp b₁ (3/2) volume) (_hd₁ : MemLp d₁ ⊤ volume) (_hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
    (_hb₂ : MemLp b₂ (3/2) volume) (_hd₂ : MemLp d₂ ⊤ volume) (_hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
    (_hgarr : UCP.IsGarriguePotential v₁ ∨ UCP.IsGarriguePotential v₂)
    {lam E₁ E₂ : ℝ} (_hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (hg₁ : DFT.IsGroundState (Coulomb.manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
    (hg₂ : DFT.IsGroundState (Coulomb.manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂) :
    let p := DFT.X12QuotientNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let L := DFT.quotientDensityDiff Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := DFT.X12QuotientDualNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1 L
    let w : DFT.PotentialQuotient := Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂
    let M := max (DFT.decompositionBound n b₁ d₁ lam E₁) (DFT.decompositionBound n b₂ d₂ lam E₂)
    (∀ x : DFT.PotentialQuotient, p x = 0 ↔ x = 0) ∧
    p w ^ 2 ≤ M * DFT.HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧ p w ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
      ∀ x, |L x| ≤ √2 * p x * ‖Ψ₁ - Ψ₂‖ := by
  have hu := _hgarr.imp
    (fun h => UCP.hasUniqueContinuation_of_garrigue_groundState v₁ h _hlam Ψ₁ hg₁)
    (fun h => UCP.hasUniqueContinuation_of_garrigue_groundState v₂ h _hlam Ψ₂ hg₂)
  exact ⟨DFT.X12QuotientNorm_eq_zero_iff Ψ₁ Ψ₂ hg₁.1 hg₂.1 hu,
    DFT.theorem_4E1_quotient_stability v₁ v₂ _hb₁ _hd₁ _hv₁ _hb₂ _hd₂ _hv₂ _hlam Ψ₁ Ψ₂ hg₁ hg₂⟩

open Coulomb in
private theorem groundState_nuclearCoulombV {n qSpin M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3)
    {lam E : ℝ} {Ψ : H1As (n+1) qSpin}
    (hg : DFT.IsGroundState (manyBodyForm (.nuclearCoulomb Z R) lam) Ψ E) :
    DFT.IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin (UCP.nuclearCoulombV Z R)) lam) Ψ E := by
  have he : oneBodyForm (.ofPotentialSpaceV n qSpin (UCP.nuclearCoulombV Z R)) =
      oneBodyForm (.nuclearCoulomb Z R) := by
    refine ContinuousLinearMap.ext fun Φ => ContinuousLinearMap.ext fun χ => ?_
    refine (oneBodyForm_apply _ Φ χ).trans (Eq.trans ?_ (oneBodyForm_apply _ Φ χ).symm)
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [(UCP.particle_quasi i).ae (UCP.nuclearCoulombV_ae Z R)] with X hx
    simp only [FormBoundedPotential.ofPotentialSpaceV_pot, FormBoundedPotential.nuclearCoulomb_pot,
      hx, FormBoundedPotential.nuclearPotential]
  exact (congrArg (fun A => DFT.IsGroundState
    (kineticForm (n+1) qSpin + A + (lam : ℂ) • repulsionForm (n+1) qSpin) Ψ E) he).mpr hg

/-- Stability and quotient separation for two arbitrary finite nuclear configurations. -/
theorem theorem_4E1_unconditional_nuclearCoulomb
    {n qSpin M₁ M₂ : ℕ} (Z₁ : Fin M₁ → ℝ) (R₁ : Fin M₁ → Pos3)
    (Z₂ : Fin M₂ → ℝ) (R₂ : Fin M₂ → Pos3) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
    (hb₁ : MemLp b₁ (3/2) volume) (hd₁ : MemLp d₁ ⊤ volume)
    (hv₁ : ⇑(UCP.nuclearCoulombV Z₁ R₁) =ᵐ[volume] b₁ + d₁)
    (hb₂ : MemLp b₂ (3/2) volume) (hd₂ : MemLp d₂ ⊤ volume)
    (hv₂ : ⇑(UCP.nuclearCoulombV Z₂ R₂) =ᵐ[volume] b₂ + d₂)
    {lam E₁ E₂ : ℝ} (hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (hg₁ : DFT.IsGroundState (Coulomb.manyBodyForm (.nuclearCoulomb Z₁ R₁) lam) Ψ₁ E₁)
    (hg₂ : DFT.IsGroundState (Coulomb.manyBodyForm (.nuclearCoulomb Z₂ R₂) lam) Ψ₂ E₂) :
    let v₁ := UCP.nuclearCoulombV Z₁ R₁
    let v₂ := UCP.nuclearCoulombV Z₂ R₂
    let p := DFT.X12QuotientNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let L := DFT.quotientDensityDiff Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := DFT.X12QuotientDualNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1 L
    let w : DFT.PotentialQuotient := Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂
    let M := max (DFT.decompositionBound n b₁ d₁ lam E₁) (DFT.decompositionBound n b₂ d₂ lam E₂)
    (∀ x : DFT.PotentialQuotient, p x = 0 ↔ x = 0) ∧
    p w ^ 2 ≤ M * DFT.HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧ p w ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
      ∀ x, |L x| ≤ √2 * p x * ‖Ψ₁ - Ψ₂‖ :=
  theorem_4E1_unconditional_garrigue _ _ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂
    (.inl (UCP.nuclearCoulombV_isGarriguePotential Z₁ R₁)) hlam Ψ₁ Ψ₂
    (groundState_nuclearCoulombV Z₁ R₁ hg₁) (groundState_nuclearCoulombV Z₂ R₂ hg₂)

-- Unconditional Pillar B Theorem 8B(2) (uniqueness + full-net β → ∞ strong L^p_0 convergence)
theorem theorem_8B2_ensemble_v_rep_converges_unconditional
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ Periodic.DensityConeWPlus p hp2 hp3 (n + 1)) :
    let Represents (v : Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : Periodic.PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        Periodic.groundEnsembleDensity Γ =ᵐ[Periodic.lebesgueTorus3] (ρ_star.toLp : Periodic.Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_β : ∀ β : ℝ, 0 < β →
          Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ β (hβ : 0 < β),
          Periodic.canonicalGibbsDensityMap n q (by rcases hq with rfl | rfl <;> omega)
            hp2 hp3 w lam hlam β hβ (v_of_β β hβ) = ρ_star) →
        Filter.Tendsto
          (fun β : ℝ => if hβ : 0 < β then v_of_β β hβ else 0)
          Filter.atTop (nhds v_star) :=
  Periodic.theorem_8B2_ensemble_v_rep_converges n q hq hp2 hp3 w hlam
    (fun v => UCP.hasPeriodicUniqueContinuation_unconditional n q hp2 hp3 v w lam hlam) ρ_star hρ

-- Unconditional Pillar B Theorem 8B(3a) (full-sequence strong L^p_0 compactness)
theorem theorem_8B3_sequential_compactness_unconditional
    (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (ρ : ℕ → Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρk : ∀ k, ρ k ∈ Periodic.DensityConeWPlus p hp2 hp3 (n + 1))
    (_hρs : ρ_star ∈ Periodic.DensityConeWPlus p hp2 hp3 (n + 1))
    (_hconv : Filter.Tendsto ρ Filter.atTop (nhds ρ_star))
    (_hrep : ∀ k, ∃ Γ : Periodic.PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 (v k) w lam hlam,
      Periodic.groundEnsembleDensity Γ =ᵐ[Periodic.lebesgueTorus3] ((ρ k).toLp : Periodic.Torus3 → ℝ)) :
    ∃ (v_star : Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
      (Γ_star : Periodic.PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
      Periodic.groundEnsembleDensity Γ_star =ᵐ[Periodic.lebesgueTorus3] (ρ_star.toLp : Periodic.Torus3 → ℝ) ∧
      Filter.Tendsto v Filter.atTop (nhds v_star) :=
  (Periodic.theorem_8B3_sequential_compactness n q _hq hp2 hp3 w hlam
    v ρ ρ_star _hρk _hρs _hconv _hrep).2
    (fun u => UCP.hasPeriodicUniqueContinuation_unconditional n q hp2 hp3 u w lam hlam)

-- Unconditional Pillar B Theorem 8B(3b) (openness, boundary, connected-region surjectivity)
theorem theorem_8B3_boundary_and_connected_surjectivity_unconditional
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    let U := Periodic.nonDegeneratePotentialSet n q hp2 hp3 w lam hlam
    let V := Periodic.nonDegenerateDensitySet n q hp2 hp3 w lam hlam
    let W := Periodic.DensityConeWPlus p hp2 hp3 (n + 1)
    let D := Periodic.degenerateDensitySet n q hp2 hp3 w lam hlam
    IsOpen U ∧
    AnalyticOnNhd ℝ (Periodic.centeredPureStateMap n q hp2 hp3 w lam hlam) U ∧
    (∀ v ∈ U, ∃ e : Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3) ≃L[ℝ]
        Periodic.PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      fderiv ℝ (Periodic.centeredPureStateMap n q hp2 hp3 w lam hlam) v = e.toContinuousLinearMap) ∧
    (∃ O_open : Set (Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      IsOpen O_open ∧ V = W ∩ O_open) ∧
    (frontier (Subtype.val ⁻¹' V : Set ↥W) ⊆ (Subtype.val ⁻¹' D : Set ↥W)) ∧
    (∀ O : Set (Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      (∃ O' : Set _, IsOpen O' ∧ O = W ∩ O') → IsConnected O → O ⊆ W \ D →
      (O ∩ V).Nonempty → O ⊆ V) :=
  Periodic.theorem_8B3_boundary_and_connected_surjectivity n q hq hp2 hp3 w hlam
    (fun v => UCP.hasPeriodicUniqueContinuation_unconditional n q hp2 hp3 v w lam hlam)

-- Unconditional Pillar B Theorem 8B(3c) (interacting N = 2 spin-singlet global diffeomorphism)
theorem theorem_8B3_singlet_global_diffeo_unconditional
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    let hp1 := lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2
    let hptop := ne_top_of_lt hp3
    let f := Periodic.centeredPureStateMap 1 2 hp2 hp3 w lam hlam
    let V := Periodic.centeredDensityConeWPlus p hp2 hp3 2
    Periodic.nonDegeneratePotentialSet 1 2 hp2 hp3 w lam hlam = Set.univ ∧
    Periodic.degenerateDensitySet 1 2 hp2 hp3 w lam hlam = ∅ ∧
    AnalyticOnNhd ℝ f Set.univ ∧
    ∃ g : Periodic.PeriodicW2p0 p hp1 hptop → Periodic.Lp0Torus3 p (le_of_lt hp1) hptop,
      AnalyticOnNhd ℝ g V ∧
      Set.MapsTo f Set.univ V ∧
      (∀ v, g (f v) = v) ∧
      (∀ y ∈ V, f (g y) = y) :=
  Periodic.theorem_8B3_singlet_global_diffeo hp2 hp3 w hlam
    (fun v => UCP.hasPeriodicUniqueContinuation_unconditional 1 2 hp2 hp3 v w lam hlam)
    (FeynmanKac.hasStrictPositivitySingletGroundState_unconditional hp2 hp3 w hlam)

-- Unconditional Pillar B Theorem 8B(4b) (primal L² Moreau–Yosida strong L^p_0 convergence)
theorem theorem_8B4_moreau_yosida_converges_unconditional
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : Periodic.AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : Periodic.PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ Periodic.DensityConeWPlus p hp2 hp3 (n + 1)) :
    let Represents (v : Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : Periodic.PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        Periodic.groundEnsembleDensity Γ =ᵐ[Periodic.lebesgueTorus3] (ρ_star.toLp : Periodic.Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_ε : ∀ ε : ℝ, 0 < ε →
          Periodic.Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ ε (hε : 0 < ε), ∃ ρ_ε : Lp ℝ 2 Periodic.lebesgueTorus3,
          (∀ σ, Periodic.moreauYosidaFunctional n q w lam (Periodic.toL2Lp ρ_star.toLp) ε ρ_ε ≤
            Periodic.moreauYosidaFunctional n q w lam (Periodic.toL2Lp ρ_star.toLp) ε σ) ∧
          ((v_of_ε ε hε).val : Periodic.Torus3 → ℝ) =ᵐ[Periodic.lebesgueTorus3]
            (fun x => ((ρ_ε : Periodic.Torus3 → ℝ) x - (ρ_star.toLp : Periodic.Torus3 → ℝ) x) / ε)) →
        Filter.Tendsto
          (fun ε : ℝ => if hε : 0 < ε then v_of_ε ε hε else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v_star) :=
  Periodic.theorem_8B4_moreau_yosida_converges n q hq hp2 hp3 w hlam
    (fun v => UCP.hasPeriodicUniqueContinuation_unconditional n q hp2 hp3 v w lam hlam) ρ_star hρ

end FormalChemPDE
