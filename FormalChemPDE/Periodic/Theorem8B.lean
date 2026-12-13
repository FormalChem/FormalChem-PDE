/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.Theorem8BThermal
public import FormalChemPDE.Periodic.Theorem8BHelpers
import all FormalChemPDE.Periodic.ThermalAnalyticity
import all FormalChemPDE.Periodic.ThermalSemigroupAnalytic
import all FormalChemPDE.Periodic.PeriodicSpectrum
import all FormalChemPDE.Periodic.PeriodicDensityIdentity
import all FormalChemPDE.Periodic.Theorem8BHelpers

@[expose] public section

noncomputable section
namespace FormalChemPDE.Periodic

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 2500
attribute [local instance 4000] thermalSemi thermalUniform thermalTopology thermalAdd
  thermalComplete thermalInner thermalNormedH thermalModH thermalCompleteH
attribute [local instance] thermalH2Real thermalH2Tower thermalL2Tower
attribute [local instance 4500] l2AsAddGroup l2AsModule

theorem theorem_8B2_ensemble_v_rep_converges
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    let Represents (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_β : ∀ β : ℝ, 0 < β →
          Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ β (hβ : 0 < β),
          canonicalGibbsDensityMap n q (by rcases hq with rfl | rfl <;> omega)
            hp2 hp3 w lam hlam β hβ (v_of_β β hβ) = ρ_star) →
        Filter.Tendsto
          (fun β : ℝ => if hβ : 0 < β then v_of_β β hβ else 0)
          Filter.atTop (nhds v_star) := by
  intro Represents
  obtain ⟨u,Γ,hΓ⟩ := theorem_8B2_ensemble_v_rep_exists n q hq hp2 hp3 w hlam ρ_star hρ
  refine ⟨⟨u,⟨Γ,hΓ⟩,?_⟩,?_⟩
  · rintro b ⟨Δ,hΔ⟩
    exact representing_potential_unique_of_ucp (ρ:=ρ_star) hucp Δ Γ hΔ hΓ
  rintro b ⟨Δ,hΔ⟩ v hv
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.eventually (eventually_ge_atTop 1))
  let s := fun k => N+k
  have hs : Tendsto s atTop atTop := (show StrictMono s from
    fun _ _ h => Nat.add_lt_add_left h N).tendsto_atTop
  let t := a ∘ s
  have ht (k) : 1 ≤ t k := hN _ (Nat.le_add_right N k)
  have hpos (k) := zero_lt_one.trans_le (ht k)
  obtain ⟨c,Ξ,φ,_,hc,hΞ⟩ := theorem_8B2_subseq_strong_convergence n q hq hp2 hp3 w hlam
    ρ_star hρ t ht (ha.comp hs) (fun k => v (t k) (hpos k)) (fun k => hv _ _)
  have he := representing_potential_unique_of_ucp (ρ:=ρ_star) hucp Ξ Δ hΞ hΔ
  rw [he] at hc
  refine ⟨s ∘ φ,hc.congr fun k => ?_⟩
  exact (dite_eq_left (hpos (φ k))).symm

theorem theorem_8B4_moreau_yosida_bound
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (_hε : 0 < ε) (ρ_ε : Lp ℝ 2 lebesgueTorus3),
        (∀ σ : Lp ℝ 2 lebesgueTorus3,
          moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
            moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ) →
        ∃ v_ε : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3),
          (v_ε.val : Torus3 → ℝ) =ᵐ[lebesgueTorus3]
            (fun x => ((ρ_ε : Torus3 → ℝ) x - (ρ_star.toLp : Torus3 → ℝ) x) / ε) ∧
          ‖v_ε‖ ≤ C := by
  obtain ⟨v,Γ,hΓ⟩ := theorem_8B2_ensemble_v_rep_exists n q hq hp2 hp3 w hlam ρ_star hρ
  exact theorem_8B4_moreau_yosida_bound_of_rep n q hq hp2 hp3 w hlam ρ_star hρ v Γ hΓ

theorem theorem_8B4_moreau_yosida_converges
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    let Represents (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_ε : ∀ ε : ℝ, 0 < ε →
          Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ ε (hε : 0 < ε), ∃ ρ_ε : Lp ℝ 2 lebesgueTorus3,
          (∀ σ, moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
            moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ) ∧
          ((v_of_ε ε hε).val : Torus3 → ℝ) =ᵐ[lebesgueTorus3]
            (fun x => ((ρ_ε : Torus3 → ℝ) x - (ρ_star.toLp : Torus3 → ℝ) x) / ε)) →
        Filter.Tendsto
          (fun ε : ℝ => if hε : 0 < ε then v_of_ε ε hε else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v_star) := by
  obtain ⟨v,Γ,hΓ⟩ := theorem_8B2_ensemble_v_rep_exists n q hq hp2 hp3 w hlam ρ_star hρ
  exact theorem_8B4_moreau_yosida_converges_of_rep n q hq hp2 hp3 w hlam hucp ρ_star hρ v Γ hΓ

/-- Simplicity is a property of the Hamiltonian. The eigenstate witness fixes the density. -/
def nonDegeneratePotentialSet (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    Set (Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :=
  { v | ∃ (Ψ : H2AsTorus (n + 1) q) (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      IsNonDegenerateGroundState (periodicHamiltonian (n + 1) q (le_of_lt hp2) hp3 v w lam hlam) ∧
      IsGroundEigenstate (periodicHamiltonian (n + 1) q hp2.le hp3 v w lam hlam) Ψ ∧
      ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1) ∧
      periodicDensity (n:=n) (q:=q) (H2AsTorus.toL2As (N:=n+1) (q:=q) Ψ) =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ) }

theorem densityCone_centered_coordinate {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {z : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (h : z ∈ DensityConeWPlus p hp2 hp3 N) :
    ∃ y ∈ centeredDensityConeWPlus p hp2 hp3 N, y.val + constW2p ((N:ℝ)/torusVol) = z := by
  rw [densityConeWPlus_eq_image] at h
  exact h

theorem nonDegenerate_coordinate {n q : ℕ} {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)}
    (h : v ∈ nonDegeneratePotentialSet n q hp2 hp3 w lam hlam) :
    ∃ y ∈ centeredDensityConeWPlus p hp2 hp3 (n+1),
      IsNonDegenerateGroundState (periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam) ∧
      ∃ u : H2AsTorus (n+1) q,
        IsGroundEigenstate (periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam) u ∧
        periodicDensity (n:=n) (q:=q) (H2AsTorus.toL2As (N:=n+1) (q:=q) u) =ᵐ[lebesgueTorus3]
          (PeriodicW2p.toLp (y.val + constW2p (((n+1:ℕ):ℝ)/torusVol)) : Torus3 → ℝ) := by
  obtain ⟨u,z,hs,hu,hz,hd⟩ := h
  obtain ⟨y,hy,rfl⟩ := densityCone_centered_coordinate hz
  exact ⟨y,hy,hs,u,hu,hd⟩

noncomputable def centeredPureStateMap (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :
    PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3) :=
  open Classical in
  if h : v ∈ nonDegeneratePotentialSet n q hp2 hp3 w lam hlam then
    (nonDegenerate_coordinate h).choose
  else 0

def nonDegenerateDensitySet (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :=
  { ρ | ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1) ∧
        ∃ v ∈ nonDegeneratePotentialSet n q hp2 hp3 w lam hlam,
          (centeredPureStateMap n q hp2 hp3 w lam hlam v).val +
            constW2p (((n + 1 : ℕ) : ℝ) / torusVol) = ρ }

def degenerateDensitySet (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :=
  { ρ | ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1) ∧
        ∃ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
          (Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam),
          groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ) ∧
          ¬ IsNonDegenerateGroundState (periodicHamiltonian (n + 1) q hp2.le hp3 v w lam hlam) }

private theorem lowest_eq {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {H : X →ₗ.[ℂ] X} {a b : ℝ} {x y : H.domain}
    (hx : IsGroundEigenstateAt H a x) (hy : IsGroundEigenstateAt H b y) : a = b := by
  have h := hx.2.1 y
  have k := hy.2.1 x
  rw [hy.2.2, inner_smul_right, inner_self_eq_norm_sq_to_K,hy.1] at h
  rw [hx.2.2, inner_smul_right, inner_self_eq_norm_sq_to_K,hx.1] at k
  change a * 1^2 ≤ ((b:ℂ) * ((1:ℝ):ℂ)^2).re at h
  change b * 1^2 ≤ ((a:ℂ) * ((1:ℝ):ℂ)^2).re at k
  simp at h k
  exact le_antisymm h k

private theorem lowest_span {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {H : X →ₗ.[ℂ] X} {a : ℝ} {x : H.domain}
    (hn : IsNonDegenerateGroundState H) (hx : IsGroundEigenstateAt H a x)
    (y : H.domain) (hy : H y = (a : ℂ) • y.val) : ∃ c : ℂ, y.val = c • x.val := by
  obtain ⟨b,z,hz,hs⟩ := hn
  obtain rfl := lowest_eq hx hz
  obtain ⟨d,hd⟩ := hs x hx.2.2
  obtain ⟨c,hc⟩ := hs y hy
  have hne : d ≠ 0 := by
    intro h
    have h1 := hx.1
    rw [hd,h,zero_smul,norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨c / d,by rw [hd,smul_smul,div_mul_cancel₀ _ hne,hc]⟩

private theorem phase_density {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : X → Torus3 → ℝ)
    (hd : ∀ (a : ℂ) (u : X), ∀ᵐ x ∂lebesgueTorus3, D (a • u) x = ‖a‖^2 * D u x)
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ∃ c : ℂ, y = c • x) :
    D y =ᵐ[lebesgueTorus3] D x := by
  obtain ⟨c,rfl⟩ := h
  rw [norm_smul,hx,mul_one] at hy
  filter_upwards [hd c x] with t ht
  simpa only [hy,one_pow,one_mul] using ht

section Pure
variable {n q : ℕ} {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)}

local notation "J" => H2AsTorus.toL2As (N:=n+1) (q:=q)
local notation "H" => periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam
local notation "E" => periodicGroundEnergy (n+1) q (toL2Lp v.val hp2.le) w.pot lam
local notation "ρ" => periodicDensity (n:=n) (q:=q)
local notation "F" => centeredPureStateMap n q hp2 hp3 w lam hlam
local notation "c₀" => constW2p (((n+1 : ℕ) : ℝ)/torusVol)

theorem centeredPureStateMap_spec (hv : v ∈ nonDegeneratePotentialSet n q hp2 hp3 w lam hlam) :
    IsNonDegenerateGroundState H ∧
    F v ∈ centeredDensityConeWPlus p hp2 hp3 (n+1) ∧
    ∃ u : H2AsTorus (n+1) q, IsGroundEigenstate H u ∧
      ρ (J u) =ᵐ[lebesgueTorus3] (PeriodicW2p.toLp ((F v).val + c₀) : Torus3 → ℝ) := by
  unfold centeredPureStateMap
  simp only [dite_eq_left hv]
  have h := (nonDegenerate_coordinate hv).choose_spec
  exact ⟨h.2.1,h.1,h.2.2⟩

private def oneState (u : H2AsTorus (n+1) q) (hu : J u ∈ (H).domain)
    (h : IsGroundEigenstateAt H E ⟨J u,hu⟩) :
    PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam where
  index := Unit
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_tsum := by simp
  stateH2 _ := u
  orthonormal := ⟨fun _ => h.1, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  is_ground_eigen _ := ⟨hu,h.2.2⟩

private theorem oneState_density (u : H2AsTorus (n+1) q) (hu : J u ∈ (H).domain)
    (h : IsGroundEigenstateAt H E ⟨J u,hu⟩) :
    groundEnsembleDensity (oneState (n:=n) (q:=q) (hp2:=hp2) u hu h) = ρ (J u) := by
  funext x
  change (∑' _ : Unit, (1:ℝ) * ρ (J u) x) = _
  simp

private theorem simple_density (hn : IsNonDegenerateGroundState H)
    (u : H2AsTorus (n+1) q) (hu : J u ∈ (H).domain)
    (h : IsGroundEigenstateAt H E ⟨J u,hu⟩)
    (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam) :
    groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ (J u) := by
  have hd (i : Γ.index) : ρ (J (Γ.stateH2 i)) =ᵐ[lebesgueTorus3] ρ (J u) := by
    have hi := (Γ.is_ground_eigen i).choose
    have he := (Γ.is_ground_eigen i).choose_spec
    exact phase_density ρ (thermalDensity_smul (n:=n) (q:=q)) h.1
      (Γ.orthonormal.norm_eq_one i) (lowest_span hn h ⟨J (Γ.stateH2 i),hi⟩ he)
  let := Γ.countable
  filter_upwards [ae_all_iff.mpr hd] with x hx
  unfold groundEnsembleDensity
  simp only [hx,tsum_mul_right,Γ.weight_tsum,one_mul]

private theorem centered_ext {hp : 1 < p} {ht : p ≠ ∞}
    {x y : PeriodicW2p0 p hp ht} {c : ℝ}
    (h : (PeriodicW2p.toLp (p:=p) (hp1:=hp) (hptop:=ht) (x.val + constW2p c) : Torus3 → ℝ) =ᵐ[lebesgueTorus3] (PeriodicW2p.toLp (p:=p) (hp1:=hp) (hptop:=ht) (y.val + constW2p c) : Torus3 → ℝ)) : x = y := by
  let L := negHalfLaplacianCLE hp ht
  have he := densityNegHalfLaplacian_congr (u:=x.val + constW2p c) (z:=y.val + constW2p c) (Lp.ext h)
  have hh (a : PeriodicW2p0 p hp ht) :
      densityNegHalfLaplacian hp ht (a.val + constW2p c) = (L a).val := by
    have hh := densityNegHalfLaplacian_reconstruction (hp:=hp) (L a) c
    rwa [show (negHalfLaplacianCLE hp ht).symm (L a) = a from L.symm_apply_apply a] at hh
  rw [hh,hh] at he
  exact L.injective (Subtype.ext he)

end Pure

section Riesz
open Complex

/-- A finite sublevel set supplies a circle separating the lowest eigenvalue from all higher modes. -/
private theorem gap_circle {ι : Type} (d : ι → ℝ) (a : ℝ)
    (h : ∀ t, {i | d i ≤ t}.Finite) (hl : ∀ i, a ≤ d i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, d i = a ∨ a + 2*r ≤ d i := by
  let s := {i | d i ≤ a + 1 ∧ a < d i}
  have hs : s.Finite := (h _).subset fun _ hi => hi.1
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi,hmin⟩ := Set.exists_min_image s d hs hn
    refine ⟨(d i - a)/2,by linarith [hi.2],fun j => ?_⟩
    rcases (hl j).eq_or_lt with he|he
    · exact .inl he.symm
    right
    by_cases hj : d j ≤ a + 1
    · have hh : d i ≤ d j := hmin j (show j ∈ s from ⟨hj,he⟩)
      linarith
    · linarith [hi.1]
  refine ⟨1/2,by norm_num,fun j => ?_⟩
  rcases (hl j).eq_or_lt with he|he
  · exact .inl he.symm
  exact .inr (by by_contra! hh; exact hn ⟨j,by linarith,he⟩)

private theorem gap_resolvent {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {H : X →ₗ.[ℂ] X} (hH : IsSelfAdjoint H)
    (b : HilbertBasis ι ℂ X) (d : ι → ℝ)
    (hb : ∀ i, ∃ h : b i ∈ H.domain, H ⟨_,h⟩ = (d i : ℂ) • b i)
    {a r : ℝ} (hr : 0 < r) (hd : ∀ i, d i = a ∨ a + 2*r ≤ d i)
    (z : ℂ) (hz : z ∈ Metric.sphere (a : ℂ) r) : z ∈ H.resolventSet := by
  have he (i) : r ≤ ‖z - (d i : ℂ)‖ := by
    rw [← dist_eq_norm]
    rcases hd i with h|h
    · rw [h]; exact (Metric.mem_sphere.mp hz).ge
    have ht := dist_triangle (d i : ℂ) z (a : ℂ)
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ d i - a),
      dist_comm _ z,Metric.mem_sphere.mp hz] at ht
    linarith
  apply hH.mem_resolventSet_of_norm_le hr
  intro x
  have hi (i) : ⟪b i,z • x.val - H x⟫_ℂ = (z - (d i : ℂ)) * ⟪b i,x.val⟫_ℂ := by
    obtain ⟨hi,hi'⟩ := hb i
    have h := hH.isFormalAdjoint ⟨_,hi⟩ x
    rw [hi',inner_smul_left,Complex.conj_ofReal] at h
    rw [inner_sub_right,inner_smul_right,sub_mul,h]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  apply hasSum_le _ ((b.hasSum_norm_sq_inner x.val).mul_left (r^2))
    (b.hasSum_norm_sq_inner (z • x.val - H x))
  intro i
  rw [hi,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (he i) 2) (sq_nonneg _)

private theorem riesz_weight (a : ℂ) (r : ℝ) :
    IntegrableOn (deriv (circleMap a r)) (Set.Ioc 0 (2 * Real.pi)) := by
  have h : Continuous (deriv (circleMap a r)) := by
    simp_rw [funext (deriv_circleMap a r)]
    exact (continuous_circleMap _ _).mul continuous_const
  exact h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The positively oriented Riesz integral in the graph norm, parametrized on [0, 2π]. -/
private def rieszCircle (a : ℂ) (r : ℝ) :
    ThermalResolvents X V →L[ℂ] (X →L[ℂ] V) := by
  let := NormedSpace.restrictScalars ℝ ℂ (X →L[ℂ] V)
  let := IsScalarTower.restrictScalars ℝ ℂ (X →L[ℂ] V)
  exact (2 * (Real.pi : ℂ) * I)⁻¹ • thermalIntegralPiece (riesz_weight a r) continuous_id

private theorem rieszCircle_mode (a e : ℂ) {r : ℝ} (hr : 0 < r)
    (he : dist e a ≠ r) (F : ThermalResolvents X V) (x : X) (u : V)
    (h : ∀ t, F t x = (circleMap a r t - e)⁻¹ • u) :
    rieszCircle a r F x = if dist e a < r then u else 0 := by
  let := NormedSpace.restrictScalars ℝ ℂ (X →L[ℂ] V)
  let := IsScalarTower.restrictScalars ℝ ℂ (X →L[ℂ] V)
  let := NormedSpace.restrictScalars ℝ ℂ V
  let := IsScalarTower.restrictScalars ℝ ℂ V
  let L := ContinuousLinearMap.apply ℂ V x
  have hh : L (thermalIntegralPiece (riesz_weight a r) continuous_id F) =
      (∮ z in C(a,r), (z - e)⁻¹) • u := by
    change L (∫ t in Set.Ioc 0 (2*Real.pi), deriv (circleMap a r) t • F (id t)) = _
    rw [← L.integral_comp_comm (thermalIntegrable (riesz_weight a r) continuous_id F),
      circleIntegral,intervalIntegral.integral_of_le (by positivity),← integral_smul_const]
    apply integral_congr_ae
    filter_upwards with t
    rw [map_smul,show L (F (id t)) = _ from h t,smul_smul]
    rfl
  change (2 * (Real.pi : ℂ) * I)⁻¹ • L (thermalIntegralPiece (riesz_weight a r) continuous_id F) = _
  rw [hh]
  split_ifs with hi
  · rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball.mpr hi),inv_smul_smul₀]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  · have hz : DifferentiableOn ℂ (fun z : ℂ => (z - e)⁻¹) (Metric.closedBall a r) := by
      refine (differentiableOn_id.sub (differentiableOn_const e)).inv ?_
      intro z hz
      exact sub_ne_zero.mpr (show z ≠ e by
        rintro rfl
        exact he ((Metric.mem_closedBall.mp hz).antisymm (le_of_not_gt hi)))
    rw [(hz.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le,
      zero_smul,smul_zero]

omit [CompleteSpace V] in
private theorem riesz_lift {H : X →ₗ.[ℂ] X} [CompleteSpace X]
    (J : V →L[ℂ] X) (hJ : Function.Injective J)
    (a : ℂ) {r : ℝ} (hr : 0 < r)
    (hz : ∀ z ∈ Metric.sphere a r, z ∈ H.resolventSet)
    (R : ∀ z, z ∈ Metric.sphere a r → X →L[ℂ] V)
    (he : ∀ z h x, J (R z h x) = H.resolvent z x) :
    ∃ F : ThermalResolvents X V, ∀ t x, J (F t x) = H.resolvent (circleMap a r t) x := by
  let S := Metric.sphere a r
  let z₀ : S := ⟨_,circleMap_mem_sphere a hr.le 0⟩
  let A (z : S) := R z.val z.property
  have hc : Continuous (fun z : S => H.resolvent z.val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (H.analyticOnNhd_resolvent _ (hz z.val z.property)).continuousAt.comp
        continuous_subtype_val.continuousAt
  let B := fun z : S => ContinuousLinearMap.id ℂ X -
    (z.val - z₀.val) • H.resolvent z.val
  have hB : Continuous B := continuous_const.sub ((continuous_subtype_val.sub continuous_const).smul hc)
  have hA : Continuous A := by
    have h : A = fun z => (A z₀).comp (B z) := by
      funext z
      apply ContinuousLinearMap.ext
      intro x
      apply hJ
      change J (R z.val z.property x) = J (R z₀.val z₀.property (B z x))
      rw [he,he]
      change _ = H.resolvent _ (x - (z.val - z₀.val) • H.resolvent z.val x)
      rw [map_sub,map_smul,← LinearPMap.resolvent_sub_resolvent_apply
        (hz _ z₀.property) (hz _ z.property) x]
      abel
    rw [h]
    exact ((ContinuousLinearMap.compL ℂ X X V (A z₀)).continuous.comp hB)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere a r)
  obtain ⟨C,hC⟩ := (isCompact_range hA).isBounded.exists_norm_le
  let z : ℝ → S := fun t => ⟨_,circleMap_mem_sphere a hr.le t⟩
  have hZ : Continuous z := (continuous_circleMap a r).subtype_mk _
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (A ∘ z) (hA.comp hZ) C
    (fun t => hC _ ⟨z t,rfl⟩), fun t => he _ (z t).property⟩

variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The Neumann expansion is uniform in the circle parameter. Its action on an eigenvector
is determined by the scalar Cauchy integral. -/
private theorem riesz_analytic (U : ThermalOperatorFamily P X V) (R : ThermalResolvents X V)
    (v : P) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ T : P → X →L[ℂ] V, AnalyticAt ℝ T v ∧
      ∀ᶠ w in 𝓝 v, ∀ (e : ℂ) (x : X) (u : V), u ≠ 0 →
      (∀ t, R t ((circleMap a r t - e) • x + U (w-v) u) = u) →
        T w x = if dist e a < r then u else 0 := by
  let L := (rieszCircle (X:=X) (V:=V) a r).restrictScalars ℝ
  let D := fun w => w-v
  let B := thermalPerturbation U R
  have hD : AnalyticAt ℝ D v := analyticAt_id.sub analyticAt_const
  have hN := thermalNeumann_analytic U R
  rw [show (0:P) = D v from (sub_self v).symm] at hN
  refine ⟨L ∘ thermalNeumann U R ∘ D, (ContinuousLinearMap.analyticAt (𝕜:=ℝ)
    (E:=ThermalResolvents X V) (F:=X →L[ℂ] V) L _).comp (hN.comp hD), ?_⟩
  have hB : Continuous (fun w => ‖B (D w)‖) :=
    Continuous.norm (f := fun w => B (D w)) (B.continuous.comp (continuous_id.sub continuous_const))
  filter_upwards [hB.continuousAt.eventually_lt (continuousAt_const (y := (1:ℝ)))
    (by
      have hn : ∀ (Y : Type) [NormedAddCommGroup Y], ‖(0 : Y)‖ < 1 := fun _ _ => by simp
      simp only [D,sub_self,map_zero]
      exact hn (BoundedContinuousFunction ℝ (X →L[ℂ] X)))] with w hw
  intro e x u hu hm
  have h1 (t) : (circleMap a r t - e) • thermalNeumann U R (w-v) t x = u := by
    have h := thermalNeumann_apply U R (w-v) hw t ((circleMap a r t - e) • x + U (w-v) u)
    rwa [hm,add_sub_cancel_right,map_smul] at h
  have hn (t) : circleMap a r t - e ≠ 0 := by
    intro h
    exact hu (by rw [← h1 t,h,zero_smul])
  have he : dist e a ≠ r := by
    intro he
    have hm : e ∈ Set.range (circleMap a r) := by
      rw [range_circleMap,abs_of_pos hr]
      exact he
    obtain ⟨t,ht⟩ := hm
    exact hn t (sub_eq_zero.mpr ht)
  exact rieszCircle_mode a e hr he _ x u (fun t => (eq_inv_smul_iff₀ (hn t)).mpr (h1 t))

end Riesz

section SimpleProjection

variable {X V ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem projection_eq {H : X →ₗ.[ℂ] X}
    (hH : IsSelfAdjoint H) (b : HilbertBasis ι ℂ X) (d : ι → ℝ)
    (hb : ∀ i, ∃ h : b i ∈ H.domain, H ⟨_,h⟩ = (d i : ℂ) • b i)
    {a r : ℝ} (hr : 0 < r) (hd : ∀ i, d i = a ∨ a + 2*r ≤ d i)
    (T : X →L[ℂ] X) (hT : ∀ i, T (b i) = if dist (d i : ℂ) (a : ℂ) < r then b i else 0)
    {x : H.domain} (hx : IsGroundEigenstateAt H a x)
    (hs : ∀ y : H.domain, H y = (a:ℂ) • y.val → ∃ c : ℂ, y.val = c • x.val) :
    T = (innerSL ℂ x.val).smulRight x.val := by
  apply b.ext_continuousLinearMap
  intro i
  obtain ⟨hi,he⟩ := hb i
  rw [hT,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
  rcases hd i with h|h
  · rw [h,dist_self,ite_eq_left hr]
    rw [h] at he
    obtain ⟨c,hc⟩ := hs ⟨_,hi⟩ he
    change b i = c • x.val at hc
    have hn : ⟪x.val,x.val⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K,hx.1]
      simp
    rw [hc,inner_smul_right,hn,mul_one]
  · have hh : ¬ dist (d i : ℂ) (a : ℂ) < r := by
      rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ d i - a)]
      linarith
    have hk := hH.isFormalAdjoint x ⟨_,hi⟩
    rw [hx.2.2,he,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hk
    have hz := (mul_eq_zero.mp (show ((a:ℂ) - d i) * ⟪x.val,b i⟫_ℂ = 0 by
      rw [sub_mul,sub_eq_zero]; exact hk)).resolve_left
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith : a ≠ d i)))
    rw [ite_eq_right hh,hz,zero_smul]

omit [CompleteSpace X] in
/-- On the fixed space of T the nearby rank-one projection S is injective. -/
private theorem fixed_simple {T S : X →L[ℂ] X} {x y : X}
    (hs : S = (innerSL ℂ x).smulRight x) (ht : ‖T - S‖ < 1)
    (hy : T y = y) (hne : y ≠ 0) :
    ∀ z, T z = z → ∃ c : ℂ, z = c • y := by
  have hi (z) (hz : T z = z) (h : ⟪x,z⟫_ℂ = 0) : z = 0 := by
    by_contra hn
    have he : (T-S) z = z := by
      rw [sub_apply,hz,hs,ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply,h,zero_smul,sub_zero]
    have hl := (T-S).le_opNorm z
    rw [he] at hl
    exact (not_lt_of_ge hl) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) ht)
  have hxy : ⟪x,y⟫_ℂ ≠ 0 := fun h => hne (hi y hy h)
  intro z hz
  refine ⟨⟪x,z⟫_ℂ / ⟪x,y⟫_ℂ,sub_eq_zero.mp (hi _ ?_ ?_)⟩
  · rw [map_sub,map_smul,hz,hy]
  · rw [inner_sub_right,inner_smul_right,div_mul_cancel₀ _ hxy,sub_self]

private theorem projection_fixed {H : X →ₗ.[ℂ] X} (hH : IsSelfAdjoint H)
    (b : HilbertBasis ι ℂ X) (d : ι → ℝ)
    (hb : ∀ i, ∃ h : b i ∈ H.domain, H ⟨_,h⟩ = (d i : ℂ) • b i)
    {a r : ℝ} (T : X →L[ℂ] X)
    (hT : ∀ i, T (b i) = if dist (d i : ℂ) (a : ℂ) < r then b i else 0)
    {e : ℝ} (he : dist (e:ℂ) (a:ℂ) < r)
    (x : H.domain) (hx : H x = (e:ℂ) • x.val) : T x.val = x.val := by
  have h : (innerSL ℂ x.val).comp T = innerSL ℂ x.val := by
    apply b.ext_continuousLinearMap
    intro i
    rw [ContinuousLinearMap.comp_apply,hT]
    split_ifs with h
    · rfl
    obtain ⟨hi,hi'⟩ := hb i
    have hk := hH.isFormalAdjoint x ⟨_,hi⟩
    rw [hx,hi',inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hk
    have hn : e ≠ d i := fun heq => h (heq ▸ he)
    rw [map_zero,innerSL_apply_apply]
    exact ((mul_eq_zero.mp (show ((e:ℂ) - d i) * ⟪x.val,b i⟫_ℂ = 0 by
      rw [sub_mul,sub_eq_zero]; exact hk)).resolve_left
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne hn))).symm
  have hsym (y z : X) : ⟪y,T z⟫_ℂ = ⟪T y,z⟫_ℂ := by
    have hs (i) : (innerSL ℂ (b i)).comp T = innerSL ℂ (T (b i)) := by
      apply b.ext_continuousLinearMap
      intro j
      rw [ContinuousLinearMap.comp_apply,hT,hT,innerSL_apply_apply,innerSL_apply_apply]
      by_cases hij : i = j
      · subst j; split <;> simp
      · split_ifs <;> simp [b.orthonormal.inner_eq_zero hij]
    have hh : (innerSL ℂ (T z)) = (innerSL ℂ z).comp T := by
      apply b.ext_continuousLinearMap
      intro i
      exact (starRingEnd ℂ).injective (by
        simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,inner_conj_symm]
        exact DFunLike.congr_fun (hs i) z)
    exact (starRingEnd ℂ).injective (by
      simp only [inner_conj_symm]
      exact DFunLike.congr_fun hh y)
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  rw [inner_sub_left,← hsym,show ⟪x.val,T _⟫_ℂ = _ from DFunLike.congr_fun h _,innerSL_apply_apply,sub_self]

end SimpleProjection

section GroundBranch
variable {P X V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

local instance branchInner (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal ℂ Y
local instance branchTower (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    IsScalarTower ℝ ℂ Y := IsScalarTower.restrictScalars ℝ ℂ Y

omit [CompleteSpace X] in
private theorem branch_inner {f g : P → X} {v : P} (hf : AnalyticAt ℝ f v)
    (hg : AnalyticAt ℝ g v) : AnalyticAt ℝ (fun w => (⟪f w,g w⟫_ℂ).re) v :=
  ((innerSL ℝ (E:=X)).analyticAt_bilinear _).comp (hf.prod hg)

omit [CompleteSpace X] in
private theorem branch_norm {f : P → X} {v : P} (hf : AnalyticAt ℝ f v)
    (hn : ‖f v‖ = 1) : AnalyticAt ℝ (fun w => ‖f w‖) v := by
  have h : AnalyticAt ℝ (fun w => ‖f w‖ ^ 2) v := by
    simp_rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
    exact branch_inner hf hf
  have hp : 0 < ‖f v‖ := by rw [hn]; exact zero_lt_one
  have ha : AnalyticAt ℝ (fun w => Real.exp (Real.log (‖f w‖ ^ 2) * (1/2))) v :=
    (((analyticAt_log (pow_pos hp 2)).comp (f:=fun w => ‖f w‖ ^ 2) (x:=v) h).mul (show AnalyticAt ℝ (fun _ : P => (1/2:ℝ)) v from analyticAt_const)).rexp'
  refine ha.congr ?_
  filter_upwards [hf.continuousAt.norm.eventually_ne hp.ne'] with w hw
  rw [Real.log_pow,Nat.cast_ofNat,show 2 * Real.log ‖f w‖ * (1/2) = Real.log ‖f w‖ by ring,
    Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw))]

/-- Project a fixed ground vector into the perturbed spectral subspace, then normalize in X.
Continuity of the lowest energy keeps it inside the circle. The projection has rank one
there, so the normalized vector belongs to the lowest eigenspace. -/
private theorem ground_branch
    (J : V →L[ℂ] X) (hJ : Function.Injective J)
    (A : P → V →L[ℂ] X) (H : P → X →ₗ.[ℂ] X)
    (hH : ∀ w, IsSelfAdjoint (H w))
    (ha : ∀ w u, ∃ h : J u ∈ (H w).domain, H w ⟨J u,h⟩ = A w u)
    (U : ThermalOperatorFamily P X V) (v : P)
    (hd : ∀ w u, A w u - A v u = U (w-v) u)
    (E : P → ℝ) (hc : ContinuousAt E v)
    (hground : ∀ w, ∃ x : (H w).domain, IsGroundEigenstateAt (H w) (E w) x)
    (hn : IsNonDegenerateGroundState (H v))
    (ι : P → Type) (b : ∀ w, HilbertBasis (ι w) ℂ X) (d : ∀ w, ι w → ℝ)
    (u : ∀ w, ι w → V) (hb : ∀ w i, b w i = J (u w i))
    (he : ∀ w i, A w (u w i) = (d w i : ℂ) • J (u w i))
    (hl : ∀ i, E v ≤ d v i) (hf : ∀ t, {i | d v i ≤ t}.Finite)
    (hr : ∀ z ∈ (H v).resolventSet, ∃ R : X →L[ℂ] V, ∀ x, J (R x) = (H v).resolvent z x) :
    AnalyticAt ℝ E v ∧ ∃ ψ : P → V, AnalyticAt ℝ ψ v ∧ ∀ᶠ w in 𝓝 v,
      IsNonDegenerateGroundState (H w) ∧ ‖J (ψ w)‖ = 1 ∧ A w (ψ w) = (E w:ℂ) • J (ψ w) := by
  have hb' (w) (i) : ∃ h : b w i ∈ (H w).domain, H w ⟨_,h⟩ = (d w i:ℂ) • b w i := by
    rw [hb]
    obtain ⟨h,hh⟩ := ha w (u w i)
    exact ⟨h,hh.trans (he w i)⟩
  obtain ⟨r,rp,gap⟩ := gap_circle _ _ hf hl
  have hz := gap_resolvent (hH v) (b v) (d v) (hb' v) rp gap
  choose R hR using fun z h => hr z (hz z h)
  obtain ⟨B,hB⟩ := riesz_lift J hJ _ rp hz R hR
  obtain ⟨T,hT,hm⟩ := riesz_analytic U B v (E v : ℂ) rp
  let S := fun w => J.comp (T w)
  have hs : AnalyticAt ℝ S v :=
    (((ContinuousLinearMap.compL ℂ X V X J).restrictScalars ℝ).analyticAt _).comp hT
  have hmode : ∀ᶠ w in 𝓝 v, ∀ i, S w (b w i) =
      if dist (d w i:ℂ) (E v:ℂ) < r then b w i else 0 := by
    filter_upwards [hm] with w hw
    intro i
    have hne : u w i ≠ 0 := by
      intro h
      have h1 := (b w).orthonormal.norm_eq_one i
      rw [hb,h,map_zero,norm_zero] at h1
      exact zero_ne_one h1
    have h := hw (d w i) (b w i) (u w i) hne (by
      intro t
      apply hJ
      rw [hB,hb,← hd,he,sub_smul,sub_add_sub_cancel]
      obtain ⟨hx,hx'⟩ := ha v (u w i)
      rw [← hx']
      exact LinearPMap.resolvent_smul_sub_apply (hz _ (circleMap_mem_sphere _ rp.le t))
        ⟨J (u w i),hx⟩)
    rw [show S w (b w i) = J (T w (b w i)) from rfl,h]
    split <;> simp only [hb,map_zero]
  obtain ⟨x,hx⟩ := hground v
  have hs0 := projection_eq (hH v) (b v) (d v) (hb' v) rp gap (S v) hmode.self_of_nhds hx
    (lowest_span hn hx)
  let y := fun w => T w x.val
  have hy : AnalyticAt ℝ y v :=
    (((ContinuousLinearMap.apply ℂ V x.val).restrictScalars ℝ).analyticAt _).comp hT
  have hj := ((J.restrictScalars ℝ).analyticAt _).comp hy
  have h1 : ‖J (y v)‖ = 1 := by
    change ‖S v x.val‖ = 1
    have hii : ⟪x.val,x.val⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hx.1]; simp
    rw [hs0,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,hii,one_smul,hx.1]
  let ψ := fun w => ((‖J (y w)‖⁻¹:ℝ):ℂ) • y w
  have hψ : AnalyticAt ℝ ψ v :=
    ((Complex.ofRealCLM.analyticAt _).comp ((branch_norm hj h1).inv (by exact h1.trans_ne one_ne_zero))).smul hy
  have hh : ∀ᶠ w in 𝓝 v, IsNonDegenerateGroundState (H w) ∧
      ‖J (ψ w)‖ = 1 ∧ A w (ψ w) = (E w:ℂ) • J (ψ w) := by
    have hd' : ContinuousAt (fun w => dist (E w:ℂ) (E v:ℂ)) v :=
      (Complex.continuous_ofReal.continuousAt.comp hc).dist continuousAt_const
    filter_upwards [hmode,hd'.eventually_lt continuousAt_const (by simpa using rp),
      (hs.continuousAt.sub (continuousAt_const (y:=S v))).norm.eventually_lt (continuousAt_const (y:=(1:ℝ)))
        (by simp), hj.continuousAt.norm.eventually_ne (h1.trans_ne one_ne_zero)] with w hw hew hsw hw1
    change ‖J (y w)‖ ≠ 0 at hw1
    obtain ⟨z,hz'⟩ := hground w
    have hfix := projection_fixed (hH w) (b w) (d w) (hb' w) (S w) hw hew
    have hsim := fixed_simple hs0 hsw (hfix z hz'.2.2) (norm_ne_zero_iff.mp (hz'.1.trans_ne one_ne_zero))
    refine ⟨⟨E w,z,hz',fun t ht => hsim _ (hfix t ht)⟩,?_,?_⟩
    · change ‖J (((‖J (y w)‖⁻¹:ℝ):ℂ) • y w)‖ = 1
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        inv_mul_cancel₀ hw1]
    have hid : (S w).comp (S w) = S w := by
      apply (b w).ext_continuousLinearMap
      intro i
      rw [ContinuousLinearMap.comp_apply,hw]
      split_ifs with hi
      · rw [hw,ite_eq_left hi]
      · exact map_zero _
    obtain ⟨c,hc'⟩ := hsim (J (ψ w)) (by
      dsimp only [ψ]
      rw [map_smul,map_smul,show S w (J (y w)) = J (y w) from DFunLike.congr_fun hid x.val])
    obtain ⟨h,h'⟩ := ha w (ψ w)
    have eq : (⟨J (ψ w),h⟩ : (H w).domain) = c • z := Subtype.ext hc'
    rw [← h',eq,hc',smul_comm]
    exact ((H w).toFun.map_smul c z).trans (congrArg (c • ·) hz'.2.2)
  have hA : AnalyticAt ℝ A v := by
    apply (analyticAt_const (v:=A v) |>.add ((U.analyticAt _).comp
      (show AnalyticAt ℝ (fun w => w-v) v from analyticAt_id.sub analyticAt_const))).congr
    exact Eventually.of_forall fun w => ContinuousLinearMap.ext fun z =>
      (add_comm _ _).trans (sub_eq_iff_eq_add.mp (hd w z)).symm
  have ha' := thermalAnalytic_apply
    (((ContinuousLinearMap.restrictScalarsL ℂ V X ℝ ℝ).analyticAt _).comp hA) hψ
  refine ⟨(branch_inner (((J.restrictScalars ℝ).analyticAt _).comp hψ) ha').congr ?_,ψ,hψ,hh⟩
  filter_upwards [hh] with w hw
  change (⟪J (ψ w),A w (ψ w)⟫_ℂ).re = E w
  rw [hw.2.2,inner_smul_right,inner_self_eq_norm_sq_to_K,hw.2.1]
  simp

end GroundBranch

section PeriodicBranch
variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

local notation "P₀" => Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)
local notation "V₂" => H2AsTorus (n+1) q
local notation "J" => H2AsTorus.toL2As (N:=n+1) (q:=q)

private def pureEnergy (v : P₀) :=
  periodicGroundEnergy (n+1) q (toL2Lp v.val hp2.le) w.pot lam

private def pureOp (v : P₀) :=
  hamiltonianH2 (n+1) q hp2.le hp3 v w lam hlam

include hq in
private theorem periodic_branch (v : P₀)
    (hn : IsNonDegenerateGroundState (periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam)) :
    let E := pureEnergy n q hp2 hp3 w lam
    AnalyticAt ℝ E v ∧ ∃ ψ : P₀ → V₂, AnalyticAt ℝ ψ v ∧ ∀ᶠ z in 𝓝 v,
      IsNonDegenerateGroundState (periodicHamiltonian (n+1) q hp2.le hp3 z w lam hlam) ∧
      ‖J (ψ z)‖ = 1 ∧ pureOp n q hp2 hp3 w lam hlam z (ψ z) = (E z:ℂ) • J (ψ z) := by
  intro E
  let H := fun z => periodicHamiltonian (n+1) q hp2.le hp3 z w lam hlam
  let S := fun z => periodicSpectralDecomp (n+1) q hp2.le hp3 z w lam hlam
  have hc : ContinuousAt E v := by
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro f hf
    exact groundEnergy_tendsto_of_weak_Lp0 n q hp2.le hp3 w lam hlam f v
      (fun l => (l.continuous.tendsto _).comp hf)
  refine ground_branch J (H2AsTorus.toL2As_injective (n+1) q)
    (pureOp n q hp2 hp3 w lam hlam) H
    (fun z => periodicHamiltonian_isSelfAdjoint hp2.le hp3 z w lam hlam (n+1) q) ?_
    (thermalPotential (n+1) q hp2.le hp3) v
    (thermalHamiltonian_difference (n+1) q hp2.le hp3 w lam hlam v)
    E hc ?_ hn (fun z => (S z).index) (fun z => (S z).basis) (fun z => (S z).eigval)
    (fun z => (S z).eigvec) (fun z => (S z).basis_eq) ?_ ?_ (S v).finite_below ?_
  · intro z u
    have hu : J u ∈ (H z).domain := by
      rw [periodicHamiltonian_domain_eq_H2As hp2.le hp3 z w lam hlam (n+1) q]
      exact ⟨u,rfl⟩
    exact ⟨hu,rfl⟩
  · intro z
    obtain ⟨u,h,hu⟩ := periodicGroundEnergy_attained (n+1) q hq hp2.le hp3 z w lam hlam
    exact ⟨⟨J u,h⟩,hu⟩
  · exact fun z i => ((S z).eigen_eq i).choose_spec
  · intro i
    exact (periodicGroundEnergy_eq_iInf_eigval (n+1) q hp2.le hp3 v w lam hlam).trans_le
      (ciInf_le (S v).bddBelow i)
  · exact fun z hz => ⟨periodicResolventH2 (n+1) q hp2.le hp3 v w lam hlam z hz,
      periodicResolventH2_toL2 (n+1) q hp2.le hp3 v w lam hlam z hz⟩

end PeriodicBranch

section Response
variable {P X V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

attribute [local instance] branchInner branchTower

/-- Differentiate the eigenvalue equation and the expectation of a shifted perturbation.
A direction with zero density response gives equality in the Rayleigh bound. -/
private theorem ground_response (J A : V →L[ℂ] X) (U : ThermalOperatorFamily P X V)
    (v f : P) (E : P → ℝ) (ψ : P → V) (D : P → W) (L : W →L[ℝ] ℝ)
    (hψ : DifferentiableAt ℝ ψ v) (hE : DifferentiableAt ℝ E v)
    (hD : DifferentiableAt ℝ D v) (hf : fderiv ℝ D v f = 0)
    (he : ∀ᶠ w in 𝓝 v, A (ψ w) + U (w-v) (ψ w) = (E w:ℂ) • J (ψ w))
    (hp : ∀ c : ℝ, ∃ k : ℝ, ∀ᶠ w in 𝓝 v,
      (⟪J (ψ w),(U f - (c:ℂ) • J) (ψ w)⟫_ℂ).re = L (D w) + k)
    (hs : ∀ c : ℝ, ∀ x y, ⟪J x,(U f - (c:ℂ) • J) y⟫_ℂ = ⟪(U f - (c:ℂ) • J) x,J y⟫_ℂ)
    (hr : ∀ u, (⟪J u,A u⟫_ℂ).re = E v * ‖J u‖^2 → A u = (E v:ℂ) • J u) :
    U f (ψ v) = (↑(fderiv ℝ E v f) : ℂ) • J (ψ v) := by
  let η := fderiv ℝ ψ v f
  let c := fderiv ℝ E v f
  let B := U f - (c:ℂ) • J
  have hj := (J.restrictScalars ℝ).hasFDerivAt.comp v hψ.hasFDerivAt
  have ha := (A.restrictScalars ℝ).hasFDerivAt.comp v hψ.hasFDerivAt
  have hu := ((ContinuousLinearMap.restrictScalarsL ℂ V X ℝ ℝ).comp U).hasFDerivAt.comp v
    ((hasFDerivAt_id (𝕜:=ℝ) v).sub_const v)
  have hk := Complex.ofRealCLM.hasFDerivAt.comp v hE.hasFDerivAt
  have eq := DFunLike.congr_fun ((ha.add (hu.clm_apply hψ.hasFDerivAt)).unique
    ((hk.fun_smul hj).congr_of_eventuallyEq he)) f
  have hlin : A η + U f (ψ v) = (E v:ℂ) • J η + (c:ℂ) • J (ψ v) := by
    change A η + (U (v-v) η + U f (ψ v)) = (E v:ℂ) • J η + (c:ℂ) • J (ψ v) at eq
    simpa only [sub_self,map_zero,zero_apply,zero_add] using eq
  have hb : A η + B (ψ v) = (E v:ℂ) • J η := by
    change A η + (U f (ψ v) - (c:ℂ) • J (ψ v)) = _
    rw [← add_sub_assoc,hlin,add_sub_cancel_right]
  obtain ⟨k,hk'⟩ := hp c
  have hq := (B.restrictScalars ℝ).hasFDerivAt.comp v hψ.hasFDerivAt
  have h' := DFunLike.congr_fun ((Complex.reCLM.hasFDerivAt.comp v (hj.inner ℂ hq)).unique
    (((L.hasFDerivAt.comp v hD.hasFDerivAt).add_const k).congr_of_eventuallyEq hk')) f
  change (⟪J (ψ v), B η⟫_ℂ + ⟪J η,B (ψ v)⟫_ℂ).re = L (fderiv ℝ D v f) at h'
  have hsym : ⟪J (ψ v), B η⟫_ℂ = ⟪B (ψ v), J η⟫_ℂ := hs c _ _
  rw [hf,map_zero,hsym,Complex.add_re,← inner_conj_symm (𝕜:=ℂ) (B (ψ v)) (J η),Complex.conj_re] at h'
  have hz : (⟪J η,B (ψ v)⟫_ℂ).re = 0 := by linarith
  have h0 := congrArg (fun x => (⟪J η,x⟫_ℂ).re) hb
  simp only [inner_add_right,Complex.add_re,hz,add_zero,inner_smul_right,
    inner_self_eq_norm_sq_to_K] at h0
  have hη := hr η (by
    change (⟪J η,A η⟫_ℂ).re = ((E v:ℂ) * (‖J η‖:ℂ)^2).re at h0
    rwa [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at h0)
  rw [hη] at hb
  exact sub_eq_zero.mp (add_left_cancel (hb.trans (add_zero _).symm))

end Response

section PureSource

variable {P Y V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

private def SourceForm (S : P → V → Y) : Prop :=
  ∃ Q : P → V →L[ℝ] V →L[ℝ] Y, AnalyticOnNhd ℝ Q Set.univ ∧
    (∀ v f, fderiv ℝ Q v f = Q (v+f) - Q v) ∧ (∀ v x, Q v x x = S v x) ∧
    ∀ v x, IsCompactOperator (Q v x + (Q v).flip x)

/-- Separate variation of the potential from the compact variation of the orbital. -/
private theorem source_calculus (S : P → V → Y) (h : SourceForm S)
    (v : P) (ψ : P → V) (hψ : AnalyticAt ℝ ψ v) :
    AnalyticAt ℝ (fun w => S w (ψ w)) v ∧
    ∃ K : P →L[ℝ] Y, IsCompactOperator K ∧ ∀ f,
      fderiv ℝ (fun w => S w (ψ w)) v f = S (v+f) (ψ v) - S v (ψ v) + K f := by
  obtain ⟨Q,hQ,hd,hs,hc⟩ := h
  have ha := hQ v (Set.mem_univ _)
  have he : (fun w => S w (ψ w)) = fun w => Q w (ψ w) (ψ w) := funext fun w => (hs w _).symm
  rw [he]
  refine ⟨thermalAnalytic_apply (thermalAnalytic_apply ha hψ) hψ,
    (Q v (ψ v) + (Q v).flip (ψ v)).comp (fderiv ℝ ψ v),
    (hc v _).comp_clm _,fun f => ?_⟩
  have hp := hψ.differentiableAt.hasFDerivAt
  rw [((ha.differentiableAt.hasFDerivAt.clm_apply hp).clm_apply hp).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
    sub_apply,hd,hs]
  abel

private theorem energy_calculus (S : ℝ → P → V → Y) (h : ∀ t, SourceForm (S t))
    (hs : ∀ t w u, S t w u = S 0 w u + t • (S 1 w u - S 0 w u))
    (v : P) (E : P → ℝ) (ψ : P → V) (he : AnalyticAt ℝ E v) (hψ : AnalyticAt ℝ ψ v) :
    AnalyticAt ℝ (fun w => S (E w) w (ψ w)) v ∧
    ∃ K : P →L[ℝ] Y, IsCompactOperator K ∧ ∀ f,
      fderiv ℝ (fun w => S (E w) w (ψ w)) v f =
        S (E v) (v+f) (ψ v) - S (E v) v (ψ v) + K f := by
  let D t := fun w => S t w (ψ w)
  let G := fun w => D 1 w - D 0 w
  have ha (t) : AnalyticAt ℝ (D t) v := (source_calculus _ (h t) v ψ hψ).1
  have hg : AnalyticAt ℝ G v := (ha 1).sub (ha 0)
  have hh : (fun w => S (E w) w (ψ w)) = fun w => D (E v) w + (E w - E v) • G w := by
    funext w
    dsimp only [D,G]
    rw [hs (E w),hs (E v),sub_smul]
    abel
  obtain ⟨K,hK,hk⟩ := (source_calculus _ (h (E v)) v ψ hψ).2
  rw [hh]
  have hf := he.differentiableAt.hasFDerivAt.sub_const (E v)
  have hc : IsCompactOperator ((fderiv ℝ E v).smulRight (G v)) :=
    (isCompactOperator_of_locallyCompactSpace_dom (fderiv ℝ E v)).clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (G v))
  refine ⟨(ha _).add ((he.sub analyticAt_const).smul hg) ,K + (fderiv ℝ E v).smulRight (G v),hK.add hc, fun f => ?_⟩
  have hh' := ((ha (E v)).differentiableAt.hasFDerivAt.add (hf.fun_smul hg.differentiableAt.hasFDerivAt)).fderiv
  change fderiv ℝ (D (E v) + fun w => (E w - E v) • G w) v f = _
  rw [hh']
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,sub_self,zero_smul,
    zero_add,D,hk,add_assoc]

private theorem source_of_forms [CompleteSpace P] [CompleteSpace V] [CompleteSpace Y] {ι : Type}
    (c : ι → Y →L[ℝ] ℝ) (sep : ∀ a b, (∀ i, c i a = c i b) → a = b) (S : P → V → Y)
    (hf : ∀ v, ∃ Q : V →L[ℝ] V →L[ℝ] Y, ∀ x, Q x x = S v x)
    (ha : ∀ i x, ∃ L : P →L[ℝ] ℝ, ∀ v, c i (S v x) = c i (S 0 x) + L v)
    (hd : ∀ v, v ∈ closure {z | ∀ Q : V →L[ℝ] V →L[ℝ] Y, (∀ x, Q x x = S z x) →
      ∀ u, IsCompactOperator (Q u + Q.flip u)}) : SourceForm S := by
  obtain ⟨A,T,hT⟩ := thermalLiftAffineQuadratic c sep S (fun v j => by
    obtain ⟨D,hD⟩ := hf v
    exact ⟨(ContinuousLinearMap.compL ℝ V Y ℝ (c j)).comp D,
      fun u => congrArg (c j) (hD u).symm⟩) ha
  let Q := fun v => A + T v
  have hQ (v u) : Q v u u = S v u := (hT v u).symm
  refine ⟨Q,fun v _ => analyticAt_const.add (ContinuousLinearMap.analyticAt (𝕜:=ℝ)
    (E:=P) (F:=V →L[ℝ] V →L[ℝ] Y) T v),fun v f => ?_,hQ,fun v u => ?_⟩
  · exact thermalAffine_comp (ContinuousLinearMap.id ℝ _) A T v f
  have hc : Continuous Q := continuous_const.add T.continuous
  have ht : Continuous (fun z => Q z u + (Q z).flip u) :=
    (hc.clm_apply continuous_const).add
      ((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp hc |>.clm_apply continuous_const)
  refine closure_minimal ?_
    (isClosed_setOfPred_isCompactOperator.preimage ht) (hd v)
  intro z hz
  exact hz (Q z) (hQ z) u

end PureSource

section OrbitalCompact
attribute [local instance 5000] thermalH2ModReal
attribute [local instance] thermalFactLow
variable (n q : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

private theorem orbital_source_form (E : ℝ) :
    SourceForm (thermalSourceLp n q hp2 hp3 w lam hlam E) := by
  refine source_of_forms (thermalTest p)
    (thermalTest_sep ((by norm_num : (1:ℝ≥0∞)<2).trans_le hp2) (ne_top_of_lt hp3))
    (thermalSourceLp n q hp2 hp3 w lam hlam E)
    (fun v => thermalSource_form n q hp2 hp3 w lam hlam v E)
    (thermalTest_affine n q hp2 hp3 w lam hlam E) ?_
  intro v
  obtain ⟨r,hpr,hr3⟩ := exists_between hp3
  let : Fact (1 ≤ r) := ⟨(one_le_two.trans hp2).trans hpr.le⟩
  refine closure_mono ?_
    (thermalHigh_approx (ne_top_of_lt hp3) (ne_top_of_lt hr3) v)
  rintro x ⟨z,hz⟩ Q hQ u
  obtain ⟨D,hD⟩ := thermalSource_form n q (hp2.trans hpr.le) hr3 w lam hlam z E
  obtain ⟨B,hB,hb⟩ := thermalSource_low n q hp2 hp3 w lam hlam x E u
  exact thermalInterpolate_diag hp2 hpr Q D hQ hD u B hB hb
    (thermalSource_transfer n q hp2 hp3 (hp2.trans hpr.le) hr3 w lam hlam x z hz E)

end OrbitalCompact

section DensityCoordinates

variable {n q : ℕ} {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)}

local notation "P₀" => Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)
local notation "W₀" => PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)
local notation "V₂" => H2AsTorus (n+1) q
local notation "J" => H2AsTorus.toL2As (N:=n+1) (q:=q)
local notation "H" => periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam
local notation "E" => pureEnergy n q hp2 hp3 w lam
local notation "A" => pureOp n q hp2 hp3 w lam hlam
local notation "D" => centeredPureStateMap n q hp2 hp3 w lam hlam
local notation "U" => nonDegeneratePotentialSet n q hp2 hp3 w lam hlam
local notation "ρ" => periodicDensity (n:=n) (q:=q)
local notation "c₀" => constW2p (((n+1 : ℕ) : ℝ)/torusVol)
local notation "S" => thermalSourceLp n q hp2.le hp3 w lam hlam

private theorem state_rep (hq : 0 < q) (hv : v ∈ U) :
    ∃ Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3]
        (PeriodicW2p.toLp ((D v).val + c₀) : Torus3 → ℝ) := by
  obtain ⟨_,_,u,⟨hu,e,he⟩,hd⟩ := centeredPureStateMap_spec hv
  obtain ⟨_,_,hz⟩ := periodicGroundEnergy_attained (n+1) q hq hp2.le hp3 v w lam hlam
  obtain rfl := lowest_eq hz he
  refine ⟨oneState (n:=n) (q:=q) (hp2:=hp2) u hu he, ?_⟩
  rw [oneState_density]
  exact hd

private theorem unique_coordinate (hq : 0 < q) (hv : v ∈ U)
    (u : V₂) (hu : J u ∈ (H).domain) (h : IsGroundEigenstateAt H (E v) ⟨J u,hu⟩)
    (y : W₀) (hy : ρ (J u) =ᵐ[lebesgueTorus3]
      (PeriodicW2p.toLp (y.val + c₀) : Torus3 → ℝ)) : D v = y := by
  obtain ⟨Γ,hΓ⟩ := state_rep hq hv
  have hs := (centeredPureStateMap_spec hv).1
  have hh := simple_density (hp2:=hp2) hs u hu h Γ
  exact centered_ext (x:=D v) (y:=y) (c:=((n+1:ℕ):ℝ)/torusVol) (hΓ.symm.trans (hh.trans hy))

set_option maxHeartbeats 4200000 in
private theorem orbital_coordinate [Fact (1 ≤ p)] (hq : 0 < q)
    (u : V₂) (hn : ‖J u‖ = 1) (he : A v u = (E v:ℂ) • J u)
    (T : Lp ℝ p lebesgueTorus3 →L[ℝ] P₀) (hT : ∀ x : P₀, T x.val = x) :
    let L := negHalfLaplacianCLE (lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2) (ne_top_of_lt hp3)
    let y := L.symm (T (S (E v) v u))
    (L y).val = S (E v) v u ∧
      ρ (J u) =ᵐ[lebesgueTorus3] (PeriodicW2p.toLp (y.val + c₀) : Torus3 → ℝ) ∧
      ∃ h : J u ∈ (H).domain, IsGroundEigenstateAt H (E v) ⟨J u,h⟩ := by
  intro L y
  have hu : J u ∈ (H).domain := by
    rw [periodicHamiltonian_domain_eq_H2As hp2.le hp3 v w lam hlam (n+1) q]
    exact ⟨u,rfl⟩
  have hg := (periodicGroundEnergy_attained (n+1) q hq hp2.le hp3 v w lam hlam).choose_spec.choose_spec
  have hh : IsGroundEigenstateAt H (E v) ⟨J u,hu⟩ := ⟨hn,hg.2.1,he⟩
  let g := eigenstateDensitySource (n:=n) (q:=q) hp2.le hp3 v w lam hlam (E v) u ⟨hu,he⟩
  have hy : y = L.symm g := congrArg L.symm (hT g)
  refine ⟨?_,?_,hu,hh⟩
  · exact congrArg Subtype.val ((congrArg L hy).trans (L.apply_symm_apply g))
  let Γ := oneState (n:=n) (q:=q) (hp2:=hp2) u hu hh
  have hd := (groundEnsembleDensityW2p_ae_eq Γ).symm
  have heq : groundEnsembleDensityW2p Γ = y.val + c₀ := by
    change (L.symm (∑' _ : Unit, (1:ℝ) • g)).val + c₀ = _
    have hsum : (∑' _ : Unit, (1:ℝ) • g) = g := by simp
    exact congrArg (fun x : W₀ => x.val + c₀) ((congrArg L.symm hsum).trans hy.symm)
  have hρ : groundEnsembleDensity Γ = ρ (J u) :=
    oneState_density (n:=n) (q:=q) (hp2:=hp2) u hu hh
  exact (Filter.EventuallyEq.of_eq hρ.symm).trans (hd.trans
    (Filter.EventuallyEq.of_eq (congrArg (fun x => (PeriodicW2p.toLp x : Torus3 → ℝ)) heq)))

set_option maxHeartbeats 3200000 in
private theorem orbital_match [Fact (1 ≤ p)] (hq : 0 < q)
    (T : Lp ℝ p lebesgueTorus3 →L[ℝ] P₀) (hT : ∀ x : P₀, T x.val = x)
    (u : V₂) (hs : IsNonDegenerateGroundState H)
    (hn : ‖J u‖ = 1) (he : A v u = (E v:ℂ) • J u) :
    let L := negHalfLaplacianCLE (lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2) (ne_top_of_lt hp3)
    let y := L.symm (T (S (E v) v u))
    (y ∈ centeredDensityConeWPlus p hp2 hp3 (n+1) → v ∈ U) ∧
    (v ∈ U → y = D v ∧
      ρ (J u) =ᵐ[lebesgueTorus3] (PeriodicW2p.toLp ((D v).val + c₀) : Torus3 → ℝ) ∧
      (L (D v)).val = S (E v) v u) := by
  intro L y
  have h := orbital_coordinate (n:=n) (q:=q) (hp2:=hp2) (hp3:=hp3)
    (w:=w) (hlam:=hlam) (v:=v) hq u hn he T hT
  have hu := h.2.2.choose
  have hg := h.2.2.choose_spec
  constructor
  · intro hy
    have hm : y.val + c₀ ∈ DensityConeWPlus p hp2 hp3 (n+1) := by
      rw [densityConeWPlus_eq_image]
      exact ⟨y,hy,rfl⟩
    exact ⟨u,y.val + c₀,hs,⟨hu,E v,hg⟩,hm,h.2.1⟩
  · intro hv
    have eq : y = D v := (unique_coordinate hq hv u hu hg y h.2.1).symm
    have ht := congrArg (fun z : W₀ => (PeriodicW2p.toLp (z.val + c₀) : Torus3 → ℝ)) eq
    exact ⟨eq,h.2.1.trans (Filter.EventuallyEq.of_eq ht),
      (congrArg (fun z : W₀ => (L z).val) eq.symm).trans h.1⟩

set_option maxHeartbeats 4600000 in
private theorem pure_analytic (hq : 0 < q) (hv : v ∈ U) :
    U ∈ 𝓝 v ∧ AnalyticAt ℝ D v ∧ AnalyticAt ℝ E v ∧
    ∃ ψ : P₀ → V₂, AnalyticAt ℝ ψ v ∧ ∀ᶠ z in 𝓝 v,
      ‖J (ψ z)‖ = 1 ∧ A z (ψ z) = (E z:ℂ) • J (ψ z) ∧
      ρ (J (ψ z)) =ᵐ[lebesgueTorus3] (PeriodicW2p.toLp ((D z).val + c₀) : Torus3 → ℝ) ∧
      (negHalfLaplacianCLE (lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2) (ne_top_of_lt hp3) (D z)).val =
        S (E z) z (ψ z) := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let L := negHalfLaplacianCLE (lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2) (ne_top_of_lt hp3)
  have spec := centeredPureStateMap_spec hv
  have hv' := spec.2.1
  have branch := periodic_branch n q hq hp2 hp3 w lam hlam v spec.1
  have hE := branch.1
  let ψ := branch.2.choose
  have hψ : AnalyticAt ℝ ψ v := branch.2.choose_spec.1
  have hg := branch.2.choose_spec.2
  obtain ⟨T,hT⟩ := thermalProjection (integralTorus3CLM p (ne_top_of_lt hp3))
    (Lp.const p lebesgueTorus3 torusVol⁻¹) (thermalUnitIntegral p (ne_top_of_lt hp3))
  let y := fun z => L.symm (T (S (E z) z (ψ z)))
  have ha : AnalyticAt ℝ y v := (L.symm.analyticAt _).comp ((T.analyticAt _).comp
    (energy_calculus S (orbital_source_form n q hp2.le hp3 w lam hlam)
      (thermalSource_energy n q hp2.le hp3 w lam hlam) v E ψ hE hψ).1)
  have matchAt := fun (z : P₀) => orbital_match (n:=n) (q:=q) (hp2:=hp2) (hp3:=hp3)
    (w:=w) (hlam:=hlam) (v:=z) hq T hT (ψ z)
  have h := hg.self_of_nhds
  have hy : y v = D v := ((matchAt v h.1 h.2.1 h.2.2).2 hv).1
  have hp := ha.continuousAt.eventually ((isOpen_centeredDensityConeWPlus p hp2 hp3 (n+1)).eventually_mem
    (hy.symm ▸ hv' : y v ∈ centeredDensityConeWPlus p hp2 hp3 (n+1)))
  have hu' : ∀ᶠ z in 𝓝 v, z ∈ U ∧ y z = D z := by
    filter_upwards [hg,hp] with z hz hz'
    have hc := matchAt z hz.1 hz.2.1 hz.2.2
    have hm := hc.1 hz'
    exact ⟨hm,(hc.2 hm).1⟩
  refine ⟨hu'.mono (fun _ h => h.1),ha.congr (hu'.mono fun _ h => h.2),hE,ψ,hψ,?_⟩
  filter_upwards [hg,hu'] with z hz hz'
  exact ⟨hz.2.1,hz.2.2,((matchAt z hz.1 hz.2.1 hz.2.2).2 hz'.1).2⟩

private theorem pairing_shift {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (j t : B →L[ℂ] X)
    (u : B) (hu : ‖j u‖ = 1) (c a b : ℝ)
    (h : (⟪j u,t u⟫_ℂ).re = a + b) :
    (⟪j u,(t - (c:ℂ) • j) u⟫_ℂ).re = a + (b - c) := by
  have hi : ⟪j u,j u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu]; simp
  rw [sub_apply,smul_apply,inner_sub_right,inner_smul_right,hi,mul_one,Complex.sub_re,h,
    Complex.ofReal_re,add_sub_assoc]

private theorem shifted_pairing (u : V₂) (f : P₀) (c : ℝ)
    (hn : ‖J u‖ = 1) (y : W₀)
    (hy : ρ (J u) =ᵐ[lebesgueTorus3] (PeriodicW2p.toLp (y.val + c₀) : Torus3 → ℝ)) :
    letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
    (⟪J u,(thermalPotential (n+1) q hp2.le hp3 f - (c:ℂ) • J) u⟫_ℂ).re =
      thermalDensityPairing hp2 hp3 f y + (thermalLpPairing hp2.le hp3 f
        (PeriodicW2p.toLp (p:=p) (hp1:=(lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2))
          (hptop:=ne_top_of_lt hp3) c₀) - c) := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let C : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2) (ne_top_of_lt hp3) := c₀
  let M := thermalLpPairing hp2.le hp3 f
  have hd : (⟪J u,thermalPotential (n+1) q hp2.le hp3 f u⟫_ℂ).re =
      M y.val.toLp + M C.toLp := by
    refine Eq.trans ?_ (map_add M y.val.toLp C.toLp)
    exact (thermalPotential_pairing n q hp2.le hp3 f u).trans
      ((integral_congr_ae (hy.mono (fun x hx => congrArg (f.val x * ·) hx))).trans
        (thermalLpPairing_apply hp2.le hp3 f (y.val.toLp + C.toLp)).symm)
  exact pairing_shift J (thermalPotential (n+1) q hp2.le hp3 f) u hn c _ _ hd

private theorem ucp_direction
    (hucp : HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (u : V₂) (hu : J u ∈ (H).domain) (hn : ‖J u‖ = 1)
    (he : A v u = (E v:ℂ) • J u) (f : P₀) (c : ℝ)
    (hf : thermalPotential (n+1) q hp2.le hp3 f u = (c:ℂ) • J u) : f = 0 := by
  have hne : u ≠ 0 := by
    intro h
    exact (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) (congrArg J h)
  have hσ := (hucp (E v) u hne ⟨hu,he⟩).choose_spec
  have ha := thermalPotential_ae (n+1) q hp2.le hp3 f u
  have eq := congrArg (fun x : L2AsTorus (n+1) q => (x.val : Torus3N (n+1) → SpinSpace (n+1) q)) hf
  have hd := (Filter.EventuallyEq.of_eq eq.symm).trans ha
  apply thermalSum_const n f c
  filter_upwards [hd,Lp.coeFn_smul (c : ℂ) (J u).val,hσ] with X hX hc hs
  have hn' : (J u).val X ≠ 0 :=
    fun hh => hs (congrArg (fun s : SpinSpace (n+1) q => s (hucp (E v) u hne ⟨hu,he⟩).choose) hh)
  exact Complex.ofReal_injective ((smul_left_inj hn').mp (hX.symm.trans hc))

private theorem pure_rayleigh (u : V₂) (he : (⟪J u,A v u⟫_ℂ).re = E v * ‖J u‖^2) :
    A v u = (E v:ℂ) • J u := by
  have hm : J u ∈ (H).domain := by
    rw [periodicHamiltonian_domain_eq_H2As hp2.le hp3 v w lam hlam (n+1) q]
    exact ⟨u,rfl⟩
  let s := periodicSpectralDecomp (n+1) q hp2.le hp3 v w lam hlam
  have hl (i) : E v ≤ s.eigval i :=
    (periodicGroundEnergy_eq_iInf_eigval (n+1) q hp2.le hp3 v w lam hlam).trans_le
      (ciInf_le s.bddBelow i)
  exact eigen_of_rayleigh_eq
    (periodicHamiltonian_isSelfAdjoint hp2.le hp3 v w lam hlam (n+1) q).isFormalAdjoint
    s.basis s.eigval s.hasEigenvector hl ⟨J u,hm⟩ he

set_option maxHeartbeats 4800000 in
private theorem pure_injective_derivative (hq : 0 < q) (hv : v ∈ U)
    (hucp : HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam) :
    Function.Injective (fderiv ℝ D v) := by
  have analytic := pure_analytic hq hv
  have hD := analytic.2.1
  have hE := analytic.2.2.1
  let ψ := analytic.2.2.2.choose
  have hψ : AnalyticAt ℝ ψ v := analytic.2.2.2.choose_spec.1
  have h := analytic.2.2.2.choose_spec.2
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let T := thermalPotential (n+1) q hp2.le hp3
  have hm (u : V₂) : J u ∈ (H).domain := by
    rw [periodicHamiltonian_domain_eq_H2As hp2.le hp3 v w lam hlam (n+1) q]
    exact ⟨u,rfl⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h0 := h.self_of_nhds
  let c := fderiv ℝ E v f
  have he : T f (ψ v) = (c : ℂ) • J (ψ v) := by
    refine ground_response J (A v) T v f E ψ D (thermalDensityPairing hp2 hp3 f)
      hψ.differentiableAt hE.differentiableAt hD.differentiableAt hf ?_ ?_
      (thermalPotential_symmetric (n+1) q hp2.le hp3 f)
      (pure_rayleigh (n:=n) (q:=q) (hp2:=hp2) (hp3:=hp3) (v:=v) (w:=w) (hlam:=hlam))
    · filter_upwards [h] with z hz
      have hd : A z (ψ z) - A v (ψ z) = T (z-v) (ψ z) :=
        thermalHamiltonian_difference (n+1) q hp2.le hp3 w lam hlam v z (ψ z)
      exact (sub_eq_iff_eq_add'.mp hd).symm.trans hz.2.1
    · intro a
      let C : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2) (ne_top_of_lt hp3) := c₀
      exact ⟨thermalLpPairing hp2.le hp3 f C.toLp - a,h.mono fun z hz =>
        shifted_pairing (n:=n) (q:=q) (hp2:=hp2) (hp3:=hp3) (ψ z) f a hz.1 (D z) hz.2.2.1⟩
  exact ucp_direction hucp (ψ v) (hm _) h0.1 h0.2.1 f c he

end DensityCoordinates

section PureFredholm
local instance : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- Extend the response to the ambient space before applying the index-zero criterion. -/
private theorem inverse_of_principal {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (I : Y →L[ℝ] ℝ) (e : Y) (he : I e = 1) (L : W ≃L[ℝ] I.ker)
    (D : I.ker → W) (v : I.ker) (hD : AnalyticAt ℝ D v)
    (hi : Function.Injective (fderiv ℝ D v))
    (S : I.ker → Y) (hs : ∀ᶠ z in 𝓝 v, (L (D z)).val = S z)
    (M : Y →L[ℝ] Y) (hm : Function.Bijective M)
    (K : I.ker →L[ℝ] Y) (hk : IsCompactOperator K)
    (h : ∀ f, -(fderiv ℝ S v f) = M f.val + K f) :
    ∃ a : I.ker ≃L[ℝ] W, fderiv ℝ D v = a.toContinuousLinearMap := by
  let T := fderiv ℝ D v
  have hd := ((I.ker.subtypeL.comp L.toContinuousLinearMap).hasFDerivAt.comp v
    hD.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (show S =ᶠ[𝓝 v] _ from hs.mono fun _ h => h.symm)
  have hb := thermalFredholm_restriction I e he L T M hm
    (thermalExtension_compact I e he L T M K hk (by
      intro f
      rw [map_neg]
      have hh := h f
      rw [hd.fderiv] at hh
      exact hh)) hi
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2),rfl⟩

variable (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))
local notation "P₀" => Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)
local notation "W₀" => PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)
local notation "J" => H2AsTorus.toL2As (N:=n+1) (q:=q)
local notation "E" => pureEnergy n q hp2 hp3 w lam
local notation "D" => centeredPureStateMap n q hp2 hp3 w lam hlam
local notation "U" => nonDegeneratePotentialSet n q hp2 hp3 w lam hlam
local notation "S" => thermalSourceLp n q hp2.le hp3 w lam hlam

/-- The external field contributes multiplication by twice the density and a compact
integral operator with the two-particle density as its kernel. -/
private theorem external_kernel [Fact (1 ≤ p)] (r : C(Torus3,ℝ))
    (d : Torus3 → ℝ) (hr : ⇑r =ᵐ[lebesgueTorus3] d)
    (k : Torus3 × Torus3 → ℝ) (hk : MemLp k 3 (lebesgueTorus3.prod lebesgueTorus3))
    (G : P₀ → Lp ℝ p lebesgueTorus3) (g : P₀ → Torus3 → ℝ)
    (ha : ∀ z, ⇑(G z) =ᵐ[lebesgueTorus3] g z)
    (h : ∀ f : P₀, ∀ᵐ x ∂lebesgueTorus3, g v x - g (v+f) x =
      2 * f.val x * d x + 2 * ∫ y, f.val y * k (x,y) ∂lebesgueTorus3) :
    ∃ K : P₀ →L[ℝ] Lp ℝ p lebesgueTorus3, IsCompactOperator K ∧ ∀ f,
      G v - G (v+f) = thermalMultiplier p (2 • r) f.val + K f := by
  obtain ⟨T,hT,_⟩ := thermalKernel_operator k hk
  let R := (Lp.ofExponentLEL ℝ ℝ (ν:=lebesgueTorus3) hp2.le).comp
    (Lp0Submodule p (ne_top_of_lt hp3)).subtypeL
  let K := ((Lp.ofExponentLEL ℝ ℝ hp3.le).comp T).comp R
  have hc : IsCompactOperator K := (thermalKernel_lower k hk T hT hp2 hp3).comp_clm R
  refine ⟨K+K,hc.add hc,fun f => ?_⟩
  have he : ⇑(R f) = ⇑f.val := Lp.coeFn_ofExponentLEL (𝕜:=ℝ) hp2.le f.val
  have hK : ⇑(K f) =ᵐ[lebesgueTorus3]
      fun x => ∫ y, f.val y * k (x,y) ∂lebesgueTorus3 := by
    have ht := hT (R f)
    rw [he] at ht
    simp only [K, ContinuousLinearMap.comp_apply, Lp.coeFn_ofExponentLEL]
    exact ht
  let M := thermalMultiplier p (2 • r)
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (G v) (G (v+f)),ha v,ha (v+f),
    Lp.coeFn_add (M f.val) (K f+K f),Lp.coeFn_add (K f) (K f),hK,hr,
    thermalMultiplier_ae (2 • r) f.val,h f] with x hs h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change (G v - G (v+f)) x = (M f.val + (K f + K f)) x
  change M f.val x = (2:ℕ) • r x * f.val x at h₇
  rw [hs,Pi.sub_apply,h₁,h₂,h₈,h₃,Pi.add_apply,h₇,two_smul,h₆,h₄,Pi.add_apply,h₅]
  rw [← two_mul,← two_mul,mul_right_comm (2:ℝ) (f.val x)]

private theorem orbital_external [Fact (1 ≤ p)] (t : ℝ) (u : H2AsTorus (n+1) q)
    (r : C(Torus3,ℝ)) (hr : ⇑r =ᵐ[lebesgueTorus3] periodicDensity (n:=n) (q:=q) (J u)) :
    ∃ K : P₀ →L[ℝ] Lp ℝ p lebesgueTorus3, IsCompactOperator K ∧ ∀ f,
      S t v u - S t (v+f) u = thermalMultiplier p (2 • r) f.val + K f := by
  let k := periodicPairDensity (N:=n+1) (q:=q) (J u)
  have hk : MemLp k 3 (lebesgueTorus3.prod lebesgueTorus3) :=
    (periodicPairDensity_memLp3 (N:=n+1) (q:=q) u).1
  exact external_kernel hp2 hp3 v r _ hr k hk (fun z => S t z u)
    (fun z => densityIdentityRHS n q hp2.le hp3 z w lam hlam t u)
    (fun z => (densityIdentityRHS_memLp n q hp2.le hp3 z w lam hlam t u).coeFn_toLp)
    (fun f => thermalExternal_identity n q hp2.le hp3 w lam hlam v f t u)

set_option maxHeartbeats 3500000 in
private theorem pure_isEquiv (hq : 0 < q) (hv : v ∈ U)
    (hucp : HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam) :
    ∃ e : P₀ ≃L[ℝ] W₀, fderiv ℝ D v = e.toContinuousLinearMap := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
  let ht := ne_top_of_lt hp3
  have analytic := pure_analytic hq hv
  have hD := analytic.2.1
  have hE := analytic.2.2.1
  let ψ := analytic.2.2.2.choose
  have hψ : AnalyticAt ℝ ψ v := analytic.2.2.2.choose_spec.1
  have h := analytic.2.2.2.choose_spec.2
  have h0 := h.self_of_nhds
  obtain ⟨_,K,hK,hk⟩ := energy_calculus S (orbital_source_form n q hp2.le hp3 w lam hlam)
    (thermalSource_energy n q hp2.le hp3 w lam hlam) v E ψ hE hψ
  let z : PeriodicW2p p hp ht := (D v).val + constW2p (((n+1:ℕ):ℝ)/torusVol)
  let r := z.contRep hp2
  have hr : 0 < sInf (Set.range r) := (centeredPureStateMap_spec hv).2.1
  have hm : Function.Bijective (thermalMultiplier p (2 • r)) := by
    apply thermalMultiplier_bijective
    intro x
    have hpos := hr.trans_le (csInf_le (isCompact_range r.continuous).bddBelow ⟨x,rfl⟩)
    change (2:ℕ) • r x ≠ 0
    rw [two_smul]
    exact (add_pos hpos hpos).ne'
  obtain ⟨B,hB,hb⟩ := orbital_external n q hp2 hp3 w lam hlam v (E v) (ψ v) r
    ((z.contRep_ae_eq hp2).trans h0.2.2.1.symm)
  refine inverse_of_principal (integralTorus3CLM p ht) _ (thermalUnitIntegral p ht)
    (negHalfLaplacianCLE hp ht) D v hD (pure_injective_derivative hq hv hucp)
    (fun z => S (E z) z (ψ z)) (h.mono fun _ hz => hz.2.2.2) _ hm (B-K) (hB.sub hK) ?_
  intro f
  have algebra {Y : Type} [AddCommGroup Y] {a b c d e k : Y}
      (hx : a = b - c + k) (hy : c - b = d + e) : -a = d + (e - k) := by
    rw [hx,neg_add,neg_sub,hy]
    abel
  exact algebra (hk f) (hb f)

end PureFredholm

section RelativeTopology

private theorem translated_image_open {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {U : Set P} {W : Set Y} {F : P → X} (L : X → Y) (hL : Topology.IsEmbedding L)
    (hw : W ⊆ Set.range L) (hu : IsOpen U) (ha : AnalyticOnNhd ℝ F U)
    (hi : ∀ x ∈ U, ∃ e : P ≃L[ℝ] X, fderiv ℝ F x = e.toContinuousLinearMap) :
    ∃ O : Set Y, IsOpen O ∧
      {y | y ∈ W ∧ ∃ x ∈ U, L (F x) = y} = W ∩ O := by
  have ho : IsOpen (F '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,he⟩ := hi x hx
    have hd : HasStrictFDerivAt F e.toContinuousLinearMap x :=
      he ▸ (ha x hx).hasStrictFDerivAt
    rw [← hd.map_nhds_eq_of_equiv]
    exact Filter.mem_map.mpr ((hu.eventually_mem hx).mono fun y hy => ⟨y,hy,rfl⟩)
  obtain ⟨O,hO,he⟩ := hL.isInducing.isOpen_iff.mp ho
  refine ⟨O,hO,?_⟩
  ext y
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨hy,show F x ∈ L ⁻¹' O by rw [he]; exact ⟨x,hx,rfl⟩⟩
  · rintro ⟨hy,ho⟩
    obtain ⟨z,rfl⟩ := hw hy
    obtain ⟨x,hx,hz⟩ := (show z ∈ F '' U by rw [← he]; exact ho)
    exact ⟨hy,x,hx,congrArg L hz⟩

private theorem relative_region {Y : Type} [TopologicalSpace Y] {V W D : Set Y}
    (ho : IsOpen (Subtype.val ⁻¹' V : Set ↥W))
    (hf : frontier (Subtype.val ⁻¹' V : Set ↥W) ⊆ (Subtype.val ⁻¹' D : Set ↥W))
    (O : Set Y) (hc : IsConnected O) (hs : O ⊆ W \ D) (hn : (O ∩ V).Nonempty) :
    O ⊆ V := by
  let i : O → W := fun x => ⟨x.val,(hs x.property).1⟩
  let : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have h := isPreconnected_range hi
  suffices Set.range i ⊆ (Subtype.val ⁻¹' V : Set ↥W) from
    fun x hx => this (Set.mem_range_self (f:=i) (⟨x,hx⟩ : O))
  apply h.subset_of_closure_inter_subset ho
  · obtain ⟨x,hx,hv⟩ := hn
    exact ⟨i ⟨x,hx⟩,Set.mem_range_self _,hv⟩
  rintro _ ⟨hcl,x,rfl⟩
  by_contra hnv
  rw [ho.frontier_eq] at hf
  exact (hs x.property).2 (hf ⟨hcl,hnv⟩)

end RelativeTopology

set_option maxHeartbeats 4200000 in
theorem theorem_8B3_boundary_and_connected_surjectivity
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam) :
    let U := nonDegeneratePotentialSet n q hp2 hp3 w lam hlam
    let V := nonDegenerateDensitySet n q hp2 hp3 w lam hlam
    let W := DensityConeWPlus p hp2 hp3 (n + 1)
    let D := degenerateDensitySet n q hp2 hp3 w lam hlam
    IsOpen U ∧
    AnalyticOnNhd ℝ (centeredPureStateMap n q hp2 hp3 w lam hlam) U ∧
    (∀ v ∈ U, ∃ e : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3) ≃L[ℝ]
        PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      fderiv ℝ (centeredPureStateMap n q hp2 hp3 w lam hlam) v = e.toContinuousLinearMap) ∧
    (∃ O_open : Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      IsOpen O_open ∧ V = W ∩ O_open) ∧
    (frontier (Subtype.val ⁻¹' V : Set ↥W) ⊆ (Subtype.val ⁻¹' D : Set ↥W)) ∧
    (∀ O : Set (PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      (∃ O' : Set _, IsOpen O' ∧ O = W ∩ O') → IsConnected O → O ⊆ W \ D →
      (O ∩ V).Nonempty → O ⊆ V) := by
  intro U V W D
  have hq' : 0 < q := by omega
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
  let ht := ne_top_of_lt hp3
  let F := centeredPureStateMap n q hp2 hp3 w lam hlam
  let C : PeriodicW2p p hp ht := constW2p (((n+1:ℕ):ℝ)/torusVol)
  let L := fun x : PeriodicW2p0 p hp ht => x.val + C
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hv => (pure_analytic hq' hv).1
  have ha : AnalyticOnNhd ℝ F U := fun _ hv => (pure_analytic hq' hv).2.1
  have hi := fun v (hv : v ∈ U) => pure_isEquiv n q hp2 hp3 w lam hlam v hq' hv (hucp v)
  have hl : Topology.IsEmbedding L :=
    (Homeomorph.addRight C).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hw : W ⊆ Set.range L := by
    intro z hz
    obtain ⟨y,_,hy⟩ := densityCone_centered_coordinate (hp2:=hp2) (hp3:=hp3) (N:=n+1) hz
    exact ⟨y,hy⟩
  have ho : ∃ O, IsOpen O ∧ V = W ∩ O := translated_image_open L hl hw hu ha hi
  have hopen : IsOpen (Subtype.val ⁻¹' V : Set ↥W) := by
    obtain ⟨O,hO,hVO⟩ := ho
    have he : (Subtype.val ⁻¹' V : Set ↥W) = Subtype.val ⁻¹' O := by
      ext x
      exact ⟨fun hx => (show x.val ∈ W ∩ O from hVO ▸ (show x.val ∈ V from hx)).2,
        fun hx => show x.val ∈ V from hVO.symm ▸ (show x.val ∈ W ∩ O from ⟨x.property,hx⟩)⟩
    rw [he]
    exact hO.preimage continuous_subtype_val
  have hf : frontier (Subtype.val ⁻¹' V : Set ↥W) ⊆ (Subtype.val ⁻¹' D : Set ↥W) := by
    rw [hopen.frontier_eq]
    rintro z ⟨hcl,hout⟩
    obtain ⟨y,hy,hty⟩ := mem_closure_iff_seq_limit.mp hcl
    have hy' (i) : (y i).val ∈ nonDegenerateDensitySet n q hp2 hp3 w lam hlam := hy i
    choose v hv he using fun i => (hy' i).2
    have hr (i) : ∃ Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 (v i) w lam hlam,
        groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (y i).val.toLp := by
      obtain ⟨Γ,hΓ⟩ := state_rep hq' (hv i)
      exact ⟨Γ,by rw [← he i]; exact hΓ⟩
    obtain ⟨b,Γ,hΓ,_⟩ := (theorem_8B3_sequential_compactness n q hq hp2 hp3 w hlam
      v (fun i => (y i).val) z.val (fun i => (y i).property) z.property
      ((continuous_subtype_val.tendsto _).comp hty) hr).2 hucp
    refine ⟨z.property,b,Γ,hΓ,fun hs => hout ?_⟩
    obtain ⟨u,hm,hg⟩ := periodicGroundEnergy_attained (n+1) q hq' hp2.le hp3 b w lam hlam
    have hd := (simple_density (hp2:=hp2) hs u hm hg Γ).symm.trans hΓ
    have hb : b ∈ U := ⟨u,z.val,hs,⟨hm,_,hg⟩,z.property,hd⟩
    obtain ⟨a,_,ha'⟩ := densityCone_centered_coordinate (hp2:=hp2) (hp3:=hp3) (N:=n+1) z.property
    have heq : F b = a := unique_coordinate hq' hb u hm hg a
      (hd.trans (Filter.EventuallyEq.of_eq (congrArg
        (fun t : PeriodicW2p p hp ht => (t.toLp : Torus3 → ℝ)) ha'.symm)))
    refine ⟨z.property,b,hb,?_⟩
    exact (congrArg L heq).trans ha'
  exact ⟨hu,ha,hi,ho,hf,fun O _ => relative_region hopen hf O⟩

/-- Parametrize the particle number and marginal separately so that specializing the
singlet result does not require normalizing the entire graph space at N = 1 + 1. -/
private def simpleFamily (m q : ℕ) (d : L2AsTorus m q → Torus3 → ℝ)
    {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) : Prop :=
  ∀ v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3),
      IsNonDegenerateGroundState (periodicHamiltonian m q (le_of_lt hp2) hp3 v w lam hlam) ∧
      ∃ (u : H2AsTorus m q)
        (z : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
        ‖H2AsTorus.toL2As (N:=m) (q:=q) u‖ = 1 ∧
        IsGroundEigenstate (periodicHamiltonian m q (le_of_lt hp2) hp3 v w lam hlam) u ∧
        z ∈ DensityConeWPlus p hp2 hp3 m ∧
        d (H2AsTorus.toL2As (N:=m) (q:=q) u) =ᵐ[lebesgueTorus3]
          (z.toLp : Torus3 → ℝ)

private theorem connected_convex {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Set X} (h : Convex ℝ W) (hn : W.Nonempty) : IsConnected W :=
  h.isConnected hn

set_option maxHeartbeats 4200000 in
private theorem global_of_simple (n q : ℕ) (hq : q = 1 ∨ q = 2)
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (hs : simpleFamily (n+1) q (periodicDensity (n:=n) (q:=q)) hp2 hp3 w hlam) :
    let hp1 := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
    let hptop := ne_top_of_lt hp3
    let f := centeredPureStateMap n q hp2 hp3 w lam hlam
    let V := centeredDensityConeWPlus p hp2 hp3 (n+1)
    nonDegeneratePotentialSet n q hp2 hp3 w lam hlam = Set.univ ∧
    degenerateDensitySet n q hp2 hp3 w lam hlam = ∅ ∧
    AnalyticOnNhd ℝ f Set.univ ∧
    ∃ g : PeriodicW2p0 p hp1 hptop → Lp0Torus3 p (le_of_lt hp1) hptop,
      AnalyticOnNhd ℝ g V ∧
      Set.MapsTo f Set.univ V ∧
      (∀ v, g (f v) = v) ∧
      (∀ y ∈ V, f (g y) = y) := by
  intro hp1 hptop f V
  let W := DensityConeWPlus p hp2 hp3 (n+1)
  let U := nonDegeneratePotentialSet n q hp2 hp3 w lam hlam
  let B := nonDegenerateDensitySet n q hp2 hp3 w lam hlam
  let D := degenerateDensitySet n q hp2 hp3 w lam hlam
  let C : PeriodicW2p p hp1 hptop := constW2p (((n+1:ℕ):ℝ)/torusVol)
  let L := fun y : PeriodicW2p0 p hp1 hptop => y.val + C
  have hL : Function.Injective L := fun _ _ h => Subtype.ext (add_right_cancel h)
  have hq' : 0 < q := by omega
  have hu (v) : v ∈ U := by
    have hh := (hs v).2
    exact ⟨hh.choose,hh.choose_spec.choose,(hs v).1,hh.choose_spec.choose_spec.2⟩
  have hu' : U = Set.univ := Set.eq_univ_of_forall hu
  have hd : D = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    exact hz.2.choose_spec.choose_spec.2 (hs hz.2.choose).1
  obtain ⟨_,ha,hi,_,_,hregion⟩ :=
    theorem_8B3_boundary_and_connected_surjectivity n q hq hp2 hp3 w hlam hucp
  have hm : Set.MapsTo f Set.univ V := fun v _ => (centeredPureStateMap_spec (hu v)).2.1
  have hw (y) (hy : y ∈ V) : L y ∈ W := by
    rw [show W = _ from densityConeWPlus_eq_image p hp2 hp3 (n+1)]
    exact ⟨y,hy,rfl⟩
  have h0 := hw (f 0) (hm (Set.mem_univ _))
  have hsur : W ⊆ B := by
    refine hregion W ⟨Set.univ,isOpen_univ,(Set.inter_univ W).symm⟩
      (connected_convex (convex_DensityConeWPlus p hp2 hp3 (n+1)) ⟨_,h0⟩) ?_ ?_
    · exact fun x hx => ⟨hx,fun h => (Set.notMem_empty x) (hd ▸ (show x ∈ D from h))⟩
    · exact ⟨_,h0,h0,0,hu 0,rfl⟩
  have hr : V ⊆ Set.range f := by
    intro y hy
    obtain ⟨_,v,_,he⟩ := hsur (hw y hy)
    refine ⟨v,hL ?_⟩
    exact he
  have hinj : Function.Injective f := by
    intro v b he
    obtain ⟨Γ,hΓ⟩ := state_rep hq' (hu v)
    obtain ⟨Δ,hΔ⟩ := state_rep hq' (hu b)
    have eq := congrArg (fun t : PeriodicW2p0 p hp1 hptop => ((L t).toLp : Torus3 → ℝ)) he
    exact representing_potential_unique_of_ucp (ρ:=L (f b)) hucp Γ Δ
      (hΓ.trans (Filter.EventuallyEq.of_eq eq)) hΔ
  have ha' : AnalyticOnNhd ℝ f Set.univ := fun v _ => ha v (hu v)
  have hl := Function.leftInverse_invFun hinj
  have hh : ∀ y ∈ V, f (Function.invFun f y) = y := fun _ hy => Function.invFun_eq (hr hy)
  exact ⟨hu',hd,ha',Function.invFun f,analyticOnNhd_globalInverse_banach isOpen_univ
    (isOpen_centeredDensityConeWPlus p hp2 hp3 (n+1)) ha' (fun v _ => hi v (hu v))
    (fun v _ => hl v) hh (fun _ _ => Set.mem_univ _),hm,hl,hh⟩

set_option maxHeartbeats 4200000 in
theorem theorem_8B3_singlet_global_diffeo
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation 1 2 hp2 hp3 v w lam hlam)
    (hsing : HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam) :
    let hp1 := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
    let hptop := ne_top_of_lt hp3
    let f := centeredPureStateMap 1 2 hp2 hp3 w lam hlam
    let V := centeredDensityConeWPlus p hp2 hp3 2
    nonDegeneratePotentialSet 1 2 hp2 hp3 w lam hlam = Set.univ ∧
    degenerateDensitySet 1 2 hp2 hp3 w lam hlam = ∅ ∧
    AnalyticOnNhd ℝ f Set.univ ∧
    ∃ g : PeriodicW2p0 p hp1 hptop → Lp0Torus3 p (le_of_lt hp1) hptop,
      AnalyticOnNhd ℝ g V ∧
      Set.MapsTo f Set.univ V ∧
      (∀ v, g (f v) = v) ∧
      (∀ y ∈ V, f (g y) = y) := by
  have hs : simpleFamily 2 2 (periodicDensity (n:=1) (q:=2)) hp2 hp3 w hlam :=
    singlet_groundState_is_unique_fermionic_groundState hp2 hp3 w hlam hsing
  exact global_of_simple 1 2 (.inr rfl) hp2 hp3 w hlam hucp hs

end FormalChemPDE.Periodic
