/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.DFT.AbstractTwoStateHK
public import FormalChemPDE.Coulomb.ManyBodyHamiltonian
import all FormalChemPDE.ManyBody.Antisymmetric
import all FormalChemPDE.ManyBody.SobolevH1

/-! # Two-state Hohenberg–Kohn stability on the full continuum potential space -/

public section

noncomputable section

namespace FormalChemPDE.DFT

open FormalChemPDE FormalChemPDE.Coulomb MeasureTheory Filter
open scoped ContDiff InnerProductSpace ComplexConjugate

variable {N n qSpin : ℕ}

/-- A normalized minimizer of the Rayleigh quotient on the form domain. -/
@[expose] def IsGroundState (form : H1As N qSpin →L⋆[ℂ] H1As N qSpin →L[ℂ] ℂ)
    (Ψ : H1As N qSpin) (E : ℝ) : Prop :=
  ‖H1As.toL2As Ψ‖ = 1 ∧
    (∀ Φ, E * ‖H1As.toL2As Φ‖ ^ 2 ≤ (form Φ Φ).re) ∧ (form Ψ Ψ).re = E

theorem IsGroundState.weak_eigenvalue_equation {v : FormBoundedPotential N qSpin} {lam E : ℝ}
    {Ψ : H1As N qSpin} (hg : IsGroundState (manyBodyForm v lam) Ψ E) (hlam : 0 ≤ lam)
    (Φ : H1As N qSpin) :
    manyBodyForm v lam Ψ Φ = (E : ℂ) * ⟪H1As.toL2As Ψ, H1As.toL2As Φ⟫_ℂ :=
  groundState_weak_eigenvalue_equation v lam hlam Ψ E hg.2.1 (by simp [hg.1, hg.2.2]) Φ

theorem IsGroundState.is_eigenstate {v : FormBoundedPotential N qSpin} {lam E : ℝ}
    {Ψ : H1As N qSpin} (hg : IsGroundState (manyBodyForm v lam) Ψ E) (hlam : 0 ≤ lam) :
    H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain ∧
    ∀ h : H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain,
      coulombHamiltonian v lam hlam ⟨H1As.toL2As Ψ, h⟩ = (E : ℂ) • H1As.toL2As Ψ :=
  groundState_is_eigenstate v lam hlam Ψ E hg.2.1 (by simp [hg.1, hg.2.2])

/-- One fixed spin component is nonzero almost everywhere. -/
@[expose] def HasUniqueContinuation (Ψ : H1As N qSpin) : Prop :=
  ∃ σ : Fin N → Fin qSpin, ∀ᵐ X : Config N ∂volume, H1As.toL2 Ψ X σ ≠ 0

theorem HasUniqueContinuation_congr_ae {Ψ : H1As N qSpin} {f : Config N → SpinSpace N qSpin}
    (hf : ⇑(H1As.toL2 Ψ) =ᵐ[volume] f) :
    HasUniqueContinuation Ψ ↔ ∃ σ, ∀ᵐ X ∂volume, f X σ ≠ 0 := by
  apply exists_congr
  intro σ
  exact eventually_congr (hf.mono fun X hx => by rw [hx])

private theorem coord_quasi (j : Fin (n+1)) :
    QuasiMeasurePreserving (particlePos j) volume volume := by
  simpa [Function.comp_def] using Measure.quasiMeasurePreserving_fst.comp
    (Config.volume_preserving_equivSplit j).quasiMeasurePreserving

private abbrev coordTerm (u z : H1As (n+1) qSpin) (h : PotentialSpaceV) (j : Fin (n+1)) (X : Config (n+1)) :=
  (h (particlePos j X) : ℂ) * ⟪u.val.toL2 X, z.val.toL2 X⟫_ℂ

private theorem pair_add (u z : H1As (n+1) qSpin) (h k : PotentialSpaceV) :
    oneBodyForm (.ofPotentialSpaceV n qSpin (h+k)) u z =
      oneBodyForm (.ofPotentialSpaceV n qSpin h) u z + oneBodyForm (.ofPotentialSpaceV n qSpin k) u z := by
  have hc (j : Fin (n+1)) : (∫ X, coordTerm u z (h+k) j X) =
      (∫ X, coordTerm u z h j X) + ∫ X, coordTerm u z k j X := by
    calc
      _ = ∫ X, coordTerm u z h j X + coordTerm u z k j X := by
        apply integral_congr_ae
        filter_upwards [(coord_quasi j).ae (AEEqFun.coeFn_add h.val k.val)] with X hx
        change (h + k : PotentialSpaceV) (particlePos j X) = h (particlePos j X) + k (particlePos j X) at hx
        simp only [coordTerm, hx, Complex.ofReal_add, add_mul]
      _ = _ := integral_add (integrable_potential_inner h u.val z.val j) (integrable_potential_inner k u.val z.val j)
  simp only [oneBodyForm_apply, FormBoundedPotential.ofPotentialSpaceV_pot]
  exact (Finset.sum_congr rfl fun j _ => hc j).trans Finset.sum_add_distrib

private theorem pair_smul (u z : H1As (n+1) qSpin) (r : ℝ) (h : PotentialSpaceV) :
    oneBodyForm (.ofPotentialSpaceV n qSpin (r • h)) u z =
      (r : ℂ) * oneBodyForm (.ofPotentialSpaceV n qSpin h) u z := by
  have hc (j : Fin (n+1)) : (∫ X, coordTerm u z (r • h) j X) = (r : ℂ) * ∫ X, coordTerm u z h j X := by
    calc
      _ = ∫ X, (r : ℂ) * coordTerm u z h j X := by
        apply integral_congr_ae
        filter_upwards [(coord_quasi j).ae (AEEqFun.coeFn_smul r h.val)] with X hx
        change (r • h : PotentialSpaceV) (particlePos j X) = r * h (particlePos j X) at hx
        simp only [coordTerm, hx, Complex.ofReal_mul, mul_assoc]
      _ = _ := integral_const_mul _ _
  simp only [oneBodyForm_apply, FormBoundedPotential.ofPotentialSpaceV_pot]
  exact (Finset.sum_congr rfl fun j _ => hc j).trans (Finset.mul_sum ..).symm

/-- Multiplication by a potential, tested against the form domain. -/
@[expose] def potentialDualPairing (n qSpin : ℕ) (Ψ : H1As (n+1) qSpin) :
    PotentialSpaceV →ₗ[ℝ] StrongDual ℂ (H1As (n+1) qSpin) where
  toFun h := oneBodyForm (.ofPotentialSpaceV n qSpin h) Ψ
  map_add' h k := by ext1 Φ; exact pair_add Ψ Φ h k
  map_smul' r h := by ext1 Φ; exact pair_smul Ψ Φ r h

theorem potentialDualPairing_apply (Ψ Φ : H1As (n+1) qSpin) (h : PotentialSpaceV) :
    potentialDualPairing n qSpin Ψ h Φ = ∑ j : Fin (n+1), ∫ X,
      (h (particlePos j X) : ℂ) * ⟪H1As.toL2 Ψ X, H1As.toL2 Φ X⟫_ℂ :=
  by
    change oneBodyForm (.ofPotentialSpaceV n qSpin h) Ψ Φ = _
    simpa only [H1As.toL2_apply, FormBoundedPotential.ofPotentialSpaceV_pot] using
      oneBodyForm_apply (.ofPotentialSpaceV n qSpin h) Ψ Φ

/-- The density difference, acting linearly on one-body potentials. -/
@[expose] def densityDiffFunctional (Ψ₁ Ψ₂ : H1As (n+1) qSpin) : PotentialSpaceV →ₗ[ℝ] ℝ where
  toFun h := (potentialDualPairing n qSpin Ψ₁ h Ψ₁).re - (potentialDualPairing n qSpin Ψ₂ h Ψ₂).re
  map_add' h k := by simp; ring
  map_smul' r h := by simp [Complex.real_smul, mul_sub]

theorem densityDiffFunctional_pairing (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h : PotentialSpaceV) :
    densityDiffFunctional Ψ₁ Ψ₂ h =
      (potentialDualPairing n qSpin Ψ₁ h Ψ₁).re - (potentialDualPairing n qSpin Ψ₂ h Ψ₂).re := by rfl

theorem densityDiffFunctional_integral (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h : PotentialSpaceV) :
    densityDiffFunctional Ψ₁ Ψ₂ h = ∫ x, h x *
      (marginalDensityFun (H1As.toL2As Ψ₁) x - marginalDensityFun (H1As.toL2As Ψ₂) x) := by
  let v := FormBoundedPotential.ofPotentialSpaceV n qSpin h
  have hi (Ψ : H1As (n+1) qSpin) := (oneBodyPotential_pairing_eq_density_integral
    (H1As.toL2As Ψ) v.pot v.measurable (by simpa only [H1As.toL2As_val, H1As.toL2_apply] using v.integrable_signed Ψ)).1
  change (oneBodyForm v Ψ₁ Ψ₁).re - (oneBodyForm v Ψ₂ Ψ₂).re = _
  simp only [oneBodyForm_density_pairing]
  refine (integral_sub (hi Ψ₁) (hi Ψ₂)).symm.trans ?_
  apply integral_congr_ae
  exact .of_forall fun x => by simp [v, mul_sub]

@[expose] def continuumTwoStatePairing (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (h₁ : ‖H1As.toL2As Ψ₁‖ = 1) (h₂ : ‖H1As.toL2As Ψ₂‖ = 1) :
    TwoStatePairing (H1As (n+1) qSpin) (L2As (n+1) qSpin) PotentialSpaceV :=
  ⟨H1As.toL2As, Ψ₁, Ψ₂, h₁, h₂, potentialDualPairing n qSpin Ψ₁, potentialDualPairing n qSpin Ψ₂⟩

abbrev X12SeminormContinuum (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ h₂) :=
  X12Seminorm (continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂)

abbrev X12DualNormContinuum (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ h₂) :=
  X12DualNorm (continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂)

@[expose] def HKBregmanDivergence (v₁ v₂ : PotentialSpaceV) (Ψ₁ Ψ₂ : H1As (n+1) qSpin) : ℝ :=
  ∫ x, (v₁ - v₂ : PotentialSpaceV) x *
    (marginalDensityFun (H1As.toL2As Ψ₂) x - marginalDensityFun (H1As.toL2As Ψ₁) x)

theorem HKBregmanDivergence_eq (v₁ v₂ : PotentialSpaceV) (Ψ₁ Ψ₂ : H1As (n+1) qSpin) :
    HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ = -densityDiffFunctional Ψ₁ Ψ₂ (v₁ - v₂) := by
  calc
    _ = densityDiffFunctional Ψ₂ Ψ₁ (v₁ - v₂) := (densityDiffFunctional_integral _ _ _).symm
    _ = _ := (neg_sub _ _).symm


private def shiftForm {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (emb : V →L[ℂ] H)
    (form : V →L⋆[ℂ] StrongDual ℂ V) (E : ℝ) : V →L⋆[ℂ] StrongDual ℂ V :=
  form - (E : ℂ) • (innerSL ℂ (E := H)).bilinearComp emb emb

/-- The Hamiltonian form shifted by the energy in the pivot space. -/
def continuumShiftedForm (v : FormBoundedPotential N qSpin) (lam E : ℝ) :
    H1As N qSpin →L⋆[ℂ] StrongDual ℂ (H1As N qSpin) :=
  shiftForm (V := H1As N qSpin) (H := L2As N qSpin) H1As.toL2As (manyBodyForm v lam) E

theorem continuumShiftedForm_apply (v : FormBoundedPotential N qSpin) (lam E : ℝ)
    (u z : H1As N qSpin) : continuumShiftedForm v lam E u z =
      manyBodyForm v lam u z - (E : ℂ) * ⟪H1As.toL2As u, H1As.toL2As z⟫_ℂ := by rfl

private theorem shifted_diag (v : FormBoundedPotential N qSpin) (lam E : ℝ)
    (u : H1As N qSpin) : (continuumShiftedForm v lam E u u).re =
      (manyBodyForm v lam u u).re - E * ‖H1As.toL2As u‖ ^ 2 := by
  simp [continuumShiftedForm_apply, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.mul_re]

private theorem shifted_herm (v : FormBoundedPotential N qSpin) (lam E : ℝ)
    (u z : H1As N qSpin) : continuumShiftedForm v lam E z u =
      star (continuumShiftedForm v lam E u z) := by
  simp only [continuumShiftedForm_apply, manyBodyForm_symm v lam u z, Complex.star_def,
    map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- The explicit shifted form bound for this decomposition. -/
abbrev decompositionBound (n : ℕ) (b d : Pos3 → ℝ) (lam E : ℝ) :=
  Mk_4E1 n (eLpNorm b (3/2) volume).toReal (eLpNorm d ⊤ volume).toReal lam E

private theorem bound_nonneg (b d : Pos3 → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (E : ℝ) :
    0 ≤ decompositionBound n b d lam E := by
  apply le_max_of_le_left
  positivity

private theorem weak_diff (v₁ v₂ : PotentialSpaceV) (lam : ℝ) (Ψ Φ : H1As (n+1) qSpin) :
    potentialDualPairing n qSpin Ψ (v₁ - v₂) Φ =
      manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam Ψ Φ -
      manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam Ψ Φ := by
  have he := congrArg (fun L : StrongDual ℂ (H1As (n+1) qSpin) => L Φ)
    ((potentialDualPairing n qSpin Ψ).map_sub v₁ v₂)
  refine he.trans ?_
  change oneBodyForm _ Ψ Φ - oneBodyForm _ Ψ Φ = _
  simp only [manyBodyForm_apply]
  abel

private theorem compare_right {w A B I : ℂ} (E₁ E₂ : ℝ) (hw : w = A - B) (hg : B = E₂ * I) :
    w - ((E₁-E₂ : ℝ) : ℂ) * I = A - E₁ * I := by rw [hw, hg, Complex.ofReal_sub]; ring

private theorem compare_left {w A B I : ℂ} (E₁ E₂ : ℝ) (hw : w = A - B) (hg : A = E₁ * I) :
    w - ((E₁-E₂ : ℝ) : ℂ) * I = -(B - E₂ * I) := by rw [hw, hg, Complex.ofReal_sub]; ring

section GroundPair

variable (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
  (hb₁ : MemLp b₁ (3/2) volume) (hd₁ : MemLp d₁ ⊤ volume) (hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
  (hb₂ : MemLp b₂ (3/2) volume) (hd₂ : MemLp d₂ ⊤ volume) (hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
  {lam E₁ E₂ : ℝ} (hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
  (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
  (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂)

include hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam hg₁ hg₂ in
@[expose] def continuumTwoStateHKSystem :
    TwoStateHKSystem (H1As (n+1) qSpin) (L2As (n+1) qSpin) PotentialSpaceV where
  toTwoStatePairing := continuumTwoStatePairing Ψ₁ Ψ₂ hg₁.1 hg₂.1
  a₁ := continuumShiftedForm (.ofPotentialSpaceV n qSpin v₁) lam E₁
  a₂ := continuumShiftedForm (.ofPotentialSpaceV n qSpin v₂) lam E₂
  herm₁ := by exact shifted_herm _ _ _
  herm₂ := by exact shifted_herm _ _ _
  pos₁ x := by rw [shifted_diag]; exact sub_nonneg.mpr (hg₁.2.1 x)
  pos₂ x := by rw [shifted_diag]; exact sub_nonneg.mpr (hg₂.2.1 x)
  M₁ := decompositionBound n b₁ d₁ lam E₁
  M₂ := decompositionBound n b₂ d₂ lam E₂
  M₁_nonneg := by exact bound_nonneg _ _ hlam _
  M₂_nonneg := by exact bound_nonneg _ _ hlam _
  upper₁ x := by exact (shifted_diag _ _ _ _).le.trans (manyBodyForm_shifted_le_Mk_4E1 v₁ hb₁ hd₁ hv₁ hlam E₁ x)
  upper₂ x := by exact (shifted_diag _ _ _ _).le.trans (manyBodyForm_shifted_le_Mk_4E1 v₂ hb₂ hd₂ hv₂ hlam E₂ x)
  ground₁ := by change (continuumShiftedForm _ _ _ Ψ₁ Ψ₁).re = 0; simp [shifted_diag, hg₁.1, hg₁.2.2]
  ground₂ := by change (continuumShiftedForm _ _ _ Ψ₂ Ψ₂).re = 0; simp [shifted_diag, hg₂.1, hg₂.2.2]
  Δρ := densityDiffFunctional Ψ₁ Ψ₂
  re_cross_symm h := by
    change (oneBodyForm (.ofPotentialSpaceV n qSpin h) Ψ₁ Ψ₂).re = (oneBodyForm _ Ψ₂ Ψ₁).re
    simpa only [Complex.star_def, Complex.conj_re] using
      congrArg Complex.re (oneBodyForm_symm (.ofPotentialSpaceV n qSpin h) Ψ₂ Ψ₁)
  density_diff_eq _ := by rfl
  w := v₁ - v₂
  e := E₁ - E₂
  weak₂ Φ := by
    exact compare_right E₁ E₂ (weak_diff v₁ v₂ lam Ψ₂ Φ) (hg₂.weak_eigenvalue_equation hlam Φ)
  weak₁ Φ := by
    exact compare_left E₁ E₂ (weak_diff v₁ v₂ lam Ψ₁ Φ) (hg₁.weak_eigenvalue_equation hlam Φ)

local notation "S₁₂" => continuumTwoStateHKSystem v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam Ψ₁ Ψ₂ hg₁ hg₂
local notation "M₁₂" => max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)

include hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam hg₁ hg₂

theorem continuum_bregman_identity :
    HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ =
      (continuumShiftedForm (.ofPotentialSpaceV n qSpin v₁) lam E₁ Ψ₂ Ψ₂).re +
      (continuumShiftedForm (.ofPotentialSpaceV n qSpin v₂) lam E₂ Ψ₁ Ψ₁).re ∧
    0 ≤ HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ := by
  have he := HKBregmanDivergence_eq v₁ v₂ Ψ₁ Ψ₂
  exact ⟨he.trans (bregman_identity S₁₂).symm, (bregman_nonneg S₁₂).trans_eq he.symm⟩

theorem continuum_polarization_identity (h : PotentialSpaceV) (c : ℝ) :
    (∫ x, h x * (marginalDensityFun (H1As.toL2As Ψ₁) x - marginalDensityFun (H1As.toL2As Ψ₂) x)) =
    ((potentialDualPairing n qSpin Ψ₁ h - (c : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1) qSpin) H1As.toL2As Ψ₁ +
      (potentialDualPairing n qSpin Ψ₂ h - (c : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1) qSpin) H1As.toL2As Ψ₂)) (Ψ₁ - Ψ₂)).re := by
  exact (densityDiffFunctional_integral Ψ₁ Ψ₂ h).symm.trans (polarization_identity S₁₂ h c)

set_option maxHeartbeats 800000 in
theorem theorem_4E1_stability :
    let p := X12SeminormContinuum Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := X12DualNormContinuum Ψ₁ Ψ₂ hg₁.1 hg₂.1 (densityDiffFunctional Ψ₁ Ψ₂)
    let M := M₁₂
    p (v₁ - v₂) ^ 2 ≤ M * HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧
    p (v₁ - v₂) ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
    ∀ h : PotentialSpaceV, |∫ x, h x * (marginalDensityFun (H1As.toL2As Ψ₁) x -
      marginalDensityFun (H1As.toL2As Ψ₂) x)| ≤ √2 * p h * ‖Ψ₁ - Ψ₂‖ := by
  exact ⟨(stability_sq_le_bregman S₁₂).trans_eq
      (congrArg (M₁₂ * ·) (HKBregmanDivergence_eq v₁ v₂ Ψ₁ Ψ₂).symm),
    stability_le_dual_norm S₁₂, density_dual_norm_le S₁₂, fun h =>
      (congrArg abs (densityDiffFunctional_integral Ψ₁ Ψ₂ h)).symm.le.trans (density_pairing_bound S₁₂ h)⟩

end GroundPair


/-- A single Fubini slice determines the one-body potential. For one particle the
    remaining configuration has dimension zero and its coordinate sum is empty. -/
theorem ae_eq_const_of_sum_ae_eq_const (h : Pos3 → ℝ) (c : ℝ)
    (hs : ∀ᵐ X : Config (n+1) ∂volume, ∑ j, h (particlePos j X) = c) :
    h =ᵐ[volume] fun _ => c / ((n+1 : ℕ) : ℝ) := by
  let e := Config.equivSplit (n := n) 0
  have he := (Config.volume_preserving_equivSplit (n := n) 0).symm.quasiMeasurePreserving.ae hs
  have split : ∀ᵐ z : Pos3 × Config n ∂volume.prod volume,
      h z.1 + ∑ j, h (particlePos j z.2) = c := by
    filter_upwards [he] with z hz
    change ∑ j, h (particlePos j (e.symm z)) = c at hz
    rw [Fin.sum_univ_succ] at hz
    have hfst : particlePos 0 (e.symm z) = z.1 := by
      rw [← Config.equivSplit_fst]; exact congrArg Prod.fst (e.apply_symm_apply z)
    have hsnd (j : Fin n) : particlePos j.succ (e.symm z) = particlePos j z.2 := by
      ext b
      have hx := congrArg (fun p : Pos3 × Config n => p.2 (j,b)) (e.apply_symm_apply z)
      simpa only [e, Config.equivSplit_snd_apply, Fin.succAbove_zero, particlePos_apply] using hx
    simpa only [hfst, hsnd] using hz
  obtain ⟨Y, hY⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae split)).exists
  let a := c - ∑ j, h (particlePos j Y)
  have ha : h =ᵐ[volume] fun _ => a := hY.mono fun x hx => eq_sub_of_add_eq hx
  have hc : ((n+1 : ℕ) : ℝ) * a = c := by
    obtain ⟨X, hX, hj⟩ := (hs.and (eventually_all.mpr
      (fun j : Fin (n+1) => (coord_quasi j).ae ha))).exists
    simpa only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hX
  have hc' : a = c / ((n+1 : ℕ) : ℝ) := (eq_div_iff (by positivity)).2 (by simpa only [mul_comm a] using hc)
  exact ha.trans (.of_forall fun _ => hc')

private abbrev residual (h : PotentialSpaceV) (c : ℝ) (u : H1As (n+1) qSpin)
    (X : Config (n+1)) : SpinSpace (n+1) qSpin :=
  (((∑ j, h (particlePos j X)) - c : ℝ) : ℂ) • H1As.toL2 u X

private theorem residual_integral (h : PotentialSpaceV) (c : ℝ) (u z : H1As (n+1) qSpin) :
    (∫ X, ⟪residual h c u X, H1As.toL2 z X⟫_ℂ) =
      potentialDualPairing n qSpin u h z - (c : ℂ) * dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1) qSpin) H1As.toL2As u z := by
  let B := fun X => ⟪H1As.toL2 u X, H1As.toL2 z X⟫_ℂ
  let T := fun (j : Fin (n+1)) (X : Config (n+1)) => (h (particlePos j X) : ℂ) * B X
  have hi (j) : Integrable (T j) := by
    simpa only [T, B, H1As.toL2_apply] using integrable_potential_inner h u.val z.val j
  have hp : dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1) qSpin) H1As.toL2As u z = ∫ X, B X := by
    rw [dualOfState_apply]
    change ⟪(H1As.toL2As u).val, (H1As.toL2As z).val⟫_ℂ = _
    rw [H1As.toL2As_val, H1As.toL2As_val, L2.inner_def]
  have hB : Integrable B := L2.integrable_inner (𝕜 := ℂ) (H1As.toL2 u) (H1As.toL2 z)
  calc
    _ = ∫ X, (∑ j, T j X) - (c : ℂ) * B X := by
      apply integral_congr_ae
      exact .of_forall fun X => by simp [residual, inner_smul_left, sub_mul, Finset.sum_mul, T, B]
    _ = (∑ j, ∫ X, T j X) - (c : ℂ) * ∫ X, B X := by
      rw [integral_sub (integrable_finsetSum _ (fun j _ => hi j)) (hB.const_mul _),
        integral_finsetSum _ (fun j _ => hi j), integral_const_mul]
    _ = _ := congrArg₂ (· - ·) (potentialDualPairing_apply u z h).symm (congrArg ((c : ℂ) * ·) hp.symm)

private theorem pairing_const (u : H1As (n+1) qSpin) (a : ℝ) :
    potentialDualPairing n qSpin u (PotentialSpaceV.const a) =
      ((((n+1 : ℕ) : ℝ) * a : ℝ) : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1) qSpin) H1As.toL2As u := by
  let c := ((n+1 : ℕ) : ℝ) * a
  have hz : residual (PotentialSpaceV.const a) c u =ᵐ[volume] 0 := by
    filter_upwards [eventually_all.mpr fun j : Fin (n+1) => (coord_quasi j).ae (PotentialSpaceV.const_ae a)] with X hx
    change ∀ j, (PotentialSpaceV.const a) (particlePos j X) = a at hx
    simp [residual, hx, c]
  ext1 z
  apply sub_eq_zero.mp
  refine (residual_integral (PotentialSpaceV.const a) c u z).symm.trans ?_
  exact integral_eq_zero_of_ae (hz.mono fun X hx => by
    change residual (PotentialSpaceV.const a) c u X = 0 at hx
    simp [hx])

private theorem residual_antisymmetric (h : PotentialSpaceV) (c : ℝ) (u : H1As (n+1) qSpin)
    (π : Equiv.Perm (Fin (n+1))) :
    permFn π (residual h c u) =ᵐ[volume] ((Equiv.Perm.sign π : ℤ) : ℂ) • residual h c u := by
  let s : ℂ := (Equiv.Perm.sign π : ℤ)
  have hp := (mem_L2AsSubmodule_iff _).mp (H1As.toL2As u).property π
  rw [H1As.toL2As_val] at hp
  have ha := (permL2_ae π (H1As.toL2 u)).symm
  rw [hp] at ha
  filter_upwards [ha.trans (Lp.coeFn_smul s (H1As.toL2 u))] with X hx
  have hpos (j : Fin (n+1)) : particlePos j (permConfig π⁻¹ X) = particlePos (π j) X := by
    ext b
    simp only [particlePos_apply, permConfig_apply, inv_inv]
  have hsum := Equiv.sum_comp π (fun j => h (particlePos j X))
  change permSpin π (H1As.toL2 u (permConfig π⁻¹ X)) = s • H1As.toL2 u X at hx
  change permSpin π (((((∑ j, h (particlePos j (permConfig π⁻¹ X))) - c : ℝ) : ℂ)) •
    H1As.toL2 u (permConfig π⁻¹ X)) = s • residual h c u X
  rw [map_smul, hx]
  simp only [residual, hpos, hsum, smul_comm s]

/-- Test a locally integrable field against a compactly supported continuous vector. -/
private theorem integrable_test_inner {F φ : Config N → SpinSpace N qSpin}
    (hF : LocallyIntegrable F volume) (hf : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun X => ⟪F X, φ X⟫_ℂ) := by
  have hn : LocallyIntegrable (fun X => ‖F X‖) volume :=
    hF.mono hF.aestronglyMeasurable.norm (.of_forall fun X => (norm_norm (F X)).le)
  have hm := hn.integrable_smul_left_of_hasCompactSupport hf.norm (hs.comp_left (norm_zero (E := SpinSpace N qSpin)))
  apply hm.mono' (hF.aestronglyMeasurable.inner hf.aestronglyMeasurable)
  exact .of_forall fun X => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)

private theorem integral_antisymFn {F φ : Config N → SpinSpace N qSpin}
    (hF : LocallyIntegrable F volume)
    (ha : ∀ π, permFn π F =ᵐ[volume] ((Equiv.Perm.sign π : ℤ) : ℂ) • F)
    (hf : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ X, ⟪F X, antisymFn φ X⟫_ℂ) = ∫ X, ⟪F X, φ X⟫_ℂ := by
  classical
  let s (π : Equiv.Perm (Fin N)) : ℂ := (Equiv.Perm.sign π : ℤ)
  let term (π : Equiv.Perm (Fin N)) (X : Config N) := s π * ⟪F X, permFn π φ X⟫_ℂ
  have hi (π) : Integrable (term π) := (integrable_test_inner hF
    (permFn_smoothCompact π hf hs).1.continuous (permFn_smoothCompact π hf hs).2).const_mul _
  have he (π) : (∫ X, term π X) = ∫ X, ⟪F X, φ X⟫_ℂ := by
    let e := permConfig π⁻¹
    rw [← (volume_preserving_permConfig π⁻¹).integral_comp e.toHomeomorph.measurableEmbedding
      (fun X => ⟪F X, φ X⟫_ℂ)]
    apply integral_congr_ae
    filter_upwards [ha π] with X hx
    change permSpin π (F (e X)) = s π • F X at hx
    change s π * ⟪F X, permSpin π (φ (e X))⟫_ℂ = ⟪F (e X), φ (e X)⟫_ℂ
    rw [← (permSpin π).inner_map_map (F (e X)) (φ (e X)), hx, inner_smul_left]
    simp [s]
  calc
    _ = ∫ X, (N.factorial : ℂ)⁻¹ * ∑ π, term π X := by
      apply integral_congr_ae
      exact .of_forall fun X => by simp [antisymFn, inner_smul_right, inner_sum, s, term]
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun π _ => hi π)]
      simp [he, Fintype.card_perm, nsmul_eq_mul, Nat.factorial_ne_zero]


private theorem residual_zero_of_dual_eq (h : PotentialSpaceV) (c : ℝ) (u : H1As (n+1) qSpin)
    (he : potentialDualPairing n qSpin u h = (c : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1) qSpin) H1As.toL2As u) :
    residual h c u =ᵐ[volume] 0 := by
  let F := residual h c u
  have hF : LocallyIntegrable F volume := by
    change LocallyIntegrable (fun X => residual h c u X) volume
    simp only [residual, H1As.toL2_apply]
    exact potential_mul_H1_mem_L1loc h c u.val
  have test (φ : Config (n+1) → SpinSpace (n+1) qSpin) (hf : ContDiff ℝ ∞ φ)
      (hs : HasCompactSupport φ) : (∫ X, ⟪F X, φ X⟫_ℂ) = 0 := by
    let z := SobolevH1.ofSmoothCompact φ hf hs
    let Φ : H1As (n+1) qSpin := ⟨antisymProjH1 z, z, rfl⟩
    have hΦ : ⇑(H1As.toL2 Φ) =ᵐ[volume] antisymFn φ := by
      rw [H1As.toL2_apply]
      change ⇑(SobolevH1.toL2 (antisymProjH1 z)) =ᵐ[volume] _
      rw [← ofSmoothCompact_antisymFn φ hf hs]
      exact SobolevH1.ofSmoothCompact_toL2_ae _ _ _
    rw [← integral_antisymFn hF (residual_antisymmetric h c u) hf hs,
      ← integral_congr_ae (hΦ.mono fun X hx => congrArg (fun a => ⟪F X, a⟫_ℂ) hx),
      residual_integral, he, smul_apply, smul_eq_mul, sub_self]
  have hc (σ : Fin (n+1) → Fin qSpin) : ∀ᵐ X ∂volume, conj (F X σ) = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · apply hF.mono
      · exact Complex.continuous_conj.comp_aestronglyMeasurable
          ((EuclideanSpace.proj σ).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable)
      · exact .of_forall fun X => by simpa using PiLp.norm_apply_le (F X) σ
    · intro g hg hs
      let v : SpinSpace (n+1) qSpin := EuclideanSpace.single σ 1
      have hg' : ContDiff ℝ ∞ (fun X => (g X : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
      have H := test (fun X => (g X : ℂ) • v) (hg'.smul contDiff_const)
        (hs.comp_left (g := fun r : ℝ => (r : ℂ) • v) (by simp))
      refine Eq.trans (integral_congr_ae (.of_forall fun X => ?_)) H
      simp only [v, inner_smul_right, EuclideanSpace.inner_single_right, one_mul, Complex.real_smul]
  filter_upwards [eventually_all.mpr hc] with X hx
  apply (WithLp.ext_iff 2).2
  funext σ
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp (hx σ)

private theorem const_of_dual_eq (h : PotentialSpaceV) (c : ℝ) (u : H1As (n+1) qSpin)
    (hu : HasUniqueContinuation u)
    (he : potentialDualPairing n qSpin u h = (c : ℂ) • dualOfState (V := H1As (n+1) qSpin) (H := L2As (n+1) qSpin) H1As.toL2As u) :
    h = PotentialSpaceV.const (c / ((n+1 : ℕ) : ℝ)) := by
  obtain ⟨σ, hσ⟩ := hu
  apply Subtype.ext
  apply AEEqFun.ext
  apply EventuallyEq.trans _ (PotentialSpaceV.const_ae _).symm
  apply ae_eq_const_of_sum_ae_eq_const (n := n)
  filter_upwards [residual_zero_of_dual_eq h c u he, hσ] with X hX hn
  have hx := congrArg (fun a : SpinSpace (n+1) qSpin => a σ) hX
  change (((∑ j, h (particlePos j X)) - c : ℝ) : ℂ) * H1As.toL2 u X σ = 0 at hx
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hn))

section Separation

variable (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ : ‖H1As.toL2As Ψ₁‖ = 1) (h₂ : ‖H1As.toL2As Ψ₂‖ = 1)
local notation "P" => continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂

/-- The kernel consists of exactly the constant potential classes. -/
theorem X12_seminorm_eq_zero_iff_ae_const (hu : HasUniqueContinuation Ψ₁ ∨ HasUniqueContinuation Ψ₂)
    (h : PotentialSpaceV) : X12Seminorm P h = 0 ↔ ∃ a, h = PotentialSpaceV.const a := by
  rw [X12Seminorm_eq_zero_iff]
  constructor
  · rintro ⟨c, hc₁, hc₂⟩
    exact ⟨_, hu.elim (fun hU => const_of_dual_eq h c Ψ₁ hU hc₁)
      (fun hU => const_of_dual_eq h c Ψ₂ hU hc₂)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, pairing_const Ψ₁ a, pairing_const Ψ₂ a⟩

/-- One-body potentials modulo the one-dimensional subspace of constants. -/
abbrev PotentialQuotient := PotentialSpaceV ⧸ (ℝ ∙ PotentialSpaceV.const 1)

private theorem smul_const_one (a : ℝ) : a • PotentialSpaceV.const 1 = PotentialSpaceV.const a := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul a (PotentialSpaceV.const 1).val,
    PotentialSpaceV.const_ae 1, PotentialSpaceV.const_ae a] with x hx h₁ h₂
  change (a • PotentialSpaceV.const 1 : PotentialSpaceV) x = a * (PotentialSpaceV.const 1) x at hx
  change (a • PotentialSpaceV.const 1 : PotentialSpaceV) x = (PotentialSpaceV.const a) x
  simp only [hx, h₁, h₂, mul_one]

private theorem mem_const_line (h : PotentialSpaceV) :
    h ∈ ℝ ∙ PotentialSpaceV.const 1 ↔ ∃ a, h = PotentialSpaceV.const a := by
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun a => by rw [smul_const_one, eq_comm]

set_option maxHeartbeats 800000 in
private theorem seminorm_eq_of_mk_eq {x y : PotentialSpaceV}
    (he : (Submodule.Quotient.mk x : PotentialQuotient) = Submodule.Quotient.mk y) :
    X12SeminormContinuum Ψ₁ Ψ₂ h₁ h₂ x = X12SeminormContinuum Ψ₁ Ψ₂ h₁ h₂ y := by
  let f := X12SeminormContinuum Ψ₁ Ψ₂ h₁ h₂
  have vanishes (u v : PotentialSpaceV) (hh : (Submodule.Quotient.mk u : PotentialQuotient) = Submodule.Quotient.mk v) :
      f (u-v) = 0 := by
    obtain ⟨a, ha⟩ := (mem_const_line (u-v)).mp ((Submodule.Quotient.eq (ℝ ∙ PotentialSpaceV.const 1)).mp hh)
    exact (congrArg f ha).trans ((X12Seminorm_eq_zero_iff P (PotentialSpaceV.const a)).2
      ⟨_, pairing_const Ψ₁ a, pairing_const Ψ₂ a⟩)
  have bound (u v : PotentialSpaceV) (hz : f (u-v) = 0) : f u ≤ f v := by
    have ht : f (u-v+v) ≤ f (u-v) + f v := X12Seminorm_add_le P (u-v) v
    simpa only [sub_add_cancel, hz, zero_add] using ht
  exact le_antisymm (bound x y (vanishes x y he)) (bound y x (vanishes y x he.symm))

/-- The two-state seminorm descends even before imposing unique continuation. -/
def X12QuotientNorm (x : PotentialQuotient) : ℝ :=
  Quotient.liftOn' x (X12Seminorm P) fun _ _ h => seminorm_eq_of_mk_eq Ψ₁ Ψ₂ h₁ h₂ (Quotient.sound' h)

theorem X12QuotientNorm_mk (h : PotentialSpaceV) :
    X12QuotientNorm Ψ₁ Ψ₂ h₁ h₂ (Submodule.Quotient.mk h) = X12Seminorm P h := by rfl

local notation "p" => X12QuotientNorm Ψ₁ Ψ₂ h₁ h₂

theorem X12QuotientNorm_eq_zero_iff (hu : HasUniqueContinuation Ψ₁ ∨ HasUniqueContinuation Ψ₂)
    (x : PotentialQuotient) : p x = 0 ↔ x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rw [X12QuotientNorm_mk, X12_seminorm_eq_zero_iff_ae_const _ _ _ _ hu,
      Submodule.Quotient.mk_eq_zero, mem_const_line]

theorem X12QuotientNorm_add_le (x y : PotentialQuotient) : p (x + y) ≤ p x + p y := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y => exact X12Seminorm_add_le P x y

theorem X12QuotientNorm_smul (r : ℝ) (x : PotentialQuotient) : p (r • x) = |r| * p x := by
  induction x using Submodule.Quotient.induction_on with
  | H x => exact X12Seminorm_smul P r x

theorem X12QuotientNorm_parallelogram (x y : PotentialQuotient) :
    p (x+y)^2 + p (x-y)^2 = 2 * p x^2 + 2 * p y^2 := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      have he := X12SeminormSq_parallelogram P x y
      simp only [← X12Seminorm_sq] at he
      exact he

/-- The norm depends on the states, so it is provided as a value rather than a global instance. -/
@[expose] def X12QuotientAddGroupNorm (hu : HasUniqueContinuation Ψ₁ ∨ HasUniqueContinuation Ψ₂) :
    AddGroupNorm PotentialQuotient where
  toFun := p
  map_zero' := (X12QuotientNorm_eq_zero_iff _ _ _ _ hu _).2 rfl
  add_le' := X12QuotientNorm_add_le _ _ _ _
  neg' x := by simpa using X12QuotientNorm_smul Ψ₁ Ψ₂ h₁ h₂ (-1) x
  eq_zero_of_map_eq_zero' x := (X12QuotientNorm_eq_zero_iff _ _ _ _ hu x).1

end Separation


private theorem density_const (Ψ : H1As (n+1) qSpin) (hΨ : ‖H1As.toL2As Ψ‖ = 1) (a : ℝ) :
    (potentialDualPairing n qSpin Ψ (PotentialSpaceV.const a) Ψ).re = ((n+1 : ℕ) : ℝ) * a := by
  have he := congrArg (fun L : StrongDual ℂ (H1As (n+1) qSpin) => (L Ψ).re) (pairing_const Ψ a)
  simp only [smul_apply, smul_eq_mul, dualOfState_apply, inner_self_eq_norm_sq_to_K, hΨ] at he
  refine he.trans ?_
  change (((((n+1 : ℕ) : ℝ) * a : ℝ) : ℂ) * ((1 : ℝ) : ℂ)^2).re = _
  norm_num

/-- The density difference descends to the same quotient because both states have unit mass. -/
def quotientDensityDiff (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (h₁ : ‖H1As.toL2As Ψ₁‖ = 1) (h₂ : ‖H1As.toL2As Ψ₂‖ = 1) : PotentialQuotient →ₗ[ℝ] ℝ :=
  (ℝ ∙ PotentialSpaceV.const 1).liftQ (densityDiffFunctional Ψ₁ Ψ₂) (by
    intro h hh
    obtain ⟨a, rfl⟩ := (mem_const_line h).mp hh
    exact sub_eq_zero.mpr ((density_const Ψ₁ h₁ a).trans (density_const Ψ₂ h₂ a).symm))

theorem quotientDensityDiff_mk (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ h₂) (h : PotentialSpaceV) :
    quotientDensityDiff Ψ₁ Ψ₂ h₁ h₂ (Submodule.Quotient.mk h) = densityDiffFunctional Ψ₁ Ψ₂ h := by rfl

/-- The dual seminorm evaluates a quotient functional on representatives of the unit ball. -/
@[expose] def X12QuotientDualNorm (Ψ₁ Ψ₂ : H1As (n+1) qSpin) (h₁ : ‖H1As.toL2As Ψ₁‖ = 1)
    (h₂ : ‖H1As.toL2As Ψ₂‖ = 1) (Λ : PotentialQuotient →ₗ[ℝ] ℝ) : ℝ :=
  X12DualNorm (continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂) (Λ.comp (ℝ ∙ PotentialSpaceV.const 1).mkQ)

section QuotientStability

variable (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
  (hb₁ : MemLp b₁ (3/2) volume) (hd₁ : MemLp d₁ ⊤ volume) (hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
  (hb₂ : MemLp b₂ (3/2) volume) (hd₂ : MemLp d₂ ⊤ volume) (hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
  {lam E₁ E₂ : ℝ} (hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
  (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
  (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂)

include hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam in
set_option maxHeartbeats 800000 in
theorem theorem_4E1_quotient_stability :
    let p := X12QuotientNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let L := quotientDensityDiff Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := X12QuotientDualNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1 L
    let w : PotentialQuotient := Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂
    let M := max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)
    p w ^ 2 ≤ M * HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧ p w ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
      ∀ x, |L x| ≤ √2 * p x * ‖Ψ₁ - Ψ₂‖ := by
  have H := theorem_4E1_stability v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam Ψ₁ Ψ₂ hg₁ hg₂
  refine ⟨H.1, H.2.1, H.2.2.1, fun x => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    exact (congrArg abs (densityDiffFunctional_integral Ψ₁ Ψ₂ x)).le.trans (H.2.2.2 x)

end QuotientStability

set_option maxHeartbeats 800000 in
/-- Stability indexed by the actual positive electron count. Only the coordinate
    split used by the marginal requires writing this count as a successor. -/
theorem theorem_4E1_stability_N (N : ℕ) (hN : 1 ≤ N) (qSpin : ℕ)
    (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
    (hb₁ : MemLp b₁ (3/2) volume) (hd₁ : MemLp d₁ ⊤ volume) (hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
    (hb₂ : MemLp b₂ (3/2) volume) (hd₂ : MemLp d₂ ⊤ volume) (hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
    {lam E₁ E₂ : ℝ} (hlam : 0 ≤ lam) :
    match N with
    | 0 => False
    | n+1 => ∀ (u₁ u₂ : H1As (n+1) qSpin)
        (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) u₁ E₁)
        (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) u₂ E₂),
      let p := X12SeminormContinuum u₁ u₂ hg₁.1 hg₂.1
      let d := X12DualNormContinuum u₁ u₂ hg₁.1 hg₂.1 (densityDiffFunctional u₁ u₂)
      let M := max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)
      p (v₁-v₂)^2 ≤ M * HKBregmanDivergence v₁ v₂ u₁ u₂ ∧
      p (v₁-v₂) ≤ M * d ∧ d ≤ √2 * ‖u₁-u₂‖ ∧
      ∀ h : PotentialSpaceV, |∫ x, h x * (marginalDensityFun (H1As.toL2As u₁) x -
        marginalDensityFun (H1As.toL2As u₂) x)| ≤ √2 * p h * ‖u₁-u₂‖ := by
  cases N with
  | zero => omega
  | succ n =>
    intro u₁ u₂ hg₁ hg₂
    exact theorem_4E1_stability v₁ v₂ hb₁ hd₁ hv₁ hb₂ hd₂ hv₂ hlam u₁ u₂ hg₁ hg₂

end FormalChemPDE.DFT
