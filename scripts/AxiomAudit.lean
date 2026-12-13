/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
meta import Lean.Elab.Frontend

open Lean

namespace AxiomAudit

-- Definitional equality ignores binder annotations. Follow only the outer Π spine.
private meta def outerBinderInfos : Expr → List BinderInfo
  | .forallE _ _ body info => info :: outerBinderInfos body
  | .mdata _ body => outerBinderInfos body
  | _ => []

/-- Compare the two full Π-types before applying the declaration to any arguments. -/
elab "#audit_type " decl:ident " : " type:term : command => do
  Elab.Command.liftTermElabM do
    let expected ← Elab.Term.elabType type
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    let actual ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels decl.getId)
    unless ← Meta.isDefEq actual expected do
      throwErrorAt decl "type mismatch for {decl}: expected {expected}, found {actual}"
    let expected ← instantiateMVars expected
    if expected.hasExprMVar then
      throwErrorAt type "incomplete expected type for {decl}"
    let expectedInfos := outerBinderInfos expected
    let actualInfos := outerBinderInfos actual
    unless actualInfos == expectedInfos do
      throwErrorAt decl "outer Π binder mismatch for {decl}: expected {repr expectedInfos}, found {repr actualInfos}"
    IO.println s!"[a1] {decl.getId}: type OK"

/-- The executable sends these fixed signatures to Lean under Lake's configured search path.
This keeps the mathematical statements readable and avoids native-linking all of Mathlib. -/
private def contracts := r###"
open FormalChemPDE FormalChemPDE.Coulomb FormalChemPDE.DFT FormalChemPDE.Periodic MeasureTheory
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
universe u v w
set_option maxHeartbeats 800000

#audit_type FormalChemPDE.Config.volume_preserving_equivSplit :
  ∀ {n : ℕ} (i : Fin (n + 1)),
    MeasurePreserving (Config.equivSplit i) volume (volume.prod volume)

#audit_type FormalChemPDE.HasWeakPartialDeriv.unique :
  ∀ {N q : ℕ} {u g g' : L2ManyBody N q} {k : Fin N × Fin 3}
    (_h : HasWeakPartialDeriv u g k) (_h' : HasWeakPartialDeriv u g' k),
    g = g'

#audit_type FormalChemPDE.dense_smoothCompactSupport_H1 :
  ∀ {N q : ℕ} (u : SobolevH1 N q) {ε : ℝ} (_hε : 0 < ε),
    ∃ (f : Config N → SpinSpace N q) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f),
      ‖SobolevH1.ofSmoothCompact f hf hs - u‖ < ε

#audit_type FormalChemPDE.dense_H1_in_L2 :
  ∀ {N q : ℕ},
    Dense (Set.range (SobolevH1.toL2 (N := N) (q := q)))

#audit_type FormalChemPDE.dense_H1As_in_L2As :
  ∀ {N q : ℕ},
    Dense (Set.range (H1As.toL2As (N := N) (q := q)))

#audit_type FormalChemPDE.marginalDensity_integral :
  ∀ {q n : ℕ} (Ψ : L2As (n+1) q),
    ∫ x, marginalDensityFun Ψ x = ((n+1 : ℕ) : ℝ) * ‖Ψ‖ ^ 2

#audit_type FormalChemPDE.oneBodyPotential_pairing_eq_density_integral :
  ∀ {q n : ℕ} (Ψ : L2As (n+1) q) (h : Pos3 → ℝ)
    (_hh : Measurable h) (_hi : ∀ j : Fin (n+1), Integrable (fun X => h (particlePos j X) * ‖Ψ.val X‖ ^ 2)),
    Integrable (fun x => h x * marginalDensityFun Ψ x) ∧
    ∑ j : Fin (n+1), (∫ X, h (particlePos j X) * ‖Ψ.val X‖ ^ 2) = ∫ x, h x * marginalDensityFun Ψ x

#audit_type FormalChemPDE.sobolev_L6_L2_coord :
  ∀ {n q : ℕ} (u : SobolevH1 (n+1) q) (j : Fin (n+1)),
    MemLp (fun x => Real.sqrt (sliceL2Sq (SobolevH1.toL2 u) j x)) 6 volume ∧
    eLpNorm (sliceL2Sq (SobolevH1.toL2 u) j) 3 volume ≤
      ENNReal.ofReal (sobolevConst3D ^ 2 * u.particleGradNormSq j)

#audit_type FormalChemPDE.potential_L32_Linfty_form_bound :
  ∀ {n q : ℕ} {b d : Pos3 → ℝ} (_hb : MemLp b (3/2) volume)
    (_hd : MemLp d ⊤ volume) (u : SobolevH1 (n+1) q),
    (∑ j : Fin (n+1), ∫ X, |b (particlePos j X) + d (particlePos j X)| * ‖SobolevH1.toL2 u X‖ ^ 2) ≤
      sobolevConst3D ^ 2 * (eLpNorm b (3/2) volume).toReal * u.gradNormSq +
        ((n+1 : ℕ) : ℝ) * (eLpNorm d ⊤ volume).toReal * ‖SobolevH1.toL2 u‖ ^ 2

#audit_type FormalChemPDE.potential_L32_Linfty_infinitesimal_form_bound :
  ∀ (n q : ℕ) (h : PotentialSpaceV)
    {η : ℝ} (_hη : 0 < η),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH1 (n+1) q,
    (∑ j : Fin (n+1), ∫ X, |h (particlePos j X)| * ‖SobolevH1.toL2 u X‖ ^ 2) ≤
      η * u.gradNormSq + C * ‖SobolevH1.toL2 u‖ ^ 2

#audit_type FormalChemPDE.potential_mul_H1_mem_L65_loc :
  ∀ {n q : ℕ} (h : PotentialSpaceV) (c : ℝ) (u : SobolevH1 (n+1) q)
    {K : Set (Config (n+1))} (_hK : IsCompact K),
    MemLp (fun X : Config (n+1) =>
      (((∑ j : Fin (n+1), h (particlePos j X)) - c : ℝ) : ℂ) • SobolevH1.toL2 u X)
      (6 / 5) (volume.restrict K)

#audit_type FormalChemPDE.potential_mul_H1_mem_L1loc :
  ∀ {n q : ℕ} (h : PotentialSpaceV) (c : ℝ) (u : SobolevH1 (n+1) q),
    LocallyIntegrable (fun X : Config (n+1) =>
      (((∑ j : Fin (n+1), h (particlePos j X)) - c : ℝ) : ℂ) • SobolevH1.toL2 u X) volume

#audit_type FormalChemPDE.hardy3D_shifted :
  ∀ {N q : ℕ} (u : SobolevH1 N q) (i : Fin N) (c : Pos3),
    ∫ X, (‖particlePos i X - c‖^2)⁻¹ * ‖u.toL2 X‖^2 ≤ 4 * u.particleGradNormSq i

#audit_type FormalChemPDE.hardy3D_pair :
  ∀ {N q : ℕ} (u : SobolevH1 N q) {i j : Fin N} (_hij : i ≠ j),
    ∫ X, (‖particlePos i X - particlePos j X‖^2)⁻¹ * ‖u.toL2 X‖^2 ≤ 4 * u.particleGradNormSq i

#audit_type FormalChemPDE.coulomb_repulsion_form_bound_sharp :
  ∀ {N q : ℕ} (u : SobolevH1 N q),
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.toL2 X‖^2) ≤
      (((N - 1 : ℕ) : ℝ) / 2) * u.gradNormSq + (Nat.choose N 2 : ℝ) * ‖u.toL2‖^2

#audit_type FormalChemPDE.coulomb_repulsion_form_bound :
  ∀ {N q : ℕ} (u : SobolevH1 N q),
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.toL2 X‖^2) ≤
      ((N - 1 : ℕ) : ℝ) * u.gradNormSq + (Nat.choose N 2 : ℝ) * ‖u.toL2‖^2

#audit_type FormalChemPDE.nuclear_attraction_quarter_bound :
  ∀ {N q : ℕ} {M : ℕ} (u : SobolevH1 N q)
    (Z : Fin M → ℝ) (R : Fin M → Pos3),
    (∑ j : Fin N, ∑ a : Fin M, |Z a| * ∫ X, ‖particlePos j X - R a‖⁻¹ * ‖u.toL2 X‖^2) ≤
      (1 / 4 : ℝ) * u.gradNormSq + (4 * (N : ℝ) * (∑ a : Fin M, |Z a|)^2) * ‖u.toL2‖^2

#audit_type FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp_isSelfAdjoint :
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (q : ClosedSemiboundedForm V H),
    IsSelfAdjoint q.associatedOp

#audit_type FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp_mem_domain_iff :
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ClosedSemiboundedForm V H) (x f : H),
    (∃ hx : x ∈ q.associatedOp.domain, q.associatedOp ⟨x, hx⟩ = f) ↔
      ∃ u : V, q.emb u = x ∧ ∀ w : V, q.form u w = ⟪f, q.emb w⟫_ℂ

#audit_type FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp_mem_domain_iff_left :
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ClosedSemiboundedForm V H) (x f : H),
    (∃ hx : x ∈ q.associatedOp.domain, q.associatedOp ⟨x, hx⟩ = f) ↔
      ∃ u : V, q.emb u = x ∧ ∀ w : V, q.form w u = ⟪q.emb w, f⟫_ℂ

#audit_type FormalChemPDE.Coulomb.ClosedSemiboundedForm.mem_domain_of_form_eq :
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ClosedSemiboundedForm V H) {u : V} {f : H}
    (_h : ∀ w : V, q.form u w = ⟪f, q.emb w⟫_ℂ),
    ∃ hmem : q.emb u ∈ q.associatedOp.domain, q.associatedOp ⟨q.emb u, hmem⟩ = f

#audit_type FormalChemPDE.Coulomb.ClosedSemiboundedForm.mem_domain_of_form_eq_left :
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : ClosedSemiboundedForm V H) {u : V} {f : H}
    (_h : ∀ w : V, q.form w u = ⟪q.emb w, f⟫_ℂ),
    ∃ hmem : q.emb u ∈ q.associatedOp.domain, q.associatedOp ⟨q.emb u, hmem⟩ = f

#audit_type FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp_eq_of_same_form :
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {q₁ q₂ : ClosedSemiboundedForm V H} (_hEmb : q₁.emb = q₂.emb) (_hForm : q₁.form = q₂.form),
    q₁.associatedOp = q₂.associatedOp

#audit_type FormalChemPDE.Coulomb.ClosedSemiboundedForm.variational_minimizer_is_eigenstate :
  ∀ {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (q : ClosedSemiboundedForm V H) (Ψ : V) (E : ℝ)
    (_hmin : ∀ Φ : V, E * ‖q.emb Φ‖ ^ 2 ≤ (q.form Φ Φ).re)
    (_hΨ : (q.form Ψ Ψ).re = E * ‖q.emb Ψ‖ ^ 2),
    q.emb Ψ ∈ q.domain ∧ ∀ h : q.emb Ψ ∈ q.domain,
      q.associatedOp ⟨q.emb Ψ, h⟩ = (E : ℂ) • q.emb Ψ

#audit_type FormalChemPDE.Coulomb.oneBodyFormOfFixedBound_apply :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (u z : H1As N q),
    oneBodyFormOfFixedBound v u z = ∑ j : Fin N, ∫ X, (v.pot (particlePos j X) : ℂ) *
      ⟪u.val.toL2 X, z.val.toL2 X⟫_ℂ

#audit_type FormalChemPDE.Coulomb.oneBodyFormOfFixedBound_symm :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (u z : H1As N q),
    oneBodyFormOfFixedBound v z u = star (oneBodyFormOfFixedBound v u z)

#audit_type FormalChemPDE.Coulomb.oneBodyFormOfFixedBound_diag_re :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (u : H1As N q),
    (oneBodyFormOfFixedBound v u u).re = ∑ j : Fin N, ∫ X, v.pot (particlePos j X) * ‖u.val.toL2 X‖^2

#audit_type FormalChemPDE.Coulomb.oneBodyFormOfFixedBound_abs_diag_re_le :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (u : H1As N q),
    |(oneBodyFormOfFixedBound v u u).re| ≤ ∑ j : Fin N, ∫ X, |v.pot (particlePos j X)| * ‖H1As.toL2 u X‖^2

#audit_type FormalChemPDE.Coulomb.manyBodyFormOfFixedBound_apply :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (lam : ℝ) (u z : H1As N q),
    manyBodyFormOfFixedBound v lam u z = kineticForm N q u z + oneBodyFormOfFixedBound v u z +
      (lam : ℂ) * repulsionForm N q u z

#audit_type FormalChemPDE.Coulomb.manyBodyFormOfFixedBound_symm :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (lam : ℝ) (u z : H1As N q),
    manyBodyFormOfFixedBound v lam z u = star (manyBodyFormOfFixedBound v lam u z)

#audit_type FormalChemPDE.Coulomb.manyBodyFormOfFixedBound_diag_re :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (lam : ℝ) (u : H1As N q),
    (manyBodyFormOfFixedBound v lam u u).re = (1/2 : ℝ) * u.val.gradNormSq +
      (oneBodyFormOfFixedBound v u u).re + lam * (repulsionForm N q u u).re

#audit_type FormalChemPDE.Coulomb.manyBodyFormOfFixedBound_lower :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) {lam : ℝ} (_hlam : 0 ≤ lam) (u : H1As N q),
    (1/2 - v.a) * u.val.gradNormSq - v.C * ‖H1As.toL2As u‖^2 ≤ (manyBodyFormOfFixedBound v lam u u).re

#audit_type FormalChemPDE.Coulomb.manyBodyFormOfFixedBound_upper :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) {lam : ℝ} (_hlam : 0 ≤ lam) (u : H1As N q),
    (manyBodyFormOfFixedBound v lam u u).re ≤
      (1/2 + v.a + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
      (v.C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2

#audit_type FormalChemPDE.Coulomb.coulombHamiltonian_isSelfAdjoint :
  ∀ {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam),
    IsSelfAdjoint (coulombHamiltonian v lam hlam)

#audit_type FormalChemPDE.Coulomb.coulombHamiltonian_form_eq :
  ∀ {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (x : (coulombHamiltonian v lam hlam).domain) (u : H1As N q),
    ⟪coulombHamiltonian v lam hlam x, H1As.toL2As u⟫_ℂ =
      manyBodyForm v lam ((manyBodyClosedForm v lam hlam).domainToV x) u

#audit_type FormalChemPDE.Coulomb.coulombHamiltonianOfFixedBound_isSelfAdjoint :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam : 0 ≤ lam),
    IsSelfAdjoint (coulombHamiltonianOfFixedBound v lam hlam)

#audit_type FormalChemPDE.Coulomb.coulombHamiltonianOfFixedBound_form_eq :
  ∀ {N q : ℕ} (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (x : (coulombHamiltonianOfFixedBound v lam hlam).domain) (u : H1As N q),
    ⟪coulombHamiltonianOfFixedBound v lam hlam x, H1As.toL2As u⟫_ℂ =
      manyBodyFormOfFixedBound v lam ((manyBodyClosedFormOfFixedBound v lam hlam).domainToV x) u

#audit_type FormalChemPDE.Coulomb.coulombHamiltonian_eq_ofFixedBound :
  ∀ {N q : ℕ} (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam),
    coulombHamiltonian v lam hlam =
      coulombHamiltonianOfFixedBound
        (v.toFixedRelBound (a := 1/4) (by norm_num) (by norm_num)) lam hlam

#audit_type FormalChemPDE.Coulomb.nuclearCoulombHamiltonian_isSelfAdjoint :
  ∀ {N q M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3)
    (lam : ℝ) (hlam : 0 ≤ lam),
    let H := coulombHamiltonian (FormBoundedPotential.nuclearCoulomb (N := N) (q := q) Z R) lam hlam
    IsSelfAdjoint H ∧ ∀ x : H.domain,
      -4 * N * (∑ a, |Z a|)^2 * ‖(x : L2As N q)‖^2 ≤ (⟪(x : L2As N q), H x⟫_ℂ).re

#audit_type FormalChemPDE.Coulomb.potentialSpaceV_hamiltonian_isSelfAdjoint :
  ∀ (n q : ℕ) (h : PotentialSpaceV)
    (lam : ℝ) (hlam : 0 ≤ lam),
    IsSelfAdjoint (coulombHamiltonian (.ofPotentialSpaceV n q h) lam hlam)

#audit_type FormalChemPDE.Coulomb.manyBodyForm_shifted_le_Mk_4E1 :
  ∀ {q n : ℕ} (h : PotentialSpaceV) {b d : Pos3 → ℝ}
    (_hb : MemLp b (3/2) volume) (_hd : MemLp d ⊤ volume) (_he : ⇑h =ᵐ[volume] b + d)
    {lam : ℝ} (_hlam : 0 ≤ lam) (E : ℝ) (u : H1As (n+1) q),
    (manyBodyForm (.ofPotentialSpaceV n q h) lam u u).re - E * ‖H1As.toL2As u‖^2 ≤
      Mk_4E1 n (eLpNorm b (3/2) volume).toReal (eLpNorm d ⊤ volume).toReal lam E * ‖u‖^2

#audit_type FormalChemPDE.DFT.X12SeminormSq_parallelogram :
  ∀ {V : Type u} {H : Type v} {Pot : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup Pot] [Module ℝ Pot] (P : TwoStatePairing V H Pot) [CompleteSpace V] (h k : Pot),
    X12SeminormSq P (h + k) + X12SeminormSq P (h - k) =
      2 * X12SeminormSq P h + 2 * X12SeminormSq P k

#audit_type FormalChemPDE.DFT.abstract_theorem_4E1 :
  ∀ {V : Type u} {H : Type v} {Pot : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup Pot] [Module ℝ Pot] (S : TwoStateHKSystem V H Pot) [CompleteSpace V],
    X12Seminorm S.toTwoStatePairing S.w ^ 2 ≤ max S.M₁ S.M₂ * (-S.Δρ S.w) ∧
    X12Seminorm S.toTwoStatePairing S.w ≤ max S.M₁ S.M₂ * X12DualNorm S.toTwoStatePairing S.Δρ ∧
    X12DualNorm S.toTwoStatePairing S.Δρ ≤ √2 * ‖S.ψ₁ - S.ψ₂‖ ∧
    ∀ h, |S.Δρ h| ≤ √2 * X12Seminorm S.toTwoStatePairing h * ‖S.ψ₁ - S.ψ₂‖

#audit_type FormalChemPDE.DFT.theorem_4E1_stability :
  ∀ {n qSpin : ℕ} (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
  (_hb₁ : MemLp b₁ (3/2) volume) (_hd₁ : MemLp d₁ ⊤ volume) (_hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
  (_hb₂ : MemLp b₂ (3/2) volume) (_hd₂ : MemLp d₂ ⊤ volume) (_hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
  {lam E₁ E₂ : ℝ} (_hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
  (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
  (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂),
    let p := X12SeminormContinuum Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := X12DualNormContinuum Ψ₁ Ψ₂ hg₁.1 hg₂.1 (densityDiffFunctional Ψ₁ Ψ₂)
    let M := max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)
    p (v₁ - v₂) ^ 2 ≤ M * HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧
    p (v₁ - v₂) ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
    ∀ h : PotentialSpaceV, |∫ x, h x * (marginalDensityFun (H1As.toL2As Ψ₁) x -
      marginalDensityFun (H1As.toL2As Ψ₂) x)| ≤ √2 * p h * ‖Ψ₁ - Ψ₂‖

#audit_type FormalChemPDE.DFT.theorem_4E1_stability_N :
  ∀ (N : ℕ) (_hN : 1 ≤ N) (qSpin : ℕ)
    (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
    (_hb₁ : MemLp b₁ (3/2) volume) (_hd₁ : MemLp d₁ ⊤ volume) (_hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
    (_hb₂ : MemLp b₂ (3/2) volume) (_hd₂ : MemLp d₂ ⊤ volume) (_hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
    {lam E₁ E₂ : ℝ} (_hlam : 0 ≤ lam),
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
        marginalDensityFun (H1As.toL2As u₂) x)| ≤ √2 * p h * ‖u₁-u₂‖

#audit_type FormalChemPDE.DFT.theorem_4E1_quotient_stability :
  ∀ {n qSpin : ℕ} (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
  (_hb₁ : MemLp b₁ (3/2) volume) (_hd₁ : MemLp d₁ ⊤ volume) (_hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
  (_hb₂ : MemLp b₂ (3/2) volume) (_hd₂ : MemLp d₂ ⊤ volume) (_hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
  {lam E₁ E₂ : ℝ} (_hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
  (hg₁ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
  (hg₂ : IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂),
    let p := X12QuotientNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let L := quotientDensityDiff Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := X12QuotientDualNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1 L
    let w : PotentialQuotient := Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂
    let M := max (decompositionBound n b₁ d₁ lam E₁) (decompositionBound n b₂ d₂ lam E₂)
    p w ^ 2 ≤ M * HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧ p w ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
      ∀ x, |L x| ≤ √2 * p x * ‖Ψ₁ - Ψ₂‖

#audit_type FormalChemPDE.DFT.X12_seminorm_eq_zero_iff_ae_const :
  ∀ {n qSpin : ℕ} (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (h₁ : ‖H1As.toL2As Ψ₁‖ = 1) (h₂ : ‖H1As.toL2As Ψ₂‖ = 1) (_hu : HasUniqueContinuation Ψ₁ ∨ HasUniqueContinuation Ψ₂)
    (h : PotentialSpaceV),
    X12Seminorm (continuumTwoStatePairing Ψ₁ Ψ₂ h₁ h₂) h = 0 ↔ ∃ a, h = PotentialSpaceV.const a

#audit_type FormalChemPDE.Periodic.parsevalEquivTorus3 :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H],
    Lp H 2 haarTorus3 ≃ₗᵢ[ℂ] FourierL2 H

#audit_type FormalChemPDE.Periodic.fourierCoeff3_closedOp_comm :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H)
    (_hA : IsClosed (A.graph : Set (H × H))) (u v : Lp H 2 haarTorus3)
    (_hpt : ∀ᵐ x ∂haarTorus3, ∃ hx : (u : Torus3 → H) x ∈ A.domain,
      A ⟨(u : Torus3 → H) x, hx⟩ = (v : Torus3 → H) x) (k : Fin 3 → ℤ),
    ∃ hk : fourierCoeff3 u k ∈ A.domain, A ⟨fourierCoeff3 u k, hk⟩ = fourierCoeff3 v k

#audit_type FormalChemPDE.Periodic.ae_graph_of_fourierCoeff3_closedOp :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H)
    (_hclosed : IsClosed (A.graph : Set (H × H))) (u v : Lp H 2 haarTorus3)
    (_hmode : ∀ k, ∃ hk : fourierCoeff3 u k ∈ A.domain,
      A ⟨fourierCoeff3 u k, hk⟩ = fourierCoeff3 v k),
    ∀ᵐ x ∂haarTorus3, ∃ hx : u x ∈ A.domain, A ⟨u x, hx⟩ = v x

#audit_type FormalChemPDE.Periodic.NonnegSelfAdjointWithSqrt.ofDiagonal :
  ∀ {ι : Type u} [DecidableEq ι]
    (lam : ι → ℝ) (_hlam : ∀ n, 0 ≤ lam n),
    NonnegSelfAdjointWithSqrt (Diagonal.Hd ι)

#audit_type FormalChemPDE.Periodic.PeriodicH2.fourierEquiv :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    PeriodicH2 H ≃ FourierH2 H

#audit_type FormalChemPDE.Periodic.fiber_operator_square_identity_8A9_fourier_split :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : NonnegSelfAdjointWithSqrt H)
    (û : (Fin 3 → ℤ) → H) (hmem : ∀ k, û k ∈ A.op.domain)
    (_h1 : Summable (fun k => freqSq k ^ 2 * ‖û k‖ ^ 2))
    (_h2 : Summable (fun k => ‖A.op ⟨û k, hmem k⟩‖ ^ 2)),
    (∀ i : Fin 3, Summable (fun k => (k i : ℝ)^2 * ‖A.sqrtOp ⟨û k, A.dom_le (hmem k)⟩‖^2)) ∧
    ∑' k, ‖(freqSq k : ℂ) • û k + (2 : ℂ) • A.op ⟨û k, hmem k⟩‖ ^ 2 =
      (∑' k, freqSq k ^ 2 * ‖û k‖ ^ 2) +
      4 * (∑ i, ∑' k, (k i : ℝ)^2 * ‖A.sqrtOp ⟨û k, A.dom_le (hmem k)⟩‖^2) +
      4 * (∑' k, ‖A.op ⟨û k, hmem k⟩‖ ^ 2)

#audit_type FormalChemPDE.Periodic.fiber_operator_square_identity_8A9_physical :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : NonnegSelfAdjointWithSqrt H)
    (u : PeriodicH2 H) (Au : Lp H 2 haarTorus3)
    (_hAu : ∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ A.op.domain, A.op ⟨u.toL2 x, h⟩ = Au x),
    ∃ sqrtA_d1 : Fin 3 → Lp H 2 haarTorus3,
      (∀ i k, ∃ hd : fourierCoeff3 (u.d1 i) k ∈ A.sqrtOp.domain,
        fourierCoeff3 (sqrtA_d1 i) k = A.sqrtOp ⟨fourierCoeff3 (u.d1 i) k, hd⟩) ∧
      (∀ i, ∀ᵐ x ∂haarTorus3, ∃ hx : u.d1 i x ∈ A.sqrtOp.domain,
        A.sqrtOp ⟨u.d1 i x, hx⟩ = sqrtA_d1 i x) ∧
      ‖u.negLaplacian + (2 : ℂ) • Au‖ ^ 2 = (∑ i, ∑ j, ‖u.d2 i j‖ ^ 2) +
        4 * (∑ i, ‖sqrtA_d1 i‖ ^ 2) + 4 * ‖Au‖ ^ 2

#audit_type FormalChemPDE.Periodic.quarter_coeff_absorption_8A9 :
  ∀ (F H_c : ℝ),
    F ^ 2 / 3 + 4 * H_c ^ 2 - (F + 2 * H_c) ^ 2 / 4 = (F - 6 * H_c) ^ 2 / 12 ∧
      (F + 2 * H_c) ^ 2 / 4 ≤ F ^ 2 / 3 + 4 * H_c ^ 2

-- Milestone 2. Check the public API through the root module.
open Filter
open scoped ENNReal NNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000

-- Vendor, Calderón–Zygmund and Sobolev estimates
#audit_type UnitAddTorus.eLpNorm_vectorTrigPoly_mihlin_le :
  ∀ {d : ℕ} (_hd : 1 ≤ d) {N : ℕ} (_hN : d < 2 * N)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ≥0∞}
    (_hp : 1 < p) (_hp_top : p ≠ (∞ : ℝ≥0∞)),
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → H),
        eLpNorm (UnitAddTorus.vectorTrigPoly s (fun k ↦
            (if k = 0 then 0 else m (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k)) p volume ≤
          (C : ℝ≥0∞) * (A : ℝ≥0∞) * eLpNorm (UnitAddTorus.vectorTrigPoly s c) p volume

#audit_type FormalChemPDE.Periodic.measurePreserving_unitToTorus3 :
  MeasurePreserving unitToTorus3 volume haarTorus3

#audit_type FormalChemPDE.Periodic.fourierCoeff3L1_eq_fourierCoeff3 :
  ∀ {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : Lp H 2 haarTorus3) (k : Fin 3 → ℤ),
    fourierCoeff3L1 (Lp.ofExponentLEL ℂ H one_le_two f) k = fourierCoeff3 f k

#audit_type FormalChemPDE.Periodic.negHalfLaplacianCLE :
  ∀ {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤),
    PeriodicW2p0 p hp1 hp_top ≃L[ℝ] Lp0Torus3 p hp1.le hp_top

#audit_type FormalChemPDE.Periodic.negHalfLaplacianCLE_apply :
  ∀ {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) (u : PeriodicW2p0 p hp1 hp_top),
    (negHalfLaplacianCLE hp1 hp_top u).val = -(1/2 : ℝ) • ∑ i : Fin 3, u.val.d2 i i

#audit_type FormalChemPDE.Periodic.periodicCoulombGreen_even :
  ∀ (x : Torus3),
    periodicCoulombGreen (-x) = periodicCoulombGreen x

#audit_type FormalChemPDE.Periodic.periodicCoulombGreen_bddBelow :
  ∃ m : ℝ, ∀ᵐ x ∂lebesgueTorus3CZ, m ≤ periodicCoulombGreen x

#audit_type FormalChemPDE.Periodic.periodicCoulombGreen_memLp :
  ∀ {r : ℝ≥0∞} (_hr : 1 ≤ r) (_hr3 : r < 3),
    MemLp periodicCoulombGreen r lebesgueTorus3CZ

#audit_type FormalChemPDE.Periodic.fourierCoeff3_periodicCoulombGreen :
  ∀ (k : Fin 3 → ℤ),
    fourierCoeff3L1 periodicCoulombGreenLp1 k = if k = 0 then 0 else
      (((4 * Real.pi / (2 * Real.pi)^3 : ℝ) / freqSq k : ℝ) : ℂ)

#audit_type FormalChemPDE.Periodic.periodic_hardy_coulomb_bound :
  ∀ (m : ℝ),
    ∃ a_G : ℝ, 0 ≤ a_G ∧ ∀ (u : Lp ℂ 2 haarTorus3) (d1 : Fin 3 → Lp ℂ 2 haarTorus3),
      (∀ i, HasWeakPeriodicDeriv u (d1 i) i) →
      (∫ x, (periodicCoulombGreen x - m)^2 * ‖u x‖^2 ∂lebesgueTorus3CZ) ≤
        a_G^2 * (‖u‖^2 + ∑ i, ‖d1 i‖^2)

#audit_type FormalChemPDE.Periodic.periodic_hardy_coulomb_estimates :
  ∀ (m : ℝ),
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (u : Lp ℂ 2 haarTorus3) (d : Fin 3 → Lp ℂ 2 haarTorus3),
      (∀ i, HasWeakPeriodicDeriv u (d i) i) →
      Integrable (fun x => (periodicCoulombGreen x - m)^2 * ‖u x‖^2) lebesgueTorus3CZ ∧
      (∫ x, (periodicCoulombGreen x - m)^2 * ‖u x‖^2 ∂lebesgueTorus3CZ) ≤
        a^2 * (‖u‖^2 + ∑ i, ‖d i‖^2)

#audit_type FormalChemPDE.Periodic.grad_div_rho_sq_memLp :
  ∀ {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)}
    (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N),
    MemLp (fun x => ρ.gradNormSq x / (ρ.contRep hp2 x)^2) p lebesgueTorus3CZ

#audit_type FormalChemPDE.Periodic.laplacian_sqrt_memLp :
  ∀ {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)}
    (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N),
    MemLp (fun x => (∑ i, ρ.d2 i i x) / (4*ρ.contRep hp2 x) -
      ρ.gradNormSq x / (8*(ρ.contRep hp2 x)^2)) p lebesgueTorus3CZ

#audit_type FormalChemPDE.Periodic.embedding_H2_C0L2 :
  ∀ (n q : ℕ),
    H2Torus3N (n + 1) q →L[ℂ] C(Torus3, Lp (SpinSpace (n + 1) q) 2 (lebesgueTorus3N n))

#audit_type FormalChemPDE.Periodic.embedding_H1_LqL2 :
  ∀ (n q : ℕ) {r : ℝ} (_hr2 : 2 ≤ r) (_hr6 : r ≤ 6),
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by linarith)⟩
    H1Torus3N (n+1) q →L[ℂ] Lp (SliceL2 n q) (ENNReal.ofReal r) lebesgueTorus3

#audit_type FormalChemPDE.Periodic.periodicPairDensity_memLp3 :
  ∀ {N q : ℕ} (u : H2AsTorus N q),
    MemLp (periodicPairDensity (N := N) (q := q) (H2AsTorus.toL2As (N := N) (q := q) u)) 3 (lebesgueTorus3.prod lebesgueTorus3) ∧
    eLpNorm (periodicPairDensity (N := N) (q := q) (H2AsTorus.toL2As (N := N) (q := q) u)) 3 (lebesgueTorus3.prod lebesgueTorus3) ≤
      periodicPairDensityBound N * ‖u‖ₑ^2

#audit_type FormalChemPDE.Periodic.gagliardo_nirenberg_L2p'_H1_L1 :
  ∀ {p η : ℝ} (_hp2 : 2 < p) (_hp3 : p < 3)
    (_hη : 0 < η),
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicH1Real,
    lpNorm u.toL2 (ENNReal.ofReal (2*p/(p-1))) lebesgueTorus3 ^ 2 ≤
      η * (∑ i, ‖u.d1 i‖ ^ 2) + C * lpNorm u.toL2 1 lebesgueTorus3 ^ 2

#audit_type FormalChemPDE.Periodic.isCompactOperator_H2_to_C0L2 :
  ∀ (n q : ℕ),
    IsCompactOperator (embedding_H2_C0L2 n q)

#audit_type FormalChemPDE.Periodic.isCompactOperator_H1_to_LqL2 :
  ∀ (n q : ℕ) {p : ℝ} (_hp2 : 2 ≤ p) (_hp3 : p < 3),
    let r := 6*p/(6-p)
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)⟩
    IsCompactOperator (embedding_H1_LqL2 n q (r := r)
      (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)
      (by dsimp [r]; apply (div_le_iff₀ (by linarith)).mpr; linarith))

#audit_type FormalChemPDE.Periodic.isCompactOperator_H2_to_LqHthetaL2 :
  ∀ (n q : ℕ) (j : Fin (n+1)) {p : ℝ} (_hp2 : 2 ≤ p) (_hp3 : p < 3),
    let r := 6*p/(6-p)
    let θ := 3/(2*p)
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)⟩
    IsCompactOperator (M₁ := H2Torus3N (n+2) q) (M₂ := MixedHsLp n q θ (ENNReal.ofReal r)) (embedding_H2_LqHthetaL2 n q j (r := r) (θ := θ)
      (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)
      (by dsimp [r]; apply (div_le_iff₀ (by linarith)).mpr; linarith)
      (by dsimp [θ]; positivity)
      (by dsimp [θ]; apply (div_le_one (by linarith)).mpr; linarith))

#audit_type FormalChemPDE.Periodic.isCompactOperator_H1Torus3_to_Lp :
  ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r < 6),
    IsCompactOperator (singleParticleLp hr.le)

#audit_type FormalChemPDE.Periodic.isCompactOperator_H1As_to_L2As :
  ∀ (N q : ℕ),
    IsCompactOperator (H1AsTorus.toL2As (N := N) (q := q))

#audit_type FormalChemPDE.Periodic.isCompactOperator_H2As_to_L2As :
  ∀ (N q : ℕ),
    IsCompactOperator (H2AsTorus.toL2As (N := N) (q := q))

#audit_type FormalChemPDE.Periodic.isOpen_centeredDensityConeWPlus :
  ∀ (p : ℝ≥0∞) (hp2 : 2 < p) (hp3 : p < 3) (N : ℕ),
    IsOpen (centeredDensityConeWPlus p hp2 hp3 N)

#audit_type FormalChemPDE.Periodic.hilbertSchmidt_comp_H2_pow_mem :
  ∀ {N q : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (_hN : 0 < N)
    (L : List ((E →L[ℂ] H2AsTorus N q) × (L2AsTorus N q →L[ℂ] E))) (_hL : L.length = N),
    factoredProduct (H2AsTorus.toL2As (N := N) (q := q)) L ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge E E).finiteSubmodule

-- Periodic Hamiltonians and Gibbs functionals
#audit_type FormalChemPDE.Periodic.periodic_pair_bound_8A3 :
  ∀ (w : AdmissiblePairInteraction),
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {m q : ℕ} (i j : Fin m), i ≠ j → ∀ u : H1Torus3N m q,
      let x := H1Torus3N.toL2 (N := m) (q := q) u
      let f := fun X : Torus3N m => (w.shifted (X i - X j) : ℂ) • x X
      MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤
        a * Real.sqrt (‖x‖^2 + ∑ b : Fin 3, ‖H1Torus3N.d1 (q := q) j b u‖^2)

#audit_type FormalChemPDE.Periodic.multiplier_H74_bound :
  ∀ {m q : ℕ} (j : Fin m) (z : Lp ℂ 2 lebesgueTorus3)
    (u : H2Torus3N m q) {ε : ℝ} (_hε : 0 < ε),
    let x := H2Torus3N.toL2 (N := m) (q := q) u
    let hx := (spinKinetic_mem_iff_H2 x).mpr ⟨u,rfl⟩
    let f := fun X : Torus3N m => z (X j) • x X
    MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤
      ε * ‖x + spinKinetic m q ⟨x,hx⟩‖ + H74MultiplierConstant * ε⁻¹^7 * ‖z‖^8 * ‖x‖

#audit_type FormalChemPDE.Periodic.periodicHamiltonian_isSelfAdjoint :
  ∀ {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (m q : ℕ),
    IsSelfAdjoint (periodicHamiltonian m q hp2 hp3 v w lam hlam)

#audit_type FormalChemPDE.Periodic.periodicSpectralDecomp :
  ∀ (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam),
    PeriodicSpectralDecomp m q (periodicHamiltonian m q hp2 hp3 v w lam hlam)

#audit_type FormalChemPDE.Periodic.NonnegSelfAdjointWithSqrt.ofCompactResolvent :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Type v} [DecidableEq J]
    (_b : HilbertBasis J ℂ H) (μ : J → ℝ) (_hμ : ∀ j, 0 ≤ μ j),
    NonnegSelfAdjointWithSqrt H

#audit_type FormalChemPDE.Periodic.fiberOp_of_nonneg_mem_domain_iff :
  ∀ {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
    (spec : PeriodicSpectralDecomp m q H) (s : ℝ)
    (hs : ∀ x : H.domain, -s * ‖(x : L2AsTorus m q)‖^2 ≤ (⟪(x : L2AsTorus m q), H x⟫_ℂ).re)
    (I : Type u) [DecidableEq I]
    (x : lp (fun _ : I => L2AsTorus m q) 2),
    let A := transportedDiagonal spec.basis (fun j => spec.eigval j + s)
    let T := (fiberOp_of_nonneg spec s hs I).op
    ActsComponentwiseAt A T x

#audit_type FormalChemPDE.Periodic.weyl_counting_8A5 :
  ∀ (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam),
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (t : ℝ),
        let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
        {a : s.index | s.eigval a ≤ t}.Finite ∧
          (Nat.card {a : s.index // s.eigval a ≤ t} : ℝ) ≤ C * (1+‖v‖+max t 0)^d

#audit_type FormalChemPDE.Periodic.eigvec_H2_bound_8A5 :
  ∀ (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam),
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
        let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
        ∀ a : s.index, ‖s.eigvec a‖ ≤ C * (1+‖v‖+|s.eigval a|)^d

noncomputable section
-- Use the antisymmetric subspace instances directly, as in Theorem8BHelpers.
local instance (priority := 4000) (m q : ℕ) : AddCommGroup (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).normedAddCommGroup.toAddCommGroup

local instance (priority := 4000) (m q : ℕ) : Module ℂ (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).toSubmodule.module

#audit_type FormalChemPDE.Periodic.distributional_density_identity_1_1 :
  ∀ {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (_he : ∃ h : H2AsTorus.toL2As (N := n+1) (q := q) Ψ ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain,
      periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨H2AsTorus.toL2As (N := n+1) (q := q) Ψ,h⟩ = (E : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
    (φ : Torus3 → ℝ) (_hφ : ContDiff ℝ ∞ (φ ∘ torusLift)),
    ∫ x, (-(1/2 : ℝ)*∑ i : Fin 3, periodicSecondPartialReal i i φ x) *
      periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ) x ∂lebesgueTorus3 =
      ∫ x, φ x * densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ x ∂lebesgueTorus3

end

#audit_type FormalChemPDE.Periodic.norm_resolvent_tendsto_of_weak_Lp0 :
  ∀ (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (v₀ : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hw : ∀ φ : StrongDual ℝ (Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      Tendsto (fun k => φ (v k)) atTop (𝓝 (φ v₀)))
    (z : ℂ) (_hz : z ∈ (periodicHamiltonian m q hp2 hp3 v₀ w lam hlam).resolventSet),
    let H := fun V => periodicHamiltonian m q hp2 hp3 V w lam hlam
    (∀ᶠ k in atTop, z ∈ (H (v k)).resolventSet) ∧
    Tendsto (fun k => (H (v k)).resolvent z) atTop (𝓝 ((H v₀).resolvent z)) ∧
    Tendsto (fun k => periodicResolventH1 m q hp2 hp3 (v k) w lam hlam z) atTop
      (𝓝 (periodicResolventH1 m q hp2 hp3 v₀ w lam hlam z))

#audit_type FormalChemPDE.Periodic.entropy_le_kinetic_add_const :
  ∀ (n q : ℕ) {β₀ : ℝ} (_hβ0 : 0 < β₀) (Γ : PeriodicEnsemble n q),
    vonNeumannEntropy Γ ≤ (β₀/2) * ensembleKinetic Γ + freePartitionLog n q (β₀/2)

#audit_type FormalChemPDE.Periodic.gibbsFreeEnergy_eq_top_of_not_representable :
  ∀ (n q : ℕ) (w : Torus3 → ℝ)
    (lam : ℝ) (invTemp : ℝ≥0) (σ : Lp ℝ 2 lebesgueTorus3)
    (_hσ : ¬ ∃ Γ : PeriodicEnsemble n q, ensembleDensity Γ =ᵐ[lebesgueTorus3] σ),
    gibbsFreeEnergy n q w lam invTemp σ = ⊤

#audit_type FormalChemPDE.Periodic.liebFunctional_proper :
  ∀ (n q : ℕ) (_hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)),
    liebFunctional n q w.pot lam (toL2Lp ρ.toLp hp2.le) < ⊤

#audit_type FormalChemPDE.Periodic.liebFunctional_bddBelow :
  ∀ (n q : ℕ) (w : AdmissiblePairInteraction) {lam : ℝ}
    (_hlam : 0 ≤ lam),
    ∃ c₀ : ℝ, ∀ σ : Lp ℝ 2 lebesgueTorus3,
      (c₀ : EReal) ≤ liebFunctional n q w.pot lam σ

#audit_type FormalChemPDE.Periodic.liebFunctional_convex :
  ∀ (n q : ℕ) (w : AdmissiblePairInteraction) {lam : ℝ} (_hlam : 0≤lam)
    (σ₁ σ₂ : Lp ℝ 2 lebesgueTorus3) {t : ℝ} (_ht : 0≤t) (_ht' : t≤1),
    liebFunctional n q w.pot lam (t • σ₁ + (1-t) • σ₂) ≤
      (t:EReal)*liebFunctional n q w.pot lam σ₁ + ((1-t:ℝ):EReal)*liebFunctional n q w.pot lam σ₂

#audit_type FormalChemPDE.Periodic.liebFunctional_weakly_lsc :
  ∀ (n q : ℕ) (w : AdmissiblePairInteraction) {lam : ℝ} (_hlam : 0≤lam)
    (σ : ℕ → Lp ℝ 2 lebesgueTorus3) (ρ : Lp ℝ 2 lebesgueTorus3)
    (_hσ : Filter.Tendsto (fun k => toWeakSpace ℝ _ (σ k)) Filter.atTop (nhds (toWeakSpace ℝ _ ρ))),
    liebFunctional n q w.pot lam ρ ≤ Filter.liminf (fun k => liebFunctional n q w.pot lam (σ k)) Filter.atTop

#audit_type FormalChemPDE.Periodic.one_body_spectral_floor_8A4 :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2:ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ}
    (_hlam : 0 ≤ lam) (_hβ0 : 0 < β₀) (_hM : 0 < M) (_hc : 0 < c),
    ∃ C_h : ℝ, 0 ≤ C_h ∧
      ∀ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (invTemp : ℝ≥0) (_hT : (invTemp:ℝ) ≤ β₀⁻¹)
        (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) (_hρM : ‖ρ‖ ≤ M)
        (_hρc : c ≤ sInf (Set.range (ρ.contRep hp2)))
        (_hsub : InGibbsSubdiff n q w.pot lam invTemp (toL2Lp ρ.toLp hp2.le) (-toL2Lp v.val hp2.le))
        (φ : PeriodicH1 ℂ), -C_h*‖φ.toL2‖^2 ≤
          (1/2:ℝ)*(∑ i : Fin 3, ‖φ.d1 i‖^2) + ∫ x, v.val x*‖φ.toL2 x‖^2 ∂lebesgueTorus3

#audit_type FormalChemPDE.Periodic.thermal_spectral_tail_8A6 :
  ∀ (n q : ℕ) {C_w β₀ C₃ : ℝ} (d_w : ℕ)
    (_hCw : 0 < C_w) (hβ0 : 0 < β₀) (_hC3 : 0 ≤ C₃),
    ∃ (C : ℝ) (d' : ℕ), 0 < C ∧
      ∀ {R β L : ℝ} (_hR : 0 ≤ R) (hβ : β₀ ≤ β) (_hL : C₃ + 1 ≤ L)
        (B : SpectralBundle n q R C_w d_w)
        (_hE0_ge : ∀ a, -C₃ ≤ B.eigval a)
        (_hE0_le : ∃ a₀ : B.index, B.eigval a₀ ≤ C₃) (x : Torus3),
        ∑' a : {a : B.index // L < B.eigval a},
          gibbsWeightOfBundle B β (hβ0.trans_le hβ) a.val * (1 + (B.eigval a.val)^2) *
            ‖sliceH2 (B.eigvec a.val).val x‖^2 ≤ C * (1+R)^d' * Real.exp (-β₀*L/2)

#audit_type FormalChemPDE.Periodic.exists_log_cutoff_8A6 :
  ∀ (n q : ℕ) {C_w β₀ C₃ : ℝ} (d_w : ℕ)
    (_hCw : 0 < C_w) (hβ0 : 0 < β₀) (_hC3 : 0 ≤ C₃),
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {R β : ℝ} (_hR : 0 ≤ R) (hβ : β₀ ≤ β)
      (B : SpectralBundle n q R C_w d_w)
      (_hlo : ∀ a, -C₃ ≤ B.eigval a) (_hhi : ∃ a₀ : B.index, B.eigval a₀ ≤ C₃)
      (x : Torus3), let L := C₁ + C₂ * Real.log (2 + R)
      ∑' a : {a : B.index // L < B.eigval a},
        gibbsWeightOfBundle B β (hβ0.trans_le hβ) a.val * (1 + (B.eigval a.val)^2) *
          ‖sliceH2 (B.eigvec a.val).val x‖^2 ≤ 1

-- Theorem 8A
#audit_type FormalChemPDE.Periodic.hasWeakPeriodicDeriv_sqrtA_apply :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : NonnegSelfAdjointWithSqrt H) (u : PeriodicH2 H) (Au : Lp H 2 haarTorus3)
    (_hAu : ∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ A.op.domain, A.op ⟨u.toL2 x, h⟩ = Au x)
    (sqrtA_d1 : Fin 3 → Lp H 2 haarTorus3)
    (_hmode : ∀ i k, ∃ hd : fourierCoeff3 (u.d1 i) k ∈ A.sqrtOp.domain,
      fourierCoeff3 (sqrtA_d1 i) k = A.sqrtOp ⟨fourierCoeff3 (u.d1 i) k, hd⟩),
    ∃ sqrtA_u : Lp H 2 haarTorus3,
      (∀ᵐ x ∂haarTorus3, ∃ hx : u.toL2 x ∈ A.sqrtOp.domain,
        A.sqrtOp ⟨u.toL2 x, hx⟩ = sqrtA_u x) ∧
      (∀ i : Fin 3, HasWeakPeriodicDeriv sqrtA_u (sqrtA_d1 i) i)

#audit_type FormalChemPDE.Periodic.theorem_8A_zero_temp :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam),
    ∃ Φ : ℝ → ℝ → ℝ,
      (∀ M c, 0 < M → 0 < c → 0 < Φ M c) ∧
      (∀ M₁ M₂ c₁ c₂, 0 < M₁ → M₁ ≤ M₂ → 0 < c₁ → c₁ ≤ c₂ → Φ M₁ c₁ ≤ Φ M₂ c₂) ∧
      ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ∀ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam)
        (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1))
        (_hmatch : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ)),
        ‖v‖ + Real.sqrt (∑' a, Γ.weight a * ‖Γ.stateH2 a‖ ^ 2) ≤
          Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹

#audit_type FormalChemPDE.Periodic.theorem_8A_Q_H1_bound :
  ∀ {p K : ℝ} (_hp2 : 2 < p) (_hp3 : p < 3) (_hK : 0 ≤ K),
    ∃ C : ℝ, 0 < C ∧ ∀ (V U b Q : Torus3 → ℝ) (f : PeriodicH1Real) (c L E : ℝ),
      0 ≤ L → MemLp V 2 lebesgueTorus3 → MemLp U 2 lebesgueTorus3 →
      MemLp (fun x => U x+c) (ENNReal.ofReal p) lebesgueTorus3 →
      2 * lpNorm (fun x => U x+c) (ENNReal.ofReal p) lebesgueTorus3 ≤ K →
      MemLp b (ENNReal.ofReal p) lebesgueTorus3 →
      lpNorm b (ENNReal.ofReal p) lebesgueTorus3 ≤ K →
      (∀ φ : PeriodicH1 ℂ, -c * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, V x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      (∀ᵐ x ∂lebesgueTorus3, V x ≤ U x + (1+L)/2 - Q x/2) →
      (∀ᵐ x ∂lebesgueTorus3, f.toL2 x^2 = Q x) →
      (∫ x, Q x ∂lebesgueTorus3) ≤ K*(1+L) →
      (∑ j, ‖f.d1 j‖^2) + (∫ x, Q x^2 ∂lebesgueTorus3)/4 ≤ E →
      E ≤ (∫ x, Q x^2 ∂lebesgueTorus3) + (∫ x, b x * Q x ∂lebesgueTorus3) + K*(1+L)^2 →
      ‖f‖^2 ≤ C*(1+L)^2 ∧ lpNorm Q 3 lebesgueTorus3 ≤ C*(1+L)^2 ∧ E ≤ C*(1+L)^2

#audit_type FormalChemPDE.Periodic.theorem_8A_u_H2_bound :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : NonnegSelfAdjointWithSqrt H)
    (u : PeriodicH2 H) (Au z : Lp H 2 haarTorus3)
    (_hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1)
    (_hAu : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x)
    (_hz : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.sqrtOp.domain, A.sqrtOp ⟨_,d⟩ = z x)
    (v g : Torus3 → ℝ) (b D W : Torus3 → H)
    (_hb : ∀ᵐ x ∂haarTorus3, (⟪u.toL2 x,b x⟫_ℂ).re = 0)
    (_he : ∀ᵐ x ∂haarTorus3, (u.negLaplacian + (2:ℂ) • Au : Lp H 2 haarTorus3) x =
      ((2*(g x-v x):ℝ):ℂ) • u.toL2 x + b x + (2:ℂ) • D x - (2:ℂ) • W x),
    let Q := conditionalEnergy u z
    let Dbar x := (⟪u.toL2 x,D x⟫_ℂ).re
    let Wbar x := (⟪u.toL2 x,W x⟫_ℂ).re
    let T := u.negLaplacian + (2:ℂ) • Au
    (∀ᵐ x ∂lebesgueTorus3, v x = g x + Dbar x - Wbar x - Q x / 2 ∧
      T x = (Q x:ℂ) • u.toL2 x + b x + (2:ℂ) • (D x - (Dbar x:ℂ) • u.toL2 x) -
        (2:ℂ) • (W x - (Wbar x:ℂ) • u.toL2 x) ∧
      ‖T x‖^2 ≤ Q x^2 + 3*‖b x‖^2 + 12*‖D x‖^2 + 12*‖W x‖^2) ∧
    (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) ≤ 2*(1+‖T‖^2)

#audit_type FormalChemPDE.Periodic.theorem_8A_Dbar_H1_bound :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (_hD : IsSelfAdjoint D)
    (u : PeriodicH2 H) (Du z : Lp H 2 haarTorus3) (B K : ℝ)
    (_hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1)
    (_hDu : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ D.domain, D ⟨_,d⟩ = Du x)
    (_hb : ∀ᵐ x ∂haarTorus3, ‖Du x‖ ≤ B)
    (_hK : (∫ x, conditionalEnergy u z x ∂lebesgueTorus3) ≤ K),
    ∃ f : PeriodicH1Real,
      (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => (⟪u.toL2 x,Du x⟫_ℂ).re) ∧
      (∀ i, ⇑(f.d1 i) =ᵐ[lebesgueTorus3] fun x => 2*(⟪u.d1 i x,Du x⟫_ℂ).re) ∧
      ‖f‖^2 ≤ B^2 * (torusVol + 4*K)

#audit_type FormalChemPDE.Periodic.theorem_8A_zero_temp_N :
  ∀ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam),
    match N with
    | 0 => False
    | n+1 => ∃ Φ : ℝ → ℝ → ℝ,
          (∀ M c, 0 < M → 0 < c → 0 < Φ M c) ∧
          (∀ M₁ M₂ c₁ c₂, 0 < M₁ → M₁ ≤ M₂ → 0 < c₁ → c₁ ≤ c₂ → Φ M₁ c₁ ≤ Φ M₂ c₂) ∧
          ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
          ∀ (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
            (Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam)
            (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
            (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1))
            (_hmatch : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ)),
            ‖v‖ + Real.sqrt (∑' a, Γ.weight a * ‖Γ.stateH2 a‖ ^ 2) ≤
              Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹

#audit_type FormalChemPDE.Periodic.theorem_8A_finite_temp_N :
  ∀ (N : ℕ) (_hN : 1 ≤ N) (q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 < β₀),
    match N with
    | 0 => False
    | n+1 => ∃ Φ : ℝ → ℝ → ℝ,
          (∀ M c, 0 < M → 0 < c → 0 < Φ M c) ∧
          (∀ M₁ M₂ c₁ c₂, 0 < M₁ → M₁ ≤ M₂ → 0 < c₁ → c₁ ≤ c₂ → Φ M₁ c₁ ≤ Φ M₂ c₂) ∧
          ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
          ∀ (β : ℝ) (hβ : β₀ ≤ β)
            (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
            (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
            (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1))
            (_hmatch : canonicalGibbsDensity n q (by rcases hq with rfl | rfl <;> omega)
              (le_of_lt hp2) hp3 w lam hlam β (lt_of_lt_of_le hβ0 hβ) v
              =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ)),
            ‖v‖ ≤ Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹

#audit_type FormalChemPDE.Periodic.theorem_8A_finite_temp :
  ∀ (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 < β₀),
    ∃ Φ : ℝ → ℝ → ℝ,
      (∀ M c, 0 < M → 0 < c → 0 < Φ M c) ∧
      (∀ M₁ M₂ c₁ c₂, 0 < M₁ → M₁ ≤ M₂ → 0 < c₁ → c₁ ≤ c₂ → Φ M₁ c₁ ≤ Φ M₂ c₂) ∧
      ContinuousOn (fun z : ℝ × ℝ => Φ z.1 z.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β)
        (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (_hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n + 1))
        (_hmatch : canonicalGibbsDensity n q (by rcases hq with rfl | rfl <;> omega)
          (le_of_lt hp2) hp3 w lam hlam β (lt_of_lt_of_le hβ0 hβ) v
          =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ)),
        ‖v‖ ≤ Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹

-- Thermal analyticity and Theorem 8B
#audit_type FormalChemPDE.Periodic.analyticAt_localInverse_banach :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {a : E} (hf : AnalyticAt ℝ f a) (e : E ≃L[ℝ] F)
    (hderiv : fderiv ℝ f a = e.toContinuousLinearMap),
    let hfd : HasStrictFDerivAt f e.toContinuousLinearMap a := hderiv ▸ hf.hasStrictFDerivAt
    AnalyticAt ℝ (hfd.localInverse f e a) (f a)

#audit_type FormalChemPDE.Periodic.analyticOnNhd_globalInverse_banach :
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} {V : Set F} (_hU : IsOpen U) (_hV : IsOpen V)
    {f : E → F} {g : F → E} (_hf : AnalyticOnNhd ℝ f U)
    (_hinv : ∀ a ∈ U, ∃ e : E ≃L[ℝ] F, fderiv ℝ f a = e.toContinuousLinearMap)
    (_hleft : ∀ x ∈ U, g (f x) = x) (_hright : ∀ y ∈ V, f (g y) = y)
    (_hmaps : Set.MapsTo g V U),
    AnalyticOnNhd ℝ g V

#audit_type FormalChemPDE.Periodic.centeredGibbsDensityMap_analytic :
  ∀ (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β),
    AnalyticOnNhd ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) Set.univ

#audit_type FormalChemPDE.Periodic.canonicalGibbsDensityMap_analytic :
  ∀ (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β),
    AnalyticOnNhd ℝ (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) Set.univ

#audit_type FormalChemPDE.Periodic.canonicalGibbsDensity_pos :
  ∀ (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)),
    0 < sInf (Set.range ((canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).contRep hp2))

#audit_type FormalChemPDE.Periodic.thermal_derivative_injective :
  ∀ (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)),
    Function.Injective (fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v)

#audit_type FormalChemPDE.Periodic.thermal_derivative_isEquiv :
  ∀ (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)),
    ∃ e : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3) ≃L[ℝ]
      PeriodicW2p0 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3),
      fderiv ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) v = e.toContinuousLinearMap

#audit_type FormalChemPDE.Periodic.canonicalGibbsDensityMap_injective :
  ∀ (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β),
    Function.Injective (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ)

#audit_type FormalChemPDE.Periodic.isOpen_range_centeredGibbsDensityMap :
  ∀ (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β),
    IsOpen (Set.range (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ))

#audit_type FormalChemPDE.Periodic.singlet_groundState_is_unique_fermionic_groundState :
  ∀ {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (_hsing : HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
    IsNonDegenerateGroundState (periodicHamiltonian 2 2 (le_of_lt hp2) hp3 v w lam hlam) ∧
    ∃ (Ψ_f : H2AsTorus 2 2) (ρ₀ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ‖(H2AsTorus.toL2As (N:=2) (q:=2) Ψ_f)‖ = 1 ∧
      IsGroundEigenstate (periodicHamiltonian 2 2 (le_of_lt hp2) hp3 v w lam hlam) Ψ_f ∧
      ρ₀ ∈ DensityConeWPlus p hp2 hp3 2 ∧
      periodicDensity (n:=1) (q:=2) (H2AsTorus.toL2As (N:=2) (q:=2) Ψ_f) =ᵐ[lebesgueTorus3] (ρ₀.toLp : Torus3 → ℝ)

#audit_type FormalChemPDE.Periodic.moreauYosida_exists_unique_minimizer :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2)
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam ε : ℝ} (_hlam : 0 ≤ lam) (_hε : 0 < ε)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)),
    ∃! ρ_ε : Lp ℝ 2 lebesgueTorus3,
      liebFunctional n q w.pot lam ρ_ε < ⊤ ∧
      ∀ σ : Lp ℝ 2 lebesgueTorus3,
        moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
          moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ

#audit_type FormalChemPDE.Periodic.theorem_8B1_global_thermal_diffeo :
  ∀ (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β),
    let hp1 := lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2
    let hptop := ne_top_of_lt hp3
    let f := centeredGibbsDensityMap n q (by rcases hq with rfl | rfl <;> omega) hp2 hp3 w lam hlam β hβ
    let V := centeredDensityConeWPlus p hp2 hp3 (n + 1)
    AnalyticOnNhd ℝ f Set.univ ∧
    ∃ g : PeriodicW2p0 p hp1 hptop → Lp0Torus3 p (le_of_lt hp1) hptop,
      AnalyticOnNhd ℝ g V ∧
      Set.MapsTo f Set.univ V ∧
      (∀ v, g (f v) = v) ∧
      (∀ y ∈ V, f (g y) = y)

#audit_type FormalChemPDE.Periodic.theorem_8B2_ensemble_v_rep_exists :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)),
    ∃ (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
      (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
      groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ)

#audit_type FormalChemPDE.Periodic.theorem_8B2_ensemble_v_rep_converges :
  ∀ (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (_hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)),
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
          Filter.atTop (nhds v_star)

#audit_type FormalChemPDE.Periodic.theorem_8B3_sequential_compactness :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (ρ : ℕ → PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρk : ∀ k, ρ k ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (_hρs : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (_hconv : Filter.Tendsto ρ Filter.atTop (nhds ρ_star))
    (_hrep : ∀ k, ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 (v k) w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ((ρ k).toLp : Torus3 → ℝ)),
    (∃ (φ : ℕ → ℕ) (_hφ : StrictMono φ)
        (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
        groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) ∧
        Filter.Tendsto (v ∘ φ) Filter.atTop (nhds v_star)) ∧
    ((∀ u, HasPeriodicUniqueContinuation n q hp2 hp3 u w lam hlam) →
      ∃ (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
        groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) ∧
        Filter.Tendsto v Filter.atTop (nhds v_star))

#audit_type FormalChemPDE.Periodic.theorem_8B3_boundary_and_connected_surjectivity :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (_hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam),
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
      (O ∩ V).Nonempty → O ⊆ V)

#audit_type FormalChemPDE.Periodic.theorem_8B3_singlet_global_diffeo :
  ∀ {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (_hucp : ∀ v, HasPeriodicUniqueContinuation 1 2 hp2 hp3 v w lam hlam)
    (_hsing : HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam),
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
      (∀ y ∈ V, f (g y) = y)

#audit_type FormalChemPDE.Periodic.theorem_8B4_moreau_yosida_bound :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (_hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (_hε : 0 < ε) (ρ_ε : Lp ℝ 2 lebesgueTorus3),
        (∀ σ : Lp ℝ 2 lebesgueTorus3,
          moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
            moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ) →
        ∃ v_ε : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3),
          (v_ε.val : Torus3 → ℝ) =ᵐ[lebesgueTorus3]
            (fun x => ((ρ_ε : Torus3 → ℝ) x - (ρ_star.toLp : Torus3 → ℝ) x) / ε) ∧
          ‖v_ε‖ ≤ C

#audit_type FormalChemPDE.Periodic.theorem_8B4_moreau_yosida_converges :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (_hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)),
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
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v_star)

open FormalChemPDE.UCP

#audit_type FormalChemPDE.UCP.weakLaplacian_unique :
  ∀ (d : ℕ) (u g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ)
    (_h₁ : HasWeakLaplacian d u g₁) (_h₂ : HasWeakLaplacian d u g₂),
    g₁ =ᵐ[volume] g₂

#audit_type FormalChemPDE.UCP.IsGlobalH2.toIsLocalH2 :
  ∀ {N : ℕ} {u : Config N → ℂ} (_hu : IsGlobalH2 (3 * N) (u ∘ (configEquivEuclidean N).symm)),
    IsLocalH2 N u

#audit_type FormalChemPDE.UCP.cartesian_carleman_H2 :
  ∀ {d : ℕ} (_hd : 3 ≤ d) {ε R δ : ℝ}
    (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2)
    (_hδ : 0 < δ) (_hδR : δ < R) (_hR : R ^ ε ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (_hu : IsAnnulusH2 d δ R u),
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 1 ≤ τ →
      let f : EuclideanSpace ℝ (Fin d) → ℂ :=
        fun x => (‖x‖ ^ (1 + ε / 2) * Real.exp (τ * carlemanWeight ε x) : ℝ) • u x
      IsGlobalH2 d f ∧
      (∫ x, ‖f x‖ ^ 2) ≤ C ^ 2 * R ^ 4 * τ ^ (-3 : ℝ) *
        (∫ x, (‖x‖ * Real.exp (τ * carlemanWeight ε x)) ^ 2 * ‖weakLaplacian d u x‖ ^ 2) ∧
      (∫ x, ‖weakLaplacian d f x‖ ^ 2) ≤ C ^ 2 * τ *
        (∫ x, (‖x‖ * Real.exp (τ * carlemanWeight ε x)) ^ 2 * ‖weakLaplacian d u x‖ ^ 2)

#audit_type FormalChemPDE.UCP.cartesian_carleman_uniform_H2 :
  ∀ {d : ℕ} (_hd : 3 ≤ d) {ε R δ τ : ℝ}
    (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2)
    (_hδ : 0 < δ) (_hδR : δ < R) (_hR : R ^ ε ≤ 1 / 2) (_ht : 1 ≤ τ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (_hu : IsAnnulusH2 d δ R u),
    let f := carlemanTransform (1 + ε / 2) ε τ u
    IsGlobalH2 d f ∧
    (∫ x, ‖f x‖ ^ 2) ≤ carlemanConstantSq d ε * R ^ 4 * τ ^ (-3 : ℝ) *
      (∫ x, carlemanSource ε τ u x) ∧
    (∫ x, ‖weakLaplacian d f x‖ ^ 2) ≤ carlemanConstantSq d ε * τ *
      (∫ x, carlemanSource ε τ u x)

#audit_type FormalChemPDE.UCP.cartesian_carleman_grad_H2 :
  ∀ {d : ℕ} (_hd : 3 ≤ d) {ε R δ τ : ℝ}
    (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2)
    (_hδ : 0 < δ) (_hδR : δ < R) (_hR : R ^ ε ≤ 1 / 2) (_ht : 1 ≤ τ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (_hu : IsAnnulusH2 d δ R u),
    let g := fun x => Real.exp (τ * carlemanWeight ε x) • u x
    IsGlobalH2 d g ∧
    τ ^ 3 * (∫ x, ‖x‖ ^ (-2 + ε : ℝ) * ‖g x‖ ^ 2) +
      τ * (∫ x, ‖x‖ ^ ε * weakGradSq g x) ≤
        carlemanConstantSq d ε * (∫ x, carlemanSource ε τ u x)

#audit_type FormalChemPDE.UCP.agmon_3D_Lp_interp :
  ∀ {q : ℝ} (_hq : 2 < q),
    ∃ C : ℝ, 0 < C ∧ ∀ h : Pos3 → ℂ, IsGlobalH2 3 h →
      eLpNorm h (ENNReal.ofReal (2 * q / (q - 2))) volume ≤
        ENNReal.ofReal C * (eLpNorm h 2 volume) ^ (1 - 3 / (2 * q)) *
          (eLpNorm (weakLaplacian 3 h) 2 volume) ^ (3 / (2 * q))

#audit_type FormalChemPDE.UCP.coord_Lp_absorption_3N :
  ∀ {q : ℝ} (_hq : 2 < q),
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (i : Fin N) {v : Pos3 → ℝ}, MemLp v (ENNReal.ofReal q) volume →
      ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
        eLpNorm ((v ∘ particlePos i) • f) 2 volume ≤
          ENNReal.ofReal C * eLpNorm v (ENNReal.ofReal q) volume *
            eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q))

#audit_type FormalChemPDE.UCP.pair_Lp_absorption_3N :
  ∀ {q : ℝ} (_hq : 2 < q),
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {i j : Fin N}, i ≠ j →
      ∀ {w : Pos3 → ℝ}, MemLp w (ENNReal.ofReal q) volume →
      ∀ {f : Config N → ℂ}, IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
        eLpNorm ((fun X => w (particlePos i X - particlePos j X)) • f) 2 volume ≤
          ENNReal.ofReal C * eLpNorm w (ENNReal.ofReal q) volume *
            eLpNorm f 2 volume ^ (1-3/(2*q)) * eLpNorm (configWeakLaplacian f) 2 volume ^ (3/(2*q))

#audit_type FormalChemPDE.UCP.vanishes_infinite_order_of_pos_measure_zero_set :
  ∀ {N : ℕ} (_hN : 1 ≤ N) {p : ℝ≥0∞} (_hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (_hv : LocallyMemLp v p volume) (_hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (_hu : IsLocalH2 N u)
    (_hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0)
    (_hpos : 0 < volume {X : Config N | u X = 0}),
    ∃ X₀ : Config N, ∀ k : ℕ, ∃ C_k r_k : ℝ, 0 < C_k ∧ 0 < r_k ∧
      ∀ r : ℝ, 0 < r → r ≤ r_k →
        (∫ X in Metric.ball X₀ r, ‖u X‖ ^ 2) ≤ C_k * r ^ k

#audit_type FormalChemPDE.UCP.infinite_order_vanishing_of_pos_measure :
  ∀ (N : ℕ),
    1 ≤ N →
    ∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) < p →
    ∀ (v w : Pos3 → ℝ) (lam E : ℝ),
      LocallyMemLp v p volume → LocallyMemLp w p volume →
      ∀ (u : Config N → ℂ), IsLocalH2 N u →
        (∀ᵐ X ∂volume, schrodingerResidual N v w lam E u X = 0) →
        0 < volume {X : Config N | u X = 0} →
        ∃ X₀ : Config N, ∀ k : ℕ, ∃ C r₀ : ℝ, 0 < r₀ ∧
          ∀ r : ℝ, 0 < r → r ≤ r₀ →
            (∫ X in Metric.ball X₀ r, ‖u X‖ ^ 2) ≤ C * r ^ k

#audit_type FormalChemPDE.UCP.carleman_lp_absorption_3N :
  ∀ (N : ℕ),
    1 ≤ N →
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
                    ‖schrodingerResidual N v w lam E u X‖ ^ 2) ^ (1 / 2 : ℝ)

#audit_type FormalChemPDE.UCP.garrigue_strong_ucp_at_point :
  ∀ {N : ℕ} (_hN : 1 ≤ N) {p : ℝ≥0∞} (_hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (_hv : LocallyMemLp v p volume) (_hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (_hu : IsLocalH2 N u)
    (_hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0) (X₀ : Config N)
    (_hvan : ∀ k : ℕ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∫ X in Metric.ball X₀ r, ‖u X‖ ^ 2 ≤ C * r ^ k),
    ∃ r : ℝ, 0 < r ∧ u =ᵐ[volume.restrict (Metric.ball X₀ r)] 0

#audit_type FormalChemPDE.UCP.garrigue_ucp_euclidean :
  ∀ (N : ℕ),
    1 ≤ N →
    ∀ {p : ℝ≥0∞}, (2 : ℝ≥0∞) < p →
    ∀ (v w : Pos3 → ℝ) (lam E : ℝ),
      LocallyMemLp v p volume → LocallyMemLp w p volume →
      ∀ (u : Config N → ℂ), IsLocalH2 N u →
        (∀ᵐ X ∂volume, schrodingerResidual N v w lam E u X = 0) →
        0 < volume {X : Config N | u X = 0} →
        ∀ᵐ X ∂volume, u X = 0

#audit_type FormalChemPDE.UCP.garrigue_ucp_euclidean_of_residual :
  ∀ {N : ℕ} (_hN : 1 ≤ N) {p : ℝ≥0∞} (_hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (_hv : LocallyMemLp v p volume) (_hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (_hu : IsLocalH2 N u)
    (_hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0)
    (_hpos : 0 < volume {X : Config N | u X = 0}),
    u =ᵐ[volume] 0

#audit_type FormalChemPDE.UCP.coulomb_potential_analyticOn_off_collisions :
  ∀ {N M : ℕ} (Z : Fin M → ℝ)
    (R : Fin M → Pos3) (lam : ℝ),
    AnalyticOnNhd ℝ (fun X : Config N =>
      (∑ i, -(∑ a, Z a * ‖particlePos i X - R a‖⁻¹)) +
      lam * ∑ i, ∑ j ∈ Finset.Ioi i, ‖particlePos i X - particlePos j X‖⁻¹)
      {X | (∀ i j : Fin N, i ≠ j → particlePos i X ≠ particlePos j X) ∧
        (∀ (i : Fin N) (a : Fin M), particlePos i X ≠ R a)}

#audit_type FormalChemPDE.UCP.nuclearCoulombV_isGarriguePotential :
  ∀ {M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3),
    IsGarriguePotential (nuclearCoulombV Z R)

#audit_type FormalChemPDE.UCP.coulombHamiltonian_domain_eq_H2As :
  ∀ {n qSpin : ℕ} (v : PotentialSpaceV) (_hv : IsGarriguePotential v)
    {lam : ℝ} (hlam : 0 ≤ lam),
    ((coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam).domain : Set (L2As (n + 1) qSpin)) =
      Set.range (H2As.toL2 (N := n + 1) (q := qSpin))

#audit_type FormalChemPDE.UCP.coulombHamiltonian_ofPotentialSpaceV_nuclearCoulomb_eq :
  ∀ {n qSpin M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3) {lam : ℝ} (hlam : 0 ≤ lam),
    coulombHamiltonian (.ofPotentialSpaceV n qSpin (nuclearCoulombV Z R)) lam hlam =
      coulombHamiltonian (.nuclearCoulomb Z R) lam hlam

#audit_type FormalChemPDE.UCP.garrigue_local_scalar_ucp :
  ∀ {N : ℕ} (_hN : 1 ≤ N) {p : ℝ≥0∞} (_hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (_hv : LocallyMemLp v p volume) (_hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (_hu : IsLocalH2 N u)
    (_hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0),
    HasLocalScalarUCP u

#audit_type FormalChemPDE.UCP.garrigue_local_scalar_ucp_torus :
  ∀ {N : ℕ}
    (_hN : 1 ≤ N) {p : ℝ≥0∞} (_hp2 : (2 : ℝ≥0∞) < p)
    {v w : Torus3 → ℝ} (_hv : MemLp v p lebesgueTorus3) (_hw : MemLp w p lebesgueTorus3)
    {lam E : ℝ} {u : Torus3N N → ℂ} (_hm : Measurable u)
    (_hn : ¬ (∀ᵐ X ∂lebesgueTorus3N N, u X = 0)) (_hu : IsLocalH2 N (u ∘ torusCover N))
    (_hpde : schrodingerResidual N (v ∘ euclideanToTorus3) (w ∘ euclideanToTorus3)
      lam E (u ∘ torusCover N) =ᵐ[volume] 0),
    ∀ᵐ X ∂lebesgueTorus3N N, u X ≠ 0

#audit_type FormalChemPDE.UCP.hasUniqueContinuation_of_garrigue_eigenstate :
  ∀ {n qSpin : ℕ} (v : PotentialSpaceV) (_hv : IsGarriguePotential v)
    {lam E : ℝ} (hlam : 0 ≤ lam) (Ψ : H1As (n + 1) qSpin)
    (_hnorm : ‖H1As.toL2As Ψ‖ = 1)
    (_heig : ∃ h : H1As.toL2As Ψ ∈ (coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam).domain,
      coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam ⟨H1As.toL2As Ψ, h⟩ =
        (E : ℂ) • H1As.toL2As Ψ),
    FormalChemPDE.DFT.HasUniqueContinuation Ψ

#audit_type FormalChemPDE.UCP.hasUniqueContinuation_of_nuclearCoulomb_eigenstate :
  ∀ {n qSpin M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3)
    {lam E : ℝ} (hlam : 0 ≤ lam) (Ψ : H1As (n + 1) qSpin)
    (_hnorm : ‖H1As.toL2As Ψ‖ = 1)
    (_heig : ∃ h : H1As.toL2As Ψ ∈ (coulombHamiltonian (.nuclearCoulomb Z R) lam hlam).domain,
      coulombHamiltonian (.nuclearCoulomb Z R) lam hlam ⟨H1As.toL2As Ψ, h⟩ =
        (E : ℂ) • H1As.toL2As Ψ),
    FormalChemPDE.DFT.HasUniqueContinuation Ψ

#audit_type FormalChemPDE.UCP.hasPeriodicUniqueContinuation_unconditional :
  ∀ (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam),
    FormalChemPDE.Periodic.HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam

open FormalChemPDE.FeynmanKac

#audit_type FormalChemPDE.FeynmanKac.torusHeatKernel3_bounds :
  ∀ {t : ℝ} (_ht : 0 < t) (x : Torus3),
    (2 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(3 * Real.pi ^ 2) / (2 * t)) ≤ torusHeatKernel3 t x ∧
    torusHeatKernel3 t x ≤ 4 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (1 + t ^ (-(3 / 2 : ℝ)))

#audit_type FormalChemPDE.FeynmanKac.torusHeatKernel6_pair_marginal :
  ∀ {t : ℝ} (_ht : 0 < t)
    {f : Torus3 → ℝ} (_hf : Integrable f lebesgueTorus3) (X : Torus3N 2),
    ∫ Y : Torus3N 2, torusHeatKernel6 t (X - Y) * f (Y 0 - Y 1) ∂lebesgueTorus3N 2 =
      ∫ z : Torus3, torusHeatKernel3 (2 * t) ((X 0 - X 1) - z) * f z ∂lebesgueTorus3

#audit_type FormalChemPDE.FeynmanKac.freeHeatSemigroup_eq_conv :
  ∀ {t : ℝ} (_ht : 0 < t) (f : L2ScalarTorus2),
    ∀ᵐ X ∂lebesgueTorus3N 2,
      (freeHeatSemigroup t f : Torus3N 2 → ℂ) X =
        ∫ Y : Torus3N 2, (torusHeatKernel6 t (X - Y) : ℂ) * (f : Torus3N 2 → ℂ) Y ∂lebesgueTorus3N 2

#audit_type FormalChemPDE.FeynmanKac.discreteTrotter_jensen_lower_bound :
  ∀ {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (_hlam : 0 ≤ lam),
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (M : ℝ), 0 < M →
      ∀ (f g : L2ScalarTorus2),
        (∀ᵐ X ∂lebesgueTorus3N 2, (f X).im = 0 ∧ 0 ≤ (f X).re) →
        (∀ᵐ X ∂lebesgueTorus3N 2, (g X).im = 0 ∧ 0 ≤ (g X).re) →
        c_star * Real.exp (-(M / (m : ℝ))) *
          (∫ X, (g X).re ∂lebesgueTorus3N 2) * (∫ X, (f X).re ∂lebesgueTorus3N 2) ≤
          (⟪g, discreteTrotterOp v w lam m M f⟫_ℂ).re

#audit_type FormalChemPDE.FeynmanKac.scalarTwoBodySemigroup_positivity_improving :
  ∀ {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam),
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ (f g : L2ScalarTorus2),
        (∀ᵐ X ∂lebesgueTorus3N 2, (f X).im = 0 ∧ 0 ≤ (f X).re) →
        (∀ᵐ X ∂lebesgueTorus3N 2, (g X).im = 0 ∧ 0 ≤ (g X).re) →
        c_star * (∫ X, (g X).re ∂lebesgueTorus3N 2) * (∫ X, (f X).re ∂lebesgueTorus3N 2) ≤
          (⟪g, scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 f⟫_ℂ).re

#audit_type FormalChemPDE.FeynmanKac.scalarTwoBodySemigroup_conj :
  ∀ {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) (f : L2ScalarTorus2),
    ∀ᵐ X ∂lebesgueTorus3N 2,
      (scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 (conjL2ScalarTorus2 f) : Torus3N 2 → ℂ) X =
        conj ((scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 f : Torus3N 2 → ℂ) X)

#audit_type FormalChemPDE.FeynmanKac.hasStrictPositivitySingletGroundState_unconditional :
  ∀ {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam),
    FormalChemPDE.Periodic.HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam

-- Unconditional DFT theorems

#audit_type FormalChemPDE.theorem_4E1_unconditional_garrigue :
  ∀ {n qSpin : ℕ} (v₁ v₂ : PotentialSpaceV) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
    (_hb₁ : MemLp b₁ (3/2) volume) (_hd₁ : MemLp d₁ ⊤ volume) (_hv₁ : ⇑v₁ =ᵐ[volume] b₁ + d₁)
    (_hb₂ : MemLp b₂ (3/2) volume) (_hd₂ : MemLp d₂ ⊤ volume) (_hv₂ : ⇑v₂ =ᵐ[volume] b₂ + d₂)
    (_hgarr : UCP.IsGarriguePotential v₁ ∨ UCP.IsGarriguePotential v₂)
    {lam E₁ E₂ : ℝ} (_hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (hg₁ : DFT.IsGroundState (Coulomb.manyBodyForm (.ofPotentialSpaceV n qSpin v₁) lam) Ψ₁ E₁)
    (hg₂ : DFT.IsGroundState (Coulomb.manyBodyForm (.ofPotentialSpaceV n qSpin v₂) lam) Ψ₂ E₂),
    let p := DFT.X12QuotientNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let L := DFT.quotientDensityDiff Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := DFT.X12QuotientDualNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1 L
    let w : DFT.PotentialQuotient := Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂
    let M := max (DFT.decompositionBound n b₁ d₁ lam E₁) (DFT.decompositionBound n b₂ d₂ lam E₂)
    (∀ x : DFT.PotentialQuotient, p x = 0 ↔ x = 0) ∧
    p w ^ 2 ≤ M * DFT.HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧ p w ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
      ∀ x, |L x| ≤ √2 * p x * ‖Ψ₁ - Ψ₂‖

#audit_type FormalChemPDE.theorem_4E1_unconditional_nuclearCoulomb :
  ∀ {n qSpin M₁ M₂ : ℕ} (Z₁ : Fin M₁ → ℝ) (R₁ : Fin M₁ → Pos3)
    (Z₂ : Fin M₂ → ℝ) (R₂ : Fin M₂ → Pos3) {b₁ d₁ b₂ d₂ : Pos3 → ℝ}
    (_hb₁ : MemLp b₁ (3/2) volume) (_hd₁ : MemLp d₁ ⊤ volume)
    (_hv₁ : ⇑(UCP.nuclearCoulombV Z₁ R₁) =ᵐ[volume] b₁ + d₁)
    (_hb₂ : MemLp b₂ (3/2) volume) (_hd₂ : MemLp d₂ ⊤ volume)
    (_hv₂ : ⇑(UCP.nuclearCoulombV Z₂ R₂) =ᵐ[volume] b₂ + d₂)
    {lam E₁ E₂ : ℝ} (_hlam : 0 ≤ lam) (Ψ₁ Ψ₂ : H1As (n+1) qSpin)
    (hg₁ : DFT.IsGroundState (Coulomb.manyBodyForm (.nuclearCoulomb Z₁ R₁) lam) Ψ₁ E₁)
    (hg₂ : DFT.IsGroundState (Coulomb.manyBodyForm (.nuclearCoulomb Z₂ R₂) lam) Ψ₂ E₂),
    let v₁ := UCP.nuclearCoulombV Z₁ R₁
    let v₂ := UCP.nuclearCoulombV Z₂ R₂
    let p := DFT.X12QuotientNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let L := DFT.quotientDensityDiff Ψ₁ Ψ₂ hg₁.1 hg₂.1
    let d := DFT.X12QuotientDualNorm Ψ₁ Ψ₂ hg₁.1 hg₂.1 L
    let w : DFT.PotentialQuotient := Submodule.Quotient.mk v₁ - Submodule.Quotient.mk v₂
    let M := max (DFT.decompositionBound n b₁ d₁ lam E₁) (DFT.decompositionBound n b₂ d₂ lam E₂)
    (∀ x : DFT.PotentialQuotient, p x = 0 ↔ x = 0) ∧
    p w ^ 2 ≤ M * DFT.HKBregmanDivergence v₁ v₂ Ψ₁ Ψ₂ ∧ p w ≤ M * d ∧ d ≤ √2 * ‖Ψ₁ - Ψ₂‖ ∧
      ∀ x, |L x| ≤ √2 * p x * ‖Ψ₁ - Ψ₂‖

#audit_type FormalChemPDE.theorem_8B2_ensemble_v_rep_converges_unconditional :
  ∀ (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)),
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
          Filter.atTop (nhds v_star)

#audit_type FormalChemPDE.theorem_8B3_sequential_compactness_unconditional :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (ρ : ℕ → PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρk : ∀ k, ρ k ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (_hρs : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (_hconv : Filter.Tendsto ρ Filter.atTop (nhds ρ_star))
    (_hrep : ∀ k, ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 (v k) w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ((ρ k).toLp : Torus3 → ℝ)),
    ∃ (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
      (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
      groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) ∧
      Filter.Tendsto v Filter.atTop (nhds v_star)

#audit_type FormalChemPDE.theorem_8B3_boundary_and_connected_surjectivity_unconditional :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam),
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
      (O ∩ V).Nonempty → O ⊆ V)

#audit_type FormalChemPDE.theorem_8B3_singlet_global_diffeo_unconditional :
  ∀ {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam),
    let hp1 := lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2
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
      (∀ y ∈ V, f (g y) = y)

#audit_type FormalChemPDE.theorem_8B4_moreau_yosida_converges_unconditional :
  ∀ (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (_hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)),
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
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v_star)
"###

private meta def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

private meta structure Counts where
  modules : Nat := 0
  declarations : Nat := 0
  privateNames : Nat := 0

private meta def Counts.add (c : Counts) (size privateCount : Nat) : Counts :=
  ⟨c.modules + 1, c.declarations + size, c.privateNames + privateCount⟩

private meta def Counts.report (c : Counts) (label : String) : IO Unit :=
  IO.println s!"[a2] {label}: modules={c.modules}, declarations={c.declarations}, private names={c.privateNames}"

-- Run with initialized environment extensions for both collectAxioms and
-- getImplementedBy?. The executable supplies independent private-olean counts.
elab "#audit_axioms " tauModules:num tauDecls:num tauPrivate:num : command => do
  let env ← getEnv
  let mut core : Counts := {}
  let mut vendor : Counts := {}
  let mut tau : Counts := {}
  let mut union : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let isTau := (`TauCeti).isPrefixOf mod
    unless isTau || (`FormalChemPDE).isPrefixOf mod do continue
    unless env.header.imports.any (fun i => i.module == mod && i.importAll) do
      throwError "{mod}: missing direct import all"
    let mut moduleUnion : NameSet := {}
    let mut privateCount := 0
    for name in data.constNames do
      let some cinfo := env.find? name
        | throwError "{mod}: missing compiled declaration {name}"
      if cinfo.isUnsafe then
        throwError "{mod}: unsafe declaration {name}"
      if let some impl := Lean.Compiler.getImplementedBy? env name then
        throwError "{mod}: {name} is implemented_by {impl}"
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{mod}: {name} depends on disallowed axiom {ax}"
        moduleUnion := moduleUnion.insert ax
        union := union.insert ax
      if isPrivateName name then privateCount := privateCount + 1
    let size := data.constNames.size
    if isTau then
      tau := tau.add size privateCount
    else
      if (`FormalChemPDE.Periodic.Vendor).isPrefixOf mod then
        vendor := vendor.add size privateCount
      else
        core := core.add size privateCount
      IO.println s!"[a2] {mod}: declarations={size}, private names={privateCount}, axioms {moduleUnion.toArray.qsort Name.lt}"
  unless tau.modules == tauModules.getNat && tau.declarations == tauDecls.getNat &&
      tau.privateNames == tauPrivate.getNat do
    throwError "TauCeti inventory mismatch: audited {tau.modules}/{tau.declarations}/{tau.privateNames}, expected {tauModules}/{tauDecls}/{tauPrivate}"
  core.report "FormalChemPDE core"
  vendor.report "FormalChemPDE/Periodic/Vendor/"
  tau.report "TauCeti (transitive, public + private)"
  IO.println s!"[a2] axiom union {union.toArray.qsort Name.lt}, unsafe=0, implemented_by=0"

local macro "forbiddenTokens" : term => `(["sorry", "admit", "axiom", "megatheorem", "native_decide", "unsafe", "implemented_by"])

private meta def checkToken (ctx : Parser.InputContext) (stx : Syntax) (token : String) : IO Unit := do
  if (forbiddenTokens).contains token then
    let pos := ctx.fileMap.toPosition (stx.getPos?.getD 0)
    throw <| IO.userError s!"[b] {ctx.fileName}:{pos.line}:{pos.column + 1}: forbidden token {token}"

private meta partial def scanSyntax (ctx : Parser.InputContext) (stx : Syntax) : IO Unit := do
  let kind := stx.getKind
  if [``Parser.Command.docComment, ``Parser.Command.moduleDoc, strLitKind,
      interpolatedStrLitKind, charLitKind].contains kind then return
  match stx with
  | .ident _ _ name _ => checkName name
  | .atom _ token => checkToken ctx stx token
  | .node _ _ children =>
    if let some name := stx.isNameLit? then checkName name
    else children.forM (scanSyntax ctx)
  | .missing => pure ()
where
  checkName (name : Name) : IO Unit := do
    for part in name.components do
      if let .str _ token := part then checkToken ctx stx token

private def sourceFiles : IO (Array System.FilePath) := do
  let sources ← (System.FilePath.mk "FormalChemPDE").walkDir
  return #[(System.FilePath.mk "FormalChemPDE.lean")] ++ (sources.filter (·.extension == some "lean")).qsort (·.toString < ·.toString)

/-- Parse in the source module's own import context. Inspect original syntax,
including terms in interpolated strings. Lean handles escapes and nested comments. -/
elab "#audit_source " filename:str mod:ident : command => do
  let path := System.FilePath.mk filename.getString
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (header, state, messages) ← Parser.parseHeader ctx
  scanSyntax ctx header
  let env := (← getEnv).setMainModule mod.getId
  let opts := (← getOptions).setBool `Elab.async false
  -- A matching word may occur only in the opening documentation of a very
  -- large module. Keep the same lexical prefilter on the unparsed suffix.
  let mut parsed : Elab.Frontend.State := {
    parserState := state, commandState := Elab.Command.mkState env messages opts, cmdPos := state.pos }
  while !ctx.atEnd parsed.parserState.pos do
    let rest := ctx.extract parsed.parserState.pos ctx.endPos
    unless (forbiddenTokens).any (fun word => rest.contains word) do break
    let (done, next) ← (Elab.Frontend.processCommand.run { inputCtx := ctx }).run parsed
    scanSyntax ctx next.commands.back!
    if done && !ctx.atEnd next.parserState.pos then
      throwError "source audit stopped early in {path}"
    parsed := next
  if parsed.commandState.messages.hasErrors then
    for msg in parsed.commandState.messages.toList do IO.eprintln (← msg.toString)
    throwError "failed to parse or elaborate {path} during source audit"

private def runLean (source : String) : IO IO.Process.Output := do
  let args := #["--stdin", "-DwarningAsError=true", "-Dwarn.sorry=true", "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
  let result ← IO.Process.output { cmd := "lean", args } source
  IO.print result.stdout
  IO.eprint result.stderr
  return result

private def tauRoot : System.FilePath := ".lake/packages/TauCeti"

/-- Read the actual transitive import closure, including non-public imports.
The extension-free environment gives the private declaration inventory. -/
private def tauInventory (mods : Array Name) : IO (Array Name × Nat × Nat) := do
  let env ← Lean.importModules (mods.map fun m => { module := m, importAll := true }) {}
    (loadExts := false)
  let taucetiMods := env.header.moduleNames.filter (`TauCeti).isPrefixOf
  let tauEnv ← Lean.importModules (taucetiMods.map fun m => { module := m, importAll := true }) {}
    (loadExts := false)
  let mut total := 0
  let mut privateCount := 0
  for mod in taucetiMods do
    let some idx := tauEnv.getModuleIdx? mod
      | throw <| IO.userError s!"[a2] failed to load {mod}"
    let names := tauEnv.header.moduleData[idx.toNat]!.constNames
    total := total + names.size
    privateCount := privateCount + (names.filter isPrivateName).size
  return (taucetiMods, total, privateCount)

public def run : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let result ← runLean ("module\nimport FormalChemPDE\nimport AxiomAudit\n" ++ contracts)
  if result.exitCode != 0 then return result.exitCode
  let passed := result.stdout.splitOn "\n" |>.filter fun s => s.startsWith "[a1] " && s.endsWith ": type OK"
  let expected := contracts.splitOn "\n" |>.filter (·.startsWith "#audit_type ")
  unless passed.length == expected.length do
    throw <| IO.userError s!"[a1] only {passed.length} of {expected.length} contracts checked"
  IO.println s!"[a1] {passed.length} full type contracts passed"

  let files ← sourceFiles
  let mods ← files.mapM fun path => moduleNameOfFileName path (some ".")
  let (tauMods, decls, privateCount) ← tauInventory mods
  -- 'import all' is not transitive. Ask Lean to initialize extensions for
  -- the same private imports, including modules added after this milestone.
  let mut imports := "module\nimport AxiomAudit\n"
  for mod in mods ++ tauMods do
    imports := imports ++ s!"import all {mod}\n"
  let result ← runLean (imports ++ s!"#audit_axioms {tauMods.size} {decls} {privateCount}\n")
  if result.exitCode != 0 then return result.exitCode

  let tauFiles := tauMods.map fun mod => modToFilePath tauRoot mod "lean"
  for path in files ++ tauFiles, mod in mods ++ tauMods do
    unless ← path.pathExists do
      throw <| IO.userError s!"[b] missing source for {mod}: {path}"
    let source ← IO.FS.readFile path
    -- A forbidden token must contain its spelling verbatim. Only ambiguous files
    -- need a syntax tree, with the same scoped notations and parser extensions as the build.
    unless (forbiddenTokens).any (fun word => source.contains word) do continue
    let ctx := Parser.mkInputContext source path.toString
    let (_, state, _) ← Parser.parseHeader ctx
    let header := ctx.extract 0 state.pos
    let result ← runLean (header ++ s!"\nimport AxiomAudit\n#audit_source {reprStr path.toString} {mod}\n")
    if result.exitCode != 0 then return result.exitCode
  let vendor := (mods.filter (`FormalChemPDE.Periodic.Vendor).isPrefixOf).size
  IO.println s!"[b] FormalChemPDE core={files.size - vendor}, FormalChemPDE/Periodic/Vendor/={vendor}, TauCeti={tauFiles.size}, 0 forbidden tokens"
  return 0

end AxiomAudit

public def main : IO UInt32 := AxiomAudit.run
