/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract quantitative two-state Hohenberg–Kohn stability

The potential seminorm measures the distance of two Riesz representatives to
the real line of common energy shifts. The density difference is bounded for
this seminorm by polarization, even if the seminorm has a nontrivial kernel.
-/

public section

noncomputable section

namespace FormalChemPDE.DFT

open scoped InnerProductSpace
open InnerProductSpace

variable {V H Pot : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup Pot] [Module ℝ Pot]

/-- The pivot-space pairing with a fixed state, as a complex-linear functional. -/
@[expose] def dualOfState (emb : V →L[ℂ] H) (ψ : V) : StrongDual ℂ V :=
  (toDualMap ℂ H (emb ψ)).comp emb

@[simp] theorem dualOfState_apply (emb : V →L[ℂ] H) (ψ φ : V) :
    dualOfState emb ψ φ = ⟪emb ψ, emb φ⟫_ℂ := rfl

/-- Two normalized states and the potential functionals acting on them. -/
structure TwoStatePairing (V H Pot : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup Pot] [Module ℝ Pot] where
  emb : V →L[ℂ] H
  ψ₁ : V
  ψ₂ : V
  normalized₁ : ‖emb ψ₁‖ = 1
  normalized₂ : ‖emb ψ₂‖ = 1
  ℓ₁ : Pot →ₗ[ℝ] StrongDual ℂ V
  ℓ₂ : Pot →ₗ[ℝ] StrongDual ℂ V

variable (P : TwoStatePairing V H Pot)

/-- Squared cost of subtracting the same real constant from both functionals. -/
@[expose] def shiftCost (h : Pot) (c : ℝ) : ℝ :=
  ‖P.ℓ₁ h - (c : ℂ) • dualOfState P.emb P.ψ₁‖ ^ 2 +
  ‖P.ℓ₂ h - (c : ℂ) • dualOfState P.emb P.ψ₂‖ ^ 2

@[expose] def X12SeminormSq (h : Pot) : ℝ := ⨅ c : ℝ, shiftCost P h c

@[expose] def X12Seminorm (h : Pot) : ℝ := √(X12SeminormSq P h)

theorem X12Seminorm_nonneg (h : Pot) : 0 ≤ X12Seminorm P h := Real.sqrt_nonneg _

private theorem cost_nonneg (h : Pot) (c : ℝ) : 0 ≤ shiftCost P h c :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem X12SeminormSq_le (h : Pot) (c : ℝ) : X12SeminormSq P h ≤ shiftCost P h c :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr (cost_nonneg P h)⟩ c

theorem X12Seminorm_sq (h : Pot) : X12Seminorm P h ^ 2 = X12SeminormSq P h :=
  Real.sq_sqrt (le_ciInf (cost_nonneg P h))

section Geometry

variable [CompleteSpace V]

private def rieszReal : StrongDual ℂ V →ₗ[ℝ] V where
  toFun := (toDual ℂ V).symm
  map_add' := map_add _
  map_smul' r f := by
    simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      map_smulₛₗ, Complex.conj_ofReal, Complex.coe_algebraMap]

private abbrev SumSpace (V : Type*) := WithLp 2 (V × V)

private def representative : Pot →ₗ[ℝ] SumSpace V :=
  ((WithLp.linearEquiv 2 ℝ (V × V)).symm.toLinearMap).comp
    ((rieszReal.comp P.ℓ₁).prod (rieszReal.comp P.ℓ₂))

private def shiftVector : SumSpace V :=
  WithLp.toLp 2 (rieszReal (dualOfState P.emb P.ψ₁), rieszReal (dualOfState P.emb P.ψ₂))

private lemma component_cost (f g : StrongDual ℂ V) (c : ℝ) :
    ‖rieszReal f - c • rieszReal g‖ = ‖f - (c : ℂ) • g‖ := by
  rw [← map_smul, ← map_sub]
  have hs : c • g = (c : ℂ) • g := by
    ext φ
    exact RCLike.real_smul_eq_coe_mul c (g φ)
  rw [hs]
  exact (toDual ℂ V).symm.norm_map _

private theorem cost_eq_dist_sq (h : Pot) (c : ℝ) :
    shiftCost P h c = ‖representative P h - c • shiftVector P‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg₂ (· + ·) (congrArg (· ^ 2) (component_cost _ _ c).symm)
    (congrArg (· ^ 2) (component_cost _ _ c).symm)

attribute [local instance] InnerProductSpace.complexToReal

private abbrev shiftLine := ℝ ∙ shiftVector P

private def projected : Pot →ₗ[ℝ] SumSpace V :=
  (shiftLine P)ᗮ.starProjection.toLinearMap.comp (representative P)

/-- Coefficient of the orthogonal projection onto the common real shift line. -/
def optimalShift (h : Pot) : ℝ :=
  ⟪shiftVector P, representative P h⟫_ℝ / ‖shiftVector P‖ ^ 2

private theorem cost_split (h : Pot) (c : ℝ) :
    shiftCost P h c = ‖(optimalShift P h - c) • shiftVector P‖ ^ 2 + ‖projected P h‖ ^ 2 := by
  let z := shiftVector P
  let x := representative P h
  let L := shiftLine P
  have hc : c • z ∈ L := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hproj : L.starProjection x = optimalShift P h • z :=
    Submodule.starProjection_singleton ℝ x
  rw [cost_eq_dist_sq]
  change ‖x - c • z‖ ^ 2 = _
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (x - c • z) L,
    map_sub, map_sub, L.starProjection_eq_self_iff.mpr hc,
    L.starProjection_orthogonal_apply_eq_zero hc, sub_zero, hproj, sub_smul]
  rfl

private theorem inf_eq_projected (h : Pot) : X12SeminormSq P h = ‖projected P h‖ ^ 2 := by
  apply le_antisymm
  · simpa [cost_split] using X12SeminormSq_le P h (optimalShift P h)
  · apply le_ciInf
    intro c
    rw [cost_split]
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem norm_eq_projected (h : Pot) : X12Seminorm P h = ‖projected P h‖ := by
  simp [X12Seminorm, inf_eq_projected]

private theorem shiftVector_ne_zero : shiftVector P ≠ 0 := by
  intro hz
  have hf : (toDual ℂ V).symm (dualOfState P.emb P.ψ₁) = 0 :=
    congrArg WithLp.fst hz
  have hg : dualOfState P.emb P.ψ₁ = 0 := (map_eq_zero_iff _ (toDual ℂ V).symm.injective).mp hf
  have hv := DFunLike.congr_fun hg P.ψ₁
  have hs := congrArg Complex.re hv
  simp [inner_self_eq_norm_sq_to_K, P.normalized₁] at hs

theorem X12SeminormSq_eq_optimalShift (h : Pot) :
    X12SeminormSq P h = shiftCost P h (optimalShift P h) := by
  simp [inf_eq_projected, cost_split]

theorem X12SeminormSq_attained (h : Pot) :
    ∃! c : ℝ, X12SeminormSq P h = shiftCost P h c := by
  refine ⟨optimalShift P h, X12SeminormSq_eq_optimalShift P h, ?_⟩
  intro c hc
  rw [inf_eq_projected, cost_split] at hc
  have hz : ‖(optimalShift P h - c) • shiftVector P‖ = 0 := by nlinarith
  have he := smul_eq_zero.mp (norm_eq_zero.mp hz)
  exact (sub_eq_zero.mp (he.resolve_right (shiftVector_ne_zero P))).symm

theorem X12SeminormSq_parallelogram (h k : Pot) :
    X12SeminormSq P (h + k) + X12SeminormSq P (h - k) =
      2 * X12SeminormSq P h + 2 * X12SeminormSq P k := by
  simpa only [inf_eq_projected, map_add, map_sub, ← mul_add] using
    parallelogram_law_with_norm ℂ (projected P h) (projected P k)

theorem X12Seminorm_smul (r : ℝ) (h : Pot) :
    X12Seminorm P (r • h) = |r| * X12Seminorm P h := by
  simp [norm_eq_projected, norm_smul, Real.norm_eq_abs]

theorem X12Seminorm_add_le (h k : Pot) :
    X12Seminorm P (h + k) ≤ X12Seminorm P h + X12Seminorm P k := by
  simpa only [norm_eq_projected, map_add] using norm_add_le (projected P h) (projected P k)

theorem X12Seminorm_eq_zero_iff (h : Pot) :
    X12Seminorm P h = 0 ↔ ∃ c : ℝ,
      P.ℓ₁ h = (c : ℂ) • dualOfState P.emb P.ψ₁ ∧
      P.ℓ₂ h = (c : ℂ) • dualOfState P.emb P.ψ₂ := by
  constructor
  · intro hz
    obtain ⟨c, hc, _⟩ := X12SeminormSq_attained P h
    rw [← X12Seminorm_sq, hz] at hc
    unfold shiftCost at hc
    refine ⟨c, sub_eq_zero.mp (norm_eq_zero.mp ?_), sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    · nlinarith [sq_nonneg ‖P.ℓ₂ h - (c : ℂ) • dualOfState P.emb P.ψ₂‖]
    · nlinarith [sq_nonneg ‖P.ℓ₁ h - (c : ℂ) • dualOfState P.emb P.ψ₁‖]
  · rintro ⟨c, h₁, h₂⟩
    have hc := X12SeminormSq_le P h c
    rw [← X12Seminorm_sq] at hc
    simp [shiftCost, h₁, h₂] at hc
    exact hc


/-- The supremum of absolute values on the seminorm unit ball.
The domination results below apply to seminorm-bounded functionals. -/
@[expose] def X12DualNorm (Λ : Pot →ₗ[ℝ] ℝ) : ℝ :=
  sSup {r : ℝ | ∃ h : Pot, X12Seminorm P h ≤ 1 ∧ r = |Λ h|}

private lemma zero_mem_values (Λ : Pot →ₗ[ℝ] ℝ) :
    (0 : ℝ) ∈ {r : ℝ | ∃ h : Pot, X12Seminorm P h ≤ 1 ∧ r = |Λ h|} := by
  exact ⟨0, by simp [norm_eq_projected], by simp⟩

omit [CompleteSpace V] in
private lemma bounds_values {Λ : Pot →ₗ[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ h, |Λ h| ≤ K * X12Seminorm P h) :
    K ∈ upperBounds {r : ℝ | ∃ h : Pot, X12Seminorm P h ≤ 1 ∧ r = |Λ h|} := by
  rintro _ ⟨h, hh, rfl⟩
  exact (hb h).trans ((mul_le_mul_of_nonneg_left hh hK).trans_eq (mul_one _))

theorem X12DualNorm_le {Λ : Pot →ₗ[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ h, |Λ h| ≤ K * X12Seminorm P h) : X12DualNorm P Λ ≤ K :=
  csSup_le ⟨0, zero_mem_values P Λ⟩ (bounds_values P hK hb)

theorem abs_le_X12DualNorm_mul (Λ : Pot →ₗ[ℝ] ℝ)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ h, |Λ h| ≤ K * X12Seminorm P h) (h : Pot) :
    |Λ h| ≤ X12DualNorm P Λ * X12Seminorm P h := by
  obtain ⟨K, hK, hbound⟩ := hb
  rcases (X12Seminorm_nonneg P h).eq_or_lt with hz | hp
  · simpa [← hz] using hbound h
  have hval : |Λ ((X12Seminorm P h)⁻¹ • h)| ≤ X12DualNorm P Λ := by
    apply le_csSup ⟨K, bounds_values P hK hbound⟩
    exact ⟨_, by simp [X12Seminorm_smul, abs_of_pos (inv_pos.mpr hp), hp.ne'], rfl⟩
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul] at hval
  exact (div_le_iff₀ hp).mp hval

theorem X12DualNorm_eq_sInf (Λ : Pot →ₗ[ℝ] ℝ)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ h, |Λ h| ≤ K * X12Seminorm P h) :
    X12DualNorm P Λ = sInf {K : ℝ | 0 ≤ K ∧ ∀ h, |Λ h| ≤ K * X12Seminorm P h} := by
  obtain ⟨K, hK, hbound⟩ := hb
  apply le_antisymm
  · exact le_csInf ⟨K, hK, hbound⟩ fun _ hC => X12DualNorm_le P hC.1 hC.2
  · exact csInf_le ⟨0, fun _ hC => hC.1⟩
      ⟨le_csSup ⟨K, bounds_values P hK hbound⟩ (zero_mem_values P Λ),
       abs_le_X12DualNorm_mul P Λ ⟨K, hK, hbound⟩⟩

end Geometry

/-- Cauchy–Schwarz for a continuous Hermitian form with nonnegative diagonal.
The form may have a kernel. -/
theorem form_cauchy_schwarz (a : V →L⋆[ℂ] StrongDual ℂ V)
    (herm : ∀ x y, a y x = star (a x y)) (pos : ∀ x, 0 ≤ (a x x).re) (x y : V) :
    ‖a x y‖ ^ 2 ≤ (a x x).re * (a y y).re := by
  let core : PreInnerProductSpace.Core ℂ V := {
    inner := fun u v => a u v
    conj_inner_symm := fun u v => (herm v u).symm
    re_inner_nonneg := pos
    add_left := fun u v t => by simp
    smul_left := fun u v r => by simp }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ V _ _ _ core x y
  change ‖a x y‖ * ‖a y x‖ ≤ (a x x).re * (a y y).re at h
  simpa only [herm x y, norm_star, sq] using h

theorem form_dual_norm_sq_le (a : V →L⋆[ℂ] StrongDual ℂ V)
    (herm : ∀ x y, a y x = star (a x y)) (pos : ∀ x, 0 ≤ (a x x).re)
    {M : ℝ} (hM : 0 ≤ M) (upper : ∀ x, (a x x).re ≤ M * ‖x‖ ^ 2) (x : V) :
    ‖a x‖ ^ 2 ≤ M * (a x x).re := by
  let B := M * (a x x).re
  have hB : 0 ≤ B := mul_nonneg hM (pos x)
  have hb : ‖a x‖ ≤ √B := by
    apply (a x).opNorm_le_bound (Real.sqrt_nonneg _)
    intro y
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hB]
    have h := (form_cauchy_schwarz a herm pos x y).trans
      (mul_le_mul_of_nonneg_left (upper y) (pos x))
    simpa [B, mul_left_comm, mul_comm, mul_assoc] using h
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hB)

/-- Weak comparison equations for two shifted Hamiltonian forms.
The sign convention is `w = v₁ - v₂`, `e = E₁ - E₂`, and `Δρ = ρ₁ - ρ₂`. -/
structure TwoStateHKSystem (V H Pot : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup Pot] [Module ℝ Pot]
    extends TwoStatePairing V H Pot where
  a₁ : V →L⋆[ℂ] StrongDual ℂ V
  a₂ : V →L⋆[ℂ] StrongDual ℂ V
  herm₁ : ∀ x y, a₁ y x = star (a₁ x y)
  herm₂ : ∀ x y, a₂ y x = star (a₂ x y)
  pos₁ : ∀ x, 0 ≤ (a₁ x x).re
  pos₂ : ∀ x, 0 ≤ (a₂ x x).re
  M₁ : ℝ
  M₂ : ℝ
  M₁_nonneg : 0 ≤ M₁
  M₂_nonneg : 0 ≤ M₂
  upper₁ : ∀ x, (a₁ x x).re ≤ M₁ * ‖x‖ ^ 2
  upper₂ : ∀ x, (a₂ x x).re ≤ M₂ * ‖x‖ ^ 2
  ground₁ : (a₁ ψ₁ ψ₁).re = 0
  ground₂ : (a₂ ψ₂ ψ₂).re = 0
  Δρ : Pot →ₗ[ℝ] ℝ
  re_cross_symm : ∀ h, (ℓ₁ h ψ₂).re = (ℓ₂ h ψ₁).re
  density_diff_eq : ∀ h, Δρ h = (ℓ₁ h ψ₁).re - (ℓ₂ h ψ₂).re
  w : Pot
  e : ℝ
  weak₂ : ∀ φ, ℓ₂ w φ - (e : ℂ) * ⟪emb ψ₂, emb φ⟫_ℂ = a₁ ψ₂ φ
  weak₁ : ∀ φ, ℓ₁ w φ - (e : ℂ) * ⟪emb ψ₁, emb φ⟫_ℂ = -(a₂ ψ₁ φ)

variable (S : TwoStateHKSystem V H Pot)

theorem bregman_identity :
    (S.a₁ S.ψ₂ S.ψ₂).re + (S.a₂ S.ψ₁ S.ψ₁).re = -S.Δρ S.w := by
  have h₁ := congrArg Complex.re (S.weak₁ S.ψ₁)
  have h₂ := congrArg Complex.re (S.weak₂ S.ψ₂)
  simp [inner_self_eq_norm_sq_to_K, S.normalized₁, S.normalized₂] at h₁ h₂
  rw [S.density_diff_eq]
  linarith

theorem bregman_nonneg : 0 ≤ -S.Δρ S.w := by
  rw [← bregman_identity]
  exact add_nonneg (S.pos₁ _) (S.pos₂ _)

theorem polarization_identity (h : Pot) (c : ℝ) :
    S.Δρ h = ((S.ℓ₁ h - (c : ℂ) • dualOfState S.emb S.ψ₁ +
      (S.ℓ₂ h - (c : ℂ) • dualOfState S.emb S.ψ₂)) (S.ψ₁ - S.ψ₂)).re := by
  rw [S.density_diff_eq]
  simp [map_sub, inner_self_eq_norm_sq_to_K, S.normalized₁, S.normalized₂, Complex.mul_re]
  have hcross := inner_re_symm (𝕜 := ℂ) (S.emb S.ψ₁) (S.emb S.ψ₂)
  change (⟪S.emb S.ψ₁, S.emb S.ψ₂⟫_ℂ).re = (⟪S.emb S.ψ₂, S.emb S.ψ₁⟫_ℂ).re at hcross
  rw [hcross, S.re_cross_symm]
  ring


variable [CompleteSpace V]

theorem density_pairing_bound (h : Pot) :
    |S.Δρ h| ≤ √2 * X12Seminorm S.toTwoStatePairing h * ‖S.ψ₁ - S.ψ₂‖ := by
  let P := S.toTwoStatePairing
  obtain ⟨c, hc, _⟩ := X12SeminormSq_attained P h
  let f := S.ℓ₁ h - (c : ℂ) • dualOfState S.emb S.ψ₁
  let g := S.ℓ₂ h - (c : ℂ) • dualOfState S.emb S.ψ₂
  have hsum : ‖f‖ + ‖g‖ ≤ √2 * X12Seminorm P h := by
    apply (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (X12Seminorm_nonneg _ _))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), X12Seminorm_sq, hc]
    change (‖f‖ + ‖g‖) ^ 2 ≤ 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2)
    nlinarith [sq_nonneg (‖f‖ - ‖g‖)]
  rw [polarization_identity S h c]
  calc
    |((f + g) (S.ψ₁ - S.ψ₂)).re| ≤ ‖(f + g) (S.ψ₁ - S.ψ₂)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖f + g‖ * ‖S.ψ₁ - S.ψ₂‖ := (f + g).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans hsum) (norm_nonneg _)

private lemma density_bound (h : Pot) :
    |S.Δρ h| ≤ (√2 * ‖S.ψ₁ - S.ψ₂‖) * X12Seminorm S.toTwoStatePairing h := by
  simpa only [mul_right_comm] using density_pairing_bound S h

theorem density_dual_norm_le :
    X12DualNorm S.toTwoStatePairing S.Δρ ≤ √2 * ‖S.ψ₁ - S.ψ₂‖ :=
  X12DualNorm_le _ (by positivity) (density_bound S)

omit [CompleteSpace V] in
theorem stability_sq_le_bregman :
    X12Seminorm S.toTwoStatePairing S.w ^ 2 ≤ max S.M₁ S.M₂ * (-S.Δρ S.w) := by
  have h₁ : S.ℓ₁ S.w - (S.e : ℂ) • dualOfState S.emb S.ψ₁ = -(S.a₂ S.ψ₁) :=
    ContinuousLinearMap.ext (S.weak₁)
  have h₂ : S.ℓ₂ S.w - (S.e : ℂ) • dualOfState S.emb S.ψ₂ = S.a₁ S.ψ₂ :=
    ContinuousLinearMap.ext (S.weak₂)
  rw [X12Seminorm_sq, ← bregman_identity, mul_add]
  apply (X12SeminormSq_le _ _ S.e).trans
  unfold shiftCost
  rw [h₁, h₂, norm_neg, add_comm]
  exact add_le_add
    ((form_dual_norm_sq_le _ S.herm₁ S.pos₁ S.M₁_nonneg S.upper₁ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.pos₁ _)))
    ((form_dual_norm_sq_le _ S.herm₂ S.pos₂ S.M₂_nonneg S.upper₂ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (S.pos₂ _)))

theorem stability_le_dual_norm :
    X12Seminorm S.toTwoStatePairing S.w ≤ max S.M₁ S.M₂ * X12DualNorm S.toTwoStatePairing S.Δρ := by
  let P := S.toTwoStatePairing
  let M := max S.M₁ S.M₂
  let K := √2 * ‖S.ψ₁ - S.ψ₂‖
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hM : 0 ≤ M := S.M₁_nonneg.trans (le_max_left _ _)
  have hdual := abs_le_X12DualNorm_mul P S.Δρ ⟨K, hK, density_bound S⟩ S.w
  have hD : -S.Δρ S.w ≤ X12DualNorm P S.Δρ * X12Seminorm P S.w :=
    (neg_le_abs _).trans hdual
  have hsq := (stability_sq_le_bregman S).trans (mul_le_mul_of_nonneg_left hD hM)
  rw [sq, ← mul_assoc] at hsq
  rcases (X12Seminorm_nonneg P S.w).eq_or_lt with hz | hp
  · have hnonneg : 0 ≤ X12DualNorm P S.Δρ :=
      le_csSup ⟨K, bounds_values P hK (density_bound S)⟩ (zero_mem_values P S.Δρ)
    exact hz ▸ mul_nonneg hM hnonneg
  · exact le_of_mul_le_mul_right hsq hp

/-- The three two-state stability estimates (4E.2), with the pointwise density bound. -/
theorem abstract_theorem_4E1 :
    X12Seminorm S.toTwoStatePairing S.w ^ 2 ≤ max S.M₁ S.M₂ * (-S.Δρ S.w) ∧
    X12Seminorm S.toTwoStatePairing S.w ≤ max S.M₁ S.M₂ * X12DualNorm S.toTwoStatePairing S.Δρ ∧
    X12DualNorm S.toTwoStatePairing S.Δρ ≤ √2 * ‖S.ψ₁ - S.ψ₂‖ ∧
    ∀ h, |S.Δρ h| ≤ √2 * X12Seminorm S.toTwoStatePairing h * ‖S.ψ₁ - S.ψ₂‖ :=
  ⟨stability_sq_le_bregman S, stability_le_dual_norm S, density_dual_norm_le S,
    density_pairing_bound S⟩

end FormalChemPDE.DFT

