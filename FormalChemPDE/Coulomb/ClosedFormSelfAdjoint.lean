/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Closed semibounded Hermitian forms and the Friedrichs self-adjoint operator

This module implements the abstract complex Friedrichs representation theorem for closed,
semibounded, coercive Hermitian sesquilinear forms on a complex Hilbert space, following the
theory of Kato and Lions–Lax–Milgram–Nelson.

## Main definitions

* `FormalChemPDE.Coulomb.ClosedSemiboundedForm`: a closed semibounded Hermitian sesquilinear form
  `form` on a dense Hilbert subspace `V ⊆ H`, together with a shift `gamma` making
  `u v ↦ form u v + gamma * ⟪emb u, emb v⟫` coercive.
* `FormalChemPDE.Coulomb.ClosedSemiboundedForm.shifted`: the coercive shifted form `q_gamma`.
* `FormalChemPDE.Coulomb.ClosedSemiboundedForm.op`: the bounded operator representing `q_gamma`
  (`⟪op u, v⟫ = q_gamma u v`).
* `FormalChemPDE.Coulomb.ClosedSemiboundedForm.resolvent`: the bounded resolvent
  `R_gamma : H →L[ℂ] V` with `q_gamma (R_gamma f) v = ⟪f, emb v⟫`.
* `FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp`: the Friedrichs associated
  unbounded operator `A : H →ₗ.[ℂ] H` with dense domain `range (emb ∘ R_gamma)`.

## Main results

* `FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp_isSelfAdjoint`: `A` is self-adjoint
  in Mathlib's `LinearPMap` sense (`A.adjoint = A`); the reverse domain inclusion is proved
  directly from surjectivity of `A + gamma • 1`, without invoking `IsSelfAdjoint.dense_domain`.
* `FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp_form_eq`: the form identity
  `⟪A x, emb v⟫ = form (domainToV x) v`.
* `FormalChemPDE.Coulomb.ClosedSemiboundedForm.associatedOp_semibounded`:
  `(-gamma) * ‖x‖ ^ 2 ≤ re ⟪x, A x⟫`.
* `FormalChemPDE.Coulomb.ClosedSemiboundedForm.variational_minimizer_is_eigenstate`: a minimizer
  of the Rayleigh quotient is an eigenvector of `A`.

## Conventions

`inner ℂ x y` (`⟪x, y⟫_ℂ`) is conjugate-linear in the first argument and `ℂ`-linear in the second.
Throughout, `form` is conjugate-linear in the first argument and `ℂ`-linear in the second, and
Hermitian symmetric: `form v u = star (form u v)`.
-/

@[expose] public section

noncomputable section

namespace FormalChemPDE.Coulomb

open RCLike LinearMap ContinuousLinearMap InnerProductSpace

open scoped NNReal

/-- A closed semibounded Hermitian sesquilinear form on a dense Hilbert subspace `V ⊆ H`.

The form `form` is conjugate-linear in the first argument, `ℂ`-linear in the second, Hermitian
symmetric, bounded by `c_high`, and coercive up to the shift `gamma`:

`c_low * ‖u‖ ^ 2 ≤ (form u u).re + gamma * ‖emb u‖ ^ 2`.

The shifted form `q_gamma u v = form u v + gamma * ⟪emb u, emb v⟫` is therefore an equivalent
inner product on `V`. -/
structure ClosedSemiboundedForm (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The continuous embedding of the form domain into the Hilbert space. -/
  emb : V →L[ℂ] H
  /-- The embedding is injective. -/
  emb_injective : Function.Injective emb
  /-- The embedding has dense range. -/
  emb_dense : Dense (Set.range emb)
  /-- The Hermitian sesquilinear form. -/
  form : V →L⋆[ℂ] V →L[ℂ] ℂ
  /-- Hermitian symmetry of the form. -/
  form_symm : ∀ u v : V, form v u = star (form u v)
  /-- The shift constant `gamma`. -/
  gamma : ℝ
  /-- The coercivity constant. -/
  c_low : ℝ
  /-- The coercivity constant is positive. -/
  hc_low : 0 < c_low
  /-- The continuity (boundedness) constant. -/
  c_high : ℝ
  /-- The continuity constant is positive. -/
  hc_high : 0 < c_high
  /-- Coercivity of the shifted form. -/
  coercive : ∀ u : V, c_low * ‖u‖ ^ 2 ≤ (form u u).re + gamma * ‖emb u‖ ^ 2
  /-- Boundedness of the form. -/
  bounded : ∀ u v : V, ‖form u v‖ ≤ c_high * ‖u‖ * ‖v‖

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ClosedSemiboundedForm

variable (q : ClosedSemiboundedForm V H)

/-! ### Elementary properties of a `ClosedSemiboundedForm` -/

theorem form_add_left (u₁ u₂ v : V) : q.form (u₁ + u₂) v = q.form u₁ v + q.form u₂ v := by
  simp

theorem form_smul_left (c : ℂ) (u v : V) : q.form (c • u) v = star c * q.form u v := by
  simp

theorem form_add_right (u v₁ v₂ : V) : q.form u (v₁ + v₂) = q.form u v₁ + q.form u v₂ := by
  simp

theorem form_smul_right (c : ℂ) (u v : V) : q.form u (c • v) = c * q.form u v := by
  simp

theorem form_sub_left (u₁ u₂ v : V) : q.form (u₁ - u₂) v = q.form u₁ v - q.form u₂ v := by
  simp

theorem form_sub_right (u v₁ v₂ : V) : q.form u (v₁ - v₂) = q.form u v₁ - q.form u v₂ := by
  simp

theorem re_form_symm (u v : V) : (q.form v u).re = (q.form u v).re := by
  rw [q.form_symm u v]
  simp

/-! ### The shifted coercive form `q_gamma` -/

/-- The sesquilinear form `(u, v) ↦ ⟪emb u, emb v⟫`. -/
def embBilin : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  (innerSL ℂ).comp (q.emb.adjoint.comp q.emb)

theorem embBilin_apply (u v : V) : q.embBilin u v = ⟪q.emb u, q.emb v⟫_ℂ := by
  simp only [embBilin, ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMap.adjoint_inner_left q.emb v (q.emb u)

/-- The shifted form `q_gamma u v = form u v + gamma * ⟪emb u, emb v⟫`. -/
def shifted : V →L⋆[ℂ] V →L[ℂ] ℂ := q.form + (q.gamma : ℂ) • q.embBilin

theorem shifted_apply (u v : V) :
    q.shifted u v = q.form u v + (q.gamma : ℂ) * ⟪q.emb u, q.emb v⟫_ℂ := by
  simp only [shifted, add_apply, smul_apply, q.embBilin_apply, smul_eq_mul]

theorem shifted_symm (u v : V) : q.shifted v u = star (q.shifted u v) := by
  rw [shifted_apply, shifted_apply, q.form_symm u v]
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]

theorem shifted_coercive (u : V) : q.c_low * ‖u‖ ^ 2 ≤ (q.shifted u u).re := by
  have h2 : ((q.gamma : ℂ) * ⟪q.emb u, q.emb u⟫_ℂ).re = q.gamma * ‖q.emb u‖ ^ 2 := by
    rw [Complex.re_ofReal_mul]
    congr 1
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [shifted_apply, Complex.add_re, h2]
  linarith [q.coercive u]

theorem shifted_bounded (u v : V) :
    ‖q.shifted u v‖ ≤ (q.c_high + |q.gamma| * ‖q.emb‖ ^ 2) * ‖u‖ * ‖v‖ := by
  rw [shifted_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖q.form u v‖ ≤ q.c_high * ‖u‖ * ‖v‖ := q.bounded u v
  have h2 : ‖(q.gamma : ℂ) * ⟪q.emb u, q.emb v⟫_ℂ‖ ≤ |q.gamma| * ‖q.emb‖ ^ 2 * ‖u‖ * ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |q.gamma| * ‖⟪q.emb u, q.emb v⟫_ℂ‖ ≤ |q.gamma| * (‖q.emb u‖ * ‖q.emb v‖) := by
          gcongr; exact norm_inner_le_norm _ _
      _ ≤ |q.gamma| * ((‖q.emb‖ * ‖u‖) * (‖q.emb‖ * ‖v‖)) := by
          gcongr
          · exact q.emb.le_opNorm u
          · exact q.emb.le_opNorm v
      _ = |q.gamma| * ‖q.emb‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
  calc _ ≤ q.c_high * ‖u‖ * ‖v‖ + |q.gamma| * ‖q.emb‖ ^ 2 * ‖u‖ * ‖v‖ := add_le_add h1 h2
    _ = (q.c_high + |q.gamma| * ‖q.emb‖ ^ 2) * ‖u‖ * ‖v‖ := by ring

/-! ### The Riesz representative of `q_gamma` on `V` -/

/-- The bounded operator on `V` representing the shifted form: `⟪op u, v⟫ = q_gamma u v`. -/
def op : V →L[ℂ] V := InnerProductSpace.continuousLinearMapOfBilin q.shifted

theorem inner_op (u v : V) : ⟪q.op u, v⟫_ℂ = q.shifted u v :=
  InnerProductSpace.continuousLinearMapOfBilin_apply q.shifted u v

theorem op_unique {u : V} {f : V} (h : ∀ v : V, ⟪f, v⟫_ℂ = q.shifted u v) : f = q.op u :=
  InnerProductSpace.unique_continuousLinearMapOfBilin q.shifted h

/-! ### The complex Lax–Milgram theorem -/

theorem op_bounded_below (u : V) : q.c_low * ‖u‖ ≤ ‖q.op u‖ := by
  rcases eq_or_lt_of_le (norm_nonneg u) with h | h
  · rw [← h]; simp
  · have h1 : q.c_low * ‖u‖ ^ 2 ≤ (⟪q.op u, u⟫_ℂ).re := by
      rw [q.inner_op]; exact q.shifted_coercive u
    have h2 : (⟪q.op u, u⟫_ℂ).re ≤ ‖q.op u‖ * ‖u‖ :=
      (re_le_norm (K := ℂ) _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    have h3 : q.c_low * ‖u‖ ^ 2 ≤ ‖q.op u‖ * ‖u‖ := h1.trans h2
    nlinarith [h3, h, pow_pos h 2, q.hc_low]

theorem op_injective : Function.Injective q.op := by
  intro a b hab
  have h0 : q.op (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have h1 := q.op_bounded_below (a - b)
  rw [h0, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := by
    rcases eq_or_lt_of_le (norm_nonneg (a - b)) with h | h
    · exact h.symm
    · have := q.hc_low
      nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

theorem op_antilipschitz : ∃ K : ℝ≥0, 0 < K ∧ AntilipschitzWith K q.op := by
  refine ⟨Real.toNNReal q.c_low⁻¹, Real.toNNReal_pos.mpr (inv_pos.mpr q.hc_low), ?_⟩
  refine ContinuousLinearMap.antilipschitz_of_bound q.op ?_
  intro u
  rw [Real.coe_toNNReal', max_eq_left_of_lt (inv_pos.mpr q.hc_low),
    ← inv_mul_le_iff₀ (inv_pos.mpr q.hc_low)]
  simpa using q.op_bounded_below u

theorem op_isClosed_range : IsClosed (q.op.range : Set V) := by
  obtain ⟨_, _, hanti⟩ := q.op_antilipschitz
  exact hanti.isClosed_range q.op.uniformContinuous

theorem op_range_eq_top : q.op.range = ⊤ := by
  have hcs : CompleteSpace q.op.range := q.op_isClosed_range.completeSpace_coe
  rw [← q.op.range.orthogonal_orthogonal, Submodule.eq_top_iff']
  intro v w mem_w_orthogonal
  have hzero : ⟪q.op w, w⟫_ℂ = 0 := mem_w_orthogonal _ ⟨w, rfl⟩
  have hco := q.shifted_coercive w
  rw [← q.inner_op w w, hzero, Complex.zero_re] at hco
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
    nlinarith [hco, mul_pos q.hc_low (pow_pos hpos 2)]
  rw [hw0]
  exact inner_zero_left _

theorem op_bijective : Function.Bijective q.op :=
  ⟨q.op_injective, LinearMap.range_eq_top.mp q.op_range_eq_top⟩

/-- The complex Lax–Milgram equivalence: the operator representing `q_gamma` is a continuous
linear equivalence of `V`. -/
def opEquiv : V ≃L[ℂ] V :=
  ContinuousLinearEquiv.ofBijective q.op (LinearMap.ker_eq_bot.mpr q.op_injective)
    q.op_range_eq_top

theorem opEquiv_apply (u : V) : q.opEquiv u = q.op u := by
  rw [opEquiv, ContinuousLinearEquiv.coeFn_ofBijective]

/-! ### The resolvent `R_gamma : H →L[ℂ] V` -/

/-- The bounded resolvent: `q_gamma (resolvent f) v = ⟪f, emb v⟫` for all `f : H`, `v : V`. -/
def resolvent : H →L[ℂ] V :=
  (q.opEquiv.symm : V →L[ℂ] V).comp (ContinuousLinearMap.adjoint q.emb)

theorem op_resolvent (f : H) : q.op (q.resolvent f) = q.emb.adjoint f := by
  have h : q.op (q.resolvent f) = q.opEquiv (q.opEquiv.symm (q.emb.adjoint f)) := by
    rw [opEquiv_apply]
    rfl
  rw [h, ContinuousLinearEquiv.apply_symm_apply]

theorem resolvent_spec (f : H) (v : V) : q.shifted (q.resolvent f) v = ⟪f, q.emb v⟫_ℂ := by
  rw [← q.inner_op, q.op_resolvent, ContinuousLinearMap.adjoint_inner_left]

theorem resolvent_injective : Function.Injective q.resolvent := by
  intro f g hfg
  have hadj : q.emb.adjoint f = q.emb.adjoint g := by
    rw [← q.op_resolvent f, ← q.op_resolvent g, hfg]
  refine q.emb_dense.eq_of_inner_left ℂ ?_
  rintro w ⟨v, rfl⟩
  rw [← ContinuousLinearMap.adjoint_inner_left q.emb v f,
    ← ContinuousLinearMap.adjoint_inner_left q.emb v g, hadj]

theorem emb_comp_resolvent_symmetric (f g : H) :
    ⟪q.emb (q.resolvent f), g⟫_ℂ = ⟪f, q.emb (q.resolvent g)⟫_ℂ := by
  have h1 : ⟪f, q.emb (q.resolvent g)⟫_ℂ = q.shifted (q.resolvent f) (q.resolvent g) :=
    (q.resolvent_spec f _).symm
  have h2 : ⟪g, q.emb (q.resolvent f)⟫_ℂ = q.shifted (q.resolvent g) (q.resolvent f) :=
    (q.resolvent_spec g _).symm
  rw [← inner_conj_symm (q.emb (q.resolvent f)) g, h2,
    q.shifted_symm (q.resolvent f) (q.resolvent g), h1, Complex.star_def, Complex.conj_conj]

/-! ### The composite `T = emb ∘ R_gamma` and the operator domain -/

/-- The composite `T = emb ∘ R_gamma : H →L[ℂ] H`, whose range is the operator domain. -/
def T : H →L[ℂ] H := q.emb.comp q.resolvent

theorem T_apply (f : H) : q.T f = q.emb (q.resolvent f) :=
  ContinuousLinearMap.comp_apply q.emb q.resolvent f

/-- The domain of the Friedrichs operator: the range of `T = emb ∘ R_gamma`. -/
def domain : Submodule ℂ H := q.T.range

theorem mem_domain_iff (x : H) : x ∈ q.domain ↔ ∃ f : H, q.T f = x :=
  LinearMap.mem_range

theorem T_mem_domain (f : H) : q.T f ∈ q.domain :=
  LinearMap.mem_range.mpr ⟨f, rfl⟩



theorem T_injective : Function.Injective q.T :=
  q.emb_injective.comp q.resolvent_injective

theorem domRestrict_injective :
    Function.Injective (q.T.codRestrict q.domain (fun f => q.T_mem_domain f)) := by
  intro a b h
  exact q.T_injective (by simpa using Subtype.ext_iff.mp h)

theorem domRestrict_surjective :
    Function.Surjective (q.T.codRestrict q.domain (fun f => q.T_mem_domain f)) := by
  intro y
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (show (y : H) ∈ q.T.range from y.2)
  exact ⟨f, Subtype.ext (by simpa using hf)⟩

/-- `T = emb ∘ R_gamma` as a linear equivalence onto the operator domain. The inverse is only
linear (not continuous), which is all a `LinearPMap` needs. -/
def domEquiv : H ≃ₗ[ℂ] q.domain :=
  LinearEquiv.ofBijective
    (q.T.codRestrict q.domain (fun f => q.T_mem_domain f)).toLinearMap
    ⟨q.domRestrict_injective, q.domRestrict_surjective⟩

theorem domEquiv_apply (f : H) : ((q.domEquiv f : q.domain) : H) = q.T f := rfl

theorem domEquiv_symm_T (x : q.domain) : q.domEquiv (q.domEquiv.symm x) = x :=
  LinearEquiv.apply_symm_apply q.domEquiv x

/-- The element of `V` representing a point of the operator domain. -/
def domainToV (x : q.domain) : V := q.resolvent (q.domEquiv.symm x)

theorem domainToV_domEquiv (f : H) : q.domainToV (q.domEquiv f) = q.resolvent f := by
  simp [domainToV]

theorem emb_domainToV (x : q.domain) : q.emb (q.domainToV x) = (x : H) := by
  rw [domainToV, ← T_apply, ← q.domEquiv_apply (q.domEquiv.symm x), LinearEquiv.apply_symm_apply]

theorem emb_domainToV_injective : Function.Injective q.domainToV := by
  intro x y hxy
  apply Subtype.ext
  rw [← q.emb_domainToV x, ← q.emb_domainToV y, hxy]

/-! ### The Friedrichs associated operator -/

/-- The action of the Friedrichs operator, transported through `H ≃ₗ[ℂ] domain`. -/
def associatedOpToFun : q.domain →ₗ[ℂ] H :=
  ((LinearMap.id : H →ₗ[ℂ] H) - (q.gamma : ℂ) • q.T.toLinearMap).comp
    q.domEquiv.symm.toLinearMap

/-- The Friedrichs associated unbounded operator `A : H →ₗ.[ℂ] H` with domain
`range (emb ∘ R_gamma)` and action `A (emb (R_gamma f)) = f - gamma • emb (R_gamma f)`. -/
def associatedOp : H →ₗ.[ℂ] H where
  domain := q.domain
  toFun := q.associatedOpToFun

theorem associatedOp_domain : q.associatedOp.domain = q.domain := rfl

theorem associatedOp_apply_domEquiv (f : H) :
    q.associatedOp (q.domEquiv f) = f - (q.gamma : ℂ) • q.T f := by
  simp [associatedOp, associatedOpToFun, LinearEquiv.symm_apply_apply]

theorem associatedOp_apply_T (f : H) (h : q.T f ∈ q.domain) :
    q.associatedOp ⟨q.T f, h⟩ = f - (q.gamma : ℂ) • q.T f := by
  have hf : (⟨q.T f, h⟩ : q.domain) = q.domEquiv f := Subtype.ext (q.domEquiv_apply f).symm
  exact (congrArg (fun z => q.associatedOp z) hf).trans (q.associatedOp_apply_domEquiv f)

/-- `(A + gamma • 1) x = f` for `x = emb (R_gamma f)`: the surjectivity of `A + gamma • 1`. -/
theorem associatedOp_add_shift_apply_domEquiv (f : H) :
    q.associatedOp (q.domEquiv f) + (q.gamma : ℂ) • q.T f = f := by
  rw [q.associatedOp_apply_domEquiv, sub_add_cancel]

theorem associatedOp_domain_le_emb (x : q.associatedOp.domain) : ∃ u : V, q.emb u = x :=
  ⟨q.domainToV ⟨(x : H), x.2⟩, q.emb_domainToV ⟨(x : H), x.2⟩⟩

/-! ### The form identity -/

theorem associatedOp_form_eq (x : q.domain) (v : V) :
    ⟪q.associatedOp x, q.emb v⟫_ℂ = q.form (q.domainToV x) v := by
  obtain ⟨f, hf⟩ : ∃ f : H, q.domEquiv f = x := ⟨q.domEquiv.symm x, q.domEquiv_symm_T x⟩
  subst hf
  rw [q.associatedOp_apply_domEquiv, q.domainToV_domEquiv, inner_sub_left, inner_smul_left,
    Complex.conj_ofReal]
  have hspec := q.resolvent_spec f v
  rw [q.shifted_apply] at hspec
  have hform : q.form (q.resolvent f) v
      = ⟪f, q.emb v⟫_ℂ - (q.gamma : ℂ) * ⟪q.emb (q.resolvent f), q.emb v⟫_ℂ :=
    eq_sub_of_add_eq hspec
  rw [hform, T_apply]

theorem associatedOp_form_eq' (x : q.domain) (v : V) :
    ⟪q.emb v, q.associatedOp x⟫_ℂ = q.form v (q.domainToV x) := by
  rw [← inner_conj_symm, q.associatedOp_form_eq, q.form_symm (q.domainToV x) v, Complex.star_def]

/-! ### Intrinsic domain characterization and shift-independence -/

/-- **Reverse domain criterion**: if `u : V` and `f : H` satisfy the weak form identity
`∀ w, form u w = ⟪f, emb w⟫`, then `emb u` lies in the operator domain and `A (emb u) = f`.

The witness is `u = R_gamma (f + gamma • emb u)`, obtained from injectivity of `op`. -/
theorem mem_domain_of_form_eq {u : V} {f : H}
    (h : ∀ w : V, q.form u w = ⟪f, q.emb w⟫_ℂ) :
    ∃ hmem : q.emb u ∈ q.associatedOp.domain, q.associatedOp ⟨q.emb u, hmem⟩ = f := by
  set g : H := f + (q.gamma : ℂ) • q.emb u with hg
  have hshift : ∀ w : V, q.shifted u w = ⟪g, q.emb w⟫_ℂ := by
    intro w
    rw [q.shifted_apply, h w, hg, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  have hopeq : q.op u = q.op (q.resolvent g) := by
    refine ext_inner_right ℂ fun w => ?_
    rw [q.inner_op, q.inner_op, hshift w, q.resolvent_spec]
  have hu : u = q.resolvent g := q.op_injective hopeq
  have hembeq : q.emb u = q.T g := by rw [hu, T_apply]
  have hmem : q.emb u ∈ q.associatedOp.domain := by
    rw [associatedOp_domain, hembeq]; exact q.T_mem_domain g
  refine ⟨hmem, ?_⟩
  have hsub : (⟨q.emb u, hmem⟩ : q.associatedOp.domain) = ⟨q.T g, q.T_mem_domain g⟩ :=
    Subtype.ext hembeq
  rw [hsub, q.associatedOp_apply_T g (q.T_mem_domain g), ← hembeq, hg]
  abel

/-- The left-hand variant of `mem_domain_of_form_eq`, using `∀ w, form w u = ⟪emb w, f⟫`. -/
theorem mem_domain_of_form_eq_left {u : V} {f : H}
    (h : ∀ w : V, q.form w u = ⟪q.emb w, f⟫_ℂ) :
    ∃ hmem : q.emb u ∈ q.associatedOp.domain, q.associatedOp ⟨q.emb u, hmem⟩ = f := by
  refine q.mem_domain_of_form_eq fun w => ?_
  rw [q.form_symm w u, h w, Complex.star_def, inner_conj_symm]

/-- **Intrinsic domain characterization**: `x` lies in the operator domain with `A x = f`
if and only if `x = emb u` for some `u : V` satisfying the weak form identity
`∀ w, form u w = ⟪f, emb w⟫`. The right-hand side mentions neither the shift `gamma` nor the
resolvent, exhibiting the domain and action intrinsically from `emb` and `form` alone. -/
theorem associatedOp_mem_domain_iff (x f : H) :
    (∃ hx : x ∈ q.associatedOp.domain, q.associatedOp ⟨x, hx⟩ = f) ↔
      ∃ u : V, q.emb u = x ∧ ∀ w : V, q.form u w = ⟪f, q.emb w⟫_ℂ := by
  constructor
  · rintro ⟨hx, hAx⟩
    set xd : q.associatedOp.domain := ⟨x, hx⟩ with hxd
    refine ⟨q.domainToV xd, q.emb_domainToV xd, fun w => ?_⟩
    rw [← q.associatedOp_form_eq xd w, hAx]
  · rintro ⟨u, hu, hform⟩
    subst hu
    exact q.mem_domain_of_form_eq hform

/-- The left-hand variant of `associatedOp_mem_domain_iff`, using `∀ w, form w u = ⟪emb w, f⟫`. -/
theorem associatedOp_mem_domain_iff_left (x f : H) :
    (∃ hx : x ∈ q.associatedOp.domain, q.associatedOp ⟨x, hx⟩ = f) ↔
      ∃ u : V, q.emb u = x ∧ ∀ w : V, q.form w u = ⟪q.emb w, f⟫_ℂ := by
  constructor
  · rintro ⟨hx, hAx⟩
    set xd : q.associatedOp.domain := ⟨x, hx⟩ with hxd
    refine ⟨q.domainToV xd, q.emb_domainToV xd, fun w => ?_⟩
    rw [q.form_symm (q.domainToV xd) w, ← q.associatedOp_form_eq xd w, hAx,
      Complex.star_def, inner_conj_symm]
  · rintro ⟨u, hu, hform⟩
    subst hu
    exact q.mem_domain_of_form_eq_left hform

/-- **Shift-independence of the Friedrichs operator**: the associated operator depends only on
the embedding `emb` and the form `form`, not on the shift `gamma` nor on the
coercivity/continuity constants. -/
theorem associatedOp_eq_of_same_form {q₁ q₂ : ClosedSemiboundedForm V H}
    (h_emb : q₁.emb = q₂.emb) (h_form : q₁.form = q₂.form) :
    q₁.associatedOp = q₂.associatedOp := by
  have key : ∀ x f : H,
      (∃ hx : x ∈ q₁.associatedOp.domain, q₁.associatedOp ⟨x, hx⟩ = f) ↔
        ∃ hx : x ∈ q₂.associatedOp.domain, q₂.associatedOp ⟨x, hx⟩ = f := by
    intro x f
    rw [q₁.associatedOp_mem_domain_iff x f, q₂.associatedOp_mem_domain_iff x f, h_emb, h_form]
  apply LinearPMap.ext
  · apply Submodule.ext
    intro x
    constructor
    · intro hx
      obtain ⟨hx', -⟩ := (key x (q₁.associatedOp ⟨x, hx⟩)).mp ⟨hx, rfl⟩
      exact hx'
    · intro hx
      obtain ⟨hx', -⟩ := (key x (q₂.associatedOp ⟨x, hx⟩)).mpr ⟨hx, rfl⟩
      exact hx'
  · intro x hf hg
    obtain ⟨_, hval⟩ := (key x (q₁.associatedOp ⟨x, hf⟩)).mp ⟨hf, rfl⟩
    rw [← hval]

/-! ### Semiboundedness -/

theorem associatedOp_semibounded (x : q.associatedOp.domain) :
    (-q.gamma) * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), q.associatedOp x⟫_ℂ).re := by
  have hx : (x : H) = q.emb (q.domainToV x) := (q.emb_domainToV x).symm
  have h1 : ⟪(x : H), q.associatedOp x⟫_ℂ = q.form (q.domainToV x) (q.domainToV x) := by
    rw [hx]; exact q.associatedOp_form_eq' x (q.domainToV x)
  rw [h1, ← q.emb_domainToV x]
  have hco := q.coercive (q.domainToV x)
  have hnn : 0 ≤ q.c_low * ‖q.domainToV x‖ ^ 2 := mul_nonneg q.hc_low.le (sq_nonneg _)
  linarith

/-! ### Density of the operator domain -/

theorem orthogonal_domain_eq_bot : Submodule.orthogonal (q.domain) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hzero : ⟪q.T g, g⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hg _ (q.T_mem_domain g)
  have hz2 : q.shifted (q.resolvent g) (q.resolvent g) = 0 := by
    rw [q.resolvent_spec g (q.resolvent g), ← q.emb_comp_resolvent_symmetric g g, ← T_apply]
    exact hzero
  have hco := q.shifted_coercive (q.resolvent g)
  rw [hz2, Complex.zero_re] at hco
  have hR : q.resolvent g = 0 := by
    by_contra hne
    have hpos : 0 < ‖q.resolvent g‖ := norm_pos_iff.mpr hne
    nlinarith [hco, mul_pos q.hc_low (pow_pos hpos 2)]
  exact q.resolvent_injective (by rw [hR, map_zero])

theorem associatedOp_dense_domain : Dense (q.associatedOp.domain : Set H) := by
  rw [associatedOp_domain, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, q.orthogonal_domain_eq_bot,
    Submodule.bot_orthogonal_eq_top]

/-! ### Self-adjointness -/

theorem associatedOp_isFormalAdjoint : q.associatedOp.IsFormalAdjoint q.associatedOp := by
  intro x y
  have hx : (x : H) = q.emb (q.domainToV x) := (q.emb_domainToV x).symm
  have hy : (y : H) = q.emb (q.domainToV y) := (q.emb_domainToV y).symm
  calc ⟪q.associatedOp x, (y : H)⟫_ℂ
      = ⟪q.associatedOp x, q.emb (q.domainToV y)⟫_ℂ := by rw [hy]
    _ = q.form (q.domainToV x) (q.domainToV y) := q.associatedOp_form_eq x (q.domainToV y)
    _ = ⟪q.emb (q.domainToV x), q.associatedOp y⟫_ℂ :=
        (q.associatedOp_form_eq' y (q.domainToV x)).symm
    _ = ⟪(x : H), q.associatedOp y⟫_ℂ := by rw [hx]

theorem associatedOp_le_adjoint : q.associatedOp ≤ q.associatedOp.adjoint :=
  LinearPMap.IsFormalAdjoint.le_adjoint q.associatedOp_dense_domain q.associatedOp_isFormalAdjoint

/-- For any `y` in the adjoint domain, `y = T f` where `f = A† y + gamma • y`. -/
theorem exists_T_of_mem_adjoint_domain (Y : q.associatedOp.adjoint.domain) :
    ∃ f : H, (Y : H) = q.T f ∧ q.associatedOp.adjoint Y + (q.gamma : ℂ) • (Y : H) = f := by
  set y : H := (Y : H) with hy
  set f : H := q.associatedOp.adjoint Y + (q.gamma : ℂ) • y with hf
  have hkey : ∀ g : H, ⟪y - q.T f, g⟫_ℂ = 0 := by
    intro g
    have hAγ : q.associatedOp ⟨q.T g, q.T_mem_domain g⟩ + (q.gamma : ℂ) • q.T g = g :=
      q.associatedOp_add_shift_apply_domEquiv g
    have hsplit : ⟪y, g⟫_ℂ
        = ⟪y, q.associatedOp ⟨q.T g, q.T_mem_domain g⟩⟫_ℂ + (q.gamma : ℂ) * ⟪y, q.T g⟫_ℂ := by
      conv_lhs => rw [← hAγ]
      rw [inner_add_right, inner_smul_right]
    have hadj : ⟪y, q.associatedOp ⟨q.T g, q.T_mem_domain g⟩⟫_ℂ
        = ⟪q.associatedOp.adjoint Y, q.T g⟫_ℂ :=
      (LinearPMap.adjoint_isFormalAdjoint (T := q.associatedOp) q.associatedOp_dense_domain
        Y ⟨q.T g, q.T_mem_domain g⟩).symm
    have hAeq : q.associatedOp.adjoint Y = f - (q.gamma : ℂ) • y := by
      rw [hf]; abel
    have h3 : ⟪q.associatedOp.adjoint Y, q.T g⟫_ℂ
        = ⟪f, q.T g⟫_ℂ - (q.gamma : ℂ) * ⟪y, q.T g⟫_ℂ := by
      rw [hAeq, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    have h4 : ⟪q.T f, g⟫_ℂ = ⟪f, q.T g⟫_ℂ := by
      simpa [T] using q.emb_comp_resolvent_symmetric f g
    rw [inner_sub_left, hsplit, hadj, h3, h4]
    ring
  have hzero : y - q.T f = 0 := by
    have h := hkey (y - q.T f)
    rwa [inner_self_eq_zero] at h
  exact ⟨f, sub_eq_zero.mp hzero, hf.symm⟩

theorem associatedOp_adjoint_le : q.associatedOp.adjoint ≤ q.associatedOp := by
  constructor
  · intro y hy
    obtain ⟨f, hf, -⟩ := q.exists_T_of_mem_adjoint_domain ⟨y, hy⟩
    have hf' : y = q.T f := hf
    rw [hf']
    exact q.T_mem_domain f
  · intro x y hxy
    obtain ⟨f, hf, hfx⟩ := q.exists_T_of_mem_adjoint_domain x
    have hyf : (y : H) = q.T f := hxy.symm.trans hf
    have hmem : q.T f ∈ q.associatedOp.domain := q.T_mem_domain f
    have hyeq : y = (⟨q.T f, hmem⟩ : q.associatedOp.domain) := Subtype.ext hyf
    have hAy : q.associatedOp y = f - (q.gamma : ℂ) • q.T f := by
      rw [hyeq]; exact q.associatedOp_apply_T f (q.T_mem_domain f)
    have hx' : q.associatedOp.adjoint x = f - (q.gamma : ℂ) • q.T f := by
      rw [hf] at hfx; exact eq_sub_of_add_eq hfx
    rw [hx', hAy]

theorem associatedOp_adjoint_eq : q.associatedOp.adjoint = q.associatedOp :=
  le_antisymm q.associatedOp_adjoint_le q.associatedOp_le_adjoint

/-- **Friedrichs representation theorem**: the operator associated with a closed semibounded
coercive Hermitian form is self-adjoint. -/
theorem associatedOp_isSelfAdjoint : IsSelfAdjoint q.associatedOp :=
  LinearPMap.isSelfAdjoint_def.mpr q.associatedOp_adjoint_eq

theorem associatedOp_isClosed : q.associatedOp.IsClosed :=
  q.associatedOp_isSelfAdjoint.isClosed

/-! ### Quadratic expansion lemmas -/

theorem form_add_smul_re (u Φ : V) (t : ℝ) :
    (q.form (u + (t : ℂ) • Φ) (u + (t : ℂ) • Φ)).re =
      (q.form u u).re + 2 * t * (q.form u Φ).re + t ^ 2 * (q.form Φ Φ).re := by
  have hs : star (t : ℂ) = (t : ℂ) := by simp
  have hexp : q.form (u + (t : ℂ) • Φ) (u + (t : ℂ) • Φ) =
      q.form u u + (t : ℂ) * q.form u Φ + (t : ℂ) * q.form Φ u
        + ((t : ℂ) * (t : ℂ)) * q.form Φ Φ := by
    simp only [q.form_add_left, q.form_add_right, q.form_smul_left, q.form_smul_right, hs]
    ring
  rw [hexp]
  have h1 : ((t : ℂ) * (t : ℂ)) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  rw [q.re_form_symm u Φ]
  ring

theorem norm_emb_add_smul_sq (u Φ : V) (t : ℝ) :
    ‖q.emb (u + (t : ℂ) • Φ)‖ ^ 2 =
      ‖q.emb u‖ ^ 2 + 2 * t * (⟪q.emb u, q.emb Φ⟫_ℂ).re + t ^ 2 * ‖q.emb Φ‖ ^ 2 := by
  rw [map_add, map_smul, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
  simp only [RCLike.mul_re, RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem norm_emb_sq_re (u : V) : ‖q.emb u‖ ^ 2 = (⟪q.emb u, q.emb u⟫_ℂ).re := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-! ### The variational minimizer is an eigenstate -/

theorem eq_zero_of_quadratic_nonneg {D C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ D * t + C * t ^ 2) : D = 0 := by
  by_contra hD
  have hDabs : 0 < |D| := abs_pos.mpr hD
  set t : ℝ := |D| / (2 * (C + 1)) with ht
  have htpos : 0 < t := by positivity
  have h1 : 0 ≤ D + C * t := by
    have hh := h t
    rw [show D * t + C * t ^ 2 = t * (D + C * t) from by ring] at hh
    exact (mul_nonneg_iff_of_pos_left htpos).mp hh
  have h2 : 0 ≤ -D + C * t := by
    have hh := h (-t)
    rw [show D * (-t) + C * (-t) ^ 2 = t * (-D + C * t) from by ring] at hh
    exact (mul_nonneg_iff_of_pos_left htpos).mp hh
  have h3 : |D| ≤ C * t := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : C * t < |D| := by
    have hrw : C * t = |D| * (C / (2 * (C + 1))) := by rw [ht]; ring
    rw [hrw]
    have hfrac : C / (2 * (C + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith [hDabs, hfrac]
  linarith

/-- Real part of the form at a minimizer: `re q Ψ Φ = E * re ⟪emb Ψ, emb Φ⟫`. -/
theorem re_form_eq_of_minimizer (Ψ : V) (E : ℝ)
    (hmin : ∀ Φ : V, E * ‖q.emb Φ‖ ^ 2 ≤ (q.form Φ Φ).re)
    (hΨ : (q.form Ψ Ψ).re = E * ‖q.emb Ψ‖ ^ 2) (Φ : V) :
    (q.form Ψ Φ).re = E * (⟪q.emb Ψ, q.emb Φ⟫_ℂ).re := by
  have hC : 0 ≤ (q.form Φ Φ).re - E * ‖q.emb Φ‖ ^ 2 := by linarith [hmin Φ]
  have hQ : ∀ t : ℝ, 0 ≤ (2 * ((q.form Ψ Φ).re - E * (⟪q.emb Ψ, q.emb Φ⟫_ℂ).re)) * t
      + ((q.form Φ Φ).re - E * ‖q.emb Φ‖ ^ 2) * t ^ 2 := by
    intro t
    have h1 : E * (‖q.emb Ψ‖ ^ 2 + 2 * t * (⟪q.emb Ψ, q.emb Φ⟫_ℂ).re
        + t ^ 2 * ‖q.emb Φ‖ ^ 2)
        ≤ (q.form Ψ Ψ).re + 2 * t * (q.form Ψ Φ).re + t ^ 2 * (q.form Φ Φ).re := by
      have h := hmin (Ψ + (t : ℂ) • Φ)
      rwa [q.form_add_smul_re Ψ Φ t, q.norm_emb_add_smul_sq Ψ Φ t] at h
    nlinarith [h1, hΨ]
  have hD := eq_zero_of_quadratic_nonneg hC hQ
  linarith

/-- The shifted form at a minimizer: `q_gamma Ψ Φ = (E + gamma) * ⟪emb Ψ, emb Φ⟫`. -/
theorem shifted_eq_of_minimizer (Ψ : V) (E : ℝ)
    (hmin : ∀ Φ : V, E * ‖q.emb Φ‖ ^ 2 ≤ (q.form Φ Φ).re)
    (hΨ : (q.form Ψ Ψ).re = E * ‖q.emb Ψ‖ ^ 2) (Φ : V) :
    q.shifted Ψ Φ = ((E : ℂ) + (q.gamma : ℂ)) * ⟪q.emb Ψ, q.emb Φ⟫_ℂ := by
  have hre := q.re_form_eq_of_minimizer Ψ E hmin hΨ Φ
  have hreI := q.re_form_eq_of_minimizer Ψ E hmin hΨ (Complex.I • Φ)
  have hI1 : (q.form Ψ (Complex.I • Φ)).re = -(q.form Ψ Φ).im := by
    rw [form_smul_right, Complex.mul_re]
    simp
  have hI2 : (⟪q.emb Ψ, q.emb (Complex.I • Φ)⟫_ℂ).re = -(⟪q.emb Ψ, q.emb Φ⟫_ℂ).im := by
    rw [map_smul, inner_smul_right, Complex.mul_re]
    simp
  rw [hI1, hI2] at hreI
  have him : (q.form Ψ Φ).im = E * (⟪q.emb Ψ, q.emb Φ⟫_ℂ).im := by linarith
  have hform : q.form Ψ Φ = (E : ℂ) * ⟪q.emb Ψ, q.emb Φ⟫_ℂ := by
    apply Complex.ext
    · simpa using hre
    · simpa using him
  rw [q.shifted_apply, hform]
  ring

/-- **Variational eigenstate lemma**: a minimizer of the Rayleigh quotient is an eigenstate of
the Friedrichs operator with eigenvalue `E`. -/
theorem variational_minimizer_is_eigenstate (Ψ : V) (E : ℝ)
    (hmin : ∀ Φ : V, E * ‖q.emb Φ‖ ^ 2 ≤ (q.form Φ Φ).re)
    (hΨ : (q.form Ψ Ψ).re = E * ‖q.emb Ψ‖ ^ 2) :
    q.emb Ψ ∈ q.domain ∧ ∀ h : q.emb Ψ ∈ q.domain,
      q.associatedOp ⟨q.emb Ψ, h⟩ = (E : ℂ) • q.emb Ψ := by
  set f : H := ((E + q.gamma : ℝ) : ℂ) • q.emb Ψ with hf
  have hsh : ∀ w : V, q.shifted (q.resolvent f) w = q.shifted Ψ w := by
    intro w
    rw [q.resolvent_spec, q.shifted_eq_of_minimizer Ψ E hmin hΨ w, hf, inner_smul_left,
      Complex.conj_ofReal, Complex.ofReal_add]
  have hop : q.op (q.resolvent f) = q.op Ψ := by
    refine q.op_unique ?_
    intro w
    rw [q.inner_op, hsh w]
  have hR : q.resolvent f = Ψ := q.op_injective hop
  have hmem : q.emb Ψ ∈ q.domain := by
    rw [← hR]
    exact q.T_mem_domain f
  refine ⟨hmem, ?_⟩
  intro h
  have heq : (⟨q.emb Ψ, h⟩ : q.domain) = q.domEquiv f := by
    apply Subtype.ext
    rw [q.domEquiv_apply, T_apply, hR]
  calc q.associatedOp ⟨q.emb Ψ, h⟩
      = q.associatedOp (q.domEquiv f) := congrArg (fun z => q.associatedOp z) heq
    _ = f - (q.gamma : ℂ) • q.T f := q.associatedOp_apply_domEquiv f
    _ = (E : ℂ) • q.emb Ψ := by
        rw [T_apply, hR, hf, ← sub_smul]
        congr 1
        push_cast
        ring

end ClosedSemiboundedForm

end FormalChemPDE.Coulomb
