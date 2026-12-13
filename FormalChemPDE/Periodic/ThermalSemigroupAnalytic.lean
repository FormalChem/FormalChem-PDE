/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import FormalChemPDE.Periodic.PeriodicDensityIdentity
public import FormalChemPDE.Periodic.PeriodicSpectrum
public import FormalChemPDE.Periodic.PeriodicManyBody
public import FormalChemPDE.Periodic.SobolevTorus3
public import FormalChemPDE.Periodic.CalderonZygmundTorus3
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.OperatorIdeal.Family.Carrier
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

public import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import all FormalChemPDE.Periodic.PeriodicSpectrum
import all FormalChemPDE.Periodic.PeriodicDensityIdentity

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

open scoped Topology ENNReal InnerProductSpace
open Filter

theorem analyticAt_localInverse_banach
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {a : E} (hf : AnalyticAt ℝ f a) (e : E ≃L[ℝ] F)
    (hderiv : fderiv ℝ f a = e.toContinuousLinearMap) :
    let hfd : HasStrictFDerivAt f e.toContinuousLinearMap a := hderiv ▸ hf.hasStrictFDerivAt
    AnalyticAt ℝ (hfd.localInverse f e a) (f a) := by
  intro hfd
  exact (hfd.toOpenPartialHomeomorph f).analyticAt_symm' hfd.mem_toOpenPartialHomeomorph_source
    hf hderiv

theorem analyticOnNhd_globalInverse_banach
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} {V : Set F} (hU : IsOpen U) (_hV : IsOpen V)
    {f : E → F} {g : F → E} (hf : AnalyticOnNhd ℝ f U)
    (hinv : ∀ a ∈ U, ∃ e : E ≃L[ℝ] F, fderiv ℝ f a = e.toContinuousLinearMap)
    (hleft : ∀ x ∈ U, g (f x) = x) (hright : ∀ y ∈ V, f (g y) = y)
    (hmaps : Set.MapsTo g V U) :
    AnalyticOnNhd ℝ g V := by
  intro y hy
  have ha := hmaps hy
  obtain ⟨e, he⟩ := hinv _ ha
  have hfd : HasStrictFDerivAt f e.toContinuousLinearMap (g y) := he ▸ (hf _ ha).hasStrictFDerivAt
  have hleft' : ∀ᶠ x in 𝓝 (g y), g (f x) = x := Filter.mem_of_superset (hU.mem_nhds ha) hleft
  rw [← hright y hy]
  exact (analyticAt_localInverse_banach (hf _ ha) e he).congr (Filter.EventuallyEq.symm (hfd.localInverse_unique hleft'))



set_option maxErrors 40
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 60000


section Resolvent

/-- The three straight pieces parametrized by the imaginary part.
Decreasing the parameter gives the positive boundary orientation around the spectrum. -/
def thermalContour (E y : ℝ) : ℂ := ⟨E - 1 + max (|y|-1) 0, y⟩

theorem thermalResolvent_norm_eq {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
    (s : PeriodicSpectralDecomp m q H) {z : ℂ} (hz : z ∈ H.resolventSet) :
    ‖H.resolvent z‖ = ⨆ a, ‖z - (s.eigval a : ℂ)‖⁻¹ := by
  let c (a : s.index) := (z - (s.eigval a : ℂ))⁻¹
  have he (a : s.index) : H.resolvent z (s.basis a) = c a • s.basis a := by
    obtain ⟨ha,he⟩ := s.hasEigenvector a
    exact LinearPMap.resolvent_apply_of_apply_eq_smul hz ⟨_,ha⟩ he
  have hb (a) : ‖c a‖ ≤ ‖H.resolvent z‖ := by
    simpa only [he, norm_smul, s.basis.orthonormal.norm_eq_one, mul_one] using
      (H.resolvent z).le_opNorm (s.basis a)
  let d : lp (fun _ : s.index => ℂ) ∞ :=
    ⟨c, memℓp_infty ⟨‖H.resolvent z‖, Set.forall_mem_range.mpr hb⟩⟩
  have hd : H.resolvent z = s.basis.diagonal d := by
    apply s.basis.ext_continuousLinearMap
    intro a
    rw [he, HilbertBasis.diagonal_apply_self]
  rw [hd, HilbertBasis.norm_diagonal, lp.norm_eq_ciSup]
  change (⨆ a, ‖(z - (s.eigval a : ℂ))⁻¹‖) = _
  simp only [norm_inv]

private theorem lower_shift_norm_complex {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x y : X) (z : ℂ) (E : ℝ) (h : E * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re) :
    (E-z.re)*‖x‖ ≤ ‖z • x-y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hh := re_inner_le_norm (𝕜 := ℂ) x (y - z • x)
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at hh
  change (⟪x,y⟫_ℂ - z * (‖x‖ : ℂ)^2).re ≤ _ at hh
  rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, norm_sub_rev] at hh
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp
  nlinarith only [h,hh]

/-- Resolvent membership and decay on the two rays and the joining segment. -/
theorem thermalContour_resolvent {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
    (s : PeriodicSpectralDecomp m q H) (hH : IsSelfAdjoint H) (y : ℝ) :
    let z := thermalContour (⨅ a, s.eigval a) y
    z ∈ H.resolventSet ∧ ‖H.resolvent z‖ ≤ (max 1 |y|)⁻¹ := by
  let E := ⨅ a, s.eigval a
  let z := thermalContour E y
  change z ∈ H.resolventSet ∧ _
  by_cases hy : |y| ≤ 1
  · have hz : z.re = E - 1 := by simp [z,thermalContour,max_eq_right (sub_nonpos.mpr hy)]
    have hb (u : H.domain) : 1 * ‖u.val‖ ≤ ‖z • u.val - H u‖ := by
      have hl := hH.isFormalAdjoint.mul_norm_sq_le_re_inner_of_hilbertBasis s.basis s.hasEigenvector
        (c := E) u (fun a ha => ((ciInf_le s.bddBelow a).not_gt ha).elim)
      have h := lower_shift_norm_complex u.val (H u) z E (hl.trans_eq (inner_re_symm ..))
      rwa [hz, sub_sub_cancel] at h
    exact ⟨hH.mem_resolventSet_of_norm_le zero_lt_one hb, by
      simpa only [max_eq_left hy] using hH.norm_resolvent_le_of_norm_le zero_lt_one hb⟩
  · have him : z.im ≠ 0 := abs_pos.mp ((zero_lt_one.trans (lt_of_not_ge hy)) : 0 < |y|)
    exact ⟨hH.mem_resolventSet_of_im_ne_zero him, by
      rw [max_eq_right (le_of_not_ge hy)]
      simpa only [RCLike.im_eq_complex_im, z, thermalContour] using hH.norm_resolvent_le him⟩


private theorem thermalContour_difference_bound (E y : ℝ) :
    ‖thermalContour E y - Complex.I‖ ≤ (|E-1|+3) * max 1 |y| := by
  let M := max 1 |y|
  have hM : 1 ≤ M := le_max_left _ _
  have hy : |y| ≤ M := le_max_right _ _
  have ht : 0 ≤ max (|y|-1) 0 := le_max_right _ _
  have ht' : max (|y|-1) 0 ≤ M := max_le (by linarith) (by linarith)
  have h := Complex.norm_le_abs_re_add_abs_im (thermalContour E y - Complex.I)
  simp only [thermalContour, Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im,
    Complex.I_im] at h
  refine h.trans ?_
  have hr := abs_add_le (E-1) (max (|y|-1) 0)
  rw [abs_of_nonneg ht] at hr
  have hi := abs_sub y 1
  rw [abs_one] at hi
  change _ ≤ (|E-1|+3)*M
  nlinarith [mul_le_mul_of_nonneg_left hM (abs_nonneg (E-1))]


private theorem lifted_resolvent_norm {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {H : X →ₗ.[ℂ] X} {z : ℂ}
    (hi : Complex.I ∈ H.resolventSet) (hz : z ∈ H.resolventSet)
    (J : V →L[ℂ] X) (hJ : Function.Injective J) (Ri Rz : X →L[ℂ] V)
    (ei : ∀ x, J (Ri x) = H.resolvent Complex.I x)
    (ez : ∀ x, J (Rz x) = H.resolvent z x) :
    ‖Rz‖ ≤ ‖Ri‖ * (1 + ‖z-Complex.I‖ * ‖H.resolvent z‖) := by
  let B := ContinuousLinearMap.id ℂ X - (z-Complex.I) • H.resolvent z
  have he : Rz = Ri.comp B := by
    apply ContinuousLinearMap.ext
    intro x
    apply hJ
    rw [ez, ContinuousLinearMap.comp_apply, ei]
    change H.resolvent z x = H.resolvent Complex.I (x - (z-Complex.I) • H.resolvent z x)
    rw [map_sub, map_smul, ← LinearPMap.resolvent_sub_resolvent_apply hi hz x]
    abel
  rw [he]
  apply (Ri.opNorm_comp_le B).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (norm_smul _ _).le)

private theorem thermal_norm_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) : 0 ≤ ‖A‖ := norm_nonneg A

theorem thermalContour_resolventH2_uniform (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (hp3 : p < 3) (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
    let E := ⨅ a, s.eigval a
    let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
    ∃ C > (0 : ℝ), ∀ y : ℝ, ∃ hz : thermalContour E y ∈ H.resolventSet,
      ‖periodicResolventH2 m q hp2 hp3 v w lam hlam (thermalContour E y) hz‖ ≤ C := by
  intro s E H
  have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
  let R := periodicResolventH2 m q hp2 hp3 v w lam hlam Complex.I hH.I_mem_resolventSet
  let K := |E-1| + 3
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨1 + ‖R‖*(1+K), add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (thermal_norm_nonneg R) (add_nonneg zero_le_one hK)), ?_⟩
  intro y
  obtain ⟨hz, hb⟩ := thermalContour_resolvent s hH y
  let z := thermalContour E y
  let M := max 1 |y|
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hprod : ‖z-Complex.I‖ * ‖H.resolvent z‖ ≤ K := by
    calc
      _ ≤ (K*M) * M⁻¹ := mul_le_mul (thermalContour_difference_bound E y) hb (thermal_norm_nonneg (H.resolvent z))
        (mul_nonneg hK hM.le)
      _ = K := by rw [mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  refine ⟨hz, ?_⟩
  have h := lifted_resolvent_norm (H := H) hH.I_mem_resolventSet hz
    (H2AsTorus.toL2As (N:=m) (q:=q)) (H2AsTorus.toL2As_injective m q) R
    (periodicResolventH2 m q hp2 hp3 v w lam hlam z hz)
    (periodicResolventH2_toL2 m q hp2 hp3 v w lam hlam Complex.I hH.I_mem_resolventSet)
    (periodicResolventH2_toL2 m q hp2 hp3 v w lam hlam z hz)
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hprod 1) (thermal_norm_nonneg R)).trans
    (le_add_of_nonneg_left zero_le_one))

end Resolvent

section OperatorFamilies

variable (P X V : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

abbrev ThermalOperatorFamily := P →L[ℝ] V →L[ℂ] X

variable {P X V}

private theorem thermal_family_of_bound (U : P → V →L[ℂ] X) (A : V → P →L[ℝ] X)
    (h : ∀ v u, U v u = A u v) (J : V →L[ℂ] X)
    {C : ℝ} (hC : 0 < C) (hb : ∀ v, ‖v‖ ≤ 1 → ∀ u, ‖U v u‖ ≤ 1 * ‖u‖ + C * ‖J u‖) :
    ∃ T : ThermalOperatorFamily P X V, ∀ v u, T v u = U v u := by
  let L : P →ₗ[ℝ] V →L[ℂ] X :=
    { toFun := U
      map_add' := fun x y => ContinuousLinearMap.ext fun u => by
        change U (x+y) u = U x u + U y u
        simp only [h, map_add]
      map_smul' := fun c x => ContinuousLinearMap.ext fun u => by
        change U (c • x) u = c • U x u
        simp only [h, map_smul] }
  have hA : ∀ x : P, ‖x‖ ≤ 1 → ‖L x‖ ≤ 1 + C * ‖J‖ := by
    intro x hx
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    have hh := hb x hx u
    have hj := J.le_opNorm u
    rw [hu,mul_one] at hh hj
    exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hj hC.le) 1)
  exact ⟨L.mkContinuous _ (bound_of_unit_ball L hA), fun _ _ => rfl⟩

end OperatorFamilies

local instance thermalL2Tower (m q : ℕ) : IsScalarTower ℝ ℂ (L2AsTorus m q) :=
  Submodule.isScalarTower (antisymmetricL2TorusSubspace ℂ m q).toSubmodule

section Potential

variable (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)

theorem thermalPotential_exists :
    ∃ U : ThermalOperatorFamily (Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
        (L2AsTorus m q) (H2AsTorus m q),
      ∀ v u, ⇑(U v u).val =ᵐ[lebesgueTorus3N m]
        fun X => ((∑ j, v.val (X j) : ℝ) : ℂ) • H2AsTorus.toL2 (N := m) (q := q) u X := by
  obtain ⟨C,hC,h⟩ := externalH2_relative m q hp2 hp3 1 zero_le_one zero_lt_one
  obtain ⟨U,hU⟩ := thermal_family_of_bound (externalH2 m q hp2 hp3) (externalAt m q hp2 hp3)
    (fun _ _ => rfl) (H2AsTorus.toL2As (N := m) (q := q)) hC h
  refine ⟨U, fun v u => ?_⟩
  rw [hU]
  exact externalH2_ae m q hp2 hp3 v u

/-- Multiplication by the sum of the external potential over the particle positions. -/
def thermalPotential :
    ThermalOperatorFamily (Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
        (L2AsTorus m q) (H2AsTorus m q) :=
  (thermalPotential_exists m q hp2 hp3).choose

theorem thermalPotential_ae
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)) (u : H2AsTorus m q) :
    ⇑(thermalPotential m q hp2 hp3 v u).val =ᵐ[lebesgueTorus3N m]
      fun X => ((∑ j, v.val (X j) : ℝ) : ℂ) • H2AsTorus.toL2 (N := m) (q := q) u X := by
  exact (thermalPotential_exists m q hp2 hp3).choose_spec v u

end Potential


section ScalarContour

open MeasureTheory Complex

def thermalLine (b : ℝ) (d : ℂ) (y : ℝ) : ℂ := (b : ℂ) + d * (y : ℂ)

def thermalKernel (t b : ℝ) (d : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * thermalLine b d y) * d

private def thermalCauchy (t e b : ℝ) (d : ℂ) (y : ℝ) : ℂ :=
  thermalKernel t b d y * (thermalLine b d y - (e : ℂ))⁻¹

private theorem thermalPrimitive (t e : ℝ) :
    ∃ F G : ℂ → ℂ,
      (∀ z : ℂ, -(z - e) ∈ slitPlane →
        HasDerivAt F (Complex.exp (-(t : ℂ) * z) / (z - e)) z) ∧
      (∀ z : ℂ, z - e ∈ slitPlane →
        HasDerivAt G (Complex.exp (-(t : ℂ) * z) / (z - e)) z) ∧
      ∀ z : ℂ, z.im ≠ 0 → F z - G z =
        Complex.exp (-(t : ℂ) * e) * (if z.im < 0 then Real.pi * I else -(Real.pi * I)) := by
  let f := fun z : ℂ => Complex.exp (-(t : ℂ) * z)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hd : Differentiable ℂ (dslope f (e : ℂ)) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
  obtain ⟨P,hP⟩ := hd.isExactOn_univ
  refine ⟨fun z => P z + f e * log (-(z - e)), fun z => P z + f e * log (z - e), ?_, ?_, ?_⟩
  · intro z hz
    have hne : z - e ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
    have h := (((hasDerivAt_id' z).sub_const (e : ℂ)).neg.clog hz).const_mul (f e)
    convert (hP z (Set.mem_univ _)).add h using 1
    rw [dslope_of_ne f (sub_ne_zero.mp hne), slope_def_field]
    change f z / _ = _ + f e * (-1 / -(z - e))
    field_simp
    ring
  · intro z hz
    have hne := slitPlane_ne_zero hz
    have h := (((hasDerivAt_id' z).sub_const (e : ℂ)).clog hz).const_mul (f e)
    convert (hP z (Set.mem_univ _)).add h using 1
    rw [dslope_of_ne f (sub_ne_zero.mp hne), slope_def_field]
    change f z / _ = _ + f e * (1 / (z - e))
    field_simp
    ring
  · intro z hz
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    congr 1
    by_cases hi : z.im < 0
    · have hn : (z - e).im < 0 := by simpa using hi
      rw [ite_eq_left hi, Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hn,
        Complex.ofReal_add]
      ring
    · have hp : 0 < (z - e).im := by simpa using lt_of_le_of_ne (not_lt.mp hi) hz.symm
      rw [ite_eq_right hi, Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hp,
        Complex.ofReal_sub]
      ring

private theorem thermalLine_FTC (t e b : ℝ) (d : ℂ) (l r : ℝ) (P : ℂ → ℂ)
    (h : ∀ y ∈ Set.uIcc l r, let z := thermalLine b d y
      z - e ≠ 0 ∧ HasDerivAt P (Complex.exp (-(t : ℂ) * z) / (z - e)) z) :
    (∫ y in l..r, thermalCauchy t e b d y) = P (thermalLine b d r) - P (thermalLine b d l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P ∘ thermalLine b d)
  · intro y hy
    have hl : HasDerivAt (thermalLine b d) d y := by
      unfold thermalLine
      simpa only [mul_one] using (((hasDerivAt_id' (y : ℂ)).const_mul d).const_add (b : ℂ)).comp_ofReal
    convert (h y hy).2.comp y hl using 1
    unfold thermalCauchy thermalKernel
    rw [div_eq_mul_inv]
    ring
  · apply ContinuousOn.intervalIntegrable
    unfold thermalCauchy thermalKernel
    have hc : Continuous (thermalLine b d) := by unfold thermalLine; fun_prop
    exact (by fun_prop : ContinuousOn (fun y => Complex.exp (-(t : ℂ) * thermalLine b d y) * d)
      (Set.uIcc l r)).mul ((hc.continuousOn.sub continuousOn_const).inv₀ fun y hy => (h y hy).1)

theorem thermalKernel_ray {t : ℝ} (ht : 0 < t) (b : ℝ) (d : ℂ) (hd : d.re = 1) :
    IntegrableOn (thermalKernel t b d) (Set.Ioi 1) := by
  have g := ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 1).const_mul (Real.exp (-t*b))).mul_const ‖d‖
  refine Integrable.mono' g (by unfold thermalKernel thermalLine; fun_prop) ?_
  filter_upwards with y
  simp only [thermalKernel, norm_mul, Complex.norm_exp, thermalLine, Complex.mul_re,
    Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.ofReal_im, Complex.neg_im, hd,
    one_mul, mul_zero, zero_mul, neg_zero, sub_zero, ← Real.exp_add, mul_add, le_refl]

private theorem thermalCauchy_ray {t : ℝ} (ht : 0 < t) (e b : ℝ) (d : ℂ)
    (hd : d.re = 1) (hi : |d.im| = 1) :
    IntegrableOn (thermalCauchy t e b d) (Set.Ioi 1) := by
  refine Integrable.mono (thermalKernel_ray ht b d hd) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold thermalCauchy thermalKernel thermalLine
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h : 1 ≤ ‖thermalLine b d y - (e : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [thermalLine, abs_mul, hi, abs_of_pos (zero_lt_one.trans hy), le_of_lt hy]
  rw [thermalCauchy,norm_mul,norm_inv]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ h)


private theorem thermalRight_tendsto {t : ℝ} (ht : 0 < t) (e b : ℝ) :
    Tendsto (fun R : ℝ => ∫ y in -R..R, thermalCauchy t e (b+R) I y) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_atTop_add_const_left atTop b tendsto_id).const_mul_atTop ht)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun R : ℝ => 4 * Real.exp (-(t * (b+R)))) atTop (𝓝 0) by
      simpa only [Function.comp_apply, id_eq, mul_zero] using h.const_mul 4)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*(e-b))] with R hR hRe
  have hp : 0 < R/2 := by positivity
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (-(t * (b+R))) * (R/2)⁻¹) ?_).trans ?_
  · intro y _
    have hn : R / 2 ≤ ‖thermalLine (b+R) I y - (e : ℂ)‖ := by
      refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      simp [thermalLine]
      linarith
    simp only [thermalCauchy, thermalKernel, norm_mul, norm_inv, norm_I, mul_one, Complex.norm_exp]
    have he : (-(t : ℂ) * thermalLine (b+R) I y).re = -(t*(b+R)) := by
      simp [thermalLine]
    rw [he]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hp hn)
      (Real.exp_pos _).le
  · rw [abs_of_pos (by linarith : 0 < R - -R)]
    apply le_of_eq
    field_simp
    ring

private theorem thermalCauchy_integral {t : ℝ} (ht : 0 < t) (e b : ℝ) (he : b+1 < e) :
    (∫ y in Set.Ioi 1, thermalCauchy t e b (1-I) y) -
      (∫ y in Set.Ioc (-1) 1, thermalCauchy t e (b+1) I y) -
      (∫ y in Set.Ioi 1, thermalCauchy t e b (1+I) y) =
      (2 * Real.pi * I) * Complex.exp (-(t : ℂ) * e) := by
  obtain ⟨F,G,hF,hG,hFG⟩ := thermalPrimitive t e
  have hm := intervalIntegral_tendsto_integral_Ioi 1
    (thermalCauchy_ray ht e b (1-I) (by simp) (by simp)) (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have hp := intervalIntegral_tendsto_integral_Ioi 1
    (thermalCauchy_ray ht e b (1+I) (by simp) (by simp)) (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have hmid := thermalLine_FTC t e (b+1) I (-1) 1 F (by
    intro y _
    have hz : -(thermalLine (b+1) I y - e) ∈ slitPlane := by
      left
      simp [thermalLine]
      linarith
    exact ⟨neg_ne_zero.mp (slitPlane_ne_zero hz), hF _ hz⟩)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hmid
  rw [hmid]
  have hlim := (thermalRight_tendsto ht e b).neg.add_const
    (2 * (Real.pi : ℂ) * I * Complex.exp (-(t : ℂ) * e))
  rw [neg_zero, zero_add] at hlim
  refine tendsto_nhds_unique ((hm.sub_const _).sub hp) (hlim.congr' ?_)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (e-b)] with R hR hre
    have hr := thermalLine_FTC t e (b+R) I (-R) R G (by
      intro y _
      have hz : thermalLine (b+R) I y - e ∈ slitPlane := by
        left
        simp [thermalLine]
        linarith
      exact ⟨slitPlane_ne_zero hz, hG _ hz⟩)
    have ray (d : ℂ) (hi : d.im ≠ 0) := thermalLine_FTC t e b d 1 R F (by
      intro y hy
      rw [Set.uIcc_of_le hR] at hy
      have hy' : 0 < y := zero_lt_one.trans_le hy.1
      have hz : -(thermalLine b d y - e) ∈ slitPlane := by
        right
        simp [thermalLine, hi, hy'.ne']
      exact ⟨neg_ne_zero.mp (slitPlane_ne_zero hz), hF _ hz⟩)
    have hu := hFG (thermalLine (b+R) I R) (by simp [thermalLine]; linarith)
    have hl := hFG (thermalLine (b+R) I (-R)) (by simp [thermalLine]; linarith)
    rw [ite_eq_right (by simp [thermalLine]; linarith : ¬(thermalLine (b+R) I R).im < 0)] at hu
    rw [ite_eq_left (by simp [thermalLine]; linarith : (thermalLine (b+R) I (-R)).im < 0)] at hl
    have em (r : ℝ) : thermalLine b (1-I) r = thermalLine (b+r) I (-r) := by
      unfold thermalLine; push_cast; ring
    have ep (r : ℝ) : thermalLine b (1+I) r = thermalLine (b+r) I r := by
      unfold thermalLine; push_cast; ring
    simp only [hr, ray (1-I) (by simp), ray (1+I) (by simp), em, ep,
      sub_eq_iff_eq_add.mp hu, sub_eq_iff_eq_add.mp hl]
    ring

end ScalarContour

section ContourIntegral

open scoped BoundedContinuousFunction
open Complex MeasureTheory

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem thermalIntegrable {s : Set ℝ} {k : ℝ → ℂ} (hk : IntegrableOn k s)
    {g : ℝ → ℝ} (hg : Continuous g) (F : ℝ →ᵇ Y) :
    IntegrableOn (fun y => k y • F (g y)) s :=
  hk.smul_bdd ‖F‖ (F.continuous.comp hg).aestronglyMeasurable
    (Eventually.of_forall fun y => F.norm_coe_le_norm (g y))

def thermalIntegralPiece {s : Set ℝ} {k : ℝ → ℂ} (hk : IntegrableOn k s)
    {g : ℝ → ℝ} (hg : Continuous g) : (ℝ →ᵇ Y) →L[ℂ] Y := by
  let L : (ℝ →ᵇ Y) →ₗ[ℂ] Y :=
    { toFun := fun F => ∫ y in s, k y • F (g y)
      map_add' := by
        intro F G
        simp only [add_apply, smul_add]
        exact integral_add (thermalIntegrable hk hg F) (thermalIntegrable hk hg G)
      map_smul' := by
        intro c F
        simp only [RingHom.id_apply, smul_apply,
          smul_comm (k _) c, integral_smul] }
  refine L.mkContinuous (∫ y in s, ‖k y‖) fun F => ?_
  change ‖∫ y in s, k y • F (g y)‖ ≤ _
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hk.norm.mul_const _) (Eventually.of_forall fun y => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _))

theorem thermalKernel_mid (t b : ℝ) :
    IntegrableOn (thermalKernel t b I) (Set.Ioc (-1) 1) :=
  (show Continuous (thermalKernel t b I) by unfold thermalKernel thermalLine; fun_prop).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

def thermalIntegral (t : ℝ) (ht : 0 < t) (b : ℝ) : (ℝ →ᵇ Y) →L[ℂ] Y :=
  (2 * (Real.pi : ℂ) * I)⁻¹ •
    (thermalIntegralPiece (thermalKernel_ray ht b (1-I) (by simp)) continuous_id.neg -
     thermalIntegralPiece (thermalKernel_mid t (b+1)) continuous_id -
     thermalIntegralPiece (thermalKernel_ray ht b (1+I) (by simp)) continuous_id)

private theorem thermalIntegralPiece_map {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] (L : Y →L[ℂ] Z)
    {s : Set ℝ} (hs : MeasurableSet s) {t b e : ℝ} {d : ℂ}
    (hk : IntegrableOn (thermalKernel t b d) s) {g : ℝ → ℝ} (hg : Continuous g)
    (F : ℝ →ᵇ Y) (u : Z)
    (h : ∀ y ∈ s, L (F (g y)) = (thermalLine b d y - e)⁻¹ • u) :
    L (thermalIntegralPiece hk hg F) = (∫ y in s, thermalCauchy t e b d y) • u := by
  change L (∫ y in s, thermalKernel t b d y • F (g y)) = _
  rw [← L.integral_comp_comm (thermalIntegrable hk hg F), ← integral_smul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with y hy
  rw [map_smul, h y hy, smul_smul, thermalCauchy]

private theorem thermalIntegral_map {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] (L : Y →L[ℂ] Z)
    (t : ℝ) (ht : 0 < t) (E e : ℝ) (he : E-1 < e) (F : ℝ →ᵇ Y) (u : Z)
    (h : ∀ y, L (F y) = (thermalContour E y - e)⁻¹ • u) :
    L (thermalIntegral t ht (E-2) F) = Complex.exp (-(t : ℂ) * e) • u := by
  have hm (y : ℝ) (hy : y ∈ Set.Ioi (1:ℝ)) :
      thermalContour E (-y) = thermalLine (E-2) (1-I) y := by
    have hy' := show 1 < y from hy
    apply Complex.ext <;> simp [thermalContour, thermalLine, abs_of_pos (zero_lt_one.trans hy'),
      max_eq_left (sub_nonneg.mpr hy'.le)]
    ring
  have hp (y : ℝ) (hy : y ∈ Set.Ioi (1:ℝ)) :
      thermalContour E y = thermalLine (E-2) (1+I) y := by
    have hy' := show 1 < y from hy
    apply Complex.ext <;> simp [thermalContour, thermalLine, abs_of_pos (zero_lt_one.trans hy'),
      max_eq_left (sub_nonneg.mpr hy'.le)]
    ring
  have hc (y : ℝ) (hy : y ∈ Set.Ioc (-1:ℝ) 1) :
      thermalContour E y = thermalLine (E-2+1) I y := by
    have hy' := abs_le.mpr ⟨hy.1.le,hy.2⟩
    apply Complex.ext <;> simp [thermalContour, thermalLine, max_eq_right (sub_nonpos.mpr hy')]
    ring
  unfold thermalIntegral
  rw [smul_apply, map_smul, sub_apply, sub_apply, map_sub, map_sub,
    thermalIntegralPiece_map L measurableSet_Ioi _ _ F u (e := e) (fun y hy => (h (-y)).trans (by rw [hm y hy])),
    thermalIntegralPiece_map L measurableSet_Ioc _ _ F u (e := e) (fun y hy => (h y).trans (by rw [hc y hy])),
    thermalIntegralPiece_map L measurableSet_Ioi _ _ F u (e := e) (fun y hy => (h y).trans (by rw [hp y hy])),
    ← sub_smul, ← sub_smul, thermalCauchy_integral ht e (E-2) (by linarith), smul_smul,
    inv_mul_cancel_left₀ (by exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)]

end ContourIntegral

section ThermalResolvers

open scoped BoundedContinuousFunction

abbrev ThermalResolvents (X V : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] := ℝ →ᵇ (X →L[ℂ] V)

private theorem thermalResolvents_exists_aux
    {X V : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (J : V →L[ℂ] X) (hJ : Function.Injective J)
    (H : X →ₗ.[ℂ] X) (E : ℝ) (R : ℝ → X →L[ℂ] V) (C : ℝ)
    (hb : ∀ y, ‖R y‖ ≤ C) (hz : ∀ y, thermalContour E y ∈ H.resolventSet)
    (he : ∀ y x, J (R y x) = H.resolvent (thermalContour E y) x) :
    ∃ F : ThermalResolvents X V, ∀ y x, J (F y x) = H.resolvent (thermalContour E y) x := by
  have hc : Continuous (thermalContour E) := by
    have h : thermalContour E = fun y : ℝ =>
        ((E - 1 + max (|y|-1) 0 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      funext y
      exact (Complex.re_add_im (thermalContour E y)).symm
    rw [h]
    fun_prop
  have hr : Continuous (fun y => H.resolvent (thermalContour E y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (H.analyticOnNhd_resolvent _ (hz y)).continuousAt.comp (hc.continuousAt)
  let B := fun y => ContinuousLinearMap.id ℂ X -
    (thermalContour E y - thermalContour E 0) • H.resolvent (thermalContour E y)
  have hB : Continuous B := continuous_const.sub ((hc.sub continuous_const).smul hr)
  have hR : Continuous R := by
    have h : R = fun y => (R 0).comp (B y) := by
      funext y
      apply ContinuousLinearMap.ext
      intro x
      apply hJ
      rw [he, ContinuousLinearMap.comp_apply, he]
      change _ = H.resolvent _ (x - (thermalContour E y - thermalContour E 0) • H.resolvent _ x)
      rw [map_sub, map_smul, ← LinearPMap.resolvent_sub_resolvent_apply (hz 0) (hz y) x]
      abel
    rw [h]
    exact ((ContinuousLinearMap.compL ℂ X X V (R 0)).continuous.comp hB)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup R hR C hb, he⟩

variable (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

def thermalFloor : ℝ := ⨅ a, (periodicSpectralDecomp m q hp2 hp3 v w lam hlam).eigval a

theorem thermalResolvents_exists :
    ∃ R : ThermalResolvents (L2AsTorus m q) (H2AsTorus m q), ∀ y x,
      H2AsTorus.toL2As (N := m) (q := q) (R y x) =
      (periodicHamiltonian m q hp2 hp3 v w lam hlam).resolvent
        (thermalContour (thermalFloor m q hp2 hp3 w lam hlam v) y) x := by
  obtain ⟨C,_,h⟩ := thermalContour_resolventH2_uniform m q hp2 hp3 v w lam hlam
  exact thermalResolvents_exists_aux (H2AsTorus.toL2As (N := m) (q := q))
    (H2AsTorus.toL2As_injective m q) (periodicHamiltonian m q hp2 hp3 v w lam hlam)
    (thermalFloor m q hp2 hp3 w lam hlam v)
    (fun y => periodicResolventH2 m q hp2 hp3 v w lam hlam _ (h y).choose)
    C (fun y => (h y).choose_spec) (fun y => (h y).choose)
    (fun y => periodicResolventH2_toL2 m q hp2 hp3 v w lam hlam _ (h y).choose)

def thermalResolvents : ThermalResolvents (L2AsTorus m q) (H2AsTorus m q) :=
  (thermalResolvents_exists m q hp2 hp3 w lam hlam v).choose

theorem thermalResolvents_apply (y : ℝ) (x : L2AsTorus m q) :
    H2AsTorus.toL2As (N := m) (q := q) (thermalResolvents m q hp2 hp3 w lam hlam v y x) =
      (periodicHamiltonian m q hp2 hp3 v w lam hlam).resolvent
        (thermalContour (thermalFloor m q hp2 hp3 w lam hlam v) y) x :=
  (thermalResolvents_exists m q hp2 hp3 w lam hlam v).choose_spec y x

end ThermalResolvers

section HeatOperators

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def thermalContourOperator (t : ℝ) (ht : 0 < t) (E : ℝ) (F : ThermalResolvents X V) :
    X →L[ℂ] V := by
  let := NormedSpace.restrictScalars ℝ ℂ (X →L[ℂ] V)
  let := IsScalarTower.restrictScalars ℝ ℂ (X →L[ℂ] V)
  exact thermalIntegral t ht (E-2) F

theorem thermalContourOperator_eigen (t : ℝ) (ht : 0 < t) (E e : ℝ) (he : E-1 < e)
    (F : ThermalResolvents X V) (x : X) (u : V)
    (h : ∀ y, F y x = (thermalContour E y - e)⁻¹ • u) :
    thermalContourOperator t ht E F x = (Real.exp (-t * e) : ℂ) • u := by
  let := NormedSpace.restrictScalars ℝ ℂ (X →L[ℂ] V)
  let := IsScalarTower.restrictScalars ℝ ℂ (X →L[ℂ] V)
  let := NormedSpace.restrictScalars ℝ ℂ V
  let := IsScalarTower.restrictScalars ℝ ℂ V
  rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  exact thermalIntegral_map (ContinuousLinearMap.apply ℂ V x) t ht E e he F u h

end HeatOperators

section ThermalSemigroup

variable (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (t : ℝ) (ht : 0 < t) (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

/-- The heat operator from the positively oriented sectorial contour, in graph norm. -/
def thermalSemigroup : L2AsTorus m q →L[ℂ] H2AsTorus m q :=
  thermalContourOperator t ht (thermalFloor m q hp2 hp3 w lam hlam v)
    (thermalResolvents m q hp2 hp3 w lam hlam v)

theorem thermalSemigroup_eigen :
    let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
    ∀ a, thermalSemigroup m q hp2 hp3 w lam hlam t ht v (s.basis a) =
      (Real.exp (-t * s.eigval a) : ℂ) • s.eigvec a := by
  intro s a
  let E := thermalFloor m q hp2 hp3 w lam hlam v
  have he : E-1 < s.eigval a := (sub_lt_self E zero_lt_one).trans_le (ciInf_le s.bddBelow a)
  apply thermalContourOperator_eigen t ht E (s.eigval a) he
  intro y
  apply H2AsTorus.toL2As_injective m q
  rw [thermalResolvents_apply, map_smul, ← s.basis_eq]
  obtain ⟨hd,hh⟩ := s.hasEigenvector a
  exact LinearPMap.resolvent_apply_of_apply_eq_smul
    (thermalContour_resolvent s (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q) y).1
    ⟨_,hd⟩ hh

end ThermalSemigroup

section Neumann

open scoped BoundedContinuousFunction

variable {P X V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The same multiplication perturbation acts at every point of the contour. -/
def thermalPerturbation (U : ThermalOperatorFamily P X V) (R : ThermalResolvents X V) :
    P →L[ℝ] (ℝ →ᵇ (X →L[ℂ] X)) := by
  let T : P →ₗ[ℝ] (ℝ →ᵇ (X →L[ℂ] X)) :=
    { toFun := fun v => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y => (U v).comp (R y))
        (((ContinuousLinearMap.compL ℂ X V X) (U v)).continuous.comp R.continuous)
        (‖U v‖ * ‖R‖) (fun y => ((U v).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (R.norm_coe_le_norm y) (norm_nonneg _)))
      map_add' := by
        intro v w
        apply BoundedContinuousFunction.ext
        intro y
        apply ContinuousLinearMap.ext
        intro x
        change U (v+w) (R y x) = U v (R y x) + U w (R y x)
        rw [map_add]; rfl
      map_smul' := by
        intro c v
        apply BoundedContinuousFunction.ext
        intro y
        apply ContinuousLinearMap.ext
        intro x
        change U (c • v) (R y x) = c • U v (R y x)
        rw [map_smul]; rfl }
  refine T.mkContinuous (‖U‖ * ‖R‖) fun v => BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
  intro y
  change ‖(U v).comp (R y)‖ ≤ _
  rw [mul_right_comm]
  exact ((U v).opNorm_comp_le _).trans
    (mul_le_mul (U.le_opNorm v) (R.norm_coe_le_norm y) (norm_nonneg _) (by positivity))

def thermalResolventProduct (R : ThermalResolvents X V) :
    (ℝ →ᵇ (X →L[ℂ] X)) →L[ℝ] ThermalResolvents X V := by
  let F (A : ℝ →ᵇ (X →L[ℂ] X)) : ThermalResolvents X V := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y => (R y).comp (A y)) (Continuous.clm_comp (𝕜 := ℂ) (E := X) (F := X) (G := V) R.continuous A.continuous)
        (‖R‖ * ‖A‖) (fun y => ((R y).opNorm_comp_le (A y)).trans
          (mul_le_mul (R.norm_coe_le_norm y) (A.norm_coe_le_norm y) (norm_nonneg (A y)) (norm_nonneg R)))
  let T : (ℝ →ᵇ (X →L[ℂ] X)) →ₗ[ℝ] ThermalResolvents X V :=
    { toFun := F
      map_add' := by
        intro A B
        apply BoundedContinuousFunction.ext
        intro y
        apply ContinuousLinearMap.ext
        intro x
        exact map_add (R y) (A y x) (B y x)
      map_smul' := by
        intro c A
        apply BoundedContinuousFunction.ext
        intro y
        apply ContinuousLinearMap.ext
        intro x
        exact (R y).map_smul_of_tower c (A y x) }
  refine LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := ℝ →ᵇ (X →L[ℂ] X))
    (F := ThermalResolvents X V) T ‖R‖ ?_
  intro A
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro y
  exact ((R y).opNorm_comp_le (A y)).trans (mul_le_mul (R.norm_coe_le_norm y)
    (A.norm_coe_le_norm y) (norm_nonneg (A y)) (norm_nonneg R))

variable [CompleteSpace X]

def thermalNeumann (U : ThermalOperatorFamily P X V) (R : ThermalResolvents X V) (h : P) :
    ThermalResolvents X V :=
  thermalResolventProduct R (Ring.inverse (1 - thermalPerturbation U R h))

theorem thermalNeumann_analytic (U : ThermalOperatorFamily P X V) (R : ThermalResolvents X V) :
    AnalyticAt ℝ (thermalNeumann U R) 0 := by
  let A := thermalPerturbation U R
  have h : AnalyticAt ℝ (fun x : ℝ →ᵇ (X →L[ℂ] X) => Ring.inverse (1 - x)) (A 0) := by
    rw [map_zero]
    exact (analyticAt_inverse_one_sub ℂ (ℝ →ᵇ (X →L[ℂ] X))).restrictScalars (𝕜 := ℝ)
  have ha := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (F := ℝ →ᵇ (X →L[ℂ] X)) A (0 : P)
  have hh := h.comp ha
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ℝ →ᵇ (X →L[ℂ] X))
    (F := ThermalResolvents X V) (thermalResolventProduct R) _).comp hh

theorem thermalNeumann_apply (U : ThermalOperatorFamily P X V) (R : ThermalResolvents X V)
    (h : P) (hh : ‖thermalPerturbation U R h‖ < 1) (y : ℝ) (x : X) :
    thermalNeumann U R h y (x - U h (R y x)) = R y x := by
  let A := thermalPerturbation U R h
  have hinv := Ring.inverse_mul_cancel (1 - A) (isUnit_one_sub_of_norm_lt_one (x := A) hh)
  have he := congrArg (fun B : ℝ →ᵇ (X →L[ℂ] X) => B y x) hinv
  exact congrArg (R y) he

omit [NormedSpace ℝ X] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ V]
    [CompleteSpace X] in
private theorem thermalMode_shift {E e : ℝ} (B : X →L[ℂ] V)
    (U : V →L[ℂ] X) (x : X) (u : V) (hx : ‖x‖ = 1)
    (hs : E-e ≤ ‖U u‖) (hb : ‖B‖ * ‖U‖ < 1/2)
    (h : B ((thermalContour E 0 - e) • x + U u) = u) :
    E-1 < e := by
  by_contra! he
  have hu : 0 < ‖U u‖ := by linarith
  have h0 : thermalContour E 0 = ((E-1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [thermalContour]
  have hn : ‖(thermalContour E 0 - e) • x + U u‖ ≤ 2 * ‖U u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hx, mul_one, h0, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
    linarith
  have hbu : ‖u‖ ≤ ‖B‖ * (2 * ‖U u‖) :=
    (congrArg norm h.symm).le.trans ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg B)))
  have hle := (U.le_opNorm u).trans (mul_le_mul_of_nonneg_left hbu (norm_nonneg U))
  nlinarith only [hle, mul_lt_mul_of_pos_right hb hu]

private theorem thermalNeumann_mode (U : ThermalOperatorFamily P X V) (R : ThermalResolvents X V)
    {h : P} (hh : ‖thermalPerturbation U R h‖ < 1)
    {E e : ℝ} (he : E-1 < e) (x : X) (u : V)
    (hmode : ∀ y, R y ((thermalContour E y - e) • x + U h u) = u) (y : ℝ) :
    thermalNeumann U R h y x = (thermalContour E y - e)⁻¹ • u := by
  let c := thermalContour E y - e
  have hc : c ≠ 0 := by
    intro hz
    have hy : y = 0 := by simpa [c, thermalContour] using congrArg Complex.im hz
    subst y
    have hr := congrArg Complex.re hz
    simp [c, thermalContour] at hr
    linarith
  have h1 := thermalNeumann_apply U R h hh y (c • x + U h u)
  rw [show R y (c • x + U h u) = u from hmode y, add_sub_cancel_right, map_smul] at h1
  exact (eq_inv_smul_iff₀ hc).mpr h1


private theorem thermalInverse_deriv {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] [CompleteSpace A] :
    HasFDerivAt (fun a : A => Ring.inverse (1 - a)) (ContinuousLinearMap.id ℝ A) 0 := by
  have hd : HasFDerivAt (Ring.inverse : A → A) (-ContinuousLinearMap.id ℂ A) 1 := by
    convert hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : Aˣ) using 1
    apply ContinuousLinearMap.ext
    intro a
    simp
  have hd' : HasFDerivAt (Ring.inverse : A → A) (-ContinuousLinearMap.id ℝ A) (1 - (0 : A)) := by
    rw [sub_zero]
    exact hd.restrictScalars ℝ
  have h := (ContinuousLinearMap.id ℝ A).hasFDerivAt (x := (0 : A)) |>.const_sub (1 : A)
  convert hd'.comp 0 h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro a
  simp

theorem thermalNeumann_hasFDerivAt (U : ThermalOperatorFamily P X V) (R : ThermalResolvents X V) :
    HasFDerivAt (thermalNeumann U R)
      ((thermalResolventProduct R).comp (thermalPerturbation U R)) 0 := by
  let A := thermalPerturbation U R
  have hi : HasFDerivAt (fun a : ℝ →ᵇ (X →L[ℂ] X) => Ring.inverse (1 - a))
      (ContinuousLinearMap.id ℝ _) (A 0) := by
    rw [map_zero]
    exact thermalInverse_deriv (A := ℝ →ᵇ (X →L[ℂ] X))
  have ha : HasFDerivAt (fun x => A x) A (0 : P) := ContinuousLinearMap.hasFDerivAt
    (𝕜 := ℝ) (E := P) (F := ℝ →ᵇ (X →L[ℂ] X)) A
  have hh := HasFDerivAt.comp (𝕜 := ℝ) (E := P) (F := ℝ →ᵇ (X →L[ℂ] X))
    (G := ℝ →ᵇ (X →L[ℂ] X)) (0 : P) hi ha
  refine HasFDerivAt.comp (𝕜 := ℝ) (E := P) (F := ℝ →ᵇ (X →L[ℂ] X))
    (G := ThermalResolvents X V) (0 : P) ?_ hh
  exact (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ℝ →ᵇ (X →L[ℂ] X))
    (F := ThermalResolvents X V) (thermalResolventProduct R))

end Neumann

section HeatCalculus

open scoped BoundedContinuousFunction

variable {P X V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [CompleteSpace X] [CompleteSpace V]

private def thermalContourCLM (t : ℝ) (ht : 0 < t) (E : ℝ) :
    ThermalResolvents X V →L[ℂ] (X →L[ℂ] V) := by
  let := NormedSpace.restrictScalars ℝ ℂ (X →L[ℂ] V)
  let := IsScalarTower.restrictScalars ℝ ℂ (X →L[ℂ] V)
  exact thermalIntegral t ht (E-2)

abbrev ThermalAnalyticAt (S : P → X →L[ℂ] V) (v : P) := AnalyticAt ℝ S v
abbrev ThermalAnalytic (S : P → X →L[ℂ] V) := AnalyticOnNhd ℝ S Set.univ
abbrev thermalDerivative (S : P → X →L[ℂ] V) (v h : P) := fderiv ℝ S v h

private theorem thermalCalculus (U : ThermalOperatorFamily P X V) (R : ThermalResolvents X V)
    (E t : ℝ) (ht : 0 < t) (v : P) (S : P → X →L[ℂ] V)
    (hS : ∀ (w : P) (T : X →L[ℂ] V),
      (∀ (e : ℝ) (x : X) (u : V), ‖x‖ = 1 → E-e ≤ ‖U (w-v) u‖ →
        (∀ y, R y ((thermalContour E y - e) • x + U (w-v) u) = u) →
        T x = (Real.exp (-t * e) : ℂ) • u) → T = S w) :
    ThermalAnalyticAt S v ∧ ∀ f : P, thermalDerivative S v f =
      thermalContourOperator t ht E (thermalResolventProduct R (thermalPerturbation U R f)) := by
  let L := (thermalContourCLM (X := X) (V := V) t ht E).restrictScalars ℝ
  let D := fun w => w-v
  let B := thermalPerturbation U R
  have hD : AnalyticAt ℝ D v := analyticAt_id.sub analyticAt_const
  have hD' : HasFDerivAt D (ContinuousLinearMap.id ℝ P) v :=
    (ContinuousLinearMap.id ℝ P).hasFDerivAt.sub_const v
  have hh : (L ∘ thermalNeumann U R ∘ D) =ᶠ[𝓝 v] S := by
    have hB : Continuous (fun w => ‖B (D w)‖) := by
      exact Continuous.norm (f := fun w => B (D w)) (B.continuous.comp (continuous_id.sub continuous_const))
    have hU : Continuous (fun w => ‖R 0‖ * ‖U (D w)‖) := continuous_const.mul
      (U.continuous.comp (continuous_id.sub continuous_const)).norm
    filter_upwards [hB.continuousAt.eventually_lt (continuousAt_const (y := (1:ℝ)))
      (by
        have hn : ∀ (Y : Type) [NormedAddCommGroup Y], ‖(0 : Y)‖ < 1 := fun _ _ => by simp
        simp only [D, sub_self, map_zero]
        exact hn (ℝ →ᵇ (X →L[ℂ] X))), hU.continuousAt.eventually_lt (continuousAt_const (y := (1/2:ℝ)))
      (by simp [D])] with w hw hw'
    apply hS
    intro e x u hx hs hm
    have he := thermalMode_shift (R 0) (U (w-v)) x u hx hs hw' (hm 0)
    exact thermalContourOperator_eigen t ht E e he (thermalNeumann U R (w-v)) x u
      (thermalNeumann_mode U R hw he x u hm)
  have hN := thermalNeumann_analytic U R
  have hd := thermalNeumann_hasFDerivAt U R
  rw [show (0 : P) = D v from (sub_self v).symm] at hN hd
  constructor
  · exact ((ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ThermalResolvents X V)
      (F := X →L[ℂ] V) L _).comp (hN.comp hD)).congr hh
  · intro f
    have h := HasFDerivAt.comp (𝕜 := ℝ) (E := P) (F := ThermalResolvents X V)
      (G := X →L[ℂ] V) v (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ThermalResolvents X V)
        (F := X →L[ℂ] V) L) (hd.comp v hD')
    exact DFunLike.congr_fun (h.congr_of_eventuallyEq hh.symm).fderiv f

end HeatCalculus

section SpectralVariation

variable (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v v' : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

private theorem thermalHamiltonian_difference (u : H2AsTorus m q) :
    hamiltonianH2 m q hp2 hp3 v' w lam hlam u - hamiltonianH2 m q hp2 hp3 v w lam hlam u =
      thermalPotential m q hp2 hp3 (v'-v) u := by
  rw [hamiltonianH2_sub]
  apply Subtype.ext
  apply MeasureTheory.Lp.ext
  exact (externalH2_ae m q hp2 hp3 (v'-v) u).trans (thermalPotential_ae m q hp2 hp3 (v'-v) u).symm

private theorem thermalModeTransfer {X V : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (J : V →L[ℂ] X) (hJ : Function.Injective J)
    (H : X →ₗ.[ℂ] X) (E e : ℝ) (x : X) (u : V) (hu : J u ∈ H.domain) (hj : x = J u)
    (hx : ‖x‖ = 1) (z : X) (hd : (e : ℂ) • J u - H ⟨J u,hu⟩ = z)
    (hl : E * ‖J u‖^2 ≤ (⟪J u,H ⟨J u,hu⟩⟫_ℂ).re)
    (R : ThermalResolvents X V) (hz : ∀ y, thermalContour E y ∈ H.resolventSet)
    (hr : ∀ y w, J (R y w) = H.resolvent (thermalContour E y) w) :
    E-e ≤ ‖z‖ ∧ ∀ y, R y ((thermalContour E y - e) • x + z) = u := by
  subst x
  constructor
  · have h := lower_shift_norm_complex (J u) (H ⟨J u,hu⟩) e E hl
    rwa [hx,mul_one,Complex.ofReal_re,hd] at h
  · intro y
    apply hJ
    rw [hr, ← hd, sub_smul, sub_add_sub_cancel]
    exact LinearPMap.resolvent_smul_sub_apply (hz y) ⟨J u,hu⟩

set_option maxHeartbeats 3500000 in
private theorem thermalShift_mode :
    let s := periodicSpectralDecomp m q hp2 hp3 v' w lam hlam
    let R := thermalResolvents m q hp2 hp3 w lam hlam v
    let U := thermalPotential m q hp2 hp3 (v'-v)
    let E := thermalFloor m q hp2 hp3 w lam hlam v
    ∀ a, E - s.eigval a ≤ ‖U (s.eigvec a)‖ ∧
      ∀ y, R y ((thermalContour E y - s.eigval a) • s.basis a + U (s.eigvec a)) = s.eigvec a := by
  intro s R U E a
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let S := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
  let J := H2AsTorus.toL2As (N := m) (q := q)
  let u := s.eigvec a
  have hu : J u ∈ H.domain := by
    rw [periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam m q]
    exact ⟨u,rfl⟩
  have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
  have hdiff : (s.eigval a : ℂ) • J u - H ⟨J u,hu⟩ = U u := by
    obtain ⟨ha,he⟩ := s.eigen_eq a
    rw [← he]
    exact thermalHamiltonian_difference m q hp2 hp3 w lam hlam v v' u
  have hl := hH.isFormalAdjoint.mul_norm_sq_le_re_inner_of_hilbertBasis S.basis S.hasEigenvector
    (c := E) ⟨J u,hu⟩ (fun a ha => ((ciInf_le S.bddBelow a).not_gt ha).elim)
  exact thermalModeTransfer J (H2AsTorus.toL2As_injective m q) H E (s.eigval a)
    (s.basis a) u hu (s.basis_eq a) (s.basis.orthonormal.norm_eq_one a)
    (U u) hdiff (hl.trans_eq (inner_re_symm ..)) R
    (fun y => (thermalContour_resolvent S hH y).1)
    (thermalResolvents_apply m q hp2 hp3 w lam hlam v)

end SpectralVariation

local instance thermalH2Real (m q : ℕ) : NormedSpace ℝ (H2AsTorus m q) :=
  NormedSpace.restrictScalars ℝ ℂ _

local instance (priority := high) thermalH2SMul (m q : ℕ) : SMul ℝ (H2AsTorus m q) :=
  (thermalH2Real m q).toModule.toSMul

local instance thermalH2Tower (m q : ℕ) : IsScalarTower ℝ ℂ (H2AsTorus m q) :=
  IsScalarTower.restrictScalars ℝ ℂ _

section HeatAnalyticity

variable (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (t : ℝ) (ht : 0 < t)
    (v f : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

private theorem thermalSemigroup_calculus :
    ThermalAnalyticAt (thermalSemigroup m q hp2 hp3 w lam hlam t ht) v ∧
    ∀ f, thermalDerivative (thermalSemigroup m q hp2 hp3 w lam hlam t ht) v f =
      let R := thermalResolvents m q hp2 hp3 w lam hlam v
      thermalContourOperator t ht (thermalFloor m q hp2 hp3 w lam hlam v)
        (thermalResolventProduct R (thermalPerturbation (thermalPotential m q hp2 hp3) R f)) := by
  refine thermalCalculus (thermalPotential m q hp2 hp3) (thermalResolvents m q hp2 hp3 w lam hlam v)
    (thermalFloor m q hp2 hp3 w lam hlam v) t ht v
    (thermalSemigroup m q hp2 hp3 w lam hlam t ht) ?_
  intro v' T hT
  let s := periodicSpectralDecomp m q hp2 hp3 v' w lam hlam
  apply s.basis.ext_continuousLinearMap
  intro a
  obtain ⟨h1,h2⟩ := thermalShift_mode m q hp2 hp3 w lam hlam v v' a
  exact (hT _ _ _ (s.basis.orthonormal.norm_eq_one a) h1 h2).trans
    (thermalSemigroup_eigen m q hp2 hp3 w lam hlam t ht v' a).symm

theorem thermalSemigroup_analytic :
    ThermalAnalytic (thermalSemigroup m q hp2 hp3 w lam hlam t ht) :=
  fun v _ => (thermalSemigroup_calculus m q hp2 hp3 w lam hlam t ht v).1

/-- Contour form of Duhamel's derivative. With the convention (z-H)⁻¹ the
integrand is the positive product R(z) U(f) R(z). -/
theorem fderiv_thermalSemigroup :
    thermalDerivative (thermalSemigroup m q hp2 hp3 w lam hlam t ht) v f =
      let R := thermalResolvents m q hp2 hp3 w lam hlam v
      thermalContourOperator t ht (thermalFloor m q hp2 hp3 w lam hlam v)
        (thermalResolventProduct R (thermalPerturbation (thermalPotential m q hp2 hp3) R f)) :=
  (thermalSemigroup_calculus m q hp2 hp3 w lam hlam t ht v).2 f

end HeatAnalyticity

section HamiltonianHeat

private theorem thermalSandwich {P X V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (S : P → X →L[ℂ] V) (U : ThermalOperatorFamily P X V) (H : P → V →L[ℂ] X)
    (hS : ThermalAnalytic S) (hH : ∀ v u, H v u - H 0 u = U (v-0) u) :
    ThermalAnalytic (fun v => (S v).comp ((H v).comp (S v))) := by
  have he : H = fun v => H 0 + U v := by
    funext v
    apply ContinuousLinearMap.ext
    intro u
    rw [add_apply, add_comm]
    exact sub_eq_iff_eq_add.mp (by simpa using hH v u)
  intro v hv
  have ha : AnalyticAt ℝ H v := by
    rw [he]
    exact analyticAt_const.add (U.analyticAt v)
  have hb : AnalyticAt ℝ (fun w => (H w).comp (S w)) v :=
    ((ContinuousLinearMap.compL ℂ X V X).analyticAt_bilinear _).restrictScalars.comp
      (ha.prod (hS v hv))
  exact ((ContinuousLinearMap.compL ℂ X X V).analyticAt_bilinear _).restrictScalars.comp
    ((hS v hv).prod hb)

variable (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (t : ℝ) (ht : 0 < t) (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

private theorem thermalSandwich_eigen {X V : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (S : X →L[ℂ] V) (H : V →L[ℂ] X)
    (t e : ℝ) (x : X) (u : V)
    (hs : S x = (Real.exp (-(t/2)*e) : ℂ) • u) (he : H u = (e : ℂ) • x) :
    S (H (S x)) = ((e * Real.exp (-t*e) : ℝ) : ℂ) • u := by
  rw [hs, map_smul, he, map_smul, map_smul, hs, smul_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, mul_left_comm, ← Real.exp_add]
  ring_nf

set_option maxHeartbeats 3500000 in
include ht in
theorem thermalHamiltonianSemigroup_exists :
    ∃ A : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3) →
        L2AsTorus m q →L[ℂ] H2AsTorus m q, ThermalAnalytic A ∧
      ∀ v, let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam; ∀ a, A v (s.basis a) =
             ((s.eigval a * Real.exp (-t * s.eigval a) : ℝ) : ℂ) • s.eigvec a := by
  let S := thermalSemigroup m q hp2 hp3 w lam hlam (t/2) (half_pos ht)
  let H := fun v => hamiltonianH2 m q hp2 hp3 v w lam hlam
  have ha := thermalSandwich S (thermalPotential m q hp2 hp3) H
    (thermalSemigroup_analytic m q hp2 hp3 w lam hlam (t/2) (half_pos ht))
    (fun v u => thermalHamiltonian_difference m q hp2 hp3 w lam hlam 0 v u)
  refine ⟨_,ha,?_⟩
  intro v s a
  have hs := thermalSemigroup_eigen m q hp2 hp3 w lam hlam (t/2) (half_pos ht) v a
  have he : H v (s.eigvec a) = (s.eigval a : ℂ) • s.basis a := by
    rw [s.basis_eq]
    exact (s.eigen_eq a).choose_spec
  exact thermalSandwich_eigen (S v) (H v) t (s.eigval a) (s.basis a) (s.eigvec a) hs he

def thermalHamiltonianSemigroup : L2AsTorus m q →L[ℂ] H2AsTorus m q :=
  (thermalHamiltonianSemigroup_exists m q hp2 hp3 w lam hlam t ht).choose v

theorem thermalHamiltonianSemigroup_analytic :
    ThermalAnalytic (thermalHamiltonianSemigroup m q hp2 hp3 w lam hlam t ht) :=
  (thermalHamiltonianSemigroup_exists m q hp2 hp3 w lam hlam t ht).choose_spec.1

theorem thermalHamiltonianSemigroup_eigen :
    let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
    ∀ a, thermalHamiltonianSemigroup m q hp2 hp3 w lam hlam t ht v (s.basis a) =
      ((s.eigval a * Real.exp (-t * s.eigval a) : ℝ) : ℂ) • s.eigvec a :=
  (thermalHamiltonianSemigroup_exists m q hp2 hp3 w lam hlam t ht).choose_spec.2 v

end HamiltonianHeat

-- Name the induced structures explicitly so typeclass search need not expand
-- the two nested derivative graphs for each use of the ideal.
local instance (priority := 4000) thermalSemi (m q : ℕ) :
    SeminormedAddCommGroup (H2AsTorus m q) :=
  (instNormedAddCommGroupH2AsTorus m q).toSeminormedAddCommGroup

local instance (priority := 4000) thermalUniform (m q : ℕ) :
    UniformSpace (H2AsTorus m q) :=
  (instNormedAddCommGroupH2AsTorus m q).toUniformSpace

local instance (priority := 4000) thermalTopology (m q : ℕ) :
    TopologicalSpace (H2AsTorus m q) :=
  (instNormedAddCommGroupH2AsTorus m q).toUniformSpace.toTopologicalSpace

local instance (priority := 4000) thermalAdd (m q : ℕ) :
    AddCommMonoid (H2AsTorus m q) :=
  (instNormedAddCommGroupH2AsTorus m q).toAddCommMonoid

local instance (priority := 4000) thermalComplete (m q : ℕ) :
    CompleteSpace (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).isClosed'.completeSpace_coe

local instance (priority := 4000) thermalInner (m q : ℕ) : InnerProductSpace ℂ (H2AsTorus m q) :=
  instInnerProductSpaceComplexH2AsTorus m q

local instance (priority := 4000) thermalNormedH (m q : ℕ) : NormedSpace ℂ (H2AsTorus m q) :=
  (thermalInner m q).toNormedSpace

local instance (priority := 4000) thermalModH (m q : ℕ) : Module ℂ (H2AsTorus m q) :=
  (thermalNormedH m q).toModule

local instance (priority := 4000) thermalCompleteH (m q : ℕ) : CompleteSpace (H2AsTorus m q) :=
  instCompleteSpaceH2AsTorus m q


section HeatIdeal

open TauCeti

abbrev ThermalHS (X V : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] :=
  ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge X V).Carrier

variable {X V : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem thermalHS_energy {ι : Type} (B : ThermalHS X V) (b : HilbertBasis ι ℂ X) :
    B.toContinuousLinearMap.hilbertSchmidtEnergy b ≠ ∞ :=
  (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).mp B.mem_finiteSubmodule

omit [CompleteSpace X] [CompleteSpace V] in
theorem thermalFactor_prod (J : V →L[ℂ] X) {m : ℕ} (a : Fin m → X →L[ℂ] V) :
    factoredProduct J (List.ofFn fun i => (a i, ContinuousLinearMap.id ℂ X)) =
      (List.ofFn fun i => J.comp (a i)).prod := by
  induction m with
  | zero => simp [factoredProduct]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i => J.comp (a i)), List.prod_cons,
      factoredProduct, ih (fun i => a i.succ)]
    rfl

omit [CompleteSpace X] [CompleteSpace V] in
theorem thermalFactor_bound {m : ℕ} (a : Fin m → X →L[ℂ] V) :
    (factorNormBound (List.ofFn fun i => (a i, ContinuousLinearMap.id ℂ X)) : ℝ) ≤
      ∏ i, ‖a i‖ := by
  rw [factorNormBound, List.map_ofFn, Fin.prod_ofFn]
  simp only [Function.comp_apply, NNReal.coe_prod, NNReal.coe_mul, coe_nnNorm]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
    mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

def thermalPowerHS {m : ℕ} (J : V →L[ℂ] X) (hm : 0 < m)
    (hmem : ∀ L : List ((X →L[ℂ] V) × (X →L[ℂ] X)), L.length = m →
      factoredProduct J L ∈ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge X X).finiteSubmodule)
    (hs : Summable fun n => (J.singularValue n : ℝ) ^ (2*m)) :
    (X →L[ℂ] V) [×m]→L[ℂ] ThermalHS X X := by
  let B := (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m (X →L[ℂ] X)).compContinuousLinearMap
    (M₁ := fun _ => X →L[ℂ] V) (fun _ => ContinuousLinearMap.compL ℂ X V X J)
  let L (a : Fin m → X →L[ℂ] V) := List.ofFn fun i => (a i, ContinuousLinearMap.id ℂ X)
  have hL (a) : (L a).length = m := List.length_ofFn
  have hB (a) : B a = factoredProduct J (L a) := by
    rw [thermalFactor_prod]
    rfl
  let T : (Fin m → X →L[ℂ] V) →ₘₗ[ℂ] ThermalHS X X :=
    { toFun := fun a => ⟨B a, hB a ▸ hmem (L a) (hL a)⟩
      map_update_add' := fun a i x y => OperatorGauge.Carrier.toContinuousLinearMap_injective
        (B.map_update_add a i x y)
      map_update_smul' := fun a i c x => OperatorGauge.Carrier.toContinuousLinearMap_injective
        (B.map_update_smul a i c x) }
  let Z := ∑' n, (J.singularValue n : ℝ) ^ (2*m)
  refine T.mkContinuous (Real.sqrt m * Real.sqrt Z) ?_
  intro a
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.toReal_gauge_hilbertSchmidt]
  change (B a).hilbertSchmidtNorm ≤ _
  rw [hB]
  refine (factoredProduct_hilbertSchmidtNorm_le J (L a) hm (hL a) hs).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), mul_assoc, mul_comm (Real.sqrt Z)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (thermalFactor_bound a) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

omit [CompleteSpace V] in
theorem thermalPowerHS_apply {m : ℕ} (J : V →L[ℂ] X) (hm : 0 < m) (hmem hs)
    (a : X →L[ℂ] V) :
    (thermalPowerHS J hm hmem hs (fun _ => a)).toContinuousLinearMap = (J.comp a)^m := by
  change (List.ofFn fun _ : Fin m => J.comp a).prod = _
  rw [List.ofFn_const, List.prod_replicate]

def thermalHSLeft : (X →L[ℂ] V) →L[ℂ] ThermalHS X X →L[ℂ] ThermalHS X V := by
  let B : (X →L[ℂ] V) →ₗ[ℂ] ThermalHS X X →ₗ[ℂ] ThermalHS X V :=
    LinearMap.mk₂ ℂ
      (fun (L : X →L[ℂ] V) (A : ThermalHS X X) =>
        (⟨L.comp A.toContinuousLinearMap,
          OperatorIdealFamily.comp_left_mem_finiteSubmodule L A.mem_finiteSubmodule⟩ : ThermalHS X V))
      (fun _ _ _ => OperatorGauge.Carrier.toContinuousLinearMap_injective rfl)
      (fun _ _ _ => OperatorGauge.Carrier.toContinuousLinearMap_injective rfl)
      (fun L A B => OperatorGauge.Carrier.toContinuousLinearMap_injective
        (ContinuousLinearMap.ext fun x => map_add L (A.toContinuousLinearMap x) (B.toContinuousLinearMap x)))
      (fun c L A => OperatorGauge.Carrier.toContinuousLinearMap_injective
        (ContinuousLinearMap.ext fun x => map_smul L c (A.toContinuousLinearMap x)))
  refine B.mkContinuous₂ 1 ?_
  intro L A
  rw [one_mul, OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def]
  let Φ := OperatorIdealFamily.hilbertSchmidt ℂ
  have hb : ‖L‖ₑ * Φ.gauge A.toContinuousLinearMap < ∞ :=
    ENNReal.mul_lt_top eNorm_lt_top (by
      have h := A.gauge_lt_top
      rw [OperatorIdealFamily.operatorGauge_apply] at h
      exact h)
  have h := ENNReal.toReal_mono hb.ne (Φ.gauge_comp_left_le L A.toContinuousLinearMap)
  rw [ENNReal.toReal_mul, toReal_eNorm] at h
  rw [OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.operatorGauge_apply]
  exact h

theorem thermalHSLeft_apply (L : X →L[ℂ] V) (A : ThermalHS X X) :
    (thermalHSLeft L A).toContinuousLinearMap = L.comp A.toContinuousLinearMap := rfl

local instance thermalHSReal : NormedSpace ℝ (ThermalHS X V) :=
  NormedSpace.restrictScalars ℝ ℂ _

local instance thermalHSTower : IsScalarTower ℝ ℂ (ThermalHS X V) :=
  IsScalarTower.restrictScalars ℝ ℂ _

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

abbrev ThermalHSAnalytic (A : P → ThermalHS X V) := AnalyticOnNhd ℝ A Set.univ

theorem thermalHS_analytic_product {m : ℕ}
    (T : (X →L[ℂ] V) [×m]→L[ℂ] ThermalHS X X)
    {A B : P → X →L[ℂ] V} (ha : ThermalAnalytic A) (hb : ThermalAnalytic B) :
    AnalyticOnNhd ℝ (fun v => thermalHSLeft (A v) (T fun _ => B v)) Set.univ := by
  let D : (X →L[ℂ] V) →L[ℂ] (Fin m → (X →L[ℂ] V)) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ _
  intro v hv
  have hd : AnalyticAt ℝ (fun w => D (B w)) v :=
    ((D.analyticAt _).restrictScalars (𝕜 := ℝ)).comp (hb v hv)
  have ht : AnalyticAt ℝ (fun w => T (D (B w))) v := T.analyticAt.restrictScalars.comp hd
  exact ((thermalHSLeft (X := X) (V := V)).analyticAt_bilinear _).restrictScalars.comp
    ((ha v hv).prod ht)

def thermalHSProduct {m : ℕ} (J : V →L[ℂ] X) (hm : 0 < m)
    (hmem : ∀ L : List ((X →L[ℂ] V) × (X →L[ℂ] X)), L.length = m →
      factoredProduct J L ∈ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge X X).finiteSubmodule)
    (hs : Summable fun n => (J.singularValue n : ℝ) ^ (2*m))
    (A B : X →L[ℂ] V) : ThermalHS X V :=
  thermalHSLeft A (thermalPowerHS J hm hmem hs (fun _ => B))

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem thermalHSProduct_eq {m : ℕ} (J : V →L[ℂ] X) (hm : 0 < m) (hmem hs)
    (A B : X →L[ℂ] V) :
    (thermalHSProduct J hm hmem hs A B).toContinuousLinearMap = A.comp ((J.comp B)^m) := by
  rw [thermalHSProduct, thermalHSLeft_apply, thermalPowerHS_apply]

theorem thermalHSProduct_analytic {m : ℕ} (J : V →L[ℂ] X) (hm : 0 < m) (hmem hs)
    {A B : P → X →L[ℂ] V} (ha : ThermalAnalytic A) (hb : ThermalAnalytic B) :
    AnalyticOnNhd ℝ (fun v => thermalHSProduct J hm hmem hs (A v) (B v)) Set.univ :=
  thermalHS_analytic_product (thermalPowerHS J hm hmem hs) ha hb

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem thermalHSProduct_eigen {m : ℕ} (J : V →L[ℂ] X) (hm : 0 < m) (hmem hs)
    (A B : X →L[ℂ] V) (x : X) (u : V) (hu : J u = x)
    (t e c : ℝ) (hA : A x = ((c * Real.exp (-t * e) : ℝ) : ℂ) • u)
    (hB : B x = (Real.exp (-t * e) : ℂ) • u) :
    (thermalHSProduct J hm hmem hs A B).toContinuousLinearMap x =
      ((c * Real.exp (-(t * (m+1)) * e) : ℝ) : ℂ) • u := by
  have hpow (k : ℕ) : ((J.comp B)^k) x = (Real.exp (-t * e) : ℂ)^k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ContinuousLinearMap.comp_apply,
        hB, map_smul, hu, smul_smul, pow_succ]
  rw [thermalHSProduct_eq, ContinuousLinearMap.comp_apply, hpow, map_smul, hA, smul_smul,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf

end HeatIdeal

section ThermalColumns

open TauCeti
open scoped lp
attribute [local instance] thermalHSReal thermalHSTower

variable {X V : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ι : Type} (b : HilbertBasis ι ℂ X) (J : V →L[ℂ] X)

def thermalHSColumns : ThermalHS X V →L[ℂ] ℓ²(ι, X) := by
  let T : ThermalHS X V →ₗ[ℂ] ℓ²(ι, X) :=
    { toFun := fun A => ⟨fun i => J (A.toContinuousLinearMap (b i)),
        ((J.comp A.toContinuousLinearMap).hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp
          ((OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).mp
            (OperatorIdealFamily.comp_left_mem_finiteSubmodule J A.mem_finiteSubmodule))⟩
      map_add' := fun A B => lp.ext <| funext fun i =>
        map_add J (A.toContinuousLinearMap (b i)) (B.toContinuousLinearMap (b i))
      map_smul' := fun c A => lp.ext <| funext fun i => map_smul J c (A.toContinuousLinearMap (b i)) }
  refine T.mkContinuous ‖J‖ fun A => ?_
  have he : b.columnOperator (T A) = J.comp A.toContinuousLinearMap :=
    b.columnOperator_eq_iff.mpr (fun _ => rfl)
  rw [← b.hilbertSchmidtNorm_columnOperator (T A), he, OperatorGauge.Carrier.norm_def,
    OperatorIdealFamily.operatorGauge_apply]
  have hb : ‖J‖ₑ * (OperatorIdealFamily.hilbertSchmidt ℂ).gauge A.toContinuousLinearMap < ∞ :=
    ENNReal.mul_lt_top eNorm_lt_top (by
      have h := A.gauge_lt_top
      rw [OperatorIdealFamily.operatorGauge_apply] at h
      exact h)
  have h := ENNReal.toReal_mono hb.ne
    ((OperatorIdealFamily.hilbertSchmidt ℂ).gauge_comp_left_le J A.toContinuousLinearMap)
  rw [ENNReal.toReal_mul, toReal_eNorm, OperatorIdealFamily.toReal_gauge_hilbertSchmidt] at h
  exact h

theorem thermalHSColumns_apply (A : ThermalHS X V) (i : ι) :
    thermalHSColumns b J A i = J (A.toContinuousLinearMap (b i)) := rfl

theorem thermalHSColumns_norm (A : ThermalHS X V) :
    ‖thermalHSColumns b J A‖ = (J.comp A.toContinuousLinearMap).hilbertSchmidtNorm := by
  rw [← b.hilbertSchmidtNorm_columnOperator (thermalHSColumns b J A),
    show b.columnOperator (thermalHSColumns b J A) = J.comp A.toContinuousLinearMap from
      b.columnOperator_eq_iff.mpr (fun _ => rfl)]

theorem thermalHSColumns_sum (A : ThermalHS X V) :
    (J.comp A.toContinuousLinearMap).hilbertSchmidtNorm ^ 2 =
      ∑' i, ‖J (A.toContinuousLinearMap (b i))‖ ^ 2 := by
  rw [← thermalHSColumns_norm b]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, thermalHSColumns_apply] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (thermalHSColumns b J A)

theorem thermalPartition_analytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P → ThermalHS X V} (hB : AnalyticOnNhd ℝ B Set.univ) :
    AnalyticOnNhd ℝ (fun v => (J.comp (B v).toContinuousLinearMap).hilbertSchmidtNorm ^ 2)
      Set.univ := by
  obtain ⟨κ,b,_⟩ := exists_hilbertBasis ℂ X
  let L := thermalHSColumns b J
  let := InnerProductSpace.rclikeToReal ℂ ℓ²(κ,X)
  intro v hv
  have ha : AnalyticAt ℝ (fun w => L (B w)) v :=
    ((L.analyticAt _).restrictScalars (𝕜 := ℝ)).comp (hB v hv)
  apply (((innerSL ℝ (E := ℓ²(κ,X))).analyticAt_bilinear _).comp (ha.prod ha)).congr
  apply Eventually.of_forall
  intro w
  change ⟪L (B w), L (B w)⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, thermalHSColumns_norm]

end ThermalColumns

section HalfTime

attribute [local instance] thermalHSReal thermalHSTower

def thermalStep (m : ℕ) (β : ℝ) : ℝ := β / (2 * ((m : ℝ) + 1))

theorem thermalStep_pos (m : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < thermalStep m β := by
  unfold thermalStep
  positivity

theorem thermalStep_mul (m : ℕ) (β : ℝ) : thermalStep m β * (m + 1) = β / 2 := by
  unfold thermalStep
  field_simp

variable (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

def thermalHalfSemigroupHS : ThermalHS (L2AsTorus (n+1) q) (H2AsTorus (n+1) q) :=
  thermalHSProduct (H2AsTorus.toL2As (N := n+1) (q := q)) (Nat.succ_pos n)
    (hilbertSchmidt_comp_H2_pow_mem (Nat.succ_pos n))
    (H2AsTorus.summable_singularValue_pow q (Nat.succ_pos n))
    (thermalSemigroup (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v)
    (thermalSemigroup (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v)

theorem thermalHalfSemigroupHS_analytic :
    ThermalHSAnalytic (thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ) :=
  thermalHSProduct_analytic (H2AsTorus.toL2As (N := n+1) (q := q)) (Nat.succ_pos n)
    (hilbertSchmidt_comp_H2_pow_mem (Nat.succ_pos n))
    (H2AsTorus.summable_singularValue_pow q (Nat.succ_pos n))
    (thermalSemigroup_analytic (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ))
    (thermalSemigroup_analytic (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ))

theorem thermalHalfSemigroupHS_eigen :
    let s := periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam
    ∀ a, (thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ v).toContinuousLinearMap (s.basis a) =
      ((Real.exp (-(β/2) * s.eigval a) : ℝ) : ℂ) • s.eigvec a := by
  intro s a
  have h := thermalHSProduct_eigen (H2AsTorus.toL2As (N := n+1) (q := q)) (Nat.succ_pos n)
    (hilbertSchmidt_comp_H2_pow_mem (Nat.succ_pos n))
    (H2AsTorus.summable_singularValue_pow q (Nat.succ_pos n))
    (thermalSemigroup (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v)
    (thermalSemigroup (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v)
    (s.basis a) (s.eigvec a) (s.basis_eq a).symm (thermalStep (n+1) β) (s.eigval a)
    1 (by rw [one_mul]; exact thermalSemigroup_eigen (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v a)
    (thermalSemigroup_eigen (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v a)
  rw [thermalStep_mul,one_mul] at h
  exact h

def thermalHalfHamiltonianHS : ThermalHS (L2AsTorus (n+1) q) (H2AsTorus (n+1) q) :=
  thermalHSProduct (H2AsTorus.toL2As (N := n+1) (q := q)) (Nat.succ_pos n)
    (hilbertSchmidt_comp_H2_pow_mem (Nat.succ_pos n))
    (H2AsTorus.summable_singularValue_pow q (Nat.succ_pos n))
    (thermalHamiltonianSemigroup (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v)
    (thermalSemigroup (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v)

theorem thermalHalfHamiltonianHS_analytic :
    ThermalHSAnalytic (thermalHalfHamiltonianHS n q hp2 hp3 w lam hlam β hβ) :=
  thermalHSProduct_analytic (H2AsTorus.toL2As (N := n+1) (q := q)) (Nat.succ_pos n)
    (hilbertSchmidt_comp_H2_pow_mem (Nat.succ_pos n))
    (H2AsTorus.summable_singularValue_pow q (Nat.succ_pos n))
    (thermalHamiltonianSemigroup_analytic (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ))
    (thermalSemigroup_analytic (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ))

theorem thermalHalfHamiltonianHS_eigen :
    let s := periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam
    ∀ a, (thermalHalfHamiltonianHS n q hp2 hp3 w lam hlam β hβ v).toContinuousLinearMap (s.basis a) =
      ((s.eigval a * Real.exp (-(β/2) * s.eigval a) : ℝ) : ℂ) • s.eigvec a := by
  intro s a
  have h := thermalHSProduct_eigen (H2AsTorus.toL2As (N := n+1) (q := q)) (Nat.succ_pos n)
    (hilbertSchmidt_comp_H2_pow_mem (Nat.succ_pos n))
    (H2AsTorus.summable_singularValue_pow q (Nat.succ_pos n))
    (thermalHamiltonianSemigroup (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v)
    (thermalSemigroup (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v)
    (s.basis a) (s.eigvec a) (s.basis_eq a).symm (thermalStep (n+1) β) (s.eigval a)
    (s.eigval a) (thermalHamiltonianSemigroup_eigen (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v a)
    (thermalSemigroup_eigen (n+1) q hp2 hp3 w lam hlam (thermalStep (n+1) β) (thermalStep_pos _ hβ) v a)
  rw [thermalStep_mul] at h
  exact h

end HalfTime

section ThermalPartition

attribute [local instance] thermalHSReal thermalHSTower

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

theorem canonicalGibbsPartition_eq_HS :
    canonicalGibbsPartition n q hq hp2 hp3 w lam hlam β hβ v =
      ((H2AsTorus.toL2As (N := n+1) (q := q)).comp
        (thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ v).toContinuousLinearMap).hilbertSchmidtNorm ^ 2 := by
  let s := periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam
  rw [thermalHSColumns_sum s.basis (H2AsTorus.toL2As (N := n+1) (q := q))
    (thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ v)]
  change (∑' a, Real.exp (-β * s.eigval a)) = _
  apply tsum_congr
  intro a
  rw [thermalHalfSemigroupHS_eigen, map_smul, ← s.basis_eq, norm_smul, s.basis.orthonormal.norm_eq_one,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    sq, ← Real.exp_add]
  congr 1
  ring

theorem canonicalGibbsPartition_analytic :
    AnalyticOnNhd ℝ (canonicalGibbsPartition n q hq hp2 hp3 w lam hlam β hβ) Set.univ := by
  have ha := thermalPartition_analytic (H2AsTorus.toL2As (N := n+1) (q := q))
    (thermalHalfSemigroupHS_analytic n q hp2 hp3 w lam hlam β hβ)
  intro v hv
  exact (ha v hv).congr (Eventually.of_forall fun z =>
    (canonicalGibbsPartition_eq_HS n q hq hp2 hp3 w lam hlam β hβ z).symm)

end ThermalPartition

section WeakPolynomial

variable {P X Y I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem thermalLiftLinear (c : I → Y →L[ℝ] ℝ)
    (sep : ∀ a b, (∀ i, c i a = c i b) → a = b) (f : X → Y)
    (hf : ∀ i, ∃ L : X →L[ℝ] ℝ, ∀ x, c i (f x) = L x) :
    ∃ T : X →L[ℝ] Y, ∀ x, T x = f x := by
  choose L hL using hf
  let A : X →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := fun x y => sep _ _ fun i => by rw [map_add,hL,hL,hL,map_add]
      map_smul' := fun r x => sep _ _ fun i => by rw [map_smul,hL,hL,map_smul]; rfl }
  have hc : Continuous A := by
    apply A.continuous_of_seq_closed_graph
    intro u x y hu hy
    apply sep
    intro i
    change c i y = c i (f x)
    rw [hL]
    refine tendsto_nhds_unique (((c i).continuous.tendsto _).comp hy)
      ((((L i).continuous.tendsto x).comp hu).congr' (Eventually.of_forall fun j => ?_))
    exact (hL i (u j)).symm
  exact ⟨⟨A,hc⟩,fun _ => rfl⟩

private theorem thermalLiftBilinear (c : I → Y →L[ℝ] ℝ)
    (sep : ∀ a b, (∀ i, c i a = c i b) → a = b) (f : X → X → Y)
    (hf : ∀ i, ∃ L : X →L[ℝ] X →L[ℝ] ℝ, ∀ x y, c i (f x y) = L x y) :
    ∃ T : X →L[ℝ] X →L[ℝ] Y, ∀ x y, T x y = f x y := by
  choose L hL using hf
  choose F hF using fun x => thermalLiftLinear c sep (f x) (fun i => ⟨L i x,hL i x⟩)
  let d (j : I × X) := (c j.1).comp (ContinuousLinearMap.apply ℝ Y j.2)
  have hd (A B : X →L[ℝ] Y) (h : ∀ j, d j A = d j B) : A = B :=
    ContinuousLinearMap.ext fun x => sep _ _ fun i => h (i,x)
  obtain ⟨T,hT⟩ := thermalLiftLinear d hd F (by
    rintro ⟨i,y⟩
    exact ⟨(L i).flip y, fun x => (congrArg (c i) (hF x y)).trans (hL i x y)⟩)
  exact ⟨T, fun x y => by rw [hT,hF]⟩

private def thermalPolar (f : X → Y) (x y : X) : Y :=
  (1/2:ℝ) • (f (x+y) - f x - f y)

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem thermalPolar_test (c : Y →L[ℝ] ℝ) (f : X → Y)
    (L : X →L[ℝ] X →L[ℝ] ℝ) (h : ∀ x, c (f x) = L x x) (x y : X) :
    c (thermalPolar f x y) = ((1/2:ℝ) • (L + L.flip)) x y := by
  simp only [thermalPolar, map_smul, map_sub, h, map_add, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

private theorem thermalLiftQuadratic (c : I → Y →L[ℝ] ℝ)
    (sep : ∀ a b, (∀ i, c i a = c i b) → a = b) (f : X → Y)
    (hf : ∀ i, ∃ L : X →L[ℝ] X →L[ℝ] ℝ, ∀ x, c i (f x) = L x x) :
    ∃ T : X →L[ℝ] X →L[ℝ] Y, (∀ x y, T x y = thermalPolar f x y) ∧ ∀ x, T x x = f x := by
  choose L hL using hf
  obtain ⟨T,hT⟩ := thermalLiftBilinear c sep (thermalPolar f) (fun i =>
    ⟨_,thermalPolar_test (c i) f (L i) (hL i)⟩)
  refine ⟨T,hT, fun x => sep _ _ fun i => ?_⟩
  rw [hT,thermalPolar_test (c i) f (L i) (hL i),hL]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

private theorem thermalLiftAffineQuadratic (c : I → Y →L[ℝ] ℝ)
    (sep : ∀ a b, (∀ i, c i a = c i b) → a = b) (f : P → X → Y)
    (hf : ∀ v i, ∃ L : X →L[ℝ] X →L[ℝ] ℝ, ∀ x, c i (f v x) = L x x)
    (ha : ∀ i x, ∃ L : P →L[ℝ] ℝ, ∀ v, c i (f v x) = c i (f 0 x) + L v) :
    ∃ (Q : X →L[ℝ] X →L[ℝ] Y) (T : P →L[ℝ] X →L[ℝ] X →L[ℝ] Y),
      ∀ v x, f v x = Q x x + T v x x := by
  choose L hL using ha
  choose B hB hdiag using fun v => thermalLiftQuadratic c sep (f v) (hf v)
  let d (j : I × X × X) := ((c j.1).comp (ContinuousLinearMap.apply ℝ Y j.2.2)).comp
    (ContinuousLinearMap.apply ℝ (X →L[ℝ] Y) j.2.1)
  have hd (A D : X →L[ℝ] X →L[ℝ] Y) (h : ∀ j, d j A = d j D) : A = D :=
    ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => sep _ _ fun i => h (i,x,y)
  obtain ⟨T,hT⟩ := thermalLiftLinear d hd (fun v => B v - B 0) (by
    rintro ⟨i,x,y⟩
    refine ⟨(1/2:ℝ) • (L i (x+y) - L i x - L i y), fun v => ?_⟩
    change c i (B v x y - B 0 x y) = _
    rw [hB,hB]
    simp only [thermalPolar, map_sub, map_smul, hL i _ v, smul_apply, sub_apply, smul_eq_mul]
    ring)
  exact ⟨B 0,T,fun v x => by rw [hT,sub_apply,sub_apply,add_sub_cancel,hdiag]⟩

end WeakPolynomial

section TraceBilinear

open TauCeti
open scoped lp

attribute [local instance] thermalHSReal thermalHSTower

variable {X V Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {ι : Type} (b : HilbertBasis ι ℂ X)

private theorem thermalColumnBound (A : ThermalHS X V) :
    ∃ g : ℓ²(ι,V), (∀ i, g i = A.toContinuousLinearMap (b i)) ∧ ‖g‖ = ‖A‖ := by
  obtain ⟨g,hg,_⟩ := b.existsUnique_columnOperator_eq (thermalHS_energy A b)
  refine ⟨g, fun i => b.columnOperator_eq_iff.mp hg i, ?_⟩
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.toReal_gauge_hilbertSchmidt, ← hg, b.hilbertSchmidtNorm_columnOperator]

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

omit [IsScalarTower ℝ ℂ V] in
private theorem thermalTrace_bound (Q : V →L[ℝ] V →L[ℝ] Y) (A B : ThermalHS X V) :
    let f := fun i => Q (A.toContinuousLinearMap (b i)) (B.toContinuousLinearMap (b i))
    Summable f ∧ ‖∑' i, f i‖ ≤ ‖Q‖ * ‖A‖ * ‖B‖ := by
  intro f
  obtain ⟨g,hg,hg'⟩ := thermalColumnBound b A
  obtain ⟨k,hk,hk'⟩ := thermalColumnBound b B
  obtain ⟨hs,hb⟩ := lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
    (by rw [Real.holderConjugate_iff]; norm_num) g k
  have hh (i) : ‖f i‖ ≤ ‖Q‖ * (‖g i‖ * ‖k i‖) := by
    rw [hg,hk,← mul_assoc]
    exact Q.le_opNorm₂ _ _
  refine ⟨Summable.of_norm_bounded (hs.mul_left _) hh, ?_⟩
  have hn := (hs.mul_left ‖Q‖).of_nonneg_of_le (fun i => norm_nonneg (f i)) hh
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hh (hs.mul_left ‖Q‖)).trans ?_)
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rwa [hg',hk'] at hb) (norm_nonneg Q)

private def thermalTraceMap :
    (V →L[ℝ] V →L[ℝ] Y) →L[ℝ] ThermalHS X V →L[ℝ] ThermalHS X V →L[ℝ] Y := by
  have hc (r : ℝ) (x : V) : (r : ℂ) • x = r • x := IsScalarTower.algebraMap_smul ℂ r x
  let F (Q : V →L[ℝ] V →L[ℝ] Y) (A B : ThermalHS X V) :=
    ∑' i, Q (A.toContinuousLinearMap (b i)) (B.toContinuousLinearMap (b i))
  let T (Q : V →L[ℝ] V →L[ℝ] Y) :
      ThermalHS X V →ₗ[ℝ] ThermalHS X V →ₗ[ℝ] Y :=
    LinearMap.mk₂ ℝ (F Q)
      (by
        intro A B C
        unfold F
        rw [← (thermalTrace_bound b Q A C).1.tsum_add (thermalTrace_bound b Q B C).1]
        apply tsum_congr
        intro i
        simp only [OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply, map_add])
      (by
        intro r A B
        unfold F
        rw [← (thermalTrace_bound b Q A B).1.tsum_const_smul]
        apply tsum_congr
        intro i
        change Q ((r : ℂ) • A.toContinuousLinearMap (b i)) _ = _
        rw [hc, map_smul, smul_apply])
      (by
        intro A B C
        unfold F
        rw [← (thermalTrace_bound b Q A B).1.tsum_add (thermalTrace_bound b Q A C).1]
        apply tsum_congr
        intro i
        simp only [OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply, map_add])
      (by
        intro r A B
        unfold F
        rw [← (thermalTrace_bound b Q A B).1.tsum_const_smul]
        apply tsum_congr
        intro i
        change Q _ ((r : ℂ) • B.toContinuousLinearMap (b i)) = _
        rw [hc, map_smul])
  let L : (V →L[ℝ] V →L[ℝ] Y) →ₗ[ℝ] ThermalHS X V →L[ℝ] ThermalHS X V →L[ℝ] Y :=
    { toFun := fun Q => (T Q).mkContinuous₂ ‖Q‖ fun A B => (thermalTrace_bound b Q A B).2
      map_add' := by
        intro Q D
        apply ContinuousLinearMap.ext
        intro A
        apply ContinuousLinearMap.ext
        intro B
        exact (thermalTrace_bound b Q A B).1.tsum_add (thermalTrace_bound b D A B).1
      map_smul' := by
        intro r Q
        apply ContinuousLinearMap.ext
        intro A
        apply ContinuousLinearMap.ext
        intro B
        exact (thermalTrace_bound b Q A B).1.tsum_const_smul r }
  refine LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := V →L[ℝ] V →L[ℝ] Y)
    (F := ThermalHS X V →L[ℝ] ThermalHS X V →L[ℝ] Y) L 1 fun Q => ?_
  rw [one_mul]
  exact LinearMap.mkContinuous₂_norm_le (T Q) (norm_nonneg Q)
    (fun A B => (thermalTrace_bound b Q A B).2)

end TraceBilinear

section ThermalForms

variable {X V W : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

private def ThermalForm (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (g : V → ℝ) : Prop :=
  (∃ L : V →L[ℝ] V →L[ℝ] ℝ, ∀ x, g x = L x x) ∧
  ∀ A : ThermalHS X V, ∃ z : ℝ, ∀ {ι : Type} (b : HilbertBasis ι ℂ X),
    HasSum (fun i => g (A.toContinuousLinearMap (b i))) z

omit [IsScalarTower ℝ ℂ V] in
private theorem ThermalForm.sub {f g : V → ℝ} (hf : ThermalForm X f) (hg : ThermalForm X g) :
    ThermalForm X (fun x => f x - g x) := by
  obtain ⟨⟨F,hF⟩,h⟩ := hf
  obtain ⟨⟨G,hG⟩,k⟩ := hg
  refine ⟨⟨F-G,fun x => congrArg₂ (· - ·) (hF x) (hG x)⟩, fun A => ?_⟩
  obtain ⟨z,hz⟩ := h A
  obtain ⟨w,hw⟩ := k A
  exact ⟨z-w, fun b => (hz b).sub (hw b)⟩

omit [IsScalarTower ℝ ℂ V] in
private theorem ThermalForm.scale {f : V → ℝ} (hf : ThermalForm X f) (c : ℝ) :
    ThermalForm X (fun x => c * f x) := by
  obtain ⟨⟨F,hF⟩,h⟩ := hf
  refine ⟨⟨c • F,fun x => congrArg (c * ·) (hF x)⟩, fun A => ?_⟩
  obtain ⟨z,hz⟩ := h A
  exact ⟨c*z,fun b => (hz b).mul_left c⟩

private theorem thermalForm_sq (J : V →L[ℂ] W) :
    ThermalForm X (fun x => ‖J x‖^2) := by
  let := InnerProductSpace.rclikeToReal ℂ W
  let L := J.restrictScalars ℝ
  refine ⟨⟨((innerSL ℝ (E := W)).comp L).flip.comp L,fun x => ?_⟩, fun A => ?_⟩
  · exact (real_inner_self_eq_norm_sq (J x)).symm
  let B := J.comp A.toContinuousLinearMap
  refine ⟨B.hilbertSchmidtNorm^2, fun {ι} b => ?_⟩
  have hB : B.hilbertSchmidtEnergy b ≠ ∞ :=
    (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).mp
      (TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule J A.mem_finiteSubmodule)
  obtain ⟨g,hg,_⟩ := b.existsUnique_columnOperator_eq hB
  change HasSum (fun i => ‖B (b i)‖^2) _
  rw [← hg,b.hilbertSchmidtNorm_columnOperator]
  simpa only [HilbertBasis.columnOperator_apply_self, ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.hasSum_norm (p := 2) (by norm_num) g

private theorem thermalForm_inner (J K : V →L[ℂ] W) :
    ThermalForm X (fun x => (⟪J x,K x⟫_ℂ).re) := by
  have h := ((thermalForm_sq (X := X) (J+K)).sub (thermalForm_sq (J-K))).scale (1/4)
  convert h using 1
  funext x
  rw [add_apply,sub_apply,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),RCLike.re_eq_complex_re]
  ring

omit [IsScalarTower ℝ ℂ V] in
private theorem ThermalForm.add {f g : V → ℝ} (hf : ThermalForm X f) (hg : ThermalForm X g) :
    ThermalForm X (fun x => f x + g x) := by
  simpa only [neg_one_mul, sub_neg_eq_add] using hf.sub (hg.scale (-1))

private theorem thermalForm_projection (J K : V →L[ℂ] W) (L : ℂ →L[ℝ] ℝ) :
    ThermalForm X (fun x => L ⟪J x,K x⟫_ℂ) := by
  have h := ((thermalForm_inner (X := X) J K).scale (L 1)).add
    ((thermalForm_inner (X := X) J ((-Complex.I) • K)).scale (L Complex.I))
  convert h using 1
  funext x
  rw [smul_apply,inner_smul_right]
  generalize ⟪J x, K x⟫_ℂ = z
  have hz : z = z.re • (1:ℂ) + z.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    _ = L (z.re • (1:ℂ) + z.im • Complex.I) := congrArg L hz
    _ = _ := by
      simp only [map_add,map_smul,smul_eq_mul,Complex.mul_re,Complex.neg_re,
        Complex.neg_im,Complex.I_re,Complex.I_im]
      ring

end ThermalForms

section AnalyticTrace

attribute [local instance] thermalHSReal thermalHSTower

variable {X V Y P I : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

private theorem thermalTrace_diagonal {ι κ : Type} (b : HilbertBasis ι ℂ X)
    (d : HilbertBasis κ ℂ X) (c : I → Y →L[ℝ] ℝ)
    (sep : ∀ a b, (∀ i, c i a = c i b) → a = b)
    (Q : V →L[ℝ] V →L[ℝ] Y)
    (hQ : ∀ i, ThermalForm X (fun x => c i (Q x x))) (B : ThermalHS X V) :
    HasSum (fun i => Q (B.toContinuousLinearMap (d i)) (B.toContinuousLinearMap (d i)))
      (thermalTraceMap b Q B B) := by
  convert (thermalTrace_bound d Q B B).1.hasSum using 1
  apply sep
  intro i
  obtain ⟨z,hz⟩ := (hQ i).2 B
  have he (L : Type) (a : HilbertBasis L ℂ X) :
      c i (thermalTraceMap a Q B B) = z :=
    (((thermalTrace_bound a Q B B).1.hasSum.mapL (c i)).unique (hz a))
  exact (he ι b).trans (he κ d).symm

private theorem thermalAnalytic_apply {A B P : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L : P → A →L[ℝ] B} {F : P → A} {v : P}
    (hL : AnalyticAt ℝ L v) (hf : AnalyticAt ℝ F v) :
    AnalyticAt ℝ (fun w => L w (F w)) v :=
  ((ContinuousLinearMap.id ℝ (A →L[ℝ] B)).analyticAt_bilinear _).comp (hL.prod hf)

private theorem thermalAffine_comp {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (Q : E) (U : P →L[ℝ] E) (v f : P) :
    fderiv ℝ (fun w => T (Q+U w)) v f = T (Q+U (v+f)) - T (Q+U v) := by
  rw [show (fun w => T (Q + U w)) = T ∘ (fun w => Q + U w) from rfl,
    (T.hasFDerivAt.comp v (U.hasFDerivAt.const_add Q)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, map_add]
  abel

private theorem thermalTrace_lift (c : I → Y →L[ℝ] ℝ) (sep : ∀ a b, (∀ i, c i a = c i b) → a = b)
    (f : P → V → Y) (hf : ∀ v i, ThermalForm X (fun x => c i (f v x)))
    (ha : ∀ i x, ∃ L : P →L[ℝ] ℝ, ∀ v, c i (f v x) = c i (f 0 x) + L v) :
    ∃ T : P → ThermalHS X V →L[ℝ] ThermalHS X V →L[ℝ] Y,
      AnalyticOnNhd ℝ T Set.univ ∧ (∀ v f, fderiv ℝ T v f = T (v+f) - T v) ∧
      ∀ v (B : ThermalHS X V) {ι : Type} (b : HilbertBasis ι ℂ X),
        HasSum (fun i => f v (B.toContinuousLinearMap (b i))) (T v B B) := by
  obtain ⟨κ,d,_⟩ := exists_hilbertBasis ℂ X
  obtain ⟨Q,U,hU⟩ := thermalLiftAffineQuadratic c sep f (fun v i => (hf v i).1) ha
  let A := fun v => Q + U v
  have he (v x) : f v x = A v x x := hU v x
  refine ⟨fun v => thermalTraceMap d (A v), ?_, ?_, ?_⟩
  · intro v _
    have han : AnalyticAt ℝ A v := analyticAt_const.add (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := P) (F := V →L[ℝ] V →L[ℝ] Y) U v)
    exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] Y)
      (F := ThermalHS X V →L[ℝ] ThermalHS X V →L[ℝ] Y) (thermalTraceMap d) _).comp han
  · exact thermalAffine_comp (P := P) (E := V →L[ℝ] V →L[ℝ] Y)
      (F := ThermalHS X V →L[ℝ] ThermalHS X V →L[ℝ] Y) (thermalTraceMap d) Q U
  · intro v B ι b
    have hm (i) : ThermalForm X (fun x => c i (A v x x)) := by
      simp_rw [← he]
      exact hf v i
    simp_rw [he]
    exact thermalTrace_diagonal d b c sep (A v) hm B

end AnalyticTrace

section ThermalMoments

open MeasureTheory

private theorem thermalForm_sum {X V : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] {ι : Type} [Fintype ι] (g : ι → V → ℝ) (hg : ∀ i, ThermalForm X (g i)) :
    ThermalForm X (fun u => ∑ i, g i u) := by
  classical
  suffices h : ∀ s : Finset ι, ThermalForm X (fun u => ∑ i ∈ s, g i u) from h _
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨0,fun _ => rfl⟩,fun _ => ⟨0,fun _ => hasSum_zero⟩⟩
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a).add ih

variable (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

local instance thermalBorel (m : ℕ) : BorelSpace (Torus3N m) := by
  change BorelSpace (Fin m → Torus3)
  exact Pi.borelSpace

private def thermalModeMultiplier (k : Fin 3 → ℤ) :
    L2Torus3N (n+1) q →L[ℂ] L2Torus3N (n+1) q :=
  modeMultiplication (lebesgueTorus3N (n+1)) (manyCharacter (firstMode k))

private def thermalEnergyTerm (E : ℝ) : H2AsTorus (n+1) q →L[ℂ] L2Torus3N (n+1) q :=
  (E : ℂ) • H2AsTorus.toL2 (N := n+1) (q := q) -
    (L2AsTorus.toL2 (N := n+1) (q := q)).comp
      (hamiltonianH2 (n+1) q hp2 hp3 v w lam hlam - kineticH2 (n+1) q)

private def thermalGradient (j : Fin (n+1)) (i : Fin 3) :
    H2AsTorus (n+1) q →L[ℂ] L2Torus3N (n+1) q :=
  (H1Torus3N.toL2 (N := n+1) (q := q)).comp (H2AsTorus.d1 (q := q) j i)

private theorem thermalEnergyTerm_ae (E : ℝ) (u : H2AsTorus (n+1) q) :
    let U := H2AsTorus.toL2 (N := n+1) (q := q) u
    ⇑(thermalEnergyTerm n q hp2 hp3 w lam hlam v E u) =ᵐ[lebesgueTorus3N (n+1)]
      fun X => ((E-configurationPotential v.val w.pot lam X : ℝ) : ℂ) • U X := by
  intro U
  let D := (hamiltonianH2 (n+1) q hp2 hp3 v w lam hlam u - kineticH2 (n+1) q u).val
  change ⇑((E : ℂ) • U - D) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub ((E : ℂ) • U) D,Lp.coeFn_smul (E : ℂ) U,
    multiplicationH2_ae (n+1) q hp2 hp3 v w lam hlam u] with X hs hm hv
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, Complex.ofReal_sub, sub_smul]
  exact congrArg ((E : ℂ) • U X - ·) hv

private theorem thermalMoment_algebra {a b c d e N : ℝ} (h : a + b = 2 * c)
    (hr : d = 2 * N * c - N * e) : d = N * (a + b - e) := by
  rw [hr, h]
  ring

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem thermalSource_moment (E : ℝ) (u : H2AsTorus (n+1) q)
    (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℤ) :
    let M := thermalModeMultiplier n q k
    let U := H2AsTorus.toL2 (N := n+1) (q := q) u
    let V := thermalEnergyTerm n q hp2 hp3 w lam hlam v E u
    let d := fun j i => thermalGradient n q j i u
    (∫ x, coulombModeTest L k x * densityIdentityRHS n q hp2 hp3 v w lam hlam E u x ∂lebesgueTorus3) =
      ((n+1 : ℕ) : ℝ) * (L ⟪M U,V⟫_ℂ + L ⟪M V,U⟫_ℂ -
        ∑ j, ∑ i, L ⟪M (d j i),d j i⟫_ℂ) := by
  intro M U V d
  let χ := manyCharacter (firstMode (n := n) k)
  have h := projected_scalar_energy (lebesgueTorus3N (n+1)) χ L U V (fun X => E-configurationPotential v.val w.pot lam X) (thermalEnergyTerm_ae n q hp2 hp3 w lam hlam v E u)
  have hχ (X : Torus3N (n+1)) : L (star (χ X)) = coulombModeTest L k (X 0) :=
    congrArg (fun a : ℂ => L (star a)) (firstMode_char k X)
  rw [map_add] at h
  simp_rw [hχ] at h
  have hd (j : Fin (n+1)) (i : Fin 3) : L ⟪M (d j i),d j i⟫_ℂ =
      ∫ x, coulombModeTest L k x * ‖firstParticleL6 n q (H2Torus3N.d1 (q := q) j i u.val) x‖^2 ∂lebesgueTorus3 :=
    projected_grad (n := n) (q := q) k L (H2Torus3N.d1 (q := q) j i u.val)
  have hr := projected_density_rhs (n := n) (q := q) hp2 hp3 v w lam hlam E u (coulombModeTest L k)
  have hk := weighted_kinetic_eq_sum (n := n) (q := q) u (coulombModeTest L k)
  dsimp only at hr hk
  rw [hk] at hr
  simp_rw [hd]
  exact thermalMoment_algebra h hr

end ThermalMoments

section SourceShape

variable {X V W P : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem thermalMoment_form {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : W →L[ℂ] W) (J D : V →L[ℂ] W) (d : ι → κ → V →L[ℂ] W)
    (L : ℂ →L[ℝ] ℝ) (N : ℝ) :
    ThermalForm X (fun u => N * (L ⟪M (J u),D u⟫_ℂ + L ⟪M (D u),J u⟫_ℂ -
        ∑ j, ∑ i, L ⟪M (d j i u),d j i u⟫_ℂ)) := by
  have h := (thermalForm_projection (X := X) (M.comp J) D L).add
    (thermalForm_projection (X := X) (M.comp D) J L)
  exact (h.sub (thermalForm_sum _ fun j =>
    thermalForm_sum _ fun i => thermalForm_projection (M.comp (d j i)) (d j i) L)).scale N

omit [CompleteSpace W] in
private theorem thermalMoment_affine [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (M : W →L[ℂ] W) (J : W) (D : P → W)
    (d : P →L[ℝ] W) (hd : ∀ v, D v = D 0 - d v)
    (L : ℂ →L[ℝ] ℝ) (N K : ℝ) :
    ∃ C : P →L[ℝ] ℝ, ∀ v, N * (L ⟪M J,D v⟫_ℂ + L ⟪M (D v),J⟫_ℂ - K) =
      N * (L ⟪M J,D 0⟫_ℂ + L ⟪M (D 0),J⟫_ℂ - K) + C v := by
  let A := (innerSL ℂ (M J)).restrictScalars ℝ
  let B := Complex.conjCLE.toContinuousLinearMap.comp
    (((innerSL ℂ J).comp M).restrictScalars ℝ)
  refine ⟨(-N) • (L.comp ((A+B).comp d)), fun v => ?_⟩
  have he : B (d v) = ⟪M (d v),J⟫_ℂ := inner_conj_symm _ _
  rw [hd v, map_sub, inner_sub_left,inner_sub_right, map_sub, map_sub,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,add_apply, he, map_add,smul_eq_mul]
  change _ = _ + -N * (L ⟪M J,d v⟫_ℂ + _)
  ring

end SourceShape

section SourceTrace

open MeasureTheory
attribute [local instance] thermalHSReal thermalHSTower

private abbrev ThermalMode := (ℂ →L[ℝ] ℝ) × (Fin 3 → ℤ)

private def thermalTest (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ThermalMode) :
    Lp ℝ p lebesgueTorus3 →L[ℝ] ℝ :=
  j.1.comp (physicalFourierMoment p j.2)

private theorem thermalTest_sep {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ∞)
    (a b : Lp ℝ p lebesgueTorus3) (h : ∀ j, thermalTest p j a = thermalTest p j b) :
    a = b := by
  apply sub_eq_zero.mp
  apply eq_zero_of_physicalFourierMoment hp ht
  intro k
  rw [map_sub]
  exact sub_eq_zero.mpr (Complex.ext (h (Complex.reCLM,k)) (h (Complex.imCLM,k)))

variable (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

def thermalSourceLp (E : ℝ) (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
    (u : H2AsTorus (n+1) q) : Lp ℝ p lebesgueTorus3 :=
  (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam E u).toLp _

private theorem thermalTest_source [Fact (1 ≤ p)] (E : ℝ)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)) (u : H2AsTorus (n+1) q)
    (j : ThermalMode) :
    let M := thermalModeMultiplier n q j.2
    let U := H2AsTorus.toL2 (N := n+1) (q := q) u
    let D := thermalEnergyTerm n q hp2 hp3 w lam hlam v E u
    let d := fun k i => thermalGradient n q k i u
    thermalTest p j (thermalSourceLp n q hp2 hp3 w lam hlam E v u) =
      ((n+1 : ℕ) : ℝ) * (j.1 ⟪M U,D⟫_ℂ + j.1 ⟪M D,U⟫_ℂ -
        ∑ k, ∑ i, j.1 ⟪M (d k i),d k i⟫_ℂ) := by
  intro M U D d
  rw [thermalTest,ContinuousLinearMap.comp_apply,map_physicalFourierMoment]
  refine Eq.trans (integral_congr_ae ?_) (thermalSource_moment n q hp2 hp3 w lam hlam v E u j.1 j.2)
  filter_upwards [(densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam E u).coeFn_toLp] with x hx
  exact congrArg (coulombModeTest j.1 j.2 x * ·) hx

private theorem thermalEnergy_diff {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (J : X →L[ℂ] Y) (a b c d : X) (e : Y)
    (h : a - b = d) : e - J (a-c) = e - J (b-c) - J d := by
  rw [← h,map_sub,map_sub,map_sub]
  abel

private theorem thermalTest_affine [Fact (1 ≤ p)] (E : ℝ) (j : ThermalMode)
    (u : H2AsTorus (n+1) q) :
    ∃ C : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3) →L[ℝ] ℝ, ∀ v,
      thermalTest p j (thermalSourceLp n q hp2 hp3 w lam hlam E v u) =
      thermalTest p j (thermalSourceLp n q hp2 hp3 w lam hlam E 0 u) + C v := by
  let D := fun v => thermalEnergyTerm n q hp2 hp3 w lam hlam v E u
  let J := L2AsTorus.toL2 (N := n+1) (q := q)
  let d := (J.restrictScalars ℝ).comp (externalAt (n+1) q hp2 hp3 u)
  have hd (v) : D v = D 0 - d v := by
    have h := hamiltonianH2_sub (n+1) q hp2 hp3 v 0 w lam hlam u
    rw [sub_zero] at h
    exact thermalEnergy_diff J _ _ (kineticH2 (n+1) q u) _
      ((E : ℂ) • H2AsTorus.toL2 (N := n+1) (q := q) u) h
  simp_rw [thermalTest_source]
  exact thermalMoment_affine (thermalModeMultiplier n q j.2)
    (H2AsTorus.toL2 (N := n+1) (q := q) u) D d hd j.1 _ _

theorem thermalSource_trace [Fact (1 ≤ p)] (E : ℝ) :
    let S := ThermalHS (L2AsTorus (n+1) q) (H2AsTorus (n+1) q)
    ∃ T : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3) →
        S →L[ℝ] S →L[ℝ] Lp ℝ p lebesgueTorus3, AnalyticOnNhd ℝ T Set.univ ∧
        (∀ v f, fderiv ℝ T v f = T (v+f) - T v) ∧ ∀ v (B : S) {ι : Type} (b : HilbertBasis ι ℂ (L2AsTorus (n+1) q)),
          HasSum (fun i => thermalSourceLp n q hp2 hp3 w lam hlam E v (B.toContinuousLinearMap (b i)))
            (T v B B) := by
  intro S
  refine thermalTrace_lift (X := L2AsTorus (n+1) q) (thermalTest p)
    (thermalTest_sep ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2) (ne_top_of_lt hp3))
    (thermalSourceLp n q hp2 hp3 w lam hlam E) ?_ (thermalTest_affine n q hp2 hp3 w lam hlam E)
  intro v j
  simp_rw [thermalTest_source]
  exact thermalMoment_form (thermalModeMultiplier n q j.2)
    (H2AsTorus.toL2 (N := n+1) (q := q)) (thermalEnergyTerm n q hp2 hp3 w lam hlam v E)
    (thermalGradient n q) j.1 _

private theorem thermalSource_scale [Fact (1 ≤ p)] (t : ℝ)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
    (r : ℝ) (u : H2AsTorus (n+1) q) :
    thermalSourceLp n q hp2 hp3 w lam hlam t v ((r : ℂ) • u) =
      r^2 • thermalSourceLp n q hp2 hp3 w lam hlam t v u := by
  apply thermalTest_sep ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2) (ne_top_of_lt hp3)
  intro j
  have ht : ThermalForm (L2AsTorus (n+1) q) (fun x =>
      thermalTest p j (thermalSourceLp n q hp2 hp3 w lam hlam t v x)) := by
    simp_rw [thermalTest_source]
    exact thermalMoment_form (thermalModeMultiplier n q j.2)
      (H2AsTorus.toL2 (N := n+1) (q := q)) (thermalEnergyTerm n q hp2 hp3 w lam hlam v t)
      (thermalGradient n q) j.1 _
  obtain ⟨L,hL⟩ := ht.1
  dsimp only at hL
  rw [show (r : ℂ) • u = r • u from IsScalarTower.algebraMap_smul ℂ r u,
    map_smul, hL, hL, map_smul L r u, smul_apply, map_smul, smul_smul, sq]

private theorem thermalSource_energy [Fact (1 ≤ p)] (t : ℝ)
    (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
    (u : H2AsTorus (n+1) q) :
    thermalSourceLp n q hp2 hp3 w lam hlam t v u =
      thermalSourceLp n q hp2 hp3 w lam hlam 0 v u +
      t • (thermalSourceLp n q hp2 hp3 w lam hlam 1 v u - thermalSourceLp n q hp2 hp3 w lam hlam 0 v u) := by
  let F (a) := thermalSourceLp n q hp2 hp3 w lam hlam a v u
  have h (a) : ⇑(F a) =ᵐ[lebesgueTorus3] densityIdentityRHS n q hp2 hp3 v w lam hlam a u :=
    (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam a u).coeFn_toLp
  apply Lp.ext
  filter_upwards [h t,h 0,h 1,Lp.coeFn_add (F 0) (t • (F 1-F 0)),
    Lp.coeFn_sub (F 1) (F 0), Lp.coeFn_smul t (F 1-F 0)] with x ht h0 h1 ha hd hs
  change F t x = (F 0 + t • (F 1-F 0)) x
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, hd, Pi.sub_apply,ht,h0,h1]
  unfold densityIdentityRHS
  simp only [smul_eq_mul]
  ring

end SourceTrace

section KernelLift

variable {P H Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem thermalTrace_combine (Q R : P → H →L[ℝ] H →L[ℝ] Y) (B C : P → H)
    (hQ : AnalyticOnNhd ℝ Q Set.univ) (hR : AnalyticOnNhd ℝ R Set.univ)
    (hB : AnalyticOnNhd ℝ B Set.univ) (hC : AnalyticOnNhd ℝ C Set.univ) :
    AnalyticOnNhd ℝ (fun v => Q v (B v) (B v) +
      (1/2 : ℝ) • ((R v (B v + C v) (B v + C v) - R v (B v) (B v) - R v (C v) (C v)) -
        (Q v (B v + C v) (B v + C v) - Q v (B v) (B v) - Q v (C v) (C v)))) Set.univ := by
  intro v hv
  have hd {T : P → H →L[ℝ] H →L[ℝ] Y} (hT : AnalyticOnNhd ℝ T Set.univ)
      {F : P → H} (hF : AnalyticAt ℝ F v) : AnalyticAt ℝ (fun w => T w (F w) (F w)) v :=
    thermalAnalytic_apply (thermalAnalytic_apply (hT v hv) hF) hF
  have hb := hB v hv
  have hc := hC v hv
  exact (hd hQ hb).add (AnalyticAt.const_smul (c := (1/2:ℝ))
    ((((hd hR (hb.add hc)).sub (hd hR hb)).sub (hd hR hc)).sub
      (((hd hQ (hb.add hc)).sub (hd hQ hb)).sub (hd hQ hc))))

private theorem thermalTrace_scalar (a e : ℝ) (x y : Y) :
    a^2 • x + (1/2 : ℝ) •
        (((a+e*a)^2 • y - a^2 • y - (e*a)^2 • y) -
        ((a+e*a)^2 • x - a^2 • x - (e*a)^2 • x)) =
      a^2 • (x + e • (y-x)) := by
  module

private theorem thermalProjection (I : Y →L[ℝ] ℝ) (e : Y) (he : I e = 1) :
    ∃ T : Y →L[ℝ] I.ker, ∀ x : I.ker, T x.val = x := by
  let L := ContinuousLinearMap.id ℝ Y - I.smulRight e
  have hL (x : Y) : L x ∈ I.ker := by
    change I (x - I x • e) = 0
    rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self]
  refine ⟨L.codRestrict I.ker hL,fun x => Subtype.ext ?_⟩
  change x.val - I x.val • e = x.val
  rw [show I x.val = 0 from x.property,zero_smul,sub_zero]

private theorem thermalSource_summation {ι : Type} {f : ι → Y} {I : Y →L[ℝ] ℝ}
    (T : Y →L[ℝ] I.ker) (hT : ∀ x : I.ker, T x.val = x)
    (g : ι → I.ker) (w : ι → ℝ) (Z : ℝ) {y : Y} (h : HasSum f y)
    (hf : ∀ i, f i = w i • (g i).val) :
    (∑' i, (w i / Z) • g i) = Z⁻¹ • T y := by
  apply HasSum.tsum_eq
  apply ((h.mapL T).const_smul Z⁻¹).congr_fun
  intro i
  rw [hf,map_smul,hT,smul_smul,div_eq_inv_mul]

private theorem thermalAnalytic_of_columns
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (I : Y →L[ℝ] ℝ) (e : Y) (he : I e = 1) (Z : P → ℝ) (hZ : AnalyticOnNhd ℝ Z Set.univ)
    (hz : ∀ v, 0 < Z v) (B C : P → H) (hB : AnalyticOnNhd ℝ B Set.univ)
    (hC : AnalyticOnNhd ℝ C Set.univ) (q : ℝ → P → V → Y)
    (hs : ∀ t v (a : ℝ) u, q t v ((a : ℂ) • u) = a^2 • q t v u)
    (hq : ∀ t v u, q t v u = q 0 v u + t • (q 1 v u - q 0 v u))
    (D : P → I.ker) (β : ℝ)
    (ι : P → Type) (A : ∀ v, H → ι v → V) (u : ∀ v, ι v → V)
    (E : ∀ v, ι v → ℝ) (g : ∀ v, ι v → I.ker)
    (h : ∀ t : ℝ, ∃ Q : P → H →L[ℝ] H →L[ℝ] Y, AnalyticOnNhd ℝ Q Set.univ ∧
      ∀ v W, HasSum (fun j => q t v (A v W j)) (Q v W W))
    (hadd : ∀ v i, A v (B v + C v) i = A v (B v) i + A v (C v) i)
    (hbe : ∀ v i, A v (B v) i = (Real.exp (-(β/2)*E v i) : ℂ) • u v i)
    (hce : ∀ v i, A v (C v) i = ((E v i * Real.exp (-(β/2)*E v i) : ℝ) : ℂ) • u v i)
    (hg : ∀ v i, (g v i).val = q (E v i) v (u v i))
    (hd : ∀ v, D v = ∑' i, (Real.exp (-β*E v i) / Z v) • g v i) :
    AnalyticOnNhd ℝ D Set.univ := by
  obtain ⟨Q,hQ,hq0⟩ := h 0
  obtain ⟨R,hR,hq1⟩ := h 1
  obtain ⟨T,hT⟩ := thermalProjection I e he
  have han := thermalTrace_combine Q R B C hQ hR hB hC
  intro v hv
  apply (((hZ v hv).inv (hz v).ne').smul ((T.analyticAt _).comp (han v hv))).congr
  apply Eventually.of_forall
  intro w
  rw [hd w]
  symm
  have hsum := (hq0 w (B w)).add
    (((((hq1 w (B w+C w)).sub (hq1 w (B w))).sub (hq1 w (C w))).sub
      (((hq0 w (B w+C w)).sub (hq0 w (B w))).sub (hq0 w (C w)))).const_smul (1/2:ℝ))
  refine thermalSource_summation T hT (g w) (fun i => Real.exp (-β*E w i)) (Z w) hsum ?_
  intro i
  have hw : Real.exp (-β*E w i) = Real.exp (-(β/2)*E w i)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [hadd, hbe, hce, ← add_smul, ← Complex.ofReal_add, hs]
  rw [hg,hq (E w i),hw]
  exact thermalTrace_scalar _ _ _ _


end KernelLift

section ThermalTangent

private theorem thermalDiagonal_inner {X ι : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (b : HilbertBasis ι ℂ X) (D : X →L[ℂ] X) (d : ι → ℝ)
    (hd : ∀ a, D (b a) = (d a : ℂ) • b a) (x : X) (i : ι) :
    ⟪b i,D x⟫_ℂ = (d i : ℂ) * ⟪b i,x⟫_ℂ := by
  have h : (innerSL ℂ (b i)).comp D = (d i : ℂ) • innerSL ℂ (b i) := by
    apply b.ext_continuousLinearMap
    intro j
    rw [ContinuousLinearMap.comp_apply,hd,innerSL_apply_apply,inner_smul_right,smul_apply,
      innerSL_apply_apply]
    by_cases hij : i = j
    · subst j; rfl
    rw [b.orthonormal.2 hij,mul_zero,smul_zero]
  exact DFunLike.congr_fun h x

private theorem thermalEigen_parseval {X ι : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (b : HilbertBasis ι ℂ X) (x y : X) (e : ι → ℝ)
    (hy : ∀ i, ⟪b i,y⟫_ℂ = (e i : ℂ) * ⟪b i,x⟫_ℂ) :
    HasSum (fun i => e i * ‖⟪b i,x⟫_ℂ‖^2) (⟪x,y⟫_ℂ).re := by
  apply ((b.hasSum_inner_mul_inner x y).mapL Complex.reCLM).congr_fun
  intro i
  change _ = (⟪x,b i⟫_ℂ * ⟪b i,y⟫_ℂ).re
  rw [hy,← inner_conj_symm (b i) x, mul_left_comm, Complex.norm_conj,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem thermalSelf_parseval {X ι : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (b : HilbertBasis ι ℂ X) (x : X) :
    HasSum (fun i => ‖⟪b i,x⟫_ℂ‖^2) (‖x‖^2) := by
  simpa only [one_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,Complex.ofReal_re] using
    thermalEigen_parseval b x x (fun _ => 1) (fun _ => by simp)

private theorem thermalTangent_bound {X ι : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (b : HilbertBasis ι ℂ X) (D : X →L[ℂ] X) (e : ι → ℝ)
    (β E : ℝ) (hd : ∀ i, D (b i) = (Real.exp (-(β/2)*e i) : ℂ) • b i)
    (x y : X) (hx : ‖x‖ = 1) (hy : ∀ i, ⟪b i,y⟫_ℂ = (e i : ℂ) * ⟪b i,x⟫_ℂ) :
    Real.exp (-β * E) * (1 - β * ((⟪x,y⟫_ℂ).re - E)) ≤ ‖D x‖^2 := by
  have h := thermalSelf_parseval b x
  rw [hx,one_pow] at h
  have h' := thermalEigen_parseval b x y e hy
  have hs := (h.sub ((h'.sub (h.mul_left E)).mul_left β)).mul_left (Real.exp (-β*E))
  rw [mul_one] at hs
  refine hasSum_le (fun i => ?_) hs (thermalSelf_parseval b (D x))
  rw [thermalDiagonal_inner b D _ hd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, sq (Real.exp _), ← Real.exp_add]
  have he := Real.add_one_le_exp (-β * e i + β * E)
  have ha := mul_le_mul_of_nonneg_left he (Real.exp_pos (-β*E)).le
  rw [← Real.exp_add] at ha
  convert mul_le_mul_of_nonneg_right ha (sq_nonneg ‖⟪b i,x⟫_ℂ‖) using 1 <;> ring_nf

private theorem thermalLog_tangent {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Z : P → ℝ) (v : P) (hZ : DifferentiableAt ℝ Z v) (hz : 0 < Z v)
    (β : ℝ) (L : P →L[ℝ] ℝ)
    (h : ∀ w, Z v * (1 - β * L (w-v)) ≤ Z w) (f : P) :
    fderiv ℝ (fun w => Real.log (Z w)) v f = -β * L f := by
  have hm : IsLocalMin (fun w => Z w + (β * Z v) * L w) v := by
    apply Eventually.of_forall
    intro w
    have hh := h w
    rw [map_sub] at hh
    dsimp
    linarith only [hh]
  have he := hm.hasFDerivAt_eq_zero
    (hZ.hasFDerivAt.add (L.hasFDerivAt.const_smul (β * Z v)))
  have hf := DFunLike.congr_fun he f
  change fderiv ℝ Z v f + β * Z v * L f = 0 at hf
  rw [(hZ.hasFDerivAt.log hz.ne').fderiv,smul_apply,smul_eq_mul,eq_neg_of_add_eq_zero_left hf]
  field_simp

end ThermalTangent

section ThermalExternalPairing

open MeasureTheory

variable (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)

theorem thermalPotential_pairing
    (f : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))
    (u : H2AsTorus (n+1) q) :
    let x := H2AsTorus.toL2As (N := n+1) (q := q) u
    (⟪x, thermalPotential (n+1) q hp2 hp3 f u⟫_ℂ).re =
      ∫ z, f.val z * periodicDensity (n := n) (q := q) x z ∂lebesgueTorus3 := by
  intro x
  let z := Complex.ofRealCLM.compLp (toL2Lp f.val hp2)
  have hz : ⇑z =ᵐ[lebesgueTorus3] fun y => (f.val y : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (toL2Lp f.val hp2),
      ((Lp.memLp f.val).mono_exponent hp2).coeFn_toLp] with y hy he
    exact hy.trans (congrArg Complex.ofReal he)
  have hi := (potential_normsq_integrable (m := n+1) (q := q) u.val z f.val hz).1
  let U := H2AsTorus.toL2 (N := n+1) (q := q) u
  let V := (thermalPotential (n+1) q hp2 hp3 f u).val
  let D (j : Fin (n+1)) (X : Torus3N (n+1)) := f.val (X j) * ‖U X‖^2
  let μ := lebesgueTorus3N (n+1)
  have hd (j : Fin (n+1)) : (∫ X, D j X ∂μ) = ∫ X, D 0 X ∂μ := by
    have h := integral_permuted_potential (m := n+1) (q := q) x (Equiv.swap 0 j)
      (fun X => f.val (X 0))
    simp only [Function.comp_apply, Equiv.swap_apply_left] at h
    exact h
  rw [densityIntegral_with (n := n) (q := q) x f.val (hi 0)]
  change Complex.reCLM ⟪U,V⟫_ℂ = _
  rw [L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner U V)]
  calc
    _ = ∫ X, ∑ j, D j X ∂μ := by
      apply integral_congr_ae
      filter_upwards [thermalPotential_ae (n+1) q hp2 hp3 f u] with X hX
      change (⟪U X,V X⟫_ℂ).re = _
      rw [hX,inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, Finset.sum_mul]
      rfl
    _ = _ := by
      have hD (j) : Integrable (D j) μ := hi j
      rw [integral_finsetSum _ (fun j _ => hD j)]
      simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl

private def thermalLpPairing [Fact (1 ≤ p)] :
    Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3) →L[ℝ] Lp ℝ p lebesgueTorus3 →L[ℝ] ℝ :=
  let U := Lp.ofExponentLEL (ν := lebesgueTorus3) ℝ ℝ hp2
  let A := (ContinuousLinearMap.mul ℝ ℝ).lpPairing lebesgueTorus3 2 2
  ((A.comp (U.comp (Lp0Submodule p (ne_top_of_lt hp3)).subtypeL)).flip.comp U).flip

private theorem thermalLpPairing_apply [Fact (1 ≤ p)]
    (f : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)) (g : Lp ℝ p lebesgueTorus3) :
    thermalLpPairing hp2 hp3 f g = ∫ x, f.val x * g x ∂lebesgueTorus3 := by
  simp only [thermalLpPairing, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply', Lp.coeFn_ofExponentLEL]
  rfl

end ThermalExternalPairing

section ThermalExpectations

open MeasureTheory

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

private theorem thermalExpectation :
    let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
    ∃ L : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3) →L[ℝ] ℝ,
      (∀ f, L f = ∫ x, f.val x * Γ.density x ∂lebesgueTorus3) ∧
      ∀ f, HasSum (fun a => Real.exp (-β*Γ.spec.eigval a) *
        (⟪Γ.spec.basis a,thermalPotential (n+1) q hp2 hp3 f (Γ.spec.eigvec a)⟫_ℂ).re)
        (Γ.partition * L f) := by
  intro Γ
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let ψ := Γ.spec.eigvec
  let r (a) := periodicDensity (n := n) (q := q)
    (H2AsTorus.toL2As (N := n+1) (q := q) (ψ a))
  let ρ (a) := (densityLp_of_H2 (n := n) (q := q) p (ψ a)).toLp (r a)
  let R (a) := Γ.weight a • ρ a
  have hw (a) : 0 ≤ Γ.weight a := by
    rw [Γ.weight_eq]
    exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  have hR : Summable (fun a => ‖R a‖) :=
    density_norm_summable (n := n) (q := q) (one_le_two.trans hp2)
      Γ.weight ψ hw (canonicalGibbs_H2_summable Γ)
  let F := thermalLpPairing hp2 hp3
  refine ⟨F.flip (∑' a, R a), ?_, ?_⟩
  · intro f
    rw [ContinuousLinearMap.flip_apply,thermalLpPairing_apply]
    apply integral_congr_ae
    have hr (a) : ⇑(R a) =ᵐ[lebesgueTorus3] fun x => Γ.weight a * r a x := by
      filter_upwards [Lp.coeFn_smul (Γ.weight a) (ρ a),
        (densityLp_of_H2 (n := n) (q := q) p (ψ a)).coeFn_toLp] with x hx hy
      exact hx.trans (congrArg (Γ.weight a * ·) hy)
    filter_upwards [Lp.coeFn_tsum (by simpa only [ofReal_norm] using hR.tsum_ofReal_ne_top),
      ae_all_iff.mpr hr] with x hx hy
    exact congrArg (f.val x * ·) (hx.trans (tsum_congr hy))
  · intro f
    refine ((hR.of_norm.hasSum.mapL (F f)).mul_left Γ.partition).congr_fun ?_
    intro a
    have hρ : F f (ρ a) =
        (⟪Γ.spec.basis a,thermalPotential (n+1) q hp2 hp3 f (ψ a)⟫_ℂ).re := by
      rw [Γ.spec.basis_eq,thermalPotential_pairing,thermalLpPairing_apply]
      apply integral_congr_ae
      filter_upwards [(densityLp_of_H2 (n := n) (q := q) p (ψ a)).coeFn_toLp] with x hx
      exact congrArg (f.val x * ·) hx
    change _ = Γ.partition * F f (Γ.weight a • ρ a)
    rw [map_smul, smul_eq_mul, hρ, Γ.weight_eq, ← mul_assoc, mul_div_cancel₀ _ Γ.partition_pos.ne']

end ThermalExpectations

section LogPartition

private theorem thermalEnergy_coeff {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (H : X →ₗ.[ℂ] X) (hH : H.IsFormalAdjoint H)
    (b : HilbertBasis ι ℂ X) (e : ι → ℝ)
    (h : ∀ i, ∃ hi : b i ∈ H.domain, H ⟨_,hi⟩ = (e i : ℂ) • b i) (x : H.domain) (i : ι) :
    ⟪b i,H x⟫_ℂ = (e i : ℂ) * ⟪b i,(x : X)⟫_ℂ := by
  obtain ⟨hi,he⟩ := h i
  rw [← hH ⟨_,hi⟩ x,he,inner_smul_left,Complex.conj_ofReal]

private theorem thermalEnergy_expect {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x y z : X) (E : ℝ) (hx : ‖x‖ = 1) (hy : y - (E : ℂ) • x = z) :
    (⟪x,y⟫_ℂ).re - E = (⟪x,z⟫_ℂ).re := by
  rw [← hy,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
  simp

private theorem thermalPartition_lower {ι : Type} {Z Z' β D : ℝ} {E U F : ι → ℝ}
    (hZ : HasSum (fun i => Real.exp (-β * E i)) Z)
    (hU : HasSum (fun i => Real.exp (-β * E i) * U i) (Z * D))
    (hF : HasSum F Z') (hb : ∀ i, Real.exp (-β * E i) * (1 - β * U i) ≤ F i) :
    Z * (1 - β * D) ≤ Z' := by
  rw [show Z * (1 - β * D) = Z - β * (Z * D) by ring]
  refine hasSum_le (fun i => ?_) (hZ.sub (hU.mul_left β)) hF
  exact le_trans (by apply le_of_eq; ring) (hb i)

open MeasureTheory
attribute [local instance] thermalHSReal thermalHSTower

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (β : ℝ) (hβ : 0 < β) (v f : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

set_option maxHeartbeats 5200000 in
theorem fderiv_log_canonicalGibbsPartition :
    fderiv ℝ (fun v => Real.log (canonicalGibbsPartition n q hq hp2 hp3 w lam hlam β hβ v)) v f =
      -β * ∫ x, f.val x * canonicalGibbsDensity n q hq hp2 hp3 w lam hlam β hβ v x ∂lebesgueTorus3 := by
  let Z := canonicalGibbsPartition n q hq hp2 hp3 w lam hlam β hβ
  let s := periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam
  let J := H2AsTorus.toL2As (N := n+1) (q := q)
  have ha := canonicalGibbsPartition_analytic n q hq hp2 hp3 w lam hlam β hβ
  obtain ⟨L,hL,hU⟩ := thermalExpectation n q hq hp2 hp3 w lam hlam β hβ v
  refine (thermalLog_tangent Z v (ha v (Set.mem_univ _)).differentiableAt
    (canonicalGibbsPartition_pos n q hq hp2 hp3 w lam hlam β hβ v) β L ?_ f).trans
    (congrArg (-β * ·) (hL f))
  intro z
  let B := thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ z
  let D := J.comp B.toContinuousLinearMap
  have hB : HasSum (fun a => ‖D (s.basis a)‖^2) (Z z) := by
    have hmem := TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule J B.mem_finiteSubmodule
    have hb := (D.hilbertSchmidtEnergy_ne_top_iff_summable s.basis).mp
      ((TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff D s.basis).mp hmem)
    rw [show Z z = D.hilbertSchmidtNorm^2 from
      canonicalGibbsPartition_eq_HS n q hq hp2 hp3 w lam hlam β hβ z, thermalHSColumns_sum s.basis J B]
    exact hb.hasSum
  refine thermalPartition_lower (Z := Z v) (D := L (z-v))
    (E := s.eigval) (U := fun i => (⟪s.basis i,
      thermalPotential (n+1) q hp2 hp3 (z-v) (s.eigvec i)⟫_ℂ).re) (β := β)
    (summable_exp_neg_mul_eigval (n+1) q hp2 hp3 v w lam hlam hβ).hasSum (hU (z-v)) hB ?_
  intro i
  let r := periodicSpectralDecomp (n+1) q hp2 hp3 z w lam hlam
  let H := periodicHamiltonian (n+1) q hp2 hp3 z w lam hlam
  let u := s.eigvec i
  have hu : J u ∈ H.domain := by
    rw [periodicHamiltonian_domain_eq_H2As hp2 hp3 z w lam hlam (n+1) q]
    exact ⟨u,rfl⟩
  let x : H.domain := ⟨J u,hu⟩
  have hx : ‖J u‖ = 1 := s.orthonormal.norm_eq_one i
  have he : H x - (s.eigval i : ℂ) • J u = thermalPotential (n+1) q hp2 hp3 (z-v) u := by
    rw [← (s.eigen_eq i).choose_spec]
    exact thermalHamiltonian_difference (n+1) q hp2 hp3 w lam hlam v z u
  have hd (a) : D (r.basis a) = (Real.exp (-(β/2) * r.eigval a) : ℂ) • r.basis a := by
    have h := thermalHalfSemigroupHS_eigen n q hp2 hp3 w lam hlam β hβ z a
    change J (B.toContinuousLinearMap (r.basis a)) = _
    rw [h,map_smul,r.basis_eq]
  rw [s.basis_eq, ← thermalEnergy_expect (J u) (H x) _ _ hx he]
  exact thermalTangent_bound r.basis D r.eigval β (s.eigval i) hd (J u) (H x) hx
    (thermalEnergy_coeff H (periodicHamiltonian_isSelfAdjoint hp2 hp3 z w lam hlam (n+1) q).isFormalAdjoint
      r.basis r.eigval r.hasEigenvector x)

end LogPartition

section TraceDifferential

variable {P H Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The two energy levels 0 and 1 recover the source term and its linear
coefficient in the energy. The second argument is the Hamiltonian column. -/
def thermalBilinearSource (Q R : H →L[ℝ] H →L[ℝ] Y) (B C A D : H) : Y :=
  Q B A + (1/2:ℝ) • ((R B D + R C A) - (Q B D + Q C A))

private theorem thermalBilinearSource_self (Q R : H →L[ℝ] H →L[ℝ] Y) (B C : H) :
    thermalBilinearSource Q R B C B C =
      Q B B + (1/2:ℝ) • ((R (B+C) (B+C) - R B B - R C C) -
        (Q (B+C) (B+C) - Q B B - Q C C)) := by
  simp only [thermalBilinearSource, map_add, add_apply]
  congr 2
  abel

private theorem thermalSource_diff (Q R : P → H →L[ℝ] H →L[ℝ] Y)
    (B C : P → H) (Z : P → ℝ) (S : P → Y) (v f : P)
    (hQ : DifferentiableAt ℝ Q v) (hR : DifferentiableAt ℝ R v)
    (hB : DifferentiableAt ℝ B v) (hC : DifferentiableAt ℝ C v)
    (hZ : DifferentiableAt ℝ Z v) (hS : DifferentiableAt ℝ S v) (hz : Z v ≠ 0)
    (dq : fderiv ℝ Q v f = Q (v+f) - Q v)
    (dr : fderiv ℝ R v f = R (v+f) - R v)
    (hs : ∀ w, Z w • S w = thermalBilinearSource (Q w) (R w) (B w) (C w) (B w) (C w)) :
    let A := fderiv ℝ B v f
    let D := fderiv ℝ C v f
    let F := fun w => thermalBilinearSource (Q w) (R w) (B v) (C v) (B v) (C v);
    -(fderiv ℝ S v f) =
      (Z v)⁻¹ • (F v - F (v+f)) +
      fderiv ℝ (fun w => Real.log (Z w)) v f • S v -
      (Z v)⁻¹ • (thermalBilinearSource (Q v) (R v) A D (B v) (C v) +
        thermalBilinearSource (Q v) (R v) (B v) (C v) A D) := by
  intro A D F
  have ht {L : P → H →L[ℝ] H →L[ℝ] Y} {a b : P → H}
      (hl : DifferentiableAt ℝ L v) (ha : DifferentiableAt ℝ a v) (hb : DifferentiableAt ℝ b v) :=
    (hl.hasFDerivAt.clm_apply ha.hasFDerivAt).clm_apply hb.hasFDerivAt
  have hh := (ht hQ hB hB).add ((((ht hR hB hC).add (ht hR hC hB)).sub
    ((ht hQ hB hC).add (ht hQ hC hB))).const_smul (1/2:ℝ))
  have h := DFunLike.congr_fun ((hZ.hasFDerivAt.fun_smul hS.hasFDerivAt).unique
    (hh.congr_of_eventuallyEq (Eventually.of_forall hs))) f
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, dq, dr] at h
  rw [(hZ.hasFDerivAt.log hz).fderiv, smul_apply, smul_eq_mul, ← smul_smul,
    ← smul_add, ← smul_sub]
  apply (eq_inv_smul_iff₀ hz).mpr
  rw [smul_neg, eq_sub_of_add_eq h]
  dsimp only [thermalBilinearSource,A,D,F]
  module

private theorem thermalTraceSeries {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Q R : H →L[ℝ] H →L[ℝ] Y) (B C : H) (A : H → ι → V)
    (β Z : ℝ) (u : ι → V) (E : ι → ℝ) (q : ℝ → V → Y)
    (hQ : ∀ W, HasSum (fun i => q 0 (A W i)) (Q W W))
    (hR : ∀ W, HasSum (fun i => q 1 (A W i)) (R W W))
    (hs : ∀ t (a : ℝ) x, q t ((a : ℂ) • x) = a^2 • q t x)
    (hq : ∀ t x, q t x = q 0 x + t • (q 1 x - q 0 x))
    (hadd : ∀ i, A (B+C) i = A B i + A C i)
    (hbe : ∀ i, A B i = (Real.exp (-(β/2)*E i) : ℂ) • u i)
    (hce : ∀ i, A C i = ((E i * Real.exp (-(β/2)*E i) : ℝ) : ℂ) • u i) :
    HasSum (fun i => (Real.exp (-β*E i)/Z) • q (E i) (u i))
      (Z⁻¹ • thermalBilinearSource Q R B C B C) := by
  rw [thermalBilinearSource_self]
  have h := (hQ B).add (((((hR (B+C)).sub (hR B)).sub (hR C)).sub
    (((hQ (B+C)).sub (hQ B)).sub (hQ C))).const_smul (1/2:ℝ))
  apply (h.const_smul Z⁻¹).congr_fun
  intro i
  have hw : Real.exp (-β*E i) = Real.exp (-(β/2)*E i)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [hadd, hbe, hce, ← add_smul, ← Complex.ofReal_add, hs]
  rw [hq (E i),hw,div_eq_inv_mul, ← smul_smul,thermalTrace_scalar]

private theorem thermalSource_ae_sum {ι : Type} [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : ι → MeasureTheory.Lp ℝ p lebesgueTorus3) (f : ι → Torus3 → ℝ)
    (y : MeasureTheory.Lp ℝ p lebesgueTorus3)
    (hs : Summable fun i => ‖A i‖) (he : ∀ i, ⇑(A i) =ᵐ[lebesgueTorus3] f i)
    (h : HasSum A y) : ∀ᵐ x ∂lebesgueTorus3, HasSum (fun i => f i x) (y x) := by
  rw [← h.tsum_eq]
  filter_upwards [MeasureTheory.Lp.hasSum_coeFn_tsum
    (by simpa only [ofReal_norm] using hs.tsum_ofReal_ne_top), MeasureTheory.ae_all_iff.mpr he] with x hx hy
  exact hx.congr_fun (fun i => (hy i).symm)

end TraceDifferential

section DensityDifferential

open MeasureTheory
attribute [local instance] thermalHSReal thermalHSTower

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v z f : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3))

/-- The bilinear lift of (1.1) at fixed scalar energy, with the trace
characterized in every Hilbert basis by `thermalSource_trace`. -/
def thermalSourceKernel [Fact (1 ≤ p)] (t : ℝ) :=
  (thermalSource_trace n q hp2 hp3 w lam hlam t).choose

private theorem thermalKernel_sum [Fact (1 ≤ p)] :
    let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
    let Q := thermalSourceKernel n q hp2 hp3 w lam hlam
    let B := thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ v
    let C := thermalHalfHamiltonianHS n q hp2 hp3 w lam hlam β hβ v
    HasSum (fun i => Γ.weight i • thermalSourceLp n q hp2 hp3 w lam hlam
      (Γ.spec.eigval i) z (Γ.spec.eigvec i))
      (Γ.partition⁻¹ • thermalBilinearSource (Q 0 z) (Q 1 z) B C B C) := by
  intro Γ Q B C
  let H := ThermalHS (L2AsTorus (n+1) q) (H2AsTorus (n+1) q)
  let A (W : H) := fun i => W.toContinuousLinearMap (Γ.spec.basis i)
  refine (thermalTraceSeries (Q 0 z) (Q 1 z) B C A β Γ.partition
    Γ.spec.eigvec Γ.spec.eigval (fun t => thermalSourceLp n q hp2 hp3 w lam hlam t z)
    (fun W => (thermalSource_trace n q hp2 hp3 w lam hlam 0).choose_spec.2.2 z W Γ.spec.basis)
    (fun W => (thermalSource_trace n q hp2 hp3 w lam hlam 1).choose_spec.2.2 z W Γ.spec.basis)
    (fun t => thermalSource_scale n q hp2 hp3 w lam hlam t z)
    (fun t => thermalSource_energy n q hp2 hp3 w lam hlam t z)
    (fun _ => rfl)
    (thermalHalfSemigroupHS_eigen n q hp2 hp3 w lam hlam β hβ v)
    (thermalHalfHamiltonianHS_eigen n q hp2 hp3 w lam hlam β hβ v)).congr_fun ?_
  exact fun i => congrArg (fun r : ℝ => r • thermalSourceLp n q hp2 hp3 w lam hlam
    (Γ.spec.eigval i) z (Γ.spec.eigvec i)) (Γ.weight_eq i)

private theorem thermalKernel_summable [Fact (1 ≤ p)] :
    let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
    Summable fun i => ‖Γ.weight i • thermalSourceLp n q hp2 hp3 w lam hlam
      (Γ.spec.eigval i) z (Γ.spec.eigvec i)‖ := by
  intro Γ
  obtain ⟨A,B,h⟩ := densitySource_norm_bound (n := n) (q := q) hp2 hp3 z w lam hlam
  apply (((canonicalGibbs_H2_summable Γ).mul_left A).add
    (Γ.energy_H2_summable.mul_left B)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  have hw : 0 ≤ Γ.weight i := by rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  rw [norm_smul, Real.norm_of_nonneg hw,thermalSourceLp,Lp.norm_toLp]
  exact (mul_le_mul_of_nonneg_left (h (Γ.spec.eigval i) (Γ.spec.eigvec i)) hw).trans_eq (by ring)

private theorem thermalKernel_source [Fact (1 ≤ p)] :
    let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
    let Q := thermalSourceKernel n q hp2 hp3 w lam hlam
    let B := thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ v
    let C := thermalHalfHamiltonianHS n q hp2 hp3 w lam hlam β hβ v
    Γ.partition • Γ.densitySource.val = thermalBilinearSource (Q 0 v) (Q 1 v) B C B C := by
  intro Γ Q B C
  let g := fun i => Γ.weight i • eigenstateDensitySource (n := n) (q := q) hp2 hp3 v w lam hlam
    (Γ.spec.eigval i) (Γ.spec.eigvec i) (Γ.spec.eigen_eq i)
  have hs : Summable g := (show Summable (fun i => ‖g i‖) from
    thermalKernel_summable n q hq hp2 hp3 w lam hlam β hβ v v).of_norm
  apply (eq_inv_smul_iff₀ Γ.partition_pos.ne').mp
  exact ((Lp0Submodule p (ne_top_of_lt hp3)).subtypeL.map_tsum hs).trans
    (thermalKernel_sum n q hq hp2 hp3 w lam hlam β hβ v v).tsum_eq

private theorem thermalKernel_pointwise [Fact (1 ≤ p)] :
    let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
    let Q := thermalSourceKernel n q hp2 hp3 w lam hlam
    let B := thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ v
    let C := thermalHalfHamiltonianHS n q hp2 hp3 w lam hlam β hβ v
    ∀ᵐ x ∂lebesgueTorus3, HasSum (fun i => Γ.weight i * densityIdentityRHS n q hp2 hp3 z w lam hlam
      (Γ.spec.eigval i) (Γ.spec.eigvec i) x)
      ((Γ.partition⁻¹ • thermalBilinearSource (Q 0 z) (Q 1 z) B C B C) x) := by
  intro Γ Q B C
  refine thermalSource_ae_sum _ (fun i x => Γ.weight i * densityIdentityRHS n q hp2 hp3 z w lam hlam
    (Γ.spec.eigval i) (Γ.spec.eigvec i) x) _ (thermalKernel_summable n q hq hp2 hp3 w lam hlam β hβ v z)
    ?_ (thermalKernel_sum n q hq hp2 hp3 w lam hlam β hβ v z)
  intro i
  let a := densityIdentityRHS_memLp n q hp2 hp3 z w lam hlam (Γ.spec.eigval i) (Γ.spec.eigvec i)
  filter_upwards [Lp.coeFn_smul (Γ.weight i) (a.toLp _),a.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (Γ.weight i * ·) hy)

private theorem thermalDensity_pointwise :
    let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
    ∀ᵐ x ∂lebesgueTorus3, HasSum (fun i => Γ.weight i * periodicDensity (n := n) (q := q)
      (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec i)) x) (Γ.density x) := by
  intro Γ
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let r := fun i => densityLp_of_H2 (n := n) (q := q) p (Γ.spec.eigvec i)
  have hw (i) : 0 ≤ Γ.weight i := by rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  have hs := density_norm_summable (n := n) (q := q) (one_le_two.trans hp2)
      Γ.weight Γ.spec.eigvec hw (canonicalGibbs_H2_summable Γ)
  have he (i) : ⇑(Γ.weight i • (r i).toLp _) =ᵐ[lebesgueTorus3] fun x =>
      Γ.weight i * periodicDensity (n := n) (q := q)
        (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec i)) x := by
    filter_upwards [Lp.coeFn_smul (Γ.weight i) ((r i).toLp _),(r i).coeFn_toLp] with x hx hy
    exact hx.trans (congrArg (Γ.weight i * ·) hy)
  filter_upwards [thermalSource_ae_sum _ _ _ hs he hs.of_norm.hasSum] with x hx
  exact hx.summable.hasSum

private theorem thermalExternal_diff {ι : Type} (h : ℝ) (P ρ w a b : ι → ℝ)
    (A B D : ℝ) (ha : HasSum (fun i => w i * a i) A) (hb : HasSum (fun i => w i * b i) B)
    (hd : HasSum (fun i => w i * ρ i) D)
    (he : ∀ i, a i - b i = 2 * h * ρ i + 2 * P i) :
    A - B = 2 * h * D + ∑' i, 2 * w i * P i := by
  have hp : HasSum (fun i => 2 * w i * P i) (A - B - 2 * h * D) := by
    apply ((ha.sub hb).sub (hd.mul_left (2*h))).congr_fun
    intro i
    rw [← mul_sub,he]
    ring
  rw [hp.tsum_eq, add_sub_cancel]

private theorem thermalExternal_identity (t : ℝ) (u : H2AsTorus (n+1) q) :
    ∀ᵐ x ∂lebesgueTorus3, densityIdentityRHS n q hp2 hp3 v w lam hlam t u x -
      densityIdentityRHS n q hp2 hp3 (v+f) w lam hlam t u x =
      2 * f.val x * periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) u) x +
      2 * ∫ y, f.val y * periodicPairDensity (N := n+1) (q := q)
        (H2AsTorus.toL2As (N := n+1) (q := q) u) (x,y) ∂lebesgueTorus3 := by
  filter_upwards [densityIdentityRHSVariation_eq n q hp2 hp3 v w lam hlam t f 0 u 0] with x hx
  unfold densityIdentityRHSVariation at hx
  simp only [zero_sub, add_zero] at hx
  linear_combination hx

def thermalPairVariation (x : Torus3) : ℝ :=
  let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
  ∑' i, 2 * Γ.weight i * ∫ y, f.val y * periodicPairDensity (N := n+1) (q := q)
    (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec i)) (x,y) ∂lebesgueTorus3

private theorem thermalKernel_external [Fact (1 ≤ p)] :
    let Γ := canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v
    let Q := thermalSourceKernel n q hp2 hp3 w lam hlam
    let B := thermalHalfSemigroupHS n q hp2 hp3 w lam hlam β hβ v
    let C := thermalHalfHamiltonianHS n q hp2 hp3 w lam hlam β hβ v
    let F := fun z => thermalBilinearSource (Q 0 z) (Q 1 z) B C B C
    ∀ᵐ x ∂lebesgueTorus3, (Γ.partition⁻¹ • (F v - F (v+f))) x =
      2 * f.val x * Γ.density x + thermalPairVariation n q hq hp2 hp3 w lam hlam β hβ v f x := by
  intro Γ Q B C F
  have hh := ae_all_iff.mpr (fun i =>
    thermalExternal_identity n q hp2 hp3 w lam hlam v f (Γ.spec.eigval i) (Γ.spec.eigvec i))
  rw [smul_sub]
  filter_upwards [thermalKernel_pointwise n q hq hp2 hp3 w lam hlam β hβ v v,
    thermalKernel_pointwise n q hq hp2 hp3 w lam hlam β hβ v (v+f),
    thermalDensity_pointwise n q hq hp2 hp3 w lam hlam β hβ v,
    Lp.coeFn_sub (Γ.partition⁻¹ • F v) (Γ.partition⁻¹ • F (v+f)),hh] with x ha hb hd hsub he
  rw [hsub,Pi.sub_apply]
  exact thermalExternal_diff (f.val x) (fun i => ∫ y, f.val y * periodicPairDensity
      (N := n+1) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec i)) (x,y) ∂lebesgueTorus3)
    (fun i => periodicDensity (n := n) (q := q)
      (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec i)) x)
    Γ.weight (fun i => densityIdentityRHS n q hp2 hp3 v w lam hlam (Γ.spec.eigval i) (Γ.spec.eigvec i) x)
    (fun i => densityIdentityRHS n q hp2 hp3 (v+f) w lam hlam (Γ.spec.eigval i) (Γ.spec.eigvec i) x)
    _ _ _ ha hb hd he

end DensityDifferential

section Density

open MeasureTheory

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)

theorem centeredGibbsDensityMap_analytic_iff_source :
    AnalyticOnNhd ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) Set.univ ↔
      AnalyticOnNhd ℝ (fun v => (canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v).densitySource)
        Set.univ := by
  let L := negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3)
  constructor
  · intro h v hv
    have he := (L.analyticAt _).comp (h v hv)
    exact he.congr (Filter.Eventually.of_forall fun x =>
      centeredGibbsDensityMap_negHalfLaplacian n q hq hp2 hp3 w lam hlam β hβ x)
  · intro h v hv
    exact (L.symm.analyticAt _).comp (h v hv)

theorem canonicalGibbsDensityMap_analytic_of_centered
    (h : AnalyticOnNhd ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) Set.univ) :
    AnalyticOnNhd ℝ (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) Set.univ := by
  let P := PeriodicW2p0Submodule p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3)
  intro v hv
  exact ((P.subtypeL.analyticAt _).comp (h v hv)).add analyticAt_const

attribute [local instance] thermalHSReal thermalHSTower

set_option maxHeartbeats 4600000 in
theorem centeredGibbsDensityMap_analytic :
    AnalyticOnNhd ℝ (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) Set.univ := by
  apply (centeredGibbsDensityMap_analytic_iff_source n q hq hp2 hp3 w lam hlam β hβ).mpr
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let I := integralTorus3CLM p (ne_top_of_lt hp3)
  let e := Lp.const p lebesgueTorus3 (torusVol⁻¹)
  have he : I e = 1 := by
    rw [integralTorus3CLM_apply, integral_congr_ae (Lp.coeFn_const p lebesgueTorus3 torusVol⁻¹)]
    simp only [Function.const_apply,integral_const,smul_eq_mul]
    rw [show lebesgueTorus3.real Set.univ = torusVol from lebesgueTorus3CZ_real_univ,
      mul_inv_cancel₀ torusVol_pos.ne']
  let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ
  let S := ThermalHS (L2AsTorus (n+1) q) (H2AsTorus (n+1) q)
  let g := fun v a => eigenstateDensitySource (n := n) (q := q) hp2.le hp3 v w lam hlam
    ((Γ v).spec.eigval a) ((Γ v).spec.eigvec a) ((Γ v).spec.eigen_eq a)
  refine thermalAnalytic_of_columns (V := H2AsTorus (n+1) q) (H := S) I e he
    (canonicalGibbsPartition n q hq hp2.le hp3 w lam hlam β hβ)
    (canonicalGibbsPartition_analytic n q hq hp2.le hp3 w lam hlam β hβ)
    (canonicalGibbsPartition_pos n q hq hp2.le hp3 w lam hlam β hβ)
    (thermalHalfSemigroupHS n q hp2.le hp3 w lam hlam β hβ)
    (thermalHalfHamiltonianHS n q hp2.le hp3 w lam hlam β hβ)
    (thermalHalfSemigroupHS_analytic n q hp2.le hp3 w lam hlam β hβ)
    (thermalHalfHamiltonianHS_analytic n q hp2.le hp3 w lam hlam β hβ)
    (thermalSourceLp n q hp2.le hp3 w lam hlam)
    (thermalSource_scale n q hp2.le hp3 w lam hlam)
    (thermalSource_energy n q hp2.le hp3 w lam hlam)
    (fun v => (Γ v).densitySource) β (fun v => (Γ v).spec.index)
    (fun v (W : S) i => W.toContinuousLinearMap ((Γ v).spec.basis i))
    (fun v => (Γ v).spec.eigvec) (fun v => (Γ v).spec.eigval) g ?_
    (fun _ _ => rfl)
    (fun v => thermalHalfSemigroupHS_eigen n q hp2.le hp3 w lam hlam β hβ v)
    (fun v => thermalHalfHamiltonianHS_eigen n q hp2.le hp3 w lam hlam β hβ v)
    (fun _ _ => rfl) ?_
  · intro t
    obtain ⟨Q,hQ,_,hs⟩ := thermalSource_trace n q hp2.le hp3 w lam hlam t
    exact ⟨Q,hQ,fun v W => hs v W (Γ v).spec.basis⟩
  · intro v
    unfold CanonicalGibbsState.densitySource
    exact tsum_congr (fun i => congrArg (fun r : ℝ => r • g v i) ((Γ v).weight_eq i))

theorem canonicalGibbsDensityMap_analytic :
    AnalyticOnNhd ℝ (canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ) Set.univ :=
  canonicalGibbsDensityMap_analytic_of_centered n q hq hp2 hp3 w lam hlam β hβ
    (centeredGibbsDensityMap_analytic n q hq hp2 hp3 w lam hlam β hβ)

set_option maxHeartbeats 6000000 in
/-- The real linearization of (1.1) at the Gibbs state. The first summand is
multiplication by twice the density. The remaining summands are the pair
variation, partition normalization, and the two differentiated columns. -/
theorem fderiv_negHalfLaplacian_centeredGibbsDensityMap
    (v f : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) :
    letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
    let L := negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3)
    let D := centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ
    let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v
    let Z := canonicalGibbsPartition n q hq hp2.le hp3 w lam hlam β hβ
    let B := thermalHalfSemigroupHS n q hp2.le hp3 w lam hlam β hβ
    let C := thermalHalfHamiltonianHS n q hp2.le hp3 w lam hlam β hβ
    let Q := thermalSourceKernel n q hp2.le hp3 w lam hlam
    let T := thermalBilinearSource (Q 0 v) (Q 1 v)
    let A := fderiv ℝ B v f
    let G := fderiv ℝ C v f
    ∀ᵐ x ∂lebesgueTorus3, (L (-(fderiv ℝ D v f))).val x =
      (2 * f.val x * Γ.density x + thermalPairVariation n q hq hp2.le hp3 w lam hlam β hβ v f x) +
      fderiv ℝ (fun z => Real.log (Z z)) v f * Γ.densitySource.val x -
      (Z v)⁻¹ * (T A G (B v) (C v) + T (B v) (C v) A G) x := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  intro L D Γ Z B C Q T A G
  let S := fun z => (canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ z).densitySource.val
  let J := (Lp0Submodule p (ne_top_of_lt hp3)).subtypeL.comp L.toContinuousLinearMap
  have hd := (centeredGibbsDensityMap_analytic n q hq hp2 hp3 w lam hlam β hβ v
    (Set.mem_univ v)).differentiableAt.hasFDerivAt
  have hS : HasFDerivAt S (J.comp (fderiv ℝ D v)) v := by
    refine (J.hasFDerivAt.comp v hd).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact congrArg Subtype.val (centeredGibbsDensityMap_negHalfLaplacian n q hq hp2 hp3 w lam hlam β hβ z).symm
  have hQ (t : ℝ) := (thermalSource_trace n q hp2.le hp3 w lam hlam t).choose_spec
  have h := thermalSource_diff (Q 0) (Q 1) B C Z S v f
    ((hQ 0).1 v (Set.mem_univ v)).differentiableAt
    ((hQ 1).1 v (Set.mem_univ v)).differentiableAt
    (thermalHalfSemigroupHS_analytic n q hp2.le hp3 w lam hlam β hβ v (Set.mem_univ v)).differentiableAt
    (thermalHalfHamiltonianHS_analytic n q hp2.le hp3 w lam hlam β hβ v (Set.mem_univ v)).differentiableAt
    (canonicalGibbsPartition_analytic n q hq hp2.le hp3 w lam hlam β hβ v (Set.mem_univ v)).differentiableAt
    hS.differentiableAt Γ.partition_pos.ne' ((hQ 0).2.1 v f) ((hQ 1).2.1 v f)
    (fun z => thermalKernel_source n q hq hp2.le hp3 w lam hlam β hβ z)
  let F := fun z => thermalBilinearSource (Q 0 z) (Q 1 z) (B v) (C v) (B v) (C v)
  let U := (Z v)⁻¹ • (F v - F (v+f))
  let c := fderiv ℝ (fun z => Real.log (Z z)) v f
  let R := T A G (B v) (C v) + T (B v) (C v) A G
  have he : (L (-(fderiv ℝ D v f))).val = U + c • Γ.densitySource.val - (Z v)⁻¹ • R := by
    rw [map_neg]
    rw [hS.fderiv] at h
    exact h
  filter_upwards [thermalKernel_external n q hq hp2.le hp3 w lam hlam β hβ v f,
    Lp.coeFn_sub (U+c • Γ.densitySource.val) ((Z v)⁻¹ • R),
    Lp.coeFn_add U (c • Γ.densitySource.val), Lp.coeFn_smul c Γ.densitySource.val,
    Lp.coeFn_smul (Z v)⁻¹ R] with x hu hsub hadd hc hr
  change U x = _ at hu
  rw [he,hsub,Pi.sub_apply,hadd,Pi.add_apply,hc,hr,Pi.smul_apply,Pi.smul_apply,hu]
  rfl

end Density

end FormalChemPDE.Periodic
