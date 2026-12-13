module

public import FormalChemPDE.UCP.EuclideanSobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace FormalChemPDE.UCP

variable {d : ℕ} {ε δ R τ r : ℝ} {x : Euclid d} {u w : Euclid d → ℂ}

def carlemanProfile (ε r : ℝ) := -Real.log r + ε⁻¹ * r ^ ε

def carlemanWeight (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  carlemanProfile ε ‖x‖

theorem carlemanWeight_strictAntiOn (hε : 0 < ε) (hR : R ^ ε ≤ 1 / 2) :
    StrictAntiOn (carlemanProfile ε) (Ioc 0 R) := by
  have hd (r : ℝ) (hr : 0 < r) :
      HasDerivAt (carlemanProfile ε) ((r ^ ε - 1) / r) r := by
    have h := ((Real.hasDerivAt_log hr.ne').neg).add
      (((hasDerivAt_id' r).rpow_const (p := ε) (.inl hr.ne')).const_mul ε⁻¹)
    convert h using 1
    · rfl
    rw [Real.rpow_sub_one hr.ne']
    field_simp
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun r hr =>
    (hd r hr.1).continuousAt.continuousWithinAt) ?_
  intro r hr
  obtain ⟨h,hr'⟩ := interior_subset hr
  rw [(hd r h).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr
    ((Real.rpow_le_rpow h.le hr' hε.le).trans_lt (by linarith))) h

def carlemanEuler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Euclid d → E) (x : Euclid d) := fderiv ℝ f x (-x)

private def e (i : Fin d) : Euclid d := EuclideanSpace.single i 1

private structure J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : Euclid d) (f : Euclid d → E) (a : E) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  eq : fderiv ℝ f x v = a

namespace J
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Euclid d → E} {a b : E} {v : Euclid d} {p q : Euclid d → ℝ} {c l : ℝ}

private theorem diff (h : J x v f a) : DifferentiableAt ℝ f x :=
  h.smooth.differentiableAt (by simp)

private theorem const (x v : Euclid d) (a : E) : J x v (fun _ => a) 0 :=
  ⟨contDiffAt_const, by simp⟩

private theorem add (h : J x v f a) (k : J x v g b) :
    J x v (fun y => f y + g y) (a+b) :=
  ⟨h.smooth.add k.smooth, by simp [fderiv_fun_add h.diff k.diff, h.eq, k.eq]⟩

private theorem sub (h : J x v f a) (k : J x v g b) :
    J x v (fun y => f y - g y) (a-b) :=
  ⟨h.smooth.sub k.smooth, by simp [fderiv_fun_sub h.diff k.diff, h.eq, k.eq]⟩

private theorem mul (h : J x v p c) (k : J x v q l) :
    J x v (fun y => p y * q y) (p x * l + q x * c) :=
  ⟨h.smooth.mul k.smooth, by simp [fderiv_fun_mul h.diff k.diff, h.eq, k.eq]⟩

private theorem smul (h : J x v p c) (k : J x v f a) :
    J x v (fun y => p y • f y) (p x • a + c • f x) :=
  ⟨h.smooth.smul k.smooth, by simp [fderiv_fun_smul h.diff k.diff, h.eq, k.eq]⟩

private theorem inn {f g : Euclid d → ℂ} {a b : ℂ} (h : J x v f a) (k : J x v g b) :
    J x v (fun y => ⟪f y,g y⟫_ℝ) (⟪f x,b⟫_ℝ + ⟪a,g x⟫_ℝ) :=
  ⟨h.smooth.inner ℝ k.smooth, by
    rw [(h.diff.hasFDerivAt.inner ℝ k.diff.hasFDerivAt).fderiv]
    simp [fderivInnerCLM_apply, h.eq, k.eq]⟩

private theorem sqn {f : Euclid d → ℂ} {a : ℂ} (h : J x v f a) :
    J x v (fun y => ‖f y‖ ^ 2) (2 * ⟪f x,a⟫_ℝ) := by
  simpa only [real_inner_self_eq_norm_sq, real_inner_comm a, two_mul] using h.inn h

private theorem sum {F : Fin d → Euclid d → E} {A : Fin d → E}
    (h : ∀ i, J x v (F i) (A i)) : J x v (fun y => ∑ i, F i y) (∑ i, A i) := by
  refine ⟨ContDiffAt.sum fun i _ => (h i).smooth, ?_⟩
  rw [fderiv_fun_sum (fun i _ => (h i).diff), sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

private theorem coord (x v : Euclid d) (i : Fin d) :
    J x v (fun y => y i) (v i) := by
  let L : Euclid d →L[ℝ] ℝ := EuclideanSpace.proj i
  change J x v L (L v)
  exact ⟨L.contDiff.contDiffAt, by rw [L.hasFDerivAt.fderiv]⟩

private theorem changeVal (h : J x v f a) (he : a = b) : J x v f b := he ▸ h

end J

private def Rad (x : Euclid d) (p : Euclid d → ℝ) (a : ℝ) :=
  ∀ v : Euclid d, J x v p (a * (-⟪x,v⟫_ℝ / ‖x‖ ^ 2))

private theorem Rad.euler {p : Euclid d → ℝ} {a : ℝ} (h : Rad x p a) (hx : x ≠ 0) :
    carlemanEuler p x = a := by
  simpa [carlemanEuler, inner_neg_right, real_inner_self_eq_norm_sq, hx] using (h (-x)).eq

private theorem jNorm (hx : x ≠ 0) (v : Euclid d) :
    J x v (fun y => ‖y‖) (⟪x,v⟫_ℝ / ‖x‖) := by
  have hn := norm_ne_zero_iff.mpr hx
  have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasFDerivAt x
    (show HasFDerivAt (fun y => ‖y‖ ^ 2) (2 • innerSL ℝ x) x by
      rw [← fderiv_norm_sq_apply]
      exact (differentiableAt_id.norm_sq ℝ).hasFDerivAt)
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at h
  refine ⟨contDiffAt_id.norm ℝ hx, ?_⟩
  rw [h.fderiv]
  simp
  ring

private theorem radPow (hx : x ≠ 0) (a : ℝ) :
    Rad x (fun y => ‖y‖ ^ a) (-a * ‖x‖ ^ a) := by
  intro v
  have h := jNorm hx v
  have hn := norm_ne_zero_iff.mpr hx
  refine ⟨h.smooth.rpow contDiffAt_const hn, ?_⟩
  have he := ((Real.hasDerivAt_rpow_const (.inl hn) (p := a)).comp_hasFDerivAt x
    h.diff.hasFDerivAt).fderiv
  simp only [Function.comp_def] at he
  rw [he]
  simp only [smul_apply, smul_eq_mul, h.eq, Real.rpow_sub_one hn]
  field_simp

private theorem radWeight (hε : 0 < ε) (hx : x ≠ 0) :
    Rad x (carlemanWeight ε) (1 - ‖x‖ ^ ε) := by
  intro v
  have h := jNorm hx v
  have hn := norm_ne_zero_iff.mpr hx
  have hl : J x v (fun y => -Real.log ‖y‖) (-⟪x,v⟫_ℝ / ‖x‖ ^ 2) := by
    refine ⟨(h.smooth.log hn).neg, ?_⟩
    have he := ((Real.hasDerivAt_log hn).comp_hasFDerivAt x h.diff.hasFDerivAt).fderiv
    simp only [Function.comp_def] at he
    rw [fderiv_fun_neg, he]
    simp only [neg_apply, smul_apply, smul_eq_mul, h.eq]
    ring
  exact (hl.add ((J.const x v ε⁻¹).mul (radPow hx ε v))).changeVal (by
    field_simp
    ring)

theorem carlemanWeight_contDiffAt (ε : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (carlemanWeight ε) x :=
  let h := (jNorm hx x).smooth
  ((h.log (norm_ne_zero_iff.mpr hx)).neg).add
    (contDiffAt_const.mul (h.rpow contDiffAt_const (norm_ne_zero_iff.mpr hx)))

theorem carlemanWeight_contDiffOn (d : ℕ) (ε : ℝ) :
    ContDiffOn ℝ ∞ (carlemanWeight ε) ({0}ᶜ : Set (Euclid d)) :=
  fun _ hx => (carlemanWeight_contDiffAt ε hx).contDiffWithinAt

theorem carlemanWeight_euler (hε : 0 < ε) (hx : x ≠ 0) :
    carlemanEuler (carlemanWeight ε) x = 1 - ‖x‖ ^ ε := (radWeight hε hx).euler hx

private theorem radFirst (hx : x ≠ 0) (ε : ℝ) :
    Rad x (fun y => 1 - ‖y‖ ^ ε) (ε * ‖x‖ ^ ε) :=
  fun v => ((J.const x v 1).sub (radPow hx ε v)).changeVal (by ring)

private theorem radMultiple (hx : x ≠ 0) (a ε : ℝ) :
    Rad x (fun y => a * ‖y‖ ^ ε) (-ε * (a * ‖x‖ ^ ε)) :=
  fun v => ((J.const x v a).mul (radPow hx ε v)).changeVal (by ring)

theorem carlemanWeight_euler₂ (ε : ℝ) (hx : x ≠ 0) :
    carlemanEuler (fun y => 1 - ‖y‖ ^ ε) x = ε * ‖x‖ ^ ε := (radFirst hx ε).euler hx

theorem carlemanWeight_euler₃ (ε : ℝ) (hx : x ≠ 0) :
    carlemanEuler (fun y => ε * ‖y‖ ^ ε) x = -(ε ^ 2) * ‖x‖ ^ ε := by
  rw [(radMultiple hx ε ε).euler hx]
  ring

theorem carlemanWeight_euler₄ (ε : ℝ) (hx : x ≠ 0) :
    carlemanEuler (fun y => -(ε ^ 2) * ‖y‖ ^ ε) x = ε ^ 2 * (ε * ‖x‖ ^ ε) := by
  rw [(radMultiple hx (-(ε^2)) ε).euler hx]
  ring

theorem carlemanWeight_derivatives (hε : 0 < ε) (hx : x ≠ 0) :
    let φ := (carlemanWeight ε : Euclid d → ℝ)
    let D := (carlemanEuler : (Euclid d → ℝ) → Euclid d → ℝ)
    D φ x = 1 - ‖x‖ ^ ε ∧ D (D φ) x = ε * ‖x‖ ^ ε ∧
      D (D (D φ)) x = -(ε ^ 2) * ‖x‖ ^ ε ∧ D (D (D (D φ))) x = ε ^ 2 * D (D φ) x := by
  intro φ D
  have step {p q : Euclid d → ℝ} (h : ∀ y, y ≠ 0 → p y = q y) (y : Euclid d) (hy : y ≠ 0) :
      D p y = D q y := by
    have he : p =ᶠ[𝓝 y] q := (isOpen_ne.eventually_mem hy).mono h
    exact congrArg (fun L : Euclid d →L[ℝ] ℝ => L (-y)) he.fderiv_eq
  have h₁ (y : Euclid d) (hy : y ≠ 0) : D φ y = 1 - ‖y‖ ^ ε :=
    carlemanWeight_euler hε hy
  have h₂ (y : Euclid d) (hy : y ≠ 0) : D (D φ) y = ε * ‖y‖ ^ ε :=
    (step h₁ y hy).trans (carlemanWeight_euler₂ ε hy)
  have h₃ (y : Euclid d) (hy : y ≠ 0) : D (D (D φ)) y = -(ε ^ 2) * ‖y‖ ^ ε :=
    (step h₂ y hy).trans (carlemanWeight_euler₃ ε hy)
  exact ⟨h₁ x hx, h₂ x hx, h₃ x hx, by
    rw [step h₃ x hx, h₂ x hx]
    exact carlemanWeight_euler₄ ε hx⟩

def carlemanC (d : ℕ) : ℝ := ((d : ℝ) - 2) / 2
def carlemanA (ε τ r : ℝ) := τ * (1 - r ^ ε)
def carlemanB (ε τ r : ℝ) := τ * ε * r ^ ε
def carlemanQ (d : ℕ) (ε τ r : ℝ) : ℝ :=
  carlemanB ε τ r * (2 * carlemanA ε τ r ^ 2 + 2 * carlemanC d ^ 2 -
    2 * ε ^ 2 - carlemanB ε τ r)

theorem carlemanQ_lower (hd : 3 ≤ d) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ht : 1 ≤ τ) (hr : 0 < r) (h : r ^ ε ≤ 1/2) :
    ε / 4 * τ ^ 3 * r ^ ε ≤ carlemanQ d ε τ r := by
  have ht0 : 0 < τ := by linarith
  have hc : ε ≤ carlemanC d := by
    unfold carlemanC
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ha : τ / 2 ≤ carlemanA ε τ r := by
    unfold carlemanA
    nlinarith
  have hb : carlemanB ε τ r ≤ τ / 4 := by
    unfold carlemanB
    have hh := mul_le_mul hε' h (Real.rpow_nonneg hr.le ε) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hh ht0.le]
  rw [show ε / 4 * τ ^ 3 * r ^ ε = carlemanB ε τ r * (τ ^ 2 / 4) by
    unfold carlemanB; ring]
  apply mul_le_mul_of_nonneg_left _ (by unfold carlemanB; positivity)
  nlinarith [pow_le_pow_left₀ hε.le hc 2,
    pow_le_pow_left₀ (by positivity : 0 ≤ τ / 2) ha 2]

private theorem radA (hx : x ≠ 0) (ε τ : ℝ) :
    Rad x (fun y => carlemanA ε τ ‖y‖) (carlemanB ε τ ‖x‖) :=
  fun v => ((J.const x v τ).mul (radFirst hx ε v)).changeVal (by unfold carlemanB; ring)

private theorem radB (hx : x ≠ 0) (ε τ : ℝ) :
    Rad x (fun y => carlemanB ε τ ‖y‖) (-ε * carlemanB ε τ ‖x‖) :=
  radMultiple hx (τ * ε) ε

private def k (c ε a b : ℝ) := (-ε * b - a * (a*a - c*c)) / 2
private def dk (c ε a b : ℝ) := (ε^2 * b - b * (3*a^2 - c^2)) / 2

private theorem radK (hx : x ≠ 0) (c ε τ : ℝ) :
    Rad x (fun y => k c ε (carlemanA ε τ ‖y‖) (carlemanB ε τ ‖y‖))
      (dk c ε (carlemanA ε τ ‖x‖) (carlemanB ε τ ‖x‖)) := by
  intro v
  have ha := radA hx ε τ v
  have hb := radB hx ε τ v
  have h := (((J.const x v (-ε)).mul hb).sub
    (ha.mul ((ha.mul ha).sub (J.const x v (c*c))))).mul (J.const x v (2:ℝ)⁻¹)
  unfold k
  simp only [div_eq_mul_inv]
  exact h.changeVal (by unfold dk; ring)

def eulerSum (x : Euclid d) (y : Fin d → ℂ) := ∑ i, (-x i) • y i

theorem eulerSum_eq (u : Euclid d → ℂ) (x : Euclid d) :
    eulerSum x (fun i => coordDeriv i u x) = carlemanEuler u x := by
  have he : ∑ i, (-x i) • e i = -x := by
    ext j
    simp [e, Pi.single_apply]
  unfold eulerSum coordDeriv carlemanEuler
  simp only [← map_smul, ← map_sum]
  exact congrArg (fderiv ℝ u x) he

private theorem jEuler (hw : ContDiff ℝ ∞ w) (i : Fin d) (x : Euclid d) :
    J x (e i) (carlemanEuler w)
      (carlemanEuler (coordDeriv i w) x - coordDeriv i w x) := by
  have hj (j : Fin d) : J x (e i) (coordDeriv j w) (coordDeriv i (coordDeriv j w) x) :=
    ⟨(coordDeriv_contDiff hw j).contDiffAt, rfl⟩
  have hh := J.sum (fun j => ((J.const x (e i) (0:ℝ)).sub (J.coord x (e i) j)).smul (hj j))
  simp only [zero_sub, Finset.sum_add_distrib] at hh
  rw [show carlemanEuler w = fun y => eulerSum y (fun j => coordDeriv j w y) from
    funext fun y => (eulerSum_eq w y).symm, ← eulerSum_eq]
  refine hh.changeVal ?_
  simp only [coordDeriv_comm hw i, eulerSum, e, PiLp.single_apply]
  simp [ite_smul, sub_eq_add_neg]

def carlemanDensity (d : ℕ) (r : ℝ) := r ^ (-(d : ℝ))

private def mix (ε τ : ℝ) (w : Euclid d → ℂ) (x : Euclid d) :=
  carlemanA ε τ ‖x‖ • carlemanEuler w x + carlemanB ε τ ‖x‖ • w x

def gradSq (w : Euclid d → ℂ) (x : Euclid d) := ∑ i, ‖coordDeriv i w x‖ ^ 2
private def gradPair (w : Euclid d → ℂ) (x : Euclid d) :=
  ∑ i, ⟪coordDeriv i w x, carlemanEuler (coordDeriv i w) x⟫_ℝ

/- The two fluxes cancel the terms containing the mixed second derivatives.
The first integrates the Laplacian against a Dw + b w. The radial flux
accounts for the Euler derivatives of the gradient energy and of |w|². -/
private def flux (ε τ : ℝ) (w : Euclid d → ℂ) (i : Fin d) (x : Euclid d) :=
  carlemanDensity d ‖x‖ * ‖x‖ ^ 2 * ⟪coordDeriv i w x, mix ε τ w x⟫_ℝ

private theorem radR2 (hx : x ≠ 0) : Rad x (fun y => ‖y‖ ^ 2) (-2 * ‖x‖ ^ 2) := by
  simpa using radPow hx 2

private theorem radRho (hx : x ≠ 0) : Rad x (fun y => carlemanDensity d ‖y‖) (d * carlemanDensity d ‖x‖) := by
  simpa [carlemanDensity] using radPow hx (-(d:ℝ))

private theorem jFlux (hw : ContDiff ℝ ∞ w) (hx : x ≠ 0) (ε τ : ℝ) (i : Fin d) :
    let a := carlemanA ε τ ‖x‖
    let b := carlemanB ε τ ‖x‖
    let y := coordDeriv i w x
    J x (e i) (flux ε τ w i) (carlemanDensity d ‖x‖ * (
      ‖x‖ ^ 2 * ⟪coordDeriv i (coordDeriv i w) x, mix ε τ w x⟫_ℝ +
      (d - 2 : ℝ) * (-x i) * ⟪y,mix ε τ w x⟫_ℝ +
      ‖x‖ ^ 2 * a * ⟪y,carlemanEuler (coordDeriv i w) x⟫_ℝ +
      ‖x‖ ^ 2 * (b - a) * ‖y‖ ^ 2 +
      b * (-x i) * ⟪y,carlemanEuler w x⟫_ℝ +
      (-ε * b) * (-x i) * ⟪y,w x⟫_ℝ)) := by
  have h : J x (e i) w (coordDeriv i w x) := ⟨hw.contDiffAt, rfl⟩
  have hi : J x (e i) (coordDeriv i w) (coordDeriv i (coordDeriv i w) x) :=
    ⟨(coordDeriv_contDiff hw i).contDiffAt, rfl⟩
  have hm := ((radA hx ε τ (e i)).smul (jEuler hw i x)).add ((radB hx ε τ (e i)).smul h)
  refine (((radRho hx (e i)).mul (radR2 hx (e i))).mul (hi.inn hm)).changeVal ?_
  have hn := norm_ne_zero_iff.mpr hx
  have he : ⟪x,e i⟫_ℝ = x i := by simp [e, EuclideanSpace.inner_single_right]
  simp only [he, mix, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

private theorem sumEulerInner (w : Euclid d → ℂ) (x : Euclid d) (v : ℂ) :
    (∑ i, -x i * ⟪coordDeriv i w x,v⟫_ℝ) = ⟪carlemanEuler w x,v⟫_ℝ := by
  rw [← eulerSum_eq, eulerSum, sum_inner]
  simp only [real_inner_smul_left]

private theorem divFlux (hw : ContDiff ℝ ∞ w) (hx : x ≠ 0) (ε τ : ℝ) :
    let a := carlemanA ε τ ‖x‖
    let b := carlemanB ε τ ‖x‖
    (∑ i, fderiv ℝ (flux ε τ w i) x (e i)) = carlemanDensity d ‖x‖ * (
      ‖x‖ ^ 2 * ⟪classicalLaplacian w x,mix ε τ w x⟫_ℝ +
      (d - 2 : ℝ) * ⟪carlemanEuler w x,mix ε τ w x⟫_ℝ +
      ‖x‖ ^ 2 * a * gradPair w x + ‖x‖ ^ 2 * (b - a) * gradSq w x +
      b * ‖carlemanEuler w x‖ ^ 2 + (-ε*b) * ⟪carlemanEuler w x,w x⟫_ℝ) := by
  simp_rw [(jFlux hw hx ε τ _).eq]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc, sumEulerInner,
    classicalLaplacian, sum_inner, gradSq, gradPair, real_inner_self_eq_norm_sq]

private def scalarFlux (ε τ : ℝ) (w : Euclid d → ℂ) (x : Euclid d) :=
  ‖x‖ ^ 2 * carlemanA ε τ ‖x‖ * gradSq w x * (1/2 : ℝ) +
    k (carlemanC d) ε (carlemanA ε τ ‖x‖) (carlemanB ε τ ‖x‖) * ‖w x‖ ^ 2

private theorem jScalar (hw : ContDiff ℝ ∞ w) (hx : x ≠ 0) (ε τ : ℝ) :
    let a := carlemanA ε τ ‖x‖
    let b := carlemanB ε τ ‖x‖
    J x (-x) (scalarFlux ε τ w) (
      ‖x‖ ^ 2 * a * gradPair w x + ‖x‖ ^ 2 * (b/2-a) * gradSq w x +
      dk (carlemanC d) ε a b * ‖w x‖ ^ 2 +
      2 * k (carlemanC d) ε a b * ⟪carlemanEuler w x,w x⟫_ℝ) := by
  have h : J x (-x) w (carlemanEuler w x) := ⟨hw.contDiffAt, rfl⟩
  have hi (i : Fin d) : J x (-x) (coordDeriv i w) (carlemanEuler (coordDeriv i w) x) :=
    ⟨(coordDeriv_contDiff hw i).contDiffAt, rfl⟩
  have hg := J.sum (fun i => (hi i).sqn)
  refine (((((radR2 hx (-x)).mul (radA hx ε τ (-x))).mul hg).mul
    (J.const x (-x) (1/2 : ℝ))).add ((radK hx (carlemanC d) ε τ (-x)).mul h.sqn)).changeVal ?_
  simp only [inner_neg_right, real_inner_self_eq_norm_sq, neg_neg,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), gradPair, gradSq,
    ← Finset.mul_sum, real_inner_comm (w x)]
  ring

private def radialFlux (s : Euclid d → ℝ) (i : Fin d) (x : Euclid d) :=
  carlemanDensity d ‖x‖ * x i * s x

private theorem jRadial {s : Euclid d → ℝ} (hs : ContDiffAt ℝ ∞ s x)
    (hx : x ≠ 0) (i : Fin d) :
    J x (e i) (radialFlux s i) (carlemanDensity d ‖x‖ * (x i * fderiv ℝ s x (e i) +
      (1 - (d:ℝ) / ‖x‖ ^ 2 * (x i)^2) * s x)) := by
  have hj : J x (e i) s (fderiv ℝ s x (e i)) := ⟨hs,rfl⟩
  refine (((radRho hx (e i)).mul (J.coord x (e i) i)).mul hj).changeVal ?_
  simp [e, EuclideanSpace.inner_single_right]
  ring

private theorem divRadial {s : Euclid d → ℝ} {z : ℝ} (hs : J x (-x) s z)
    (hx : x ≠ 0) :
    (∑ i, fderiv ℝ (radialFlux s i) x (e i)) = -carlemanDensity d ‖x‖ * z := by
  have he : ∑ i, x i • e i = x := by
    ext j
    simp [e, Pi.single_apply]
  have hf : (∑ i, x i * fderiv ℝ s x (e i)) = -z := by
    rw [← hs.eq, map_neg, neg_neg]
    simpa [map_sum] using congrArg (fderiv ℝ s x) he
  simp_rw [(jRadial hs.smooth hx _).eq]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hf, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  simp [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

/-- The symmetric and skew parts in the dilation-invariant measure.
The last three inputs represent the value, Euler derivative and Laplacian. -/
def carlemanSym (d : ℕ) (ε τ r : ℝ) (z y l : ℂ) :=
  r ^ 2 • l + ((d:ℝ)-2) • y + (carlemanA ε τ r ^ 2 - carlemanC d ^ 2) • z

def carlemanSkew (ε τ r : ℝ) (z y : ℂ) :=
  (-2 * carlemanA ε τ r) • y - carlemanB ε τ r • z

def carlemanP (d : ℕ) (ε τ r : ℝ) (z y l : ℂ) :=
  carlemanSym d ε τ r z y l + carlemanSkew ε τ r z y

def carlemanEnergy (d : ℕ) (ε τ r : ℝ) (z y l : ℂ) (G : ℝ) :=
  ‖carlemanSym d ε τ r z y l + carlemanB ε τ r • z‖ ^ 2 +
    ‖carlemanSkew ε τ r z y‖ ^ 2 +
    4 * carlemanB ε τ r * ‖y‖ ^ 2 + 2 * carlemanB ε τ r * r ^ 2 * G +
    carlemanQ d ε τ r * ‖z‖ ^ 2

private theorem squareCross (s z y : ℂ) (a b : ℝ) :
    ‖s + ((-2*a) • y - b • z)‖ ^ 2 - (‖s + b • z‖ ^ 2 + ‖(-2*a) • y - b • z‖ ^ 2) =
      -4 * ⟪s, a • y + b • z⟫_ℝ - b ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real s, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem rellichPoint (hw : ContDiff ℝ ∞ w) (hx : x ≠ 0) (ε τ : ℝ) :
    let y := carlemanEuler w x
    let l := classicalLaplacian w x
    carlemanDensity d ‖x‖ * (‖carlemanP d ε τ ‖x‖ (w x) y l‖ ^ 2 -
      carlemanEnergy d ε τ ‖x‖ (w x) y l (gradSq w x)) =
      -4 * ((∑ i, fderiv ℝ (flux ε τ w i) x (e i)) +
        ∑ i, fderiv ℝ (radialFlux (scalarFlux ε τ w) i) x (e i)) := by
  dsimp only [carlemanEnergy, carlemanP, carlemanSkew]
  rw [divFlux hw hx, divRadial (jScalar hw hx ε τ) hx]
  rw [← sub_sub, ← sub_sub, ← sub_sub, squareCross]
  unfold carlemanSym mix carlemanQ dk k
  simp only [inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (w x) (carlemanEuler w x)]
  ring

private theorem intDiv (F : Fin d → Euclid d → ℝ) (K : Set (Euclid d))
    (hc : IsCompact K) (hcl : IsClosed K)
    (ho : ∀ i x, x ∉ K → F i x = 0)
    (hs : ∀ i x, x ∈ K → ContDiffAt ℝ ∞ (F i) x) :
    Integrable (fun x => ∑ i, fderiv ℝ (F i) x (e i)) volume ∧
    (∫ x, ∑ i, fderiv ℝ (F i) x (e i)) = 0 := by
  have h (i : Fin d) : ContDiff ℝ ∞ (F i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact hs i x hx
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        ((hcl.isOpen_compl.eventually_mem (show x ∈ Kᶜ from hx)).mono (ho i))
  have hk (i : Fin d) := HasCompactSupport.intro hc (ho i)
  have hi (i : Fin d) : Integrable (fun x => fderiv ℝ (F i) x (e i)) volume :=
    (((h i).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hk i).fderiv_apply ℝ _)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := e i) (f := fun _ => (1:ℝ)) (g := F i)
    (by simp) (by simpa using hi i)
    (by simpa using (h i).continuous.integrable_of_hasCompactSupport (hk i) (μ := volume))
    (fun _ _ => differentiableAt_const _) (fun x _ => (h i).differentiable (by simp) x)

theorem cartesian_rellich_smooth (hd : 3 ≤ d) (ε τ : ℝ) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (ho : 0 ∉ tsupport w) :
    (∫ x, carlemanDensity d ‖x‖ * (‖carlemanP d ε τ ‖x‖ (w x) (carlemanEuler w x)
      (classicalLaplacian w x)‖ ^ 2 - carlemanEnergy d ε τ ‖x‖ (w x)
      (carlemanEuler w x) (classicalLaplacian w x) (gradSq w x))) = 0 := by
  have hn : ∀ x ∈ tsupport w, x ≠ 0 := fun _ hx h => ho (h ▸ hx)
  have hz (i : Fin d) (x : Euclid d) (hx : x ∉ tsupport w) : coordDeriv i w x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_coordDeriv_subset i w h))
  obtain ⟨hf, hf'⟩ := intDiv (flux ε τ w) _ hc (isClosed_tsupport _)
    (fun i x hx => by simp [flux, hz i x hx])
    (fun i x hx => (jFlux hw (hn x hx) ε τ i).smooth)
  obtain ⟨hg, hg'⟩ := intDiv (radialFlux (scalarFlux ε τ w)) _ hc (isClosed_tsupport _)
    (fun i x hx => by simp [radialFlux, scalarFlux, gradSq, fun j => hz j x hx,
      image_eq_zero_of_notMem_tsupport hx])
    (fun i x hx => (jRadial (jScalar hw (hn x hx) ε τ).smooth (hn x hx) i).smooth)
  have : NeZero d := ⟨by omega⟩
  have hnz : ∀ᵐ x : Euclid d ∂volume, x ≠ 0 := by simp [ae_iff]
  calc
    _ = ∫ x, -4 * ((∑ i, fderiv ℝ (flux ε τ w i) x (e i)) +
        ∑ i, fderiv ℝ (radialFlux (scalarFlux ε τ w) i) x (e i)) :=
      integral_congr_ae (hnz.mono fun _ hx =>
        rellichPoint hw hx ε τ)
    _ = 0 := by rw [integral_const_mul, integral_add hf hg, hf', hg']; ring

/- A smooth multiplier agreeing on a neighbourhood of the closed annulus. -/
private theorem extendWeight (hδ : 0 < δ) (hR : 0 < R) (p : Euclid d → ℝ)
    (hp : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ p x) :
    ∃ q : Euclid d → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
      ∀ x, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R → q =ᶠ[𝓝 x] p := by
  let a : ContDiffBump (0 : Euclid d) := ⟨δ/4, δ/2, by positivity, by linarith⟩
  let b : ContDiffBump (0 : Euclid d) := ⟨R+1, R+2, by positivity, by linarith⟩
  refine ⟨fun x => (p x * (1 - a x)) * b x, ?_, b.hasCompactSupport.mul_left, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [a.eventuallyEq_one] with y hy
      simp [hy]
    exact ((hp x hx).mul (contDiffAt_const.sub a.contDiff.contDiffAt)).mul
      b.contDiff.contDiffAt
  · rintro x ⟨hl,hu⟩
    have ha : a.rOut < ‖x‖ := by change δ/2 < _; linarith
    have hb : ‖x‖ < b.rIn := by change _ < R+1; linarith
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds ha),
      continuousAt_id.norm.eventually (gt_mem_nhds hb)] with y hy hz
    have h₁ : a y = 0 := a.zero_of_le_dist (by simpa using (show a.rOut < ‖y‖ from hy).le)
    have h₂ : b y = 1 := b.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall] using (show ‖y‖ < b.rIn from hz).le)
    simp [h₁,h₂]

/- An index of none stands for the limit. Strong records L² convergence on
one common compact annulus, Quad records convergence of the corresponding integrals. -/
private abbrev Seq (d : ℕ) := Option ℕ → Euclid d → ℂ
private structure Strong (δ R : ℝ) (f : Seq d) : Prop where
  mem : ∀ n, MemLp (f n) 2 volume
  supp : ∀ n, ∀ᵐ x ∂volume, f n x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R
  lim : Tendsto (fun n : ℕ => (mem (some n)).toLp _) atTop (𝓝 ((mem none).toLp _))

private structure Quad (F : Option ℕ → Euclid d → ℝ) : Prop where
  int : ∀ n, Integrable (F n) volume
  lim : Tendsto (fun n : ℕ => ∫ x, F (some n) x) atTop (𝓝 (∫ x, F none x))

variable {f g : Option ℕ → Euclid d → ℂ}

private theorem toLp_iff (hm : ∀ n, MemLp (f n) 2 volume) :
    Tendsto (fun n : ℕ => (hm (some n)).toLp _) atTop (𝓝 ((hm none).toLp _)) ↔
    Tendsto (fun n : ℕ => eLpNorm (f (some n) - f none) 2 volume) atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
  apply iff_of_eq
  congr 1
  funext n
  exact eLpNorm_congr_ae ((hm (some n)).coeFn_toLp.sub EventuallyEq.rfl)

private theorem Strong.add (hf : Strong δ R f) (hg : Strong δ R g) :
    Strong δ R (fun n x => f n x + g n x) := by
  refine ⟨fun n => (hf.mem n).add (hg.mem n), ?_, ?_⟩
  · intro n
    filter_upwards [hf.supp n, hg.supp n] with x ha hb
    contrapose
    intro h
    simp [not_ne_iff.mp (mt ha h), not_ne_iff.mp (mt hb h)]
  · simpa only [← MemLp.toLp_add] using! hf.lim.add hg.lim

private theorem Strong.sub (hf : Strong δ R f) (hg : Strong δ R g) :
    Strong δ R (fun n x => f n x - g n x) := by
  refine ⟨fun n => (hf.mem n).sub (hg.mem n), ?_, ?_⟩
  · intro n
    filter_upwards [hf.supp n, hg.supp n] with x ha hb
    contrapose
    intro h
    simp [not_ne_iff.mp (mt ha h), not_ne_iff.mp (mt hb h)]
  · simpa only [← MemLp.toLp_sub] using! hf.lim.sub hg.lim

private theorem Strong.sum {F : Fin d → Seq d} (h : ∀ i, Strong δ R (F i)) :
    Strong δ R (fun n x => ∑ i, F i n x) := by
  suffices ∀ s : Finset (Fin d), Strong δ R (fun n x => ∑ i ∈ s, F i n x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => MemLp.zero, by simp, tendsto_const_nhds⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem Strong.mul (hf : Strong δ R f) (hδ : 0 < δ) (hR : 0 < R)
    (p : Euclid d → ℝ) (hp : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ p x) :
    Strong δ R (fun n x => p x • f n x) := by
  obtain ⟨q,hq,hc,he⟩ := extendWeight hδ hR p hp
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hq.continuous
  have eq (n) : (fun x => p x • f n x) =ᵐ[volume] fun x => q x • f n x := by
    filter_upwards [hf.supp n] with x hx
    by_cases hz : f n x = 0
    · simp [hz]
    rw [(he x (hx hz)).eq_of_nhds]
  have hm (n) : MemLp (fun x => p x • f n x) 2 volume :=
    ((hf.mem n).of_le_mul (hq.continuous.aestronglyMeasurable.smul (hf.mem n).aestronglyMeasurable)
      (c := C) (Eventually.of_forall fun x => by
        change ‖q x • f n x‖ ≤ _
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))).ae_eq (eq n).symm
  refine ⟨hm, fun n => (hf.supp n).mono fun x hx h => hx fun heq => h (by simp [heq]), ?_⟩
  rw [toLp_iff hm]
  have ht := ENNReal.Tendsto.const_mul ((toLp_iff hf.mem).mp hf.lim)
    (a := ENNReal.ofReal C) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) ?_
  intro n
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hm (some n)).sub (hm none)).aestronglyMeasurable
  filter_upwards [eq (some n), eq none] with x hx hy
  simp only [Pi.sub_apply, hx, hy, ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private theorem Strong.inner (hf : Strong δ R f) (hg : Strong δ R g) :
    Quad (fun n x => ⟪f n x,g n x⟫_ℝ) := by
  have he (n) : (fun x => ⟪(hf.mem n).toLp _ x,(hg.mem n).toLp _ x⟫_ℝ) =ᵐ[volume]
      fun x => ⟪f n x,g n x⟫_ℝ := by
    filter_upwards [(hf.mem n).coeFn_toLp,(hg.mem n).coeFn_toLp] with x hx hy
    rw [hx,hy]
  refine ⟨fun n => (L2.integrable_inner (𝕜 := ℝ) ((hf.mem n).toLp _)
    ((hg.mem n).toLp _)).congr (he n), ?_⟩
  have h (n) : ⟪(hf.mem n).toLp _,(hg.mem n).toLp _⟫_ℝ = ∫ x, ⟪f n x,g n x⟫_ℝ :=
    (L2.inner_def _ _).trans (integral_congr_ae (he n))
  simpa only [h] using hf.lim.inner (𝕜 := ℝ) hg.lim

private theorem Strong.sq (hf : Strong δ R f) (hδ : 0 < δ) (hR : 0 < R)
    (p : Euclid d → ℝ) (hp : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ p x) :
    Quad (fun n x => p x * ‖f n x‖ ^ 2) := by
  simpa only [real_inner_smul_left, real_inner_self_eq_norm_sq] using
    (hf.mul hδ hR p hp).inner hf

private theorem Quad.add {F G : Option ℕ → Euclid d → ℝ} (h : Quad F) (k : Quad G) :
    Quad (fun n x => F n x + G n x) := by
  refine ⟨fun n => (h.int n).add (k.int n), ?_⟩
  simp_rw [integral_add (h.int _) (k.int _)]
  exact h.lim.add k.lim

private theorem Quad.sum {F : Fin d → Option ℕ → Euclid d → ℝ} (h : ∀ i, Quad (F i)) :
    Quad (fun n x => ∑ i, F i n x) := by
  refine ⟨fun n => integrable_finsetSum _ fun i _ => (h i).int n, ?_⟩
  simp_rw [integral_finsetSum _ (fun i _ => (h i).int _)]
  exact tendsto_finsetSum _ fun i _ => (h i).lim

private theorem strongEnergy (hδ : 0 < δ) (hR : 0 < R) (ε τ : ℝ)
    {z l : Seq d} {g : Fin d → Seq d}
    (hz : Strong δ R z) (hg : ∀ i, Strong δ R (g i)) (hl : Strong δ R l) :
    let y := fun n x => eulerSum x (fun i => g i n x)
    Quad (fun n x => carlemanDensity d ‖x‖ *
      ‖carlemanP d ε τ ‖x‖ (z n x) (y n x) (l n x)‖ ^ 2) ∧
    Quad (fun n x => carlemanDensity d ‖x‖ *
      carlemanEnergy d ε τ ‖x‖ (z n x) (y n x) (l n x) (∑ i, ‖g i n x‖ ^ 2)) := by
  intro y
  have hy : Strong δ R y := Strong.sum fun i =>
    (hg i).mul hδ hR (fun x => -x i) fun x _ => (J.coord x x i).smooth.neg
  have ha (x : Euclid d) (hx : x ≠ 0) := (radA hx ε τ x).smooth
  have hb (x : Euclid d) (hx : x ≠ 0) := (radB hx ε τ x).smooth
  have hr (x : Euclid d) (hx : x ≠ 0) := (radRho hx x).smooth
  have hs : Strong δ R (fun n x => carlemanSym d ε τ ‖x‖ (z n x) (y n x) (l n x)) :=
    ((hl.mul hδ hR _ fun x hx => (radR2 hx x).smooth).add
      (hy.mul hδ hR _ fun _ _ => contDiffAt_const)).add
        (hz.mul hδ hR _ fun x hx => ((ha x hx).pow 2).sub contDiffAt_const)
  have ht : Strong δ R (fun n x => carlemanSkew ε τ ‖x‖ (z n x) (y n x)) :=
    (hy.mul hδ hR _ fun x hx => contDiffAt_const.mul (ha x hx)).sub (hz.mul hδ hR _ hb)
  refine ⟨(hs.add ht).sq hδ hR _ hr, ?_⟩
  have h1 := (hs.add (hz.mul hδ hR _ hb)).sq hδ hR _ hr
  have h2 := ht.sq hδ hR _ hr
  have h3 := hy.sq hδ hR (fun x => carlemanDensity d ‖x‖ * (4 * carlemanB ε τ ‖x‖))
    fun x hx => (hr x hx).mul (contDiffAt_const.mul (hb x hx))
  have h4 := Quad.sum fun i => (hg i).sq hδ hR
    (fun x => carlemanDensity d ‖x‖ * (2 * carlemanB ε τ ‖x‖ * ‖x‖ ^ 2))
    fun x hx => (hr x hx).mul ((contDiffAt_const.mul (hb x hx)).mul (radR2 hx x).smooth)
  have h5 := hz.sq hδ hR (fun x => carlemanDensity d ‖x‖ * carlemanQ d ε τ ‖x‖)
    fun x hx => (hr x hx).mul ((hb x hx).mul
      ((((contDiffAt_const.mul ((ha x hx).pow 2)).add contDiffAt_const).sub
        contDiffAt_const).sub (hb x hx)))
  simpa only [carlemanEnergy, mul_add, mul_assoc, ← Finset.mul_sum] using
    (((h1.add h2).add h3).add h4).add h5

def weakEuler (w : Euclid d → ℂ) (x : Euclid d) :=
  eulerSum x (fun i => weakGrad d w i x)

def weakGradSq (w : Euclid d → ℂ) (x : Euclid d) :=
  ∑ i, ‖weakGrad d w i x‖ ^ 2

def rellichDensity (ε τ : ℝ) (w : Euclid d → ℂ) (x : Euclid d) :=
  carlemanDensity d ‖x‖ * carlemanEnergy d ε τ ‖x‖ (w x)
    (weakEuler w x) (weakLaplacian d w x) (weakGradSq w x)

def conjugateDensity (ε τ : ℝ) (w : Euclid d → ℂ) (x : Euclid d) :=
  carlemanDensity d ‖x‖ * ‖carlemanP d ε τ ‖x‖ (w x)
    (weakEuler w x) (weakLaplacian d w x)‖ ^ 2

private def seqOf (u : Euclid d → ℂ) (v : ℕ → Euclid d → ℂ) : Seq d
  | none => u
  | some n => v n

private theorem strongOf (hδ : 0 < δ) {v : ℕ → Euclid d → ℂ}
    (hu : MemLp u 2 volume) (hs : ∀ᵐ x ∂volume, u x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R)
    (hv : ∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧
      tsupport (v n) ⊆ {x | δ/2 < ‖x‖ ∧ ‖x‖ < R + δ/4})
    (hl : Tendsto (fun n => eLpNorm (v n - u) 2 volume) atTop (𝓝 0)) :
    Strong (δ/2) (R + δ/4) (seqOf u v) := by
  have hm : ∀ n, MemLp (seqOf u v n) 2 volume
    | none => hu
    | some n => (hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1
  refine ⟨hm, ?_, (toLp_iff hm).mpr hl⟩
  rintro (_ | n)
  · filter_upwards [hs] with x hx h
    obtain ⟨hl',hr'⟩ := hx h
    constructor <;> linarith
  · exact Eventually.of_forall fun x hx =>
      let h := (hv n).2.2 (subset_tsupport (v n) hx)
      ⟨h.1.le, h.2.le⟩

/-- The identity survives the limit before any sign condition on the potential is used. -/
theorem cartesian_rellich_H2 (hd : 3 ≤ d) (ε τ : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (hw : IsAnnulusH2 d δ R w) :
    Integrable (conjugateDensity ε τ w) volume ∧ Integrable (rellichDensity ε τ w) volume ∧
    (∫ x, conjugateDensity ε τ w x) = ∫ x, rellichDensity ε τ w x := by
  obtain ⟨v,hv,hz,hg,_,hl⟩ := exists_smooth_approx_annulusH2 hw hδ
    (show 0 < δ/4 by positivity)
  have hz' := strongOf hδ hw.memLp hw.support hv hz
  have hg' (i : Fin d) := strongOf hδ (hw.grad_memLp i) (hw.grad_support i)
    (v := fun n => coordDeriv i (v n))
    (fun n => ⟨coordDeriv_contDiff (hv n).1 i, coordDeriv_compact (hv n).2.1 i,
      (tsupport_coordDeriv_subset i _).trans (hv n).2.2⟩) (hg i)
  have hl' := strongOf hδ hw.laplacian_memLp hw.laplacian_support
    (v := fun n => classicalLaplacian (v n))
    (fun n => ⟨classicalLaplacian_contDiff (hv n).1, classicalLaplacian_compact (hv n).2.1,
      (tsupport_classicalLaplacian_subset _).trans (hv n).2.2⟩) hl
  obtain ⟨hp,he⟩ := strongEnergy (half_pos hδ) (by linarith) ε τ hz' hg' hl'
  refine ⟨hp.int none, he.int none, tendsto_nhds_unique (hp.lim.congr ?_) he.lim⟩
  intro n
  rw [← sub_eq_zero, ← integral_sub (hp.int (some n)) (he.int (some n))]
  have hn : 0 ∉ tsupport (v n) := by
    intro h
    have h0 := ((hv n).2.2 h).1
    simp at h0
    linarith
  simpa only [seqOf, eulerSum_eq, gradSq, mul_sub] using
    cartesian_rellich_smooth hd ε τ (hv n).1 (hv n).2.1 hn

/- Radial multiplication in H². The logarithmic derivative is a - α. -/
def carlemanFactor (α ε τ : ℝ) (x : Euclid d) :=
  ‖x‖ ^ α * Real.exp (τ * carlemanWeight ε x)

def carlemanTransform (α ε τ : ℝ) (u : Euclid d → ℂ) (x : Euclid d) :=
  carlemanFactor α ε τ x • u x

def carlemanSlope (α ε τ : ℝ) (x : Euclid d) := carlemanA ε τ ‖x‖ - α

private theorem radFactor (hε : 0 < ε) (hx : x ≠ 0) (α τ : ℝ) :
    Rad x (carlemanFactor α ε τ) (carlemanFactor α ε τ x * carlemanSlope α ε τ x) := by
  intro v
  have hj := (J.const x v τ).mul (radWeight hε hx v)
  have he : J x v (fun y => Real.exp (τ * carlemanWeight ε y))
      (Real.exp (τ * carlemanWeight ε x) * (carlemanA ε τ ‖x‖ *
        (-⟪x,v⟫_ℝ / ‖x‖ ^ 2))) := by
    refine ⟨hj.smooth.exp, ?_⟩
    rw [hj.diff.hasFDerivAt.exp.fderiv, smul_apply, smul_eq_mul, hj.eq]
    unfold carlemanA
    ring
  exact ((radPow hx α v).mul he).changeVal (by unfold carlemanFactor carlemanSlope; ring)

private theorem radSlope (hx : x ≠ 0) (α ε τ : ℝ) :
    Rad x (carlemanSlope α ε τ) (carlemanB ε τ ‖x‖) :=
  fun v => ((radA hx ε τ v).sub (J.const x v α)).changeVal (by ring)

private theorem J.complex {v : Euclid d} {p : Euclid d → ℝ} {a : ℝ} (h : J x v p a) :
    J x v (fun y => (p y : ℂ)) (a : ℂ) := by
  refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp x h.smooth, ?_⟩
  change fderiv ℝ (Complex.ofRealCLM ∘ p) x v = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x h.diff.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, h.eq]
  rfl

private theorem partialFactor (hε : 0 < ε) (hx : x ≠ 0) (α τ : ℝ) (i : Fin d)
    {q : Euclid d → ℝ} (he : q =ᶠ[𝓝 x] carlemanFactor α ε τ) :
    coordDeriv i (fun y => (q y : ℂ)) x =
      ↑(carlemanFactor α ε τ x * carlemanSlope α ε τ x * (‖x‖ ^ 2)⁻¹ * (-x i)) := by
  have hj := (radFactor hε hx α τ (e i)).complex
  have hq : (fun y => (q y : ℂ)) =ᶠ[𝓝 x] fun y => (carlemanFactor α ε τ y : ℂ) :=
    he.mono fun _ h => congrArg Complex.ofReal h
  change fderiv ℝ _ _ (e i) = _
  rw [hq.fderiv_eq, hj.eq]
  simp [e, EuclideanSpace.inner_single_right]
  ring

private theorem secondFactor (hε : 0 < ε) (hx : x ≠ 0) (α τ : ℝ) (i : Fin d)
    {q : Euclid d → ℝ} (he : q =ᶠ[𝓝 x] carlemanFactor α ε τ) :
    let p := carlemanFactor α ε τ x
    let a := carlemanSlope α ε τ x
    coordDeriv i (coordDeriv i (fun y => (q y : ℂ))) x =
      Complex.ofReal (p * (‖x‖ ^ 2)⁻¹ * ((a^2 + carlemanB ε τ ‖x‖ + 2*a) *
        (‖x‖ ^ 2)⁻¹ * (x i)^2 - a)) := by
  have hq : coordDeriv i (fun y => (q y : ℂ)) =ᶠ[𝓝 x] fun y =>
      ↑(carlemanFactor α ε τ y * carlemanSlope α ε τ y * (‖y‖ ^ 2)⁻¹ * (-y i)) := by
    filter_upwards [he.eventuallyEq_nhds, isOpen_ne.mem_nhds hx] with y hy hn
    exact partialFactor hε hn α τ i hy
  have hi : Rad x (fun y => (‖y‖ ^ 2)⁻¹) (2 * (‖x‖ ^ 2)⁻¹) := by
    simpa [Real.rpow_neg (norm_nonneg _)] using radPow hx (-2)
  have hj := ((((radFactor hε hx α τ (e i)).mul (radSlope hx α ε τ (e i))).mul
    (hi (e i))).mul ((J.const x (e i) (0:ℝ)).sub (J.coord x (e i) i))).complex
  simp only [zero_sub] at hj
  dsimp only
  change fderiv ℝ _ _ (e i) = _
  rw [hq.fderiv_eq, hj.eq]
  congr 1
  simp [e, EuclideanSpace.inner_single_right]
  ring

private theorem lapFactor (hε : 0 < ε) (hx : x ≠ 0) (α τ : ℝ)
    {q : Euclid d → ℝ} (he : q =ᶠ[𝓝 x] carlemanFactor α ε τ) :
    let p := carlemanFactor α ε τ x
    let a := carlemanSlope α ε τ x
    classicalLaplacian (fun y => (q y : ℂ)) x =
      Complex.ofReal (p * (‖x‖ ^ 2)⁻¹ * (a^2 + carlemanB ε τ ‖x‖ - ((d:ℝ)-2)*a)) := by
  unfold classicalLaplacian
  simp_rw [secondFactor hε hx α τ _ he]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have hn := norm_ne_zero_iff.mpr hx
  field_simp
  ring

private theorem global_congr {v : Euclid d → ℂ} (hu : IsGlobalH2 d u)
    (he : u =ᵐ[volume] v) : IsGlobalH2 d v :=
  IsGlobalH2.of_derivatives (hu.memLp.ae_eq he)
    (fun i => (hu.first i).congr he EventuallyEq.rfl) hu.second hu.grad_memLp hu.hessian_memLp

theorem IsAnnulusH2.weighted (hu : IsAnnulusH2 d δ R u)
    (hδ : 0 < δ) (hδR : δ < R) (hε : 0 < ε) (α τ : ℝ) :
    IsAnnulusH2 d δ R (carlemanTransform α ε τ u) ∧
    (∀ᵐ x ∂volume, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R →
      (∀ i, weakGrad d (carlemanTransform α ε τ u) i x =
        carlemanFactor α ε τ x • (weakGrad d u i x +
          (carlemanSlope α ε τ x * (‖x‖ ^ 2)⁻¹ * (-x i)) • u x)) ∧
      ‖x‖ ^ 2 • weakLaplacian d (carlemanTransform α ε τ u) x =
        carlemanFactor α ε τ x • (‖x‖ ^ 2 • weakLaplacian d u x +
          (2 * carlemanSlope α ε τ x) • weakEuler u x +
          (carlemanSlope α ε τ x ^ 2 + carlemanB ε τ ‖x‖ -
            ((d:ℝ)-2) * carlemanSlope α ε τ x) • u x)) := by
  obtain ⟨q,hq,hc,he⟩ := extendWeight hδ (hδ.trans hδR) (carlemanFactor α ε τ)
    (fun x hx => (radFactor hε hx α τ x).smooth)
  let χ : Euclid d → ℂ := fun x => ↑(q x)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hq
  have hcχ : HasCompactSupport χ := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hv : χ * u =ᵐ[volume] carlemanTransform α ε τ u := by
    filter_upwards [hu.support] with x hx
    by_cases hz : u x = 0
    · simp [hz, carlemanTransform]
    simp [χ, (he x (hx hz)).eq_of_nhds, carlemanTransform, Complex.real_smul]
  have hg (i : Fin d) := (((hu.first i).mul_smooth hχ).congr hv EventuallyEq.rfl).eq_rep
  refine ⟨⟨global_congr (hu.localize.mul_cutoff hχ hcχ) hv, hu.support.mono fun x hx hn =>
    hx fun h => hn (by simp [carlemanTransform,h])⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr hg, (weakLaplacian_of_ae_eq hv.symm).trans
    (weakLaplacian_mul_cutoff hu.toHasH2Derivatives hχ)] with x hx hl
  intro h
  have hx0 := hδ.trans_le h.1
  have hn := norm_pos_iff.mp hx0
  have hq' : χ x = (carlemanFactor α ε τ x : ℂ) := congrArg Complex.ofReal (he x h).eq_of_nhds
  have hi (i : Fin d) : coordDeriv i χ x =
      ↑(carlemanFactor α ε τ x * carlemanSlope α ε τ x * (‖x‖ ^ 2)⁻¹ * (-x i)) :=
    partialFactor hε hn α τ i (he x h)
  constructor
  · intro i
    change ∀ i, weakGrad d (carlemanTransform α ε τ u) i x = _ at hx
    rw [hx i]
    simp [hi, hq', Complex.real_smul]
    ring
  · have hs : (∑ i, coordDeriv i χ x * weakGrad d u i x) =
        ↑(carlemanFactor α ε τ x * carlemanSlope α ε τ x * (‖x‖ ^ 2)⁻¹) * weakEuler u x := by
      simp only [weakEuler, eulerSum, hi, Finset.mul_sum, Complex.ofReal_mul,
        Complex.real_smul, mul_assoc]
    rw [hl, hs, hq']
    unfold χ
    rw [lapFactor hε hn α τ (he x h)]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
    have hr : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    field_simp

private theorem norm_two (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_add_le x y, norm_nonneg (x+y), sq_nonneg (‖x‖-‖y‖)]

private theorem norm_scale (a : ℝ) (z : ℂ) : ‖a • z‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

def carlemanConstantSq (d : ℕ) (ε : ℝ) := (1000 + 8 * carlemanC d ^ 2) / ε

private def shiftedLap (d : ℕ) (ε τ r : ℝ) (z y l : ℂ) :=
  carlemanSym d ε τ r z y l + carlemanB ε τ r • z +
    (-(2 + ε)) • y +
    ((1+ε/2)^2 - carlemanA ε τ r ^ 2 - carlemanB ε τ r) • z

private theorem shiftBound (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ht : 1 ≤ τ) (hr : 0 < r) (h : r ^ ε ≤ 1/2) (z y l : ℂ) (d : ℕ) :
    ‖shiftedLap d ε τ r z y l‖ ^ 2 ≤
    4 * ‖carlemanSym d ε τ r z y l + carlemanB ε τ r • z‖ ^ 2 +
    36 * ‖y‖ ^ 2 + 32 * τ ^ 4 * ‖z‖ ^ 2 := by
  have ht0 : 0 < τ := by linarith
  have hr0 := Real.rpow_pos_of_pos hr ε
  have ha : 0 ≤ carlemanA ε τ r := mul_nonneg ht0.le (by linarith)
  have ha' : carlemanA ε τ r ≤ τ := by unfold carlemanA; nlinarith
  have hb : 0 ≤ carlemanB ε τ r := by unfold carlemanB; positivity
  have hb' : carlemanB ε τ r ≤ τ := by
    unfold carlemanB
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul hε' h hr0.le (by norm_num)) ht0.le]
  have hk : |(1+ε/2)^2 - carlemanA ε τ r ^ 2 - carlemanB ε τ r| ≤ 4 * τ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [pow_le_pow_left₀ ha ha' 2]
  have hk' := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at hk'
  have hy : (-(2+ε))^2 ≤ 9 := by nlinarith
  unfold shiftedLap
  refine (norm_two _ _).trans ?_
  rw [norm_scale]
  have hn := norm_two (carlemanSym d ε τ r z y l + carlemanB ε τ r • z) ((-(2+ε)) • y)
  rw [norm_scale] at hn
  linarith only [hn, mul_le_mul_of_nonneg_right hy (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_right hk' (sq_nonneg ‖z‖)]

private theorem energyControls (hd : 3 ≤ d) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ht : 1 ≤ τ) (hr : 0 < r) (h : r ^ ε ≤ 1/2) (z y l : ℂ) {G : ℝ} (hG : 0 ≤ G) :
    let E := carlemanEnergy d ε τ r z y l G
    let K := carlemanConstantSq d ε
    0 ≤ E ∧ τ^3 * r^ε * ‖z‖^2 ≤ K * E ∧
    r^ε * ‖shiftedLap d ε τ r z y l‖^2 ≤ K * τ * E ∧
    τ^3 * r^ε * ‖z‖^2 + τ * r^ε * (2*r^2*G + 2*carlemanC d^2*‖z‖^2) ≤ K * E := by
  let S := ‖carlemanSym d ε τ r z y l + carlemanB ε τ r • z‖ ^ 2
  intro E K
  have ht0 : 0 < τ := by linarith
  have hr0 := Real.rpow_pos_of_pos hr ε
  have hq := mul_le_mul_of_nonneg_right (carlemanQ_lower hd hε hε' ht hr h)
    (sq_nonneg ‖z‖)
  have he : S + 4 * (ε*τ*r^ε*‖y‖^2) + 2 * (ε*τ*r^ε*r^2*G) +
      ε/4*τ^3*r^ε*‖z‖^2 ≤ E := by
    unfold E S carlemanEnergy
    unfold carlemanB
    linarith only [hq, sq_nonneg ‖carlemanSkew ε τ r z y‖]
  have hs : 0 ≤ S := sq_nonneg _
  have hy0 : 0 ≤ ε*τ*r^ε*‖y‖^2 := by positivity
  have hg0 : 0 ≤ ε*τ*r^ε*r^2*G := by positivity
  have hz0 : 0 ≤ ε/4*τ^3*r^ε*‖z‖^2 := by positivity
  have he0 : 0 ≤ E := by linarith
  have hz : ε*τ^3*r^ε*‖z‖^2 ≤ 4*E := by linarith
  have hc := mul_nonneg (sq_nonneg (carlemanC d)) he0
  refine ⟨he0, ?_, ?_, ?_⟩
  · unfold K carlemanConstantSq
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith only [hz, he0, hc]
  · have h₁ : ε*r^ε*S ≤ E := by
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul hε' h hr0.le (by norm_num)) hs
      linarith
    have h₂ : ε*r^ε*‖y‖^2 ≤ E := by
      have h' := mul_le_mul_of_nonneg_right ht
        (show 0 ≤ ε*r^ε*‖y‖^2 by positivity)
      linarith
    have h₃ := mul_le_mul_of_nonneg_left hz ht0.le
    have h₄ := mul_le_mul_of_nonneg_right ht he0
    have h₅ := mul_le_mul_of_nonneg_left (shiftBound hε hε' ht hr h z y l d)
      (show 0 ≤ ε*r^ε by positivity)
    unfold K carlemanConstantSq
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hε]
    unfold S at h₁
    linarith only [h₁,h₂,h₃,h₄,h₅, he0, mul_nonneg ht0.le hc]
  · have h₁ : ε*τ*r^ε*r^2*G ≤ E := by linarith
    have h₂ : τ ≤ τ^3 := by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr
      (show 1 ≤ τ^2 by nlinarith))]
    have h₃ : ε*τ*r^ε*‖z‖^2 ≤ 4*E := by
      linarith only [hz, mul_le_mul_of_nonneg_right h₂
        (show 0 ≤ ε*r^ε*‖z‖^2 by positivity)]
    unfold K carlemanConstantSq
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith only [hz,h₁,mul_le_mul_of_nonneg_left h₃ (sq_nonneg (carlemanC d)),he0]

private theorem transformCompose (hd : 3 ≤ d) (α β ε τ σ : ℝ)
    (u : Euclid d → ℂ) :
    carlemanTransform α ε τ (carlemanTransform β ε σ u) =ᵐ[volume]
      carlemanTransform (α+β) ε (τ+σ) u := by
  have : NeZero d := ⟨by omega⟩
  have hn : ∀ᵐ x : Euclid d ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  simp only [carlemanTransform, carlemanFactor, smul_smul,
    Real.rpow_add (norm_pos_iff.mpr hx), add_mul, Real.exp_add]
  congr 1
  ring

private theorem lapInverse (ε τ r : ℝ) (z y l : ℂ) (d : ℕ) :
    r ^ 2 • l + (2 * (carlemanA ε (-τ) r - -carlemanC d)) • y +
      ((carlemanA ε (-τ) r - -carlemanC d)^2 + carlemanB ε (-τ) r -
        ((d:ℝ)-2)*(carlemanA ε (-τ) r - -carlemanC d)) • z =
      carlemanP d ε τ r z y l := by
  simp only [carlemanP, carlemanSym, carlemanSkew, carlemanC, carlemanA, carlemanB,
    Complex.real_smul]
  push_cast
  ring

private theorem lapShift (ε τ r : ℝ) (z y l : ℂ) (d : ℕ) :
    let α := 1+ε/2-carlemanC d
    r^2 • l + (2 * (carlemanA ε 0 r - α)) • y +
      ((carlemanA ε 0 r - α)^2 + carlemanB ε 0 r -
        ((d:ℝ)-2)*(carlemanA ε 0 r - α)) • z =
      shiftedLap d ε τ r z y l := by
  simp only [shiftedLap, carlemanSym, carlemanC, carlemanA, carlemanB,
    Complex.real_smul]
  push_cast
  ring

private theorem rpow_sq (hr : 0 < r) (a : ℝ) : (r ^ a)^2 = r ^ (a+a) := by
  rw [Real.rpow_add hr, sq]

private theorem inputNorm (hr : 0 < r) (t : ℝ) (d : ℕ) (z l : ℂ)
    (he : r ^ 2 • l = (r ^ (-carlemanC d) * Real.exp (-t)) • z) :
    (r * Real.exp t)^2 * ‖l‖^2 = carlemanDensity d r * ‖z‖^2 := by
  have h := congrArg (fun v : ℂ => ‖v‖ ^ 2) he
  simp only [norm_scale, mul_pow, Real.exp_neg] at h
  have hp : (r ^ (-carlemanC d))^2 = carlemanDensity d r * r ^ 2 := by
    rw [rpow_sq hr, carlemanDensity, ← Real.rpow_two, ← Real.rpow_add hr]
    congr 1
    unfold carlemanC
    ring
  rw [hp] at h
  field_simp at h
  rw [mul_pow]
  linarith only [h]

private theorem outputNorm (hr : 0 < r) (ε : ℝ) (d : ℕ) (z l : ℂ)
    (he : r ^ 2 • l = r ^ (1+ε/2-carlemanC d) • z) :
    ‖l‖^2 = carlemanDensity d r * (r ^ ε * ‖z‖^2) := by
  have h := congrArg (fun v : ℂ => ‖v‖ ^ 2) he
  simp only [norm_scale] at h
  have hp : (r ^ (1+ε/2-carlemanC d))^2 = (r^2)^2 * (carlemanDensity d r * r ^ ε) := by
    rw [rpow_sq hr, carlemanDensity, ← Real.rpow_add hr, ← pow_mul,
      ← Real.rpow_natCast r (2*2), ← Real.rpow_add hr]
    congr 1
    unfold carlemanC
    push_cast
    ring
  rw [hp, mul_assoc] at h
  exact mul_left_cancel₀ (by positivity) (by simpa [mul_assoc] using h)

private theorem valueNorm (hr : 0 < r) (ε : ℝ) (d : ℕ) (z : ℂ) :
    ‖r ^ (1+ε/2-carlemanC d) • z‖^2 =
      r ^ 4 * carlemanDensity d r * (r ^ ε * ‖z‖^2) := by
  rw [norm_scale, rpow_sq hr, ← mul_assoc, carlemanDensity,
    ← Real.rpow_natCast r 4, ← Real.rpow_add hr, ← Real.rpow_add hr]
  congr 2
  unfold carlemanC
  push_cast
  ring

private theorem gradNorm (hx : 0 < ‖x‖) (g w : Euclid d → ℂ)
    (he : g x = ‖x‖ ^ (-carlemanC d) • w x)
    (hg : ∀ i, weakGrad d g i x = ‖x‖ ^ (-carlemanC d) • (weakGrad d w i x +
        (carlemanC d * (‖x‖ ^ 2)⁻¹ * (-x i)) • w x)) :
    ‖x‖ ^ (-2+ε : ℝ) * ‖g x‖^2 = carlemanDensity d ‖x‖ * (‖x‖^ε * ‖w x‖^2) ∧
    weakGradSq g x ≤ carlemanDensity d ‖x‖ *
      (2 * ‖x‖^2 * weakGradSq w x + 2 * carlemanC d ^ 2 * ‖w x‖ ^ 2) := by
  have hp : (‖x‖ ^ (-carlemanC d))^2 = carlemanDensity d ‖x‖ * ‖x‖ ^ 2 := by
    rw [rpow_sq hx, carlemanDensity, ← Real.rpow_two, ← Real.rpow_add hx]
    congr 1
    unfold carlemanC
    ring
  constructor
  · rw [he, norm_scale, rpow_sq hx, ← mul_assoc, ← Real.rpow_add hx,
      carlemanDensity, ← mul_assoc, ← Real.rpow_add hx]
    congr 2
    unfold carlemanC
    ring
  · let c := carlemanC d
    have hi (i : Fin d) : ‖weakGrad d g i x‖ ^ 2 ≤ carlemanDensity d ‖x‖ * ‖x‖ ^ 2 *
        (2 * ‖weakGrad d w i x‖^2 + (2 * (c * (‖x‖^2)⁻¹)^2 * ‖w x‖^2) * (x i)^2) := by
      rw [hg, norm_scale, hp]
      refine mul_le_mul_of_nonneg_left ((norm_two _ _).trans ?_)
        (by unfold carlemanDensity; positivity)
      rw [norm_scale]
      unfold c
      exact le_of_eq (by ring)
    unfold weakGradSq
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq]
    unfold c
    field_simp
    exact le_of_eq (by ring)

private theorem weakGrad_congr {v : Euclid d → ℂ} (hu : IsGlobalH2 d u)
    (he : u =ᵐ[volume] v) (i : Fin d) :
    weakGrad d v i =ᵐ[volume] weakGrad d u i :=
  ((hu.first i).congr he EventuallyEq.rfl).eq_rep

def carlemanSource (ε τ : ℝ) (u : Euclid d → ℂ) (x : Euclid d) :=
  (‖x‖ * Real.exp (τ * carlemanWeight ε x)) ^ 2 * ‖weakLaplacian d u x‖ ^ 2

private theorem outside (hu : IsAnnulusH2 d δ R u) :
    ∀ᵐ x ∂volume, ¬ (δ ≤ ‖x‖ ∧ ‖x‖ ≤ R) →
      u x = 0 ∧ weakEuler u x = 0 ∧ weakGradSq u x = 0 ∧ weakLaplacian d u x = 0 := by
  filter_upwards [hu.support, ae_all_iff.mpr hu.grad_support, hu.laplacian_support]
    with x hz hg hl
  intro hn
  have h (i : Fin d) := not_ne_iff.mp (mt (hg i) hn)
  exact ⟨not_ne_iff.mp (mt hz hn), by simp [weakEuler, eulerSum, h],
    by simp [weakGradSq,h], not_ne_iff.mp (mt hl hn)⟩

/-- Exact conjugation, including the factors from the change of density. -/
theorem carleman_conjugate (hd : 3 ≤ d) (hε : 0 < ε) (hδ : 0 < δ)
    (hδR : δ < R) (τ : ℝ) (hu : IsAnnulusH2 d δ R u) :
    carlemanSource ε τ u =ᵐ[volume]
      conjugateDensity ε τ (carlemanTransform (carlemanC d) ε τ u) := by
  let w := carlemanTransform (carlemanC d) ε τ u
  have hw : IsAnnulusH2 d δ R w := (hu.weighted hδ hδR hε _ _).1
  have he : carlemanTransform (-carlemanC d) ε (-τ) w =ᵐ[volume] u := by
    have h0 : carlemanTransform 0 ε 0 u = u := by
      funext x
      simp [carlemanTransform, carlemanFactor]
    simpa [h0] using
      transformCompose hd (-carlemanC d) (carlemanC d) ε (-τ) τ u
  filter_upwards [(hw.weighted hδ hδR hε (-carlemanC d) (-τ)).2,
    weakLaplacian_of_ae_eq he, outside hu, outside hw] with x hj hl hu0 hw0
  change carlemanSource ε τ u x = conjugateDensity ε τ w x
  by_cases h : δ ≤ ‖x‖ ∧ ‖x‖ ≤ R
  · have hh := (hj h).2
    unfold carlemanSlope carlemanFactor at hh
    rw [hl, lapInverse, neg_mul] at hh
    exact inputNorm (hδ.trans_le h.1) (τ * carlemanWeight ε x) d _ _ hh
  · obtain ⟨hz,hy,_,hl'⟩ := hw0 h
    simp [carlemanSource, conjugateDensity, (hu0 h).2.2.2, hz, hy, hl',
      carlemanP, carlemanSym, carlemanSkew]

theorem cartesian_carleman_identity_H2 (hd : 3 ≤ d) (hε : 0 < ε)
    (hδ : 0 < δ) (hδR : δ < R) (τ : ℝ) (hu : IsAnnulusH2 d δ R u) :
    let w := carlemanTransform (carlemanC d) ε τ u
    Integrable (carlemanSource ε τ u) volume ∧ Integrable (rellichDensity ε τ w) volume ∧
    (∫ x, carlemanSource ε τ u x) = ∫ x, rellichDensity ε τ w x := by
  obtain ⟨hp,he,hi⟩ := cartesian_rellich_H2 hd ε τ hδ hδR
    (hu.weighted hδ hδR hε (carlemanC d) τ).1
  have h := carleman_conjugate hd hε hδ hδR τ hu
  exact ⟨hp.congr h.symm,he,(integral_congr_ae h).trans hi⟩

private theorem outputChange (hd : 3 ≤ d) (hε : 0 < ε) (hδ : 0 < δ)
    (hδR : δ < R) (τ : ℝ) (hu : IsAnnulusH2 d δ R u) :
    let w := carlemanTransform (carlemanC d) ε τ u
    let f := carlemanTransform (1+ε/2) ε τ u
    ∀ᵐ x ∂volume, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R →
      ‖f x‖^2 = ‖x‖^4 * carlemanDensity d ‖x‖ * (‖x‖^ε * ‖w x‖^2) ∧
      ‖weakLaplacian d f x‖^2 = carlemanDensity d ‖x‖ *
        (‖x‖^ε * ‖shiftedLap d ε τ ‖x‖ (w x) (weakEuler w x) (weakLaplacian d w x)‖^2) := by
  intro w f
  let α := 1+ε/2-carlemanC d
  have hw : IsAnnulusH2 d δ R w := (hu.weighted hδ hδR hε _ _).1
  have he : carlemanTransform α ε 0 w =ᵐ[volume] f := by
    simpa [α] using transformCompose hd α (carlemanC d) ε 0 τ u
  filter_upwards [he, weakLaplacian_of_ae_eq he, (hw.weighted hδ hδR hε α 0).2]
    with x hx hl hj
  intro h
  have hh := (hj h).2
  unfold carlemanSlope carlemanFactor at hh
  rw [hl] at hh
  simp only [α, zero_mul, Real.exp_zero, mul_one, lapShift ε τ] at hh
  constructor
  · rw [← hx]
    simpa only [carlemanTransform, carlemanFactor, α, zero_mul, Real.exp_zero, mul_one] using
      valueNorm (hδ.trans_le h.1) ε d (w x)
  · exact outputNorm (hδ.trans_le h.1) ε d _ _ hh

private theorem gradientChange (hd : 3 ≤ d) (hε : 0 < ε) (hδ : 0 < δ)
    (hδR : δ < R) (τ : ℝ) (hu : IsAnnulusH2 d δ R u) :
    let w := carlemanTransform (carlemanC d) ε τ u
    let g := carlemanTransform 0 ε τ u
    ∀ᵐ x ∂volume, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R →
      ‖x‖ ^ (-2+ε : ℝ) * ‖g x‖^2 = carlemanDensity d ‖x‖ * (‖x‖^ε * ‖w x‖^2) ∧
      weakGradSq g x ≤ carlemanDensity d ‖x‖ *
        (2 * ‖x‖^2 * weakGradSq w x + 2 * carlemanC d ^ 2 * ‖w x‖ ^ 2) := by
  intro w g
  have hw : IsAnnulusH2 d δ R w := (hu.weighted hδ hδR hε _ _).1
  have he : carlemanTransform (-carlemanC d) ε 0 w =ᵐ[volume] g := by
    simpa using transformCompose hd (-carlemanC d) (carlemanC d) ε 0 τ u
  obtain ⟨hv,hj⟩ := hw.weighted hδ hδR hε (-carlemanC d) 0
  filter_upwards [he, ae_all_iff.mpr (weakGrad_congr hv.toIsGlobalH2 he), hj] with x hx hg hj'
  intro h
  refine gradNorm (hδ.trans_le h.1) g w ?_ ?_
  · rw [← hx]
    simp [carlemanTransform, carlemanFactor]
  · intro i
    rw [hg i, (hj' h).1 i]
    simp [carlemanFactor, carlemanSlope, carlemanA]

private theorem pointEstimates (hd : 3 ≤ d) (hε : 0 < ε) (hε' : ε ≤ 1/2) (hδ : 0 < δ)
    (hδR : δ < R) (hR : R ^ ε ≤ 1/2) (ht : 1 ≤ τ) (hu : IsAnnulusH2 d δ R u) :
    let w := carlemanTransform (carlemanC d) ε τ u
    let f := carlemanTransform (1+ε/2) ε τ u
    let g := carlemanTransform 0 ε τ u
    let K := carlemanConstantSq d ε
    ∀ᵐ x ∂volume, τ^3 * ‖f x‖^2 ≤ K * R^4 * rellichDensity ε τ w x ∧
      ‖weakLaplacian d f x‖^2 ≤ K * τ * rellichDensity ε τ w x ∧
      τ^3 * (‖x‖ ^ (-2+ε : ℝ) * ‖g x‖^2) + τ * (‖x‖^ε * weakGradSq g x) ≤
        K * rellichDensity ε τ w x := by
  intro w f g K
  have hw : IsAnnulusH2 d δ R w := (hu.weighted hδ hδR hε _ _).1
  have hf : IsAnnulusH2 d δ R f := (hu.weighted hδ hδR hε _ _).1
  have hg : IsAnnulusH2 d δ R g := (hu.weighted hδ hδR hε _ _).1
  filter_upwards [outside hw, outside hf, outside hg, outputChange hd hε hδ hδR τ hu,
    gradientChange hd hε hδ hδR τ hu] with x hw0 hf0 hg0 hf' hg'
  by_cases h : δ ≤ ‖x‖ ∧ ‖x‖ ≤ R
  · have hr := hδ.trans_le h.1
    have hr' := (Real.rpow_le_rpow hr.le h.2 hε.le).trans hR
    have ht0 : 0 < τ := by linarith
    have hm : 0 ≤ carlemanDensity d ‖x‖ := by unfold carlemanDensity; positivity
    have hK : 0 ≤ K := by unfold K carlemanConstantSq; positivity
    have hG : 0 ≤ weakGradSq w x := by unfold weakGradSq; positivity
    obtain ⟨he,hz,hl,hg₁⟩ := energyControls hd hε hε' ht hr hr' (w x)
      (weakEuler w x) (weakLaplacian d w x) hG
    obtain ⟨hf₁,hf₂⟩ := hf' h
    obtain ⟨hg₂,hg₃⟩ := hg' h
    unfold rellichDensity
    rw [hf₁,hf₂,hg₂]
    refine ⟨?_, ?_, ?_⟩
    · have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ ‖x‖^4 * carlemanDensity d ‖x‖
        by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le h.2 4)
        (mul_nonneg hm (mul_nonneg hK he))
      unfold K at *
      linarith only [h₁,h₂]
    · unfold K
      linarith only [mul_le_mul_of_nonneg_left hl hm]
    · unfold K
      linarith only [mul_le_mul_of_nonneg_left hg₁ hm, mul_le_mul_of_nonneg_left hg₃
        (show 0 ≤ τ * ‖x‖^ε by positivity)]
  · obtain ⟨hw₁,hw₂,hw₃,hw₄⟩ := hw0 h
    obtain ⟨hf₁,_,_,hf₂⟩ := hf0 h
    obtain ⟨hg₁,_,hg₂,_⟩ := hg0 h
    simp [hf₁,hf₂,hg₁,hg₂,rellichDensity,carlemanEnergy,carlemanSym,carlemanSkew,
      hw₁,hw₂,hw₃,hw₄]

private theorem normIntegrable (hu : MemLp u 2 volume) :
    Integrable (fun x => ‖u x‖ ^ 2) volume := hu.norm.integrable_sq

private theorem weightedNormInt (hδ : 0 < δ) (hR : 0 < R)
    (hu : MemLp u 2 volume) (hs : ∀ᵐ x ∂volume, u x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R) (a : ℝ) :
    Integrable (fun x => ‖x‖ ^ a * ‖u x‖ ^ 2) volume := by
  have h : Strong δ R (fun _ => u) := ⟨fun _ => hu, fun _ => hs, tendsto_const_nhds⟩
  exact (h.sq hδ hR (fun x => ‖x‖ ^ a) (fun x hx => (radPow hx a x).smooth)).int none

theorem carlemanConstantSq_pos (d : ℕ) (hε : 0 < ε) : 0 < carlemanConstantSq d ε := by
  unfold carlemanConstantSq
  positivity

/-- The constant is independent of the inner and outer radii, the function, and τ. -/
theorem cartesian_carleman_uniform_H2
    {d : ℕ} (hd : 3 ≤ d) {ε R δ τ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hδR : δ < R) (hR : R ^ ε ≤ 1 / 2) (ht : 1 ≤ τ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (hu : IsAnnulusH2 d δ R u) :
    let f := carlemanTransform (1 + ε / 2) ε τ u
    IsGlobalH2 d f ∧
    (∫ x, ‖f x‖ ^ 2) ≤ carlemanConstantSq d ε * R ^ 4 * τ ^ (-3 : ℝ) *
      (∫ x, carlemanSource ε τ u x) ∧
    (∫ x, ‖weakLaplacian d f x‖ ^ 2) ≤ carlemanConstantSq d ε * τ *
      (∫ x, carlemanSource ε τ u x) := by
  intro f
  let K := carlemanConstantSq d ε
  have hf : IsGlobalH2 d f := (hu.weighted hδ hδR hε0 _ _).1.toIsGlobalH2
  obtain ⟨_,he,hi⟩ := cartesian_carleman_identity_H2 hd hε0 hδ hδR τ hu
  have hp := pointEstimates hd hε0 hε1 hδ hδR hR ht hu
  refine ⟨hf, ?_, ?_⟩
  · have hm := integral_mono_ae ((normIntegrable hf.memLp).const_mul (τ^3))
      (he.const_mul (K * R^4)) (hp.mono fun _ h => h.1)
    rw [integral_const_mul, integral_const_mul, ← hi] at hm
    have ht0 : 0 < τ := by linarith
    rw [Real.rpow_neg ht0.le, show τ ^ (3 : ℝ) = τ ^ (3 : ℕ) by norm_cast]
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < τ ^ 3)]
    rw [mul_comm _ (τ ^ 3)]
    exact hm
  · have hm := integral_mono_ae (normIntegrable hf.laplacian_memLp)
      (he.const_mul (K * τ)) (hp.mono fun _ h => h.2.1)
    rw [integral_const_mul, ← hi] at hm
    exact hm

theorem cartesian_carleman_H2
    {d : ℕ} (hd : 3 ≤ d) {ε R δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hδR : δ < R) (hR : R ^ ε ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (hu : IsAnnulusH2 d δ R u) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 1 ≤ τ →
      let f : EuclideanSpace ℝ (Fin d) → ℂ :=
        fun x => (‖x‖ ^ (1 + ε / 2) * Real.exp (τ * carlemanWeight ε x) : ℝ) • u x
      IsGlobalH2 d f ∧
      (∫ x, ‖f x‖ ^ 2) ≤ C ^ 2 * R ^ 4 * τ ^ (-3 : ℝ) *
        (∫ x, (‖x‖ * Real.exp (τ * carlemanWeight ε x)) ^ 2 * ‖weakLaplacian d u x‖ ^ 2) ∧
      (∫ x, ‖weakLaplacian d f x‖ ^ 2) ≤ C ^ 2 * τ *
        (∫ x, (‖x‖ * Real.exp (τ * carlemanWeight ε x)) ^ 2 * ‖weakLaplacian d u x‖ ^ 2) := by
  have hk := carlemanConstantSq_pos d hε0
  refine ⟨Real.sqrt (carlemanConstantSq d ε), Real.sqrt_pos.mpr hk, ?_⟩
  intro τ ht
  rw [Real.sq_sqrt hk.le]
  exact cartesian_carleman_uniform_H2 hd hε0 hε1 hδ hδR hR ht u hu

/-- Joint zeroth- and first-order estimate for the exponentially conjugated function. -/
theorem cartesian_carleman_grad_H2
    {d : ℕ} (hd : 3 ≤ d) {ε R δ τ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hδR : δ < R) (hR : R ^ ε ≤ 1 / 2) (ht : 1 ≤ τ)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (hu : IsAnnulusH2 d δ R u) :
    let g := fun x => Real.exp (τ * carlemanWeight ε x) • u x
    IsGlobalH2 d g ∧
    τ ^ 3 * (∫ x, ‖x‖ ^ (-2 + ε : ℝ) * ‖g x‖ ^ 2) +
      τ * (∫ x, ‖x‖ ^ ε * weakGradSq g x) ≤
        carlemanConstantSq d ε * (∫ x, carlemanSource ε τ u x) := by
  intro g
  have heq : g = carlemanTransform 0 ε τ u := by
    funext x
    simp [g, carlemanTransform, carlemanFactor]
  rw [heq]
  let v := carlemanTransform 0 ε τ u
  have hv : IsAnnulusH2 d δ R v := (hu.weighted hδ hδR hε0 _ _).1
  obtain ⟨_,he,hi⟩ := cartesian_carleman_identity_H2 hd hε0 hδ hδR τ hu
  have hp := pointEstimates hd hε0 hε1 hδ hδR hR ht hu
  have hz := weightedNormInt hδ (hδ.trans hδR) hv.memLp hv.support (-2+ε)
  have hg : Integrable (fun x => ‖x‖ ^ ε * weakGradSq v x) volume := by
    simp only [weakGradSq, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ =>
      weightedNormInt hδ (hδ.trans hδR) (hv.grad_memLp i) (hv.grad_support i) ε
  have hm := integral_mono_ae ((hz.const_mul (τ^3)).add (hg.const_mul τ))
    (he.const_mul (carlemanConstantSq d ε)) (hp.mono fun _ h => h.2.2)
  simp only [Pi.add_apply] at hm
  rw [integral_add (hz.const_mul (τ^3)) (hg.const_mul τ), integral_const_mul,
    integral_const_mul, integral_const_mul, ← hi] at hm
  exact ⟨hv.toIsGlobalH2, hm⟩

/-- Scalar-radius, unsquared formulation with a uniform choice of constant. -/
theorem cartesian_carleman_profile_H2
    (d : ℕ) : 3 ≤ d →
    ∀ {ε R : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < R → R ^ ε ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ {δ τ : ℝ}, 0 < δ → δ < R → 1 ≤ τ →
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℂ),
        IsAnnulusH2 d δ R u →
        let f : EuclideanSpace ℝ (Fin d) → ℂ :=
          fun x => ((‖x‖ ^ (1 + ε / 2) * Real.exp (τ * carlemanProfile ε ‖x‖) : ℝ) : ℂ) * u x
        let rhs : ℝ :=
          (∫ x, ‖x‖ ^ 2 * Real.exp (2 * τ * carlemanProfile ε ‖x‖) *
            ‖weakLaplacian d u x‖ ^ 2) ^ (1 / 2 : ℝ)
        (∫ x, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ C * R ^ 2 * τ ^ (-(3 / 2 : ℝ)) * rhs ∧
        (∫ x, ‖weakLaplacian d f x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ C * τ ^ (1 / 2 : ℝ) * rhs := by
  intro hd ε R hε hε' hR hr
  refine ⟨Real.sqrt (carlemanConstantSq d ε), Real.sqrt_pos.mpr
    (carlemanConstantSq_pos d hε), ?_⟩
  intro δ τ hδ hδR ht u hu f rhs
  obtain ⟨_,hf,hl⟩ := cartesian_carleman_uniform_H2 hd hε hε' hδ hδR hr ht u hu
  have he : f = carlemanTransform (1+ε/2) ε τ u := by
    funext x
    simp [f, carlemanTransform, carlemanFactor, carlemanWeight, Complex.real_smul]
  have hh : rhs = Real.sqrt (∫ x, carlemanSource ε τ u x) := by
    unfold rhs
    rw [← Real.sqrt_eq_rpow]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    rw [carlemanSource, mul_pow, carlemanWeight, ← Real.exp_nat_mul]
    push_cast
    rw [mul_assoc 2]
  have hτ : 0 < τ := by linarith
  have hk := carlemanConstantSq_pos d hε
  have hp : Real.sqrt (τ ^ (-3:ℝ)) = τ ^ (-(3/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]
    congr 1
    ring
  have h4 : Real.sqrt (R ^ 4) = R ^ 2 := by
    rw [show R ^ 4 = (R ^ 2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [he,hh, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  constructor
  · refine (Real.sqrt_le_sqrt hf).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hk.le, h4, hp]
  · refine (Real.sqrt_le_sqrt hl).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hk.le]

/-- The three-dimensional specialization. -/
theorem cartesian_carleman_3D
    {ε R δ τ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hδR : δ < R) (hR : R ^ ε ≤ 1 / 2) (ht : 1 ≤ τ)
    (u : Euclid 3 → ℂ) (hu : IsAnnulusH2 3 δ R u) :
    let f := carlemanTransform (1 + ε / 2) ε τ u
    IsGlobalH2 3 f ∧
    (∫ x, ‖f x‖ ^ 2) ≤ carlemanConstantSq 3 ε * R ^ 4 * τ ^ (-3 : ℝ) *
      (∫ x, carlemanSource ε τ u x) ∧
    (∫ x, ‖weakLaplacian 3 f x‖ ^ 2) ≤ carlemanConstantSq 3 ε * τ *
      (∫ x, carlemanSource ε τ u x) :=
  cartesian_carleman_uniform_H2 le_rfl hε0 hε1 hδ hδR hR ht u hu

/-- Exact Cartesian identity in classical coordinates for arbitrary smooth compact
support disjoint from the origin. There is no smallness restriction on its radius. -/
theorem cartesian_carleman_identity_smooth (hd : 3 ≤ d) (hε : 0 < ε) (τ : ℝ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (ho : 0 ∉ tsupport u) :
    let w := carlemanTransform (carlemanC d) ε τ u
    (∫ x, (‖x‖ * Real.exp (τ * carlemanWeight ε x)) ^ 2 * ‖classicalLaplacian u x‖ ^ 2) =
      ∫ x, carlemanDensity d ‖x‖ * carlemanEnergy d ε τ ‖x‖ (w x)
        (carlemanEuler w x) (classicalLaplacian w x) (gradSq w x) := by
  intro w
  obtain ⟨a,ha,ha'⟩ := Metric.isOpen_iff.mp (isClosed_tsupport u).isOpen_compl 0 ho
  obtain ⟨b,hb⟩ := hc.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := tsupport u))
  have h : IsAnnulusH2 d a (max b a + 1) u := by
    refine ⟨IsGlobalH2.of_contDiff hu hc, Eventually.of_forall fun x hx => ?_⟩
    have hs := subset_tsupport u hx
    have hl : a ≤ ‖x‖ := le_of_not_gt fun hh =>
      ha' (show x ∈ Metric.ball 0 a by simpa [Metric.mem_ball]) hs
    exact ⟨hl, (hb x hs).trans (by linarith [le_max_left b a])⟩
  have hw : ContDiff ℝ ∞ w := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ho] with y hy
      simp [w, carlemanTransform, hy]
    exact (radFactor hε hx _ _ x).smooth.smul hu.contDiffAt
  have he := (cartesian_carleman_identity_H2 hd hε ha (by linarith [le_max_right b a]) τ h).2.2
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [weakLaplacian_of_contDiff hu] with x hx
    rw [carlemanSource, hx]
  · apply integral_congr_ae
    filter_upwards [weakLaplacian_of_contDiff hw,
      ae_all_iff.mpr (fun i => (hasWeakPartialDerivEuclid_of_contDiff hw i).eq_rep)] with x hx hg
    change ∀ i, weakGrad d w i x = coordDeriv i w x at hg
    change rellichDensity ε τ w x = _
    simp only [rellichDensity, weakEuler, weakGradSq, hg, hx, eulerSum_eq, gradSq]

end FormalChemPDE.UCP

