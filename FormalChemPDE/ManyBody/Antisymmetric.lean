/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.ManyBody.SobolevH1
-- The frozen H¹ interface keeps the coordinate sum defining gradNormSq opaque.
import all FormalChemPDE.ManyBody.SobolevH1
public import Mathlib.GroupTheory.Perm.Sign

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace FormalChemPDE

variable {N q : ℕ}

def permConfig (π : Equiv.Perm (Fin N)) : Config N ≃ₗᵢ[ℝ] Config N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (π.prodCongr (Equiv.refl (Fin 3)))

@[simp] theorem permConfig_apply (π : Equiv.Perm (Fin N)) (X : Config N) (i : Fin N) (b : Fin 3) :
    permConfig π X (i,b) = X (π⁻¹ i,b) := by unfold permConfig; rfl

theorem volume_preserving_permConfig (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (permConfig π) volume volume := (permConfig π).measurePreserving

@[simp] theorem permConfig_symm (π : Equiv.Perm (Fin N)) : (permConfig π).symm = permConfig π⁻¹ := by
  unfold permConfig
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

@[simp] theorem permConfig_one : permConfig (N := N) 1 = LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem permConfig_mul (π τ : Equiv.Perm (Fin N)) :
    permConfig (π * τ) = (permConfig τ).trans (permConfig π) :=
  LinearIsometryEquiv.ext fun _ => rfl

private def spinIndex (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N → Fin q) :=
  π.arrowCongr (Equiv.refl (Fin q))

/-- Relabel spin configurations by the same left action as the particle positions. -/
def permSpin (π : Equiv.Perm (Fin N)) : SpinSpace N q ≃ₗᵢ[ℂ] SpinSpace N q :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (spinIndex π)

@[simp] theorem permSpin_apply (π : Equiv.Perm (Fin N)) (v : SpinSpace N q) (σ : Fin N → Fin q) :
    permSpin π v σ = v (σ ∘ π) := by unfold permSpin spinIndex; rfl

@[simp] theorem permSpin_one : permSpin (N := N) (q := q) 1 = LinearIsometryEquiv.refl ℂ _ :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem permSpin_mul (π τ : Equiv.Perm (Fin N)) :
    permSpin (q := q) (π * τ) = (permSpin τ).trans (permSpin π) :=
  LinearIsometryEquiv.ext fun _ => rfl

@[expose] def permFn (π : Equiv.Perm (Fin N)) (f : Config N → SpinSpace N q) (X : Config N) :
    SpinSpace N q := permSpin π (f (permConfig π⁻¹ X))

theorem permFn_smoothCompact (π : Equiv.Perm (Fin N)) {f : Config N → SpinSpace N q}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (permFn π f) ∧ HasCompactSupport (permFn π f) :=
  ⟨((permSpin π).toContinuousLinearEquiv.restrictScalars ℝ).contDiff.comp
      (hf.comp (permConfig π⁻¹).toContinuousLinearEquiv.contDiff),
    (hs.comp_homeomorph (permConfig π⁻¹).toHomeomorph).comp_left (map_zero (permSpin π))⟩

@[simp] theorem permFn_one (f : Config N → SpinSpace N q) : permFn 1 f = f := by
  funext X
  rfl

theorem permFn_mul (π τ : Equiv.Perm (Fin N)) (f : Config N → SpinSpace N q) :
    permFn (π * τ) f = permFn π (permFn τ f) := by
  rfl

private def permL2Map (π : Equiv.Perm (Fin N)) : L2ManyBody N q →L[ℂ] L2ManyBody N q :=
  ((permSpin π).toContinuousLinearMap.compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (volume_preserving_permConfig π⁻¹)).toContinuousLinearMap

private theorem permL2Map_ae (π : Equiv.Perm (Fin N)) (u : L2ManyBody N q) :
    ⇑(permL2Map π u) =ᵐ[volume] permFn π u := by
  let w := Lp.compMeasurePreserving _ (volume_preserving_permConfig π⁻¹) u
  exact ((permSpin π).toContinuousLinearMap.coeFn_compLp' w).trans
    ((Lp.coeFn_compMeasurePreserving u (volume_preserving_permConfig π⁻¹)).mono
      fun _ hx => congrArg (permSpin π) hx)

private theorem permFn_congr (π : Equiv.Perm (Fin N)) {f g : Config N → SpinSpace N q}
    (h : f =ᵐ[volume] g) : permFn π f =ᵐ[volume] permFn π g :=
  ((volume_preserving_permConfig π⁻¹).quasiMeasurePreserving.ae h).mono fun _ hx => congrArg (permSpin π) hx

private theorem permL2Map_mul (π τ : Equiv.Perm (Fin N)) (u : L2ManyBody N q) :
    permL2Map (π * τ) u = permL2Map π (permL2Map τ u) := by
  apply Lp.ext
  exact (permL2Map_ae _ _).trans ((permL2Map_ae _ _).trans (permFn_congr _ (permL2Map_ae _ _))).symm

private theorem permL2Map_cancel (π : Equiv.Perm (Fin N)) (u : L2ManyBody N q) :
    permL2Map π⁻¹ (permL2Map π u) = u := by
  rw [← permL2Map_mul, inv_mul_cancel]
  exact Lp.ext (permL2Map_ae 1 u)

def permL2 (π : Equiv.Perm (Fin N)) : L2ManyBody N q ≃ₗᵢ[ℂ] L2ManyBody N q where
  __ := (permL2Map π).toLinearMap
  invFun := permL2Map π⁻¹
  left_inv := permL2Map_cancel π
  right_inv u := by simpa using permL2Map_cancel π⁻¹ u
  norm_map' u := by
    let w := Lp.compMeasurePreserving _ (volume_preserving_permConfig π⁻¹) u
    have hn : ∀ᵐ X ∂volume, ‖permL2Map π u X‖ = ‖w X‖ := by
        filter_upwards [(permSpin (q := q) π).toContinuousLinearMap.coeFn_compLp w] with X hx
        exact (congrArg norm hx).trans ((permSpin π).norm_map _)
    calc
      ‖permL2Map π u‖ = ‖w‖ := le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.le))
        (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.ge))
      _ = ‖u‖ := Lp.norm_compMeasurePreserving _ _

theorem permL2_ae (π : Equiv.Perm (Fin N)) (u : L2ManyBody N q) :
    ⇑(permL2 π u) =ᵐ[volume] permFn π u := permL2Map_ae _ _

@[simp] theorem permL2_one : permL2 (N := N) (q := q) 1 = LinearIsometryEquiv.refl ℂ _ := by
  apply LinearIsometryEquiv.ext
  exact fun u => Lp.ext (permL2_ae 1 u)

theorem permL2_mul (π τ : Equiv.Perm (Fin N)) :
    permL2 (q := q) (π * τ) = (permL2 τ).trans (permL2 π) := LinearIsometryEquiv.ext (permL2Map_mul π τ)

@[simp] theorem permL2_symm (π : Equiv.Perm (Fin N)) : (permL2 (q := q) π).symm = permL2 π⁻¹ :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem permL2_inner (π : Equiv.Perm (Fin N)) (u v : L2ManyBody N q) :
    ⟪permL2 π u, v⟫_ℂ = ⟪u, permL2 π⁻¹ v⟫_ℂ := by
  simpa only [permL2_symm] using (permL2 π).inner_map_eq_flip u v

private theorem integral_smul_permL2 (π : Equiv.Perm (Fin N)) (a : Config N → ℝ)
    (u : L2ManyBody N q) :
    (∫ X, a X • permL2 π u X) = permSpin π (∫ X, a (permConfig π X) • u X) := by
  let e := permConfig π
  have h := (volume_preserving_permConfig π).quasiMeasurePreserving.ae (permL2_ae π u)
  calc
    _ = ∫ X, a (e X) • permL2 π u (e X) :=
      ((volume_preserving_permConfig π).integral_comp e.toHomeomorph.measurableEmbedding _).symm
    _ = ∫ X, (permSpin π) (a (e X) • u X) := by
      apply integral_congr_ae
      filter_upwards [h] with X hx
      change permL2 π u (e X) = permSpin π (u (permConfig π⁻¹ (e X))) at hx
      rw [← permConfig_symm] at hx
      change permL2 π u (e X) = permSpin π (u (e.symm (e X))) at hx
      rw [e.symm_apply_apply] at hx
      rw [hx]
      exact
        (((permSpin π).toContinuousLinearEquiv.restrictScalars ℝ).map_smul (a (e X)) (u X)).symm
    _ = _ := (permSpin π).toLinearIsometry.integral_comp_comm _

theorem HasWeakPartialDeriv.perm {u g : L2ManyBody N q} {k : Fin N × Fin 3}
    (hg : HasWeakPartialDeriv u g k) (π : Equiv.Perm (Fin N)) :
    HasWeakPartialDeriv (permL2 π u) (permL2 π g) (π k.1, k.2) := by
  intro φ hf hs
  let e := permConfig π
  have he := hg (φ ∘ e) (hf.comp e.toContinuousLinearEquiv.contDiff) (hs.comp_homeomorph e.toHomeomorph)
  have hd (X : Config N) : fderiv ℝ (φ ∘ e) X (EuclideanSpace.single k 1) =
      fderiv ℝ φ (e X) (EuclideanSpace.single (π k.1,k.2) 1) := by
    change fderiv ℝ (φ ∘ e.toContinuousLinearEquiv) X _ = _
    rw [fderiv_comp _ (hf.differentiable (by simp) _) e.toContinuousLinearEquiv.differentiableAt]
    change fderiv ℝ φ (e X) ((fderiv ℝ e.toContinuousLinearEquiv X) _) = _
    rw [e.toContinuousLinearEquiv.fderiv]
    congr 1
    exact LinearIsometryEquiv.piLpCongrLeft_single (π.prodCongr (Equiv.refl (Fin 3))) k (1 : ℝ)
  simp_rw [hd] at he
  rw [integral_smul_permL2, integral_smul_permL2, he, map_neg]
  rfl

private def permH1Value (π : Equiv.Perm (Fin N)) (u : SobolevH1 N q) : SobolevH1 N q :=
  SobolevH1.ofWeakDeriv (permL2 π (SobolevH1.toL2 u))
    (fun k => permL2 π (SobolevH1.weakDeriv (π⁻¹ k.1, k.2) u)) fun k => by
      simpa using (u.hasWeakPartialDeriv (π⁻¹ k.1,k.2)).perm π

private theorem permH1Value_grad (π : Equiv.Perm (Fin N)) (u : SobolevH1 N q) :
    (permH1Value π u).gradNormSq = u.gradNormSq := by
  unfold SobolevH1.gradNormSq
  change (∑ k : Fin N × Fin 3, ‖permL2 π (SobolevH1.weakDeriv (π⁻¹ k.1,k.2) u)‖^2) = _
  simp only [LinearIsometryEquiv.norm_map]
  exact Fintype.sum_equiv (π⁻¹.prodCongr (Equiv.refl (Fin 3))) _ _ fun _ => rfl

def permH1 (π : Equiv.Perm (Fin N)) : SobolevH1 N q ≃ₗᵢ[ℂ] SobolevH1 N q where
  toFun := permH1Value π
  invFun := permH1Value π⁻¹
  map_add' u v := SobolevH1.toL2_injective (by change permL2 π (SobolevH1.toL2 (u + v)) = _; simp [permH1Value])
  map_smul' c u := SobolevH1.toL2_injective (by change permL2 π (SobolevH1.toL2 (c • u)) = _; simp [permH1Value])
  left_inv u := SobolevH1.toL2_injective ((permL2 π).symm_apply_apply (SobolevH1.toL2 u))
  right_inv u := SobolevH1.toL2_injective ((permL2 π).apply_symm_apply (SobolevH1.toL2 u))
  norm_map' u := by
    have he := (permH1Value π u).norm_sq
    change ‖permH1Value π u‖ ^ 2 = ‖permL2 π (SobolevH1.toL2 u)‖ ^ 2 + (permH1Value π u).gradNormSq at he
    rw [permH1Value_grad, LinearIsometryEquiv.norm_map] at he
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (he.trans u.norm_sq.symm)

@[simp] theorem permH1_toL2 (π : Equiv.Perm (Fin N)) (u : SobolevH1 N q) :
    SobolevH1.toL2 (permH1 π u) = permL2 π (SobolevH1.toL2 u) := by rfl

@[simp] theorem permH1_weakDeriv (π : Equiv.Perm (Fin N)) (u : SobolevH1 N q) (i : Fin N) (b : Fin 3) :
    SobolevH1.weakDeriv (π i,b) (permH1 π u) = permL2 π (SobolevH1.weakDeriv (i,b) u) := by
  change permL2 π (SobolevH1.weakDeriv (π⁻¹ (π i),b) u) = _
  simp

@[simp] theorem permH1_gradNormSq (π : Equiv.Perm (Fin N)) (u : SobolevH1 N q) :
    (permH1 π u).gradNormSq = u.gradNormSq := permH1Value_grad _ _

@[simp] theorem permH1_one : permH1 (N := N) (q := q) 1 = LinearIsometryEquiv.refl ℂ _ := by
  apply LinearIsometryEquiv.ext
  intro u
  apply SobolevH1.toL2_injective
  simp

theorem permH1_mul (π τ : Equiv.Perm (Fin N)) :
    permH1 (q := q) (π * τ) = (permH1 τ).trans (permH1 π) := by
  apply LinearIsometryEquiv.ext
  intro u
  apply SobolevH1.toL2_injective
  simp [permL2_mul]

@[simp] theorem permH1_symm (π : Equiv.Perm (Fin N)) : (permH1 (q := q) π).symm = permH1 π⁻¹ :=
  LinearIsometryEquiv.ext fun _ => rfl

section Averaging

private abbrev signC (π : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)

private theorem signC_mul (π τ : Equiv.Perm (Fin N)) : signC (π * τ) = signC π * signC τ := by
  simp [signC, Equiv.Perm.sign_mul]

private theorem signC_cases (π : Equiv.Perm (Fin N)) : signC π = 1 ∨ signC π = -1 := by
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign π).isUnit with h | h <;> simp [signC, h]

private theorem signC_sq (π : Equiv.Perm (Fin N)) : signC π * signC π = 1 := by
  rcases signC_cases π with h | h <;> simp [h]

private theorem norm_signC (π : Equiv.Perm (Fin N)) : ‖signC π‖ = 1 := by
  rcases signC_cases π with h | h <;> simp [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (U : Equiv.Perm (Fin N) → E ≃ₗᵢ[ℂ] E)

/-- The sign-weighted group average, shared by both Hilbert spaces. -/
private def signedAverage : E →L[ℂ] E :=
  (N.factorial : ℂ)⁻¹ • ∑ π, signC π • (U π).toContinuousLinearEquiv.toContinuousLinearMap

private theorem signedAverage_apply (x : E) :
    signedAverage U x = (N.factorial : ℂ)⁻¹ • ∑ π, signC π • U π x := by
  simp [signedAverage, sum_apply]

private theorem signedAverage_perm
    (hm : ∀ π τ, U (π * τ) = (U τ).trans (U π)) (π : Equiv.Perm (Fin N)) (x : E) :
    U π (signedAverage U x) = signC π • signedAverage U x := by
  rw [signedAverage_apply, map_smul, map_sum, smul_comm (signC π)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft π)
  intro τ
  change U π (signC τ • U τ x) = signC π • signC (π * τ) • U (π * τ) x
  rw [map_smul, hm, signC_mul, smul_smul, ← mul_assoc, signC_sq, one_mul]
  rfl

private theorem signedAverage_fix (x : E) (hx : ∀ π, U π x = signC π • x) :
    signedAverage U x = x := by
  simp only [signedAverage_apply, hx, smul_smul, signC_sq, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast N.factorial_ne_zero), one_smul]

private theorem signedAverage_norm : ‖signedAverage U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [signedAverage_apply, norm_smul, norm_inv, Complex.norm_natCast, one_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  simp only [norm_smul, norm_signC, one_mul, LinearIsometryEquiv.norm_map, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast N.factorial_ne_zero), one_mul]

end Averaging

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (U : Equiv.Perm (Fin N) → E ≃ₗᵢ[ℂ] E)

private theorem signedAverage_inner (hi : ∀ π x y, ⟪U π x,y⟫_ℂ = ⟪x,U π⁻¹ y⟫_ℂ) (x y : E) :
    ⟪signedAverage U x,y⟫_ℂ = ⟪x,signedAverage U y⟫_ℂ := by
  simp only [signedAverage_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    map_inv₀, map_natCast]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv _)
  intro π
  simp [signC, hi, Equiv.Perm.sign_inv]

end Inner

def antisymProjL2 : L2ManyBody N q →L[ℂ] L2ManyBody N q := signedAverage permL2
def antisymProjH1 : SobolevH1 N q →L[ℂ] SobolevH1 N q := signedAverage (E := SobolevH1 N q) (N := N) (permH1 (q := q))

theorem antisymProjL2_apply (u : L2ManyBody N q) :
    antisymProjL2 u = (N.factorial : ℂ)⁻¹ • ∑ π, ((Equiv.Perm.sign π : ℤ) : ℂ) • permL2 π u :=
  signedAverage_apply _ _

theorem antisymProjH1_apply (u : SobolevH1 N q) :
    antisymProjH1 u = (N.factorial : ℂ)⁻¹ • ∑ π, ((Equiv.Perm.sign π : ℤ) : ℂ) • permH1 π u :=
  signedAverage_apply (N := N) (E := SobolevH1 N q) (permH1 (q := q)) u

theorem antisymProjL2_perm (π : Equiv.Perm (Fin N)) (u : L2ManyBody N q) :
    permL2 π (antisymProjL2 u) = ((Equiv.Perm.sign π : ℤ) : ℂ) • antisymProjL2 u :=
  signedAverage_perm _ permL2_mul _ _

theorem antisymProjH1_perm (π : Equiv.Perm (Fin N)) (u : SobolevH1 N q) :
    permH1 π (antisymProjH1 u) = ((Equiv.Perm.sign π : ℤ) : ℂ) • antisymProjH1 u :=
  signedAverage_perm (N := N) (E := SobolevH1 N q) (permH1 (q := q)) permH1_mul _ _

theorem antisymProjL2_idempotent :
    antisymProjL2 (N := N) (q := q) ∘L antisymProjL2 = antisymProjL2 :=
  ContinuousLinearMap.ext fun u => signedAverage_fix _ _ fun π => antisymProjL2_perm π u

theorem antisymProjH1_idempotent :
    antisymProjH1 (N := N) (q := q) ∘L antisymProjH1 = antisymProjH1 :=
  ContinuousLinearMap.ext fun u => signedAverage_fix (N := N) (E := SobolevH1 N q)
    (permH1 (q := q)) _ fun π => antisymProjH1_perm π u

theorem antisymProjL2_selfAdjoint (u v : L2ManyBody N q) :
    ⟪antisymProjL2 u,v⟫_ℂ = ⟪u,antisymProjL2 v⟫_ℂ := signedAverage_inner _ permL2_inner _ _

set_option maxHeartbeats 800000 in
theorem antisymProjH1_selfAdjoint (u v : SobolevH1 N q) :
    ⟪antisymProjH1 u,v⟫_ℂ = ⟪u,antisymProjH1 v⟫_ℂ :=
  signedAverage_inner (N := N) (E := SobolevH1 N q) (permH1 (q := q))
    (fun π x y => by simpa only [permH1_symm] using (permH1 (q := q) π).inner_map_eq_flip x y) u v

theorem antisymProjL2_norm_le_one : ‖antisymProjL2 (N := N) (q := q)‖ ≤ 1 := signedAverage_norm _
theorem antisymProjH1_norm_le_one : ‖antisymProjH1 (N := N) (q := q)‖ ≤ 1 :=
  signedAverage_norm (N := N) (E := SobolevH1 N q) (permH1 (q := q))

@[simp] theorem antisymProjH1_toL2 (u : SobolevH1 N q) :
    SobolevH1.toL2 (antisymProjH1 u) = antisymProjL2 (SobolevH1.toL2 u) := by
  simp [antisymProjL2_apply, antisymProjH1_apply]

@[expose] def antisymFn (f : Config N → SpinSpace N q) (X : Config N) : SpinSpace N q :=
  (N.factorial : ℂ)⁻¹ • ∑ π, ((Equiv.Perm.sign π : ℤ) : ℂ) • permFn π f X

theorem antisymFn_smoothCompact {f : Config N → SpinSpace N q}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (antisymFn f) ∧ HasCompactSupport (antisymFn f) := by
  constructor
  · exact (contDiff_const (c := (N.factorial : ℂ)⁻¹)).smul (ContDiff.sum fun π _ =>
      (contDiff_const (c := signC π)).smul (permFn_smoothCompact π hf hs).1)
  · have h := HasCompactSupport.finset_sum (s := Finset.univ)
          (f := fun π => signC π • permFn π f) fun π _ =>
            (permFn_smoothCompact π hf hs).2.comp_left (smul_zero (signC π))
    change HasCompactSupport (fun X => (N.factorial : ℂ)⁻¹ • ∑ π, signC π • permFn π f X)
    simpa only [Function.comp_def, Finset.sum_apply, Pi.smul_apply] using
      h.comp_left (show (N.factorial : ℂ)⁻¹ • (0 : SpinSpace N q) = 0 from smul_zero _)

theorem antisymProjL2_ae {f : Config N → SpinSpace N q} {u : L2ManyBody N q}
    (hu : ⇑u =ᵐ[volume] f) : ⇑(antisymProjL2 u) =ᵐ[volume] antisymFn f := by
  rw [antisymProjL2_apply]
  let w (π : Equiv.Perm (Fin N)) := signC π • permL2 π u
  have h (π : Equiv.Perm (Fin N)) : ⇑(w π) =ᵐ[volume] signC π • permFn π f :=
    (Lp.coeFn_smul _ _).trans (((permL2_ae π u).trans (permFn_congr π hu)).mono
      fun X hx => congrArg (signC π • ·) hx)
  have hh := (Lp.coeFn_finsetSum Finset.univ w).trans (eventuallyEq_sum fun π _ => h π)
  filter_upwards [Lp.coeFn_smul (N.factorial : ℂ)⁻¹ (∑ π, w π), hh] with X ha hb
  change ((N.factorial : ℂ)⁻¹ • ∑ π, w π) X = _
  rw [ha, Pi.smul_apply, hb]
  simp [antisymFn, Finset.sum_apply]

theorem ofSmoothCompact_antisymFn (f : Config N → SpinSpace N q)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    SobolevH1.ofSmoothCompact (antisymFn f) (antisymFn_smoothCompact hf hs).1 (antisymFn_smoothCompact hf hs).2 =
      antisymProjH1 (SobolevH1.ofSmoothCompact f hf hs) := by
  apply SobolevH1.toL2_injective
  rw [antisymProjH1_toL2]
  exact Lp.ext ((SobolevH1.ofSmoothCompact_toL2_ae _ _ _).trans
    (antisymProjL2_ae (SobolevH1.ofSmoothCompact_toL2_ae _ _ _)).symm)

private theorem range_eq_ker_id_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) (h : P ∘L P = P) : Set.range P = ((ContinuousLinearMap.id ℂ E - P).ker : Set E) := by
  ext x
  change (∃ y, P y = x) ↔ x - P x = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨y,rfl⟩
    exact (DFunLike.congr_fun h y).symm
  · intro hx
    exact ⟨x,hx.symm⟩

theorem isClosed_range_antisymProjL2 : IsClosed (Set.range (antisymProjL2 (N := N) (q := q))) := by
  rw [range_eq_ker_id_sub _ antisymProjL2_idempotent]
  exact ContinuousLinearMap.isClosed_ker _

theorem isClosed_range_antisymProjH1 : IsClosed (Set.range (antisymProjH1 (N := N) (q := q))) := by
  rw [range_eq_ker_id_sub _ antisymProjH1_idempotent]
  exact ContinuousLinearMap.isClosed_ker _

def L2AsSubmodule (N q : ℕ) : Submodule ℂ (L2ManyBody N q) := (antisymProjL2.toLinearMap).range
def H1AsSubmodule (N q : ℕ) : Submodule ℂ (SobolevH1 N q) := (antisymProjH1.toLinearMap).range

abbrev L2As (N q : ℕ) := ↥(L2AsSubmodule N q)
abbrev H1As (N q : ℕ) := ↥(H1AsSubmodule N q)

instance instInnerProductSpaceL2As : InnerProductSpace ℂ (L2As N q) := (L2AsSubmodule N q).innerProductSpace
instance instInnerProductSpaceH1As : InnerProductSpace ℂ (H1As N q) := (H1AsSubmodule N q).innerProductSpace

instance instCompleteSpaceL2As : CompleteSpace (L2As N q) := isClosed_range_antisymProjL2.completeSpace_coe
instance instCompleteSpaceH1As : CompleteSpace (H1As N q) := isClosed_range_antisymProjH1.completeSpace_coe

theorem mem_L2AsSubmodule_iff (u : L2ManyBody N q) : u ∈ L2AsSubmodule N q ↔
    ∀ π, permL2 π u = ((Equiv.Perm.sign π : ℤ) : ℂ) • u := by
  constructor
  · rintro ⟨v,rfl⟩ π
    exact antisymProjL2_perm π v
  · intro h
    exact ⟨u,signedAverage_fix _ _ h⟩

theorem mem_H1AsSubmodule_iff (u : SobolevH1 N q) : u ∈ H1AsSubmodule N q ↔
    ∀ π, permH1 π u = ((Equiv.Perm.sign π : ℤ) : ℂ) • u := by
  constructor
  · rintro ⟨v,rfl⟩ π
    exact antisymProjH1_perm π v
  · intro h
    exact ⟨u,signedAverage_fix (N := N) (E := SobolevH1 N q) (permH1 (q := q)) _ h⟩

namespace H1As

def toSobolevH1 : H1As N q →L[ℂ] SobolevH1 N q := (H1AsSubmodule N q).subtypeL
def toL2 : H1As N q →L[ℂ] L2ManyBody N q := SobolevH1.toL2.comp toSobolevH1

def toL2As : H1As N q →L[ℂ] L2As N q :=
  toL2.codRestrict (L2AsSubmodule N q) fun u => by
    obtain ⟨v,hv⟩ := u.property
    exact ⟨SobolevH1.toL2 v, (antisymProjH1_toL2 v).symm.trans (congrArg SobolevH1.toL2 hv)⟩

@[simp] theorem toSobolevH1_apply (u : H1As N q) : toSobolevH1 u = u.val := by rfl

@[simp] theorem toL2_apply (u : H1As N q) : toL2 u = SobolevH1.toL2 u.val := by rfl

@[simp] theorem toL2As_val (u : H1As N q) : (toL2As u).val = toL2 u := by rfl

theorem toL2As_injective : Function.Injective (toL2As (N := N) (q := q)) :=
  fun _ _ h => Subtype.ext (SobolevH1.toL2_injective (congrArg Subtype.val h))

end H1As

theorem dense_H1As_in_L2As : Dense (Set.range (H1As.toL2As (N := N) (q := q))) := by
  let P := antisymProjL2 (N := N) (q := q)
  let f : L2ManyBody N q → L2As N q := fun u => ⟨P u, ⟨u,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,y,hy⟩
    exact ⟨y,Subtype.ext hy⟩
  have hd := hf.denseRange.comp (show DenseRange SobolevH1.toL2 from dense_H1_in_L2)
    (P.continuous.subtype_mk _)
  apply hd.mono
  rintro _ ⟨v,rfl⟩
  exact ⟨⟨antisymProjH1 v, ⟨v,rfl⟩⟩,Subtype.ext (antisymProjH1_toL2 v)⟩

section Marginal

variable {n : ℕ}

@[expose] def marginalDensityFun (Ψ : L2As (n + 1) q) (x : Pos3) : ℝ :=
  ((n+1 : ℕ) : ℝ) * ∫ Y : Config n, ‖Ψ.val ((Config.equivSplit 0).symm (x,Y))‖ ^ 2

theorem marginalDensityFun_congr_ae (Ψ : L2As (n+1) q) {f : Config (n+1) → SpinSpace (n+1) q}
    (hf : ⇑Ψ.val =ᵐ[volume] f) : marginalDensityFun Ψ =ᵐ[volume]
      fun x => ((n+1 : ℕ) : ℝ) * ∫ Y, ‖f ((Config.equivSplit 0).symm (x,Y))‖ ^ 2 :=
  (Config.ae_marginal_norm_sq_eq 0 hf).mono fun _ hx => congrArg (((n+1 : ℕ) : ℝ) * ·) hx

theorem marginalDensityFun_nonneg (Ψ : L2As (n+1) q) (x : Pos3) : 0 ≤ marginalDensityFun Ψ x := by
  unfold marginalDensityFun
  positivity

/-- Fubini in the coordinates of particle zero, with the particle count included. -/
private theorem weighted_split (Ψ : L2As (n+1) q) (h : Pos3 → ℝ)
    (hi : Integrable (fun X => h (particlePos 0 X) * ‖Ψ.val X‖ ^ 2)) :
    Integrable (fun x => h x * marginalDensityFun Ψ x) ∧
      ((n+1 : ℕ) : ℝ) * (∫ X, h (particlePos 0 X) * ‖Ψ.val X‖ ^ 2) =
        ∫ x, h x * marginalDensityFun Ψ x := by
  let e := Config.equivSplit (n := n) 0
  let F := fun (X : Config (n+1)) => h (particlePos 0 X) * ‖Ψ.val X‖ ^ 2
  have hp := (Config.volume_preserving_equivSplit (n := n) 0).symm
  have hi' : Integrable (F ∘ e.symm) (volume.prod volume) := (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  have hpos (x : Pos3) (Y : Config n) : particlePos 0 (e.symm (x,Y)) = x := by
    rw [← Config.equivSplit_fst]
    exact congrArg Prod.fst (e.apply_symm_apply (x,Y))
  have hf (x : Pos3) : ((n+1 : ℕ) : ℝ) * (∫ Y, (F ∘ e.symm) (x,Y)) = h x * marginalDensityFun Ψ x := by
    simp only [Function.comp_apply, F, hpos, integral_const_mul, marginalDensityFun, e]
    ring
  constructor
  · exact (hi'.integral_prod_left.const_mul ((n+1 : ℕ) : ℝ)).congr (.of_forall hf)
  · change _ * (∫ X, F X) = _
    rw [← hp.integral_comp' F]
    change _ * (∫ p, (F ∘ e.symm) p ∂volume.prod volume) = _
    rw [integral_prod (F ∘ e.symm) hi', ← integral_const_mul]
    exact integral_congr_ae (.of_forall hf)

private theorem integrable_norm_sq (Ψ : L2As (n+1) q) : Integrable (fun X => ‖Ψ.val X‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Ψ.val)).mp (Lp.memLp Ψ.val)

theorem marginalDensityFun_integrable (Ψ : L2As (n+1) q) : Integrable (marginalDensityFun Ψ) := by
  simpa using (weighted_split Ψ (fun _ => 1) (by simpa using integrable_norm_sq Ψ)).1

def marginalDensity (Ψ : L2As (n+1) q) : Lp ℝ 1 (volume : Measure Pos3) :=
  (marginalDensityFun_integrable Ψ).toL1 _

theorem marginalDensity_ae (Ψ : L2As (n+1) q) : ⇑(marginalDensity Ψ) =ᵐ[volume] marginalDensityFun Ψ :=
  (marginalDensityFun_integrable Ψ).coeFn_toL1

theorem marginalDensity_nonneg (Ψ : L2As (n+1) q) : ∀ᵐ x ∂volume, 0 ≤ marginalDensity Ψ x :=
  (marginalDensity_ae Ψ).mono fun x hx => hx ▸ marginalDensityFun_nonneg Ψ x

theorem marginalDensity_integral (Ψ : L2As (n+1) q) :
    ∫ x, marginalDensityFun Ψ x = ((n+1 : ℕ) : ℝ) * ‖Ψ‖ ^ 2 := by
  have H := (weighted_split Ψ (fun _ => 1) (by simpa using integrable_norm_sq Ψ)).2.symm
  simp only [one_mul] at H
  rw [H]
  congr 1
  have h := L2.inner_def (𝕜 := ℂ) Ψ.val Ψ.val
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  exact_mod_cast h.symm

theorem integral_marginalDensity (Ψ : L2As (n+1) q) :
    ∫ x, marginalDensity Ψ x = ((n+1 : ℕ) : ℝ) * ‖Ψ‖ ^ 2 :=
  (integral_congr_ae (marginalDensity_ae Ψ)).trans (marginalDensity_integral Ψ)

private theorem norm_permConfig_ae (Ψ : L2As N q) (π : Equiv.Perm (Fin N)) :
    ∀ᵐ X ∂volume, ‖Ψ.val (permConfig π⁻¹ X)‖ = ‖Ψ.val X‖ := by
  have he := (mem_L2AsSubmodule_iff Ψ.val).mp Ψ.property π
  have ha := permL2_ae π Ψ.val
  rw [he] at ha
  filter_upwards [ha, Lp.coeFn_smul (signC π) Ψ.val] with X h₁ h₂
  change _ = permSpin π (Ψ.val (permConfig π⁻¹ X)) at h₁
  have hn := congrArg norm (h₂.symm.trans h₁)
  simpa only [Pi.smul_apply, norm_smul, norm_signC, one_mul, LinearIsometryEquiv.norm_map] using hn.symm

theorem oneBodyPotential_pairing_eq_density_integral (Ψ : L2As (n+1) q) (h : Pos3 → ℝ)
    (_hh : Measurable h) (hi : ∀ j : Fin (n+1), Integrable (fun X => h (particlePos j X) * ‖Ψ.val X‖ ^ 2)) :
    Integrable (fun x => h x * marginalDensityFun Ψ x) ∧
    ∑ j : Fin (n+1), (∫ X, h (particlePos j X) * ‖Ψ.val X‖ ^ 2) = ∫ x, h x * marginalDensityFun Ψ x := by
  let F := fun (j : Fin (n+1)) (X : Config (n+1)) => h (particlePos j X) * ‖Ψ.val X‖ ^ 2
  have he (j : Fin (n+1)) : (∫ X, F j X) = ∫ X, F 0 X := by
    let π := Equiv.swap 0 j
    have hpos (X : Config (n+1)) : particlePos j (permConfig π⁻¹ X) = particlePos 0 X := by
      ext b
      simp [π]
    rw [← (volume_preserving_permConfig π⁻¹).integral_comp (permConfig π⁻¹).toHomeomorph.measurableEmbedding (F j)]
    apply integral_congr_ae
    filter_upwards [norm_permConfig_ae Ψ π] with X hx
    simp only [F, hpos, hx]
  refine ⟨(weighted_split Ψ h (hi 0)).1, ?_⟩
  change (∑ j, ∫ X, F j X) = _
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (weighted_split Ψ h (hi 0)).2

end Marginal

end FormalChemPDE
