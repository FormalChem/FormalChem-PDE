/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.PeriodicSpectrum
public import FormalChemPDE.Periodic.PeriodicGibbs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import all FormalChemPDE.Periodic.PeriodicManyBody
import all FormalChemPDE.Periodic.PeriodicGibbs
import all FormalChemPDE.Periodic.PeriodicSpectrum

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

/-- Conditional states retain the spin of the distinguished particle. -/
abbrev ActiveFiberH (ι : Type*) (n q : ℕ) :=
  lp (fun _ : ι × Fin q => L2AsTorus n q) 2

/-- The spin-resolved fiber at one position. Only the strictly positive weights enter its index. -/
def normalizedActiveFiber {ι : Type*} {n q : ℕ} (t : ι → ℝ)
    (ψ : ι → Fin q → L2AsTorus n q) (ρ : ℝ) (hρ : 0 < ρ)
    (hmass : ∑' a : {a : ι // 0 < t a} × Fin q,
      ((n+1 : ℕ) : ℝ) * t a.1.val * ‖ψ a.1.val a.2‖^2 = ρ) :
    ActiveFiberH {a : ι // 0 < t a} n q := by
  let e (a : {a : ι // 0 < t a} × Fin q) := ((n+1 : ℕ) : ℝ) * t a.1.val * ‖ψ a.1.val a.2‖^2
  have hs : Summable e := by
    by_contra h
    exact hρ.ne' (hmass.symm.trans (tsum_eq_zero_of_not_summable h))
  let F (a : {a : ι // 0 < t a} × Fin q) :=
    ((Real.sqrt (((n+1 : ℕ) : ℝ) * t a.1.val) / Real.sqrt ρ : ℝ) : ℂ) • ψ a.1.val a.2
  refine ⟨F, (memℓp_gen_iff (by norm_num)).mpr ?_⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  apply (hs.div_const ρ).congr
  intro a
  have ha := a.1.property.le
  simp only [F,e,norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow, div_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) ha), Real.sq_sqrt hρ.le]
  ring

theorem normalizedActiveFiber_norm {ι : Type*} {n q : ℕ} (t : ι → ℝ)
    (ψ : ι → Fin q → L2AsTorus n q) (ρ : ℝ) (hρ : 0 < ρ)
    (hmass : ∑' a : {a : ι // 0 < t a} × Fin q,
      ((n+1 : ℕ) : ℝ) * t a.1.val * ‖ψ a.1.val a.2‖^2 = ρ) :
    ‖normalizedActiveFiber t ψ ρ hρ hmass‖ = 1 := by
  let f := normalizedActiveFiber t ψ ρ hρ hmass
  have h := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have he (a : {a : ι // 0 < t a} × Fin q) : ‖f a‖^2 =
      (((n+1 : ℕ) : ℝ) * t a.1.val * ‖ψ a.1.val a.2‖^2)/ρ := by
    have ha := a.1.property.le
    change ‖((Real.sqrt (((n+1 : ℕ) : ℝ) * t a.1.val) / Real.sqrt ρ : ℝ) : ℂ) • ψ a.1.val a.2‖^2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),mul_pow,div_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) ha),Real.sq_sqrt hρ.le]
    ring
  simp only [he,tsum_div_const,hmass,div_self hρ.ne'] at h
  change ‖f‖ = 1
  nlinarith only [h,norm_nonneg f]

/-- Project a first-coordinate slice to one fixed spin, retaining all spectator spins. -/
def spinSliceComponent {n q : ℕ} (σ : Fin q) : SliceL2 n q →L[ℂ] L2Torus3N n q :=
  ((PiLp.proj 2 (fun _ : Fin q => SpinSpace n q) σ).comp
    (spinSpaceSplit (n:=n) (q:=q) 0).toContinuousLinearMap).compLpL 2 _

theorem spinSliceComponent_norm_sq {n q : ℕ} (f : SliceL2 n q) :
    ∑ σ : Fin q, ‖spinSliceComponent σ f‖^2 = ‖f‖^2 := by
  let S := spinSpaceSplit (n:=n) (q:=q) 0
  have he (σ : Fin q) : ⇑(spinSliceComponent σ f) =ᵐ[lebesgueTorus3N n] fun Y => S (f Y) σ :=
    ((PiLp.proj 2 (fun _ : Fin q => SpinSpace n q) σ).comp S.toContinuousLinearMap).coeFn_compLpL f
  rw [← integral_sq_norm_complexLp2 f]
  simp_rw [← integral_sq_norm_complexLp2 (spinSliceComponent _ f)]
  rw [← integral_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (spinSliceComponent i f))).mp
      (Lp.memLp (spinSliceComponent i f))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with Y hY
  simp only [hY, ← PiLp.norm_sq_eq_of_L2, S.norm_map]

/-- Almost every distinguished position has an actual spectator L² slice. Splitting off
the distinguished spin recovers its contribution to the physical density. -/
theorem ae_physical_spin_slice {n q : ℕ} (ψ : L2AsTorus (n+1) q) :
    ∀ᵐ x ∂lebesgueTorus3, ∃ f : SliceL2 n q,
      (⇑f =ᵐ[lebesgueTorus3N n] fun Y => ψ.toL2 ((torusSplit 0).symm (x,Y))) ∧
      ((n+1:ℕ):ℝ) * (∑ σ : Fin q, ‖spinSliceComponent σ f‖^2) = periodicDensity ψ x := by
  let e := (torusSplit (n:=n) 0).symm
  let F (z : Torus3 × Torus3N n) := ψ.toL2 (e z)
  have hF : StronglyMeasurable F := (Lp.stronglyMeasurable ψ.toL2).comp_measurable e.measurable
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ.toL2)).mp (Lp.memLp _)
  have hp := (measurePreserving_torusSplit (n:=n) 0).symm.integrable_comp_of_integrable hi
  have hx : ∀ᵐ x ∂lebesgueTorus3, Integrable (fun Y => ‖F (x,Y)‖^2) (lebesgueTorus3N n) :=
    ((integrable_prod_iff (hF.norm.pow 2).aestronglyMeasurable).mp hp).1
  filter_upwards [hx] with x h
  have hmem : MemLp (fun Y => F (x,Y)) 2 (lebesgueTorus3N n) :=
    (memLp_two_iff_integrable_sq_norm (hF.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h
  let f := hmem.toLp _
  have hf : ⇑f =ᵐ[lebesgueTorus3N n] fun Y => F (x,Y) := hmem.coeFn_toLp
  refine ⟨f,hf,?_⟩
  rw [spinSliceComponent_norm_sq,← integral_sq_norm_complexLp2]
  exact congrArg (((n+1:ℕ):ℝ) * ·) (integral_congr_ae (hf.mono fun Y hy => congrArg (fun z => ‖z‖^2) hy))

private theorem permute_spin_coordinates_ae {n q : ℕ} (f : L2Torus3N n q) (π : Equiv.Perm (Fin n)) :
    ∀ᵐ X ∂lebesgueTorus3N n, ∀ σ, torusPermL2 ℂ π f X σ = f (X ∘ π) (σ ∘ π) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Torus3) π.symm
  have he (X : Torus3N n) : e X = X ∘ π := by
    funext l
    simpa only [e,Function.comp_apply,π.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => Torus3) π.symm X (π l)
  filter_upwards [torusPermL2_ae π f] with X h σ
  change torusPermL2 ℂ π f X = spinPerm π (f (e X)) at h
  rw [h,he]
  rfl

private theorem insert_spectator_perm {α : Type*} {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : α) (Y : Fin n → α) :
    (0 : Fin (n+1)).insertNth x Y ∘ π.extendDomain (finSuccAboveEquiv 0) =
      (0 : Fin (n+1)).insertNth x (Y ∘ π) := by
  funext j
  refine (0 : Fin (n+1)).succAboveCases ?_ (fun k => ?_) j
  · simp only [Function.comp_apply,π.extendDomain_apply_not_subtype (finSuccAboveEquiv 0) (not_not_intro rfl),
      Fin.insertNth_apply_same]
  · have he := π.extendDomain_apply_image (finSuccAboveEquiv 0) k
    change π.extendDomain (finSuccAboveEquiv 0) ((0:Fin (n+1)).succAbove k) = (0:Fin (n+1)).succAbove (π k) at he
    simp only [Function.comp_apply,he,Fin.insertNth_apply_succAbove]

/-- The spin-resolved physical slices lie in the antisymmetric Hilbert space on the
spectator particles even when the input has only L² regularity. -/
theorem ae_antisymmetric_spin_slices {n q : ℕ} (ψ : L2AsTorus (n+1) q) :
    ∀ᵐ x ∂lebesgueTorus3, ∃ f : Fin q → L2AsTorus n q,
      (∀ σ, ∀ᵐ Y ∂lebesgueTorus3N n, ∀ τ, (f σ).val Y τ =
        ψ.toL2 ((torusSplit 0).symm (x,Y)) ((0:Fin (n+1)).insertNth σ τ)) ∧
      ((n+1:ℕ):ℝ) * (∑ σ : Fin q, ‖f σ‖^2) = periodicDensity ψ x := by
  classical
  let μ := lebesgueTorus3N n
  let ins (x : Torus3) (Y : Torus3N n) := (0 : Fin (n+1)).insertNth (α:=fun _ => Torus3) x Y
  have hπ (π : Equiv.Perm (Fin n)) : ∀ᵐ x ∂lebesgueTorus3, ∀ᵐ Y ∂μ,
      ∀ s : Fin (n+1) → Fin q, ψ.val (ins x (Y ∘ π)) (s ∘ π.extendDomain (finSuccAboveEquiv 0)) =
        ((Equiv.Perm.sign π : ℤ):ℂ) * ψ.val (ins x Y) s := by
    let π' := π.extendDomain (finSuccAboveEquiv 0)
    have hp := permute_spin_coordinates_ae ψ.val π'
    rw [(mem_antisymmetric_iff _).mp ψ.property π'] at hp
    have hh : ∀ᵐ X ∂lebesgueTorus3N (n+1), ∀ s, ψ.val (X ∘ π') (s ∘ π') =
        ((Equiv.Perm.sign π : ℤ):ℂ) * ψ.val X s := by
      filter_upwards [hp,Lp.coeFn_smul ((Equiv.Perm.sign π' : ℤ):ℂ) ψ.val] with X h hs s
      rw [← h,hs]; simp only [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,π',Equiv.Perm.sign_extendDomain]
    have hpair := (measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae hh
    have hxy := Measure.ae_ae_of_ae_prod hpair
    filter_upwards [hxy] with x hx
    filter_upwards [hx] with Y h s
    have hv := h s
    change ψ.val (((0:Fin (n+1)).insertNth (α:=fun _ => Torus3) x Y) ∘ π') (s ∘ π') =
      ((Equiv.Perm.sign π : ℤ):ℂ) * ψ.val (ins x Y) s at hv
    rw [show ((0:Fin (n+1)).insertNth (α:=fun _ => Torus3) x Y) ∘ π' = ins x (Y ∘ π) from
      insert_spectator_perm π x Y] at hv
    exact hv
  filter_upwards [ae_physical_spin_slice ψ,ae_all_iff.mpr hπ] with x h hπx
  obtain ⟨g,hg,hmass⟩ := h
  let f (σ : Fin q) := spinSliceComponent σ g
  have hf (σ : Fin q) : ∀ᵐ Y ∂μ, ∀ τ, f σ Y τ = ψ.toL2 (ins x Y) ((0:Fin (n+1)).insertNth σ τ) := by
    have hs := ((PiLp.proj 2 (fun _ : Fin q => SpinSpace n q) σ).comp
      (spinSpaceSplit (n:=n) (q:=q) 0).toContinuousLinearMap).coeFn_compLpL (p:=2) g
    filter_upwards [hs,hg] with Y hy hy' τ
    change f σ Y = (spinSpaceSplit 0 (g Y)) σ at hy
    rw [hy,hy']; rfl
  have ha (σ : Fin q) : f σ ∈ antisymmetricL2TorusSubspace ℂ n q := by
    apply (mem_antisymmetric_iff _).mpr
    intro π
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Torus3) π.symm
    have he (Y : Torus3N n) : e Y = Y ∘ π := by
      funext l
      simpa only [e,Function.comp_apply,π.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => Torus3) π.symm Y (π l)
    have ht := (measurePreserving_piCongrLeft (fun _ : Fin n => lebesgueTorus3) π.symm).quasiMeasurePreserving.ae (hf σ)
    apply Lp.ext
    filter_upwards [permute_spin_coordinates_ae (f σ) π,hπx π,hf σ,ht,
      Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ):ℂ) (f σ)] with Y h₁ h₂ h₃ h₄ h₅
    ext τ
    change ∀ τ, f σ (e Y) τ = _ at h₄
    rw [he] at h₄
    rw [h₁,h₅,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,h₄,h₃]
    have hfinal := h₂ ((0:Fin (n+1)).insertNth σ τ)
    rw [insert_spectator_perm] at hfinal
    exact hfinal
  exact ⟨fun σ => ⟨f σ,ha σ⟩,hf,hmass⟩

/-- The diagonal entries alone yield the three-dimensional Gram bound. -/
theorem conditional_gram_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Fin 3 → H) :
    (∑ i, ‖v i‖^2)^2 / 3 ≤ ∑ i, ∑ j, (⟪v i,v j⟫_ℂ).re^2 := by
  have htrace := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => ‖v i‖^2)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at htrace
  have hdiag : (∑ i, (‖v i‖^2)^2) ≤ ∑ i, ∑ j, (⟪v i,v j⟫_ℂ).re^2 := by
    apply Finset.sum_le_sum
    intro i _
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (⟪v i,v j⟫_ℂ).re^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hii : (⟪v i,v i⟫_ℂ).re = ‖v i‖^2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) (v i)).symm
    rwa [hii] at h
  linarith

/-- The radial part of the Hessian and the fiber potential provide the quarter of the squared
conditional energy in the operator-square estimate. -/
theorem conditional_radial_square_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : NonnegSelfAdjointWithSqrt H) (x : A.op.domain) (hx : ‖(x : H)‖ = 1)
    (v : Fin 3 → H) :
    ((∑ i, ‖v i‖^2) + 2 * ‖A.sqrtOp ⟨x.val,A.dom_le x.property⟩‖^2)^2 / 4 ≤
      (∑ i, ∑ j, (⟪v i,v j⟫_ℂ).re^2) + 4 * ‖A.op x‖^2 := by
  let h := ‖A.sqrtOp ⟨x.val,A.dom_le x.property⟩‖^2
  have hh : h ≤ ‖A.op x‖ := by
    rw [show h = _ from A.sqrt_norm_sq_eq x]
    have hr : (⟪(x : H), A.op x⟫_ℂ).re ≤ ‖(x : H)‖ * ‖A.op x‖ :=
      re_inner_le_norm (𝕜:=ℂ) _ _
    rwa [hx,one_mul] at hr
  have hsq := pow_le_pow_left₀ (sq_nonneg _) hh 2
  exact (quarter_coeff_absorption_8A9 _ h).2.trans
    (add_le_add (conditional_gram_bound v) (mul_le_mul_of_nonneg_left hsq (by norm_num)))

/-- Radial and tangential projections of the expanded eigenvalue equation at a unit fiber.
The radial Hessian entries are the second differentiated unit-norm identities. -/
theorem conditional_radial_tangential_split {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : NonnegSelfAdjointWithSqrt H)
    (u : A.op.domain) (hu : ‖(u : H)‖ = 1) (du diag : Fin 3 → H)
    (drift Du Wu : H) (v g Dbar Wbar : ℝ)
    (hd : ∀ i, ⟪(u:H),diag i⟫_ℂ = -((‖du i‖^2 : ℝ) : ℂ))
    (hb : ⟪(u:H),drift⟫_ℂ = 0)
    (hD : ⟪(u:H),Du⟫_ℂ = (Dbar : ℂ)) (hW : ⟪(u:H),Wu⟫_ℂ = (Wbar : ℂ))
    (he : -(∑ i, diag i) + (2:ℂ) • A.op u =
      ((2*(g-v) : ℝ):ℂ) • (u:H) + drift + (2:ℂ) • Du - (2:ℂ) • Wu) :
    let Q := (∑ i, ‖du i‖^2) + 2 * ‖A.sqrtOp ⟨u.val,A.dom_le u.property⟩‖^2
    v = g + Dbar - Wbar - Q/2 ∧
      -(∑ i, diag i) + (2:ℂ) • A.op u = (Q:ℂ) • (u:H) + drift +
        (2:ℂ) • (Du-(Dbar:ℂ) • (u:H)) - (2:ℂ) • (Wu-(Wbar:ℂ) • (u:H)) ∧
      ⟪(u:H),Du-(Dbar:ℂ) • (u:H)⟫_ℂ = 0 ∧ ⟪(u:H),Wu-(Wbar:ℂ) • (u:H)⟫_ℂ = 0 := by
  intro Q
  have hx : ⟪(u:H),(u:H)⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu]; simp
  have ha : ⟪(u:H),A.op u⟫_ℂ = ((‖A.sqrtOp ⟨u.val,A.dom_le u.property⟩‖^2 : ℝ) : ℂ) := by
    rw [← A.sqrt_inner_eq,inner_self_eq_norm_sq_to_K]; norm_cast
  have hp := congrArg (fun y => ⟪(u:H),y⟫_ℂ) he
  simp only [inner_add_right,inner_sub_right,inner_neg_right,inner_sum,inner_smul_right,
    hd,Finset.sum_neg_distrib,neg_neg,ha,hx,mul_one,hb,add_zero,hD,hW] at hp
  have hq : (Q : ℂ) = ((2*(g-v):ℝ):ℂ) + 2*(Dbar:ℂ) - 2*(Wbar:ℂ) := by
    simpa only [Q,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ofNat] using hp
  have hr : Q = 2*(g-v) + 2*Dbar - 2*Wbar := by exact_mod_cast hq
  refine ⟨by linarith,?_,by rw [inner_sub_right,inner_smul_right,hD,hx,mul_one,sub_self],
      by rw [inner_sub_right,inner_smul_right,hW,hx,mul_one,sub_self]⟩
  rw [he,hq]
  simp only [sub_smul,add_smul,smul_sub,smul_smul]
  abel

theorem conditional_tangential_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u b d w : H) (hu : ‖u‖ = 1) (Q : ℝ)
    (hb : ⟪u,b⟫_ℂ = 0) (hd : ⟪u,d⟫_ℂ = 0) (hw : ⟪u,w⟫_ℂ = 0) :
    ‖(Q:ℂ) • u + b + (2:ℂ) • d - (2:ℂ) • w‖^2 ≤
      Q^2 + 3*‖b‖^2 + 12*‖d‖^2 + 12*‖w‖^2 := by
  let t := b + (2:ℂ) • d - (2:ℂ) • w
  have horth : ⟪(Q:ℂ) • u,t⟫_ℂ = 0 := by
    rw [inner_smul_left]
    simp only [t,inner_sub_right,inner_add_right,inner_smul_right,hb,hd,hw,mul_zero,add_zero,sub_zero]
  have ht : ‖t‖ ≤ ‖b‖ + 2*‖d‖ + 2*‖w‖ := by
    calc
      _ ≤ ‖b + (2:ℂ) • d‖ + ‖(2:ℂ) • w‖ := norm_sub_le .. 
      _ ≤ (‖b‖ + ‖(2:ℂ) • d‖) + ‖(2:ℂ) • w‖ := by gcongr; exact norm_add_le .. 
      _ = _ := by simp [norm_smul]
  have hsum : (Q:ℂ) • u + b + (2:ℂ) • d - (2:ℂ) • w = (Q:ℂ) • u + t := by dsimp [t]; abel
  rw [hsum,norm_add_sq (𝕜:=ℂ),horth,map_zero,mul_zero,add_zero,norm_smul,hu,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have ht' := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [ht',sq_nonneg (‖b‖-2*‖d‖),sq_nonneg (‖b‖-2*‖w‖),sq_nonneg (2*‖d‖-2*‖w‖)]

section SliceRegularity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

theorem fourierCoeff3_compLp (L : X →L[ℂ] Y) (f : Lp X 2 haarTorus3) (k : Fin 3 → ℤ) :
    fourierCoeff3 (L.compLp f) k = L (fourierCoeff3 f k) := by
  unfold fourierCoeff3
  rw [← L.integral_comp_comm (integrable_conj_char3_smul k f)]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp f] with x hx
  rw [hx, L.map_smul]

theorem HasWeakPeriodicDeriv.compLp {f g : Lp X 2 haarTorus3} {i : Fin 3}
    (h : HasWeakPeriodicDeriv f g i) (L : X →L[ℂ] Y) :
    HasWeakPeriodicDeriv (L.compLp f) (L.compLp g) i :=
  fourierCoeff3_hasWeakPeriodicDeriv.mpr fun k => by
    rw [fourierCoeff3_compLp, fourierCoeff3_compLp, h.fourierCoeff3, L.map_smul]

def PeriodicH2.mapCLM (f : PeriodicH2 X) (L : X →L[ℂ] Y) : PeriodicH2 Y where
  toL2 := L.compLp f.toL2
  d1 i := L.compLp (f.d1 i)
  d2 i j := L.compLp (f.d2 i j)
  hasDeriv1 i := (f.hasDeriv1 i).compLp L
  hasDeriv2 i j := (f.hasDeriv2 i j).compLp L

/-- Regard a many-body wave as an H² function of its distinguished position, in the
unitary Haar normalization for the outer coordinate. -/
def firstPositionH2 {n q : ℕ} (u : H2Torus3N (n+1) q) : PeriodicH2 (SliceL2 n q) :=
  let J := (lebesgueToHaarSingle (SliceL2 n q)).toLinearIsometry.comp (outerWave n q)
  let f := H2Torus3N.toH1 (N:=n+1) (q:=q) u
  let d (i : Fin 3) := H2Torus3N.d1 (N:=n+1) (q:=q) 0 i u
  { toL2 := J (H1Torus3N.toL2 (N:=n+1) (q:=q) f)
    d1 := fun i => J (H1Torus3N.toL2 (N:=n+1) (q:=q) (d i))
    d2 := fun i j => J (H1Torus3N.d1 (N:=n+1) (q:=q) 0 j (d i))
    hasDeriv1 := fun i => by
      rw [show H1Torus3N.toL2 (N:=n+1) (q:=q) (d i) = _ from u.d1_toL2 (0,i)]
      exact outerWave_hasDeriv f i
    hasDeriv2 := fun i j => outerWave_hasDeriv (d i) j }

/-- The spin-resolved slice and its two outer derivatives. -/
def firstSpinPositionH2 {n q : ℕ} (u : H2AsTorus (n+1) q) (σ : Fin q) :
    PeriodicH2 (L2Torus3N n q) :=
  (firstPositionH2 u.val).mapCLM (spinSliceComponent σ)

end SliceRegularity

/-- Assemble countably many H² columns in a single square-summable fiber, preserving the
weak derivatives of every column. Weights may be incorporated into the columns themselves. -/
theorem exists_periodicH2_columns {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ι → PeriodicH2 H)
    (hs : Summable (fun a => ∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 (u a).toL2 k‖^2)) :
    ∃ f : PeriodicH2 (lp (fun _ : ι => H) 2), ∀ a,
      f.mapCLM (lp.evalCLM ℂ (fun _ : ι => H) 2 a) = u a := by
  classical
  let c a k := fourierCoeff3 (u a).toL2 k
  let W k := (1+freqSq k)^2
  let F (b : ι × (Fin 3 → ℤ)) := W b.2 * ‖c b.1 b.2‖^2
  have hF : Summable F := (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
    ⟨fun a => by
      simpa only [PeriodicH2.fourierEquiv, Equiv.coe_fn_mk, parsevalEquivTorus3_apply]
        using (PeriodicH2.fourierEquiv (u a)).property, hs⟩
  have hS : Summable (fun b : (Fin 3 → ℤ) × ι => F (b.2,b.1)) :=
    (Equiv.prodComm _ _).summable_iff.mpr hF
  obtain ⟨hr,hk⟩ := (summable_prod_of_nonneg (f:=fun b : (Fin 3 → ℤ) × ι => F (b.2,b.1))
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hS
  have hW k : 1 ≤ W k := one_le_pow₀ (by linarith [freqSq_nonneg k])
  let C (k : Fin 3 → ℤ) : lp (fun _ : ι => H) 2 := ⟨fun a => c a k, by
    apply (memℓp_gen_iff (by norm_num)).mpr
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (hr k).of_nonneg_of_le (fun _ => sq_nonneg _) (fun a => le_mul_of_one_le_left (sq_nonneg _) (hW k))⟩
  have hnorm k : ‖C k‖^2 = ∑' a, ‖c a k‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (C k)
  have hweighted : Summable (fun k => W k*‖C k‖^2) := by
    apply hk.congr
    intro k
    change (∑' a, W k * ‖c a k‖^2) = W k * ‖C k‖^2
    rw [tsum_mul_left,hnorm]
  let c₂ : FourierL2 (lp (fun _ : ι => H) 2) := ⟨C,by
    apply (memℓp_gen_iff (by norm_num)).mpr
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    exact hweighted.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => le_mul_of_one_le_left (sq_nonneg _) (hW k))⟩
  let f := PeriodicH2.ofFourierH2 (⟨c₂,hweighted⟩ : FourierH2 _)
  refine ⟨f,fun a => PeriodicH2.ext ?_⟩
  apply (parsevalEquivTorus3 H).injective
  apply lp.ext
  funext k
  simp only [parsevalEquivTorus3_apply]
  change fourierCoeff3 ((lp.evalCLM ℂ (fun _ : ι => H) 2 a).compLp f.toL2) k = fourierCoeff3 (u a).toL2 k
  rw [fourierCoeff3_compLp, show f.toL2 = _ from PeriodicH2.ofFourierH2_toL2 _, ← parsevalEquivTorus3_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

section Leibniz

open scoped ContDiff Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem smooth_periodicPoly (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) :
    ContDiff ℝ ∞ (⇑(periodicPoly s c) ∘ torusLift) := by
  simp only [Function.comp_def, periodicPoly_apply]
  exact ContDiff.sum fun k _ => (char3_contDiff_lift k).smul contDiff_const

private theorem tendsto_weighted_inner_poly (w : C(Torus3,ℝ)) (f g : Lp H 2 haarTorus3) :
    Tendsto (fun s => ∫ x, w x *
      (⟪periodicPoly s (fourierCoeff3 f) x,periodicPoly s (fourierCoeff3 g) x⟫_ℂ).re ∂haarTorus3)
      atTop (𝓝 (∫ x, w x * (⟪f x,g x⟫_ℂ).re ∂haarTorus3)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let M := (innerSL ℝ (E:=H)).holderL haarTorus3 2 2 1
  let T := haarL1Pair (haarRealContinuousLinf w)
  have hpair (a b : Lp H 2 haarTorus3) :
      T (M a b) = ∫ x, w x * (⟪a x,b x⟫_ℂ).re ∂haarTorus3 := by
    unfold T M haarL1Pair
    rw [ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.holderL_apply_apply]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=⊤) haarTorus3 (𝕜:=ℝ) w,
      (innerSL ℝ (E:=H)).coeFn_holder (r:=1) a b] with x h₁ h₂
    change (haarRealContinuousLinf w x) * _ = _
    rw [show haarRealContinuousLinf w x = w x from h₁, h₂]
    rfl
  rw [← hpair]
  have ht := (T.continuous.tendsto _).comp
    (tendsto_bilinear_torus M (tendsto_trigProj f) (tendsto_trigProj g))
  refine ht.congr fun s => ?_
  rw [Function.comp_apply, hpair]
  apply integral_congr_ae
  have hp (a : Lp H 2 haarTorus3) : ⇑(trigProj s a) =ᵐ[haarTorus3] periodicPoly s (fourierCoeff3 a) := by
    rw [← periodicPoly_toLp_haar]
    exact ContinuousMap.coeFn_toLp ..
  filter_upwards [hp f,hp g] with x ha hb
  rw [ha,hb]

/-- Weak periodic Leibniz rule for the real part of the inner product of two Hilbert-valued
fields. Approximation and both first derivatives are taken in the physical Fourier directions. -/
theorem integral_by_parts_periodic_inner {i : Fin 3} {f g df dg : Lp H 2 haarTorus3}
    (hf : HasWeakPeriodicDeriv f df i) (hg : HasWeakPeriodicDeriv g dg i)
    (φ : Torus3 → ℝ) (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    (∫ x, periodicPartialReal i φ x * (⟪f x,g x⟫_ℂ).re ∂haarTorus3) =
      -((∫ x, φ x * (⟪f x,dg x⟫_ℂ).re ∂haarTorus3) +
         ∫ x, φ x * (⟪df x,g x⟫_ℂ).re ∂haarTorus3) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let ψ : C(Torus3,ℝ) := ⟨φ,continuous_of_contDiff_torusLift hφ⟩
  let dψ : C(Torus3,ℝ) := ⟨_,continuous_periodicPartialReal hφ i⟩
  have hl := tendsto_weighted_inner_poly dψ f g
  have hr := ((tendsto_weighted_inner_poly ψ f dg).add (tendsto_weighted_inner_poly ψ df g)).neg
  apply tendsto_nhds_unique hl (hr.congr fun s => ?_)
  let P (a : Lp H 2 haarTorus3) := periodicPoly s (fourierCoeff3 a)
  have hs (a : Lp H 2 haarTorus3) := smooth_periodicPoly s (fourierCoeff3 a)
  have hpg : ContDiff ℝ ∞ ((fun x => ⟪P f x,P g x⟫_ℝ) ∘ torusLift) := (hs f).inner ℝ (hs g)
  have hd (x : Torus3) : periodicPartialReal i (fun y => ⟪P f y,P g y⟫_ℝ) x =
      ⟪P f x,P dg x⟫_ℝ + ⟪P df x,P g x⟫_ℝ := by
    let t : Fin 3 → ℝ := fun j => (x j).out
    have ht : torusLift t = x := funext fun j => Quotient.out_eq _
    rw [← ht, periodicPartialReal_torusLift]
    change fderiv ℝ (fun t => ⟪(⇑(P f) ∘ torusLift) t,(⇑(P g) ∘ torusLift) t⟫_ℝ) t _ = _
    rw [fderiv_inner_apply ℝ ((hs f).differentiable (by simp) t) ((hs g).differentiable (by simp) t)]
    simp only [P,periodicPoly_lift_partial, ← funext hf.fourierCoeff3, ← funext hg.fourierCoeff3, Function.comp_apply]
  have h := integral_by_parts_periodicReal hφ hpg i
  simp_rw [hd, mul_add] at h
  have hi (a b : Lp H 2 haarTorus3) : Integrable (fun x => φ x * ⟪P a x,P b x⟫_ℝ) haarTorus3 :=
    (ψ.continuous.mul ((P a).continuous.inner (P b).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add (hi f dg) (hi df g)] at h
  exact h.symm

/-- Differentiate the expectation of a fixed unbounded self-adjoint operator. The Fourier
truncations take values in its graph, so no graph-domain hypothesis on the weak derivative
of the field is needed. -/
theorem integral_by_parts_operator_expectation (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (u y g : Lp H 2 haarTorus3) {i : Fin 3} (hu : HasWeakPeriodicDeriv u g i)
    (hy : ∀ᵐ x ∂haarTorus3, ∃ h : u x ∈ D.domain, D ⟨u x,h⟩ = y x)
    (φ : Torus3 → ℝ) (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    (∫ x, periodicPartialReal i φ x * (⟪u x,y x⟫_ℂ).re ∂haarTorus3) =
      -(2 * ∫ x, φ x * (⟪g x,y x⟫_ℂ).re ∂haarTorus3) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let ψ : C(Torus3,ℝ) := ⟨φ,continuous_of_contDiff_torusLift hφ⟩
  let dψ : C(Torus3,ℝ) := ⟨_,continuous_periodicPartialReal hφ i⟩
  have hl := tendsto_weighted_inner_poly dψ u y
  have hr := ((tendsto_weighted_inner_poly ψ g y).const_mul 2).neg
  apply tendsto_nhds_unique hl (hr.congr fun s => ?_)
  let P (f : Lp H 2 haarTorus3) := periodicPoly s (fourierCoeff3 f)
  let d (a : Lp H 2 haarTorus3) := periodicPoly s (fun k => (Complex.I*(k i : ℂ)) • fourierCoeff3 a k)
  have hd : d u = P g := (congrArg (periodicPoly s) (funext hu.fourierCoeff3)).symm
  have hs (a : Lp H 2 haarTorus3) := smooth_periodicPoly s (fourierCoeff3 a)
  have hmode := fourierCoeff3_closedOp_comm D hD.isClosed u y hy
  have graph (r : (Fin 3 → ℤ) → ℂ) :
      (∑ k ∈ s, r k • fourierCoeff3 u k, ∑ k ∈ s, r k • fourierCoeff3 y k) ∈ D.graph := by
    have h := D.graph.sum_mem (t:=s) (fun k _ => D.graph.smul_mem (r k)
      ((D.image_iff (hmode k).choose).mp (hmode k).choose_spec.symm))
    simpa only [Prod.smul_mk,← prod_mk_sum] using h
  have symm (x : Torus3) : ⟪P u x,d y x⟫_ℝ = ⟪P g x,P y x⟫_ℝ := by
    have h₁ : (P u x,P y x) ∈ D.graph := by
      simpa only [P,periodicPoly_apply] using graph (fun k => char3 k x)
    have h₂ : (d u x,d y x) ∈ D.graph := by
      simpa only [d,periodicPoly_apply,smul_smul] using graph (fun k => char3 k x*(Complex.I*(k i:ℂ)))
    rw [hd] at h₂
    have h₁' := LinearPMap.mem_domain_of_mem_graph h₁
    have h₂' := LinearPMap.mem_domain_of_mem_graph h₂
    have he := hD.isFormalAdjoint ⟨P u x,h₁'⟩ ⟨P g x,h₂'⟩
    change ⟪D ⟨P u x,h₁'⟩,P g x⟫_ℂ = ⟪P u x,D ⟨P g x,h₂'⟩⟫_ℂ at he
    rw [← (D.image_iff h₁').mpr h₁, ← (D.image_iff h₂').mpr h₂] at he
    change (⟪P u x,d y x⟫_ℂ).re = (⟪P g x,P y x⟫_ℂ).re
    rw [← he]
    exact inner_re_symm (𝕜:=ℂ) _ _
  have hpg : ContDiff ℝ ∞ ((fun x => ⟪P u x,P y x⟫_ℝ) ∘ torusLift) := (hs u).inner ℝ (hs y)
  have hgrad (x : Torus3) : periodicPartialReal i (fun z => ⟪P u z,P y z⟫_ℝ) x =
      2 * ⟪P g x,P y x⟫_ℝ := by
    let t : Fin 3 → ℝ := fun j => (x j).out
    have ht : torusLift t = x := funext fun j => Quotient.out_eq _
    rw [← ht,periodicPartialReal_torusLift]
    change fderiv ℝ (fun t => ⟪(⇑(P u) ∘ torusLift) t,(⇑(P y) ∘ torusLift) t⟫_ℝ) t _ = _
    rw [fderiv_inner_apply ℝ ((hs u).differentiable (by simp) t) ((hs y).differentiable (by simp) t)]
    simp only [P,periodicPoly_lift_partial, Function.comp_apply]
    change ⟪P u (torusLift t),d y (torusLift t)⟫_ℝ + ⟪d u (torusLift t),P y (torusLift t)⟫_ℝ = _
    rw [symm,hd]
    exact (two_mul _).symm
  have he := integral_by_parts_periodicReal hφ hpg i
  simp_rw [hgrad, mul_left_comm (φ _) (2:ℝ),integral_const_mul] at he
  exact he.symm

end Leibniz

/-- Convert the physical test-function derivatives into the Fourier graph used by the
real H¹ space, with the Haar-to-Lebesgue normalization made explicit. -/
theorem exists_periodicH1Real_of_weak_derivatives (u : Lp ℝ 2 lebesgueTorus3)
    (g : Fin 3 → Lp ℝ 2 lebesgueTorus3) (hg : ∀ i, HasWeakPeriodicDerivLp (p:=2) one_le_two u (g i) i) :
    ∃ f : PeriodicH1Real, f.toL2 = u ∧ ∀ i, f.d1 i = g i := by
  let C : ℂ := Real.sqrt torusVol
  let J (a : Lp ℝ 2 lebesgueTorus3) := lebesgueToHaarSingle ℂ (Complex.ofRealCLM.compLp a)
  have hJ (a) : J a = C • complexHaarL2OfLp le_rfl a := by
    apply Lp.ext
    filter_upwards [lebesgueToHaarSingle_ae (Complex.ofRealCLM.compLp a),
      ae_mono haarTorus3_le_lebesgueTorus3CZ (Complex.ofRealCLM.coeFn_compLp a),
      coeFn_complexHaarL2OfLp le_rfl a,Lp.coeFn_smul C (complexHaarL2OfLp le_rfl a)] with x h₁ h₂ h₃ h₄
    change (lebesgueToHaarSingle ℂ _) x = _
    rw [h₁,h₂,h₄,Pi.smul_apply,h₃,Complex.coe_smul]
    rfl
  have hcoef a k : realSingleCoeff k a = C * fourierCoeff3 (complexHaarL2OfLp le_rfl a) k := by
    change parsevalEquivTorus3 ℂ (J a) k = _
    rw [hJ,map_smul,lp.coeFn_smul,Pi.smul_apply,parsevalEquivTorus3_apply]
    rfl
  let f := WithLp.toLp 2 (u,WithLp.toLp 2 g)
  have hf : f ∈ firstDerivativeGraph realSingleCoeff (fun k (i : Fin 3) => (Complex.I * (k i:ℂ)) • realSingleCoeff k) := by
    simp only [firstDerivativeGraph,ClosedSubmodule.mem_iInf]
    intro k i
    apply sub_eq_zero.mpr
    change realSingleCoeff k (g i) = (Complex.I*(k i:ℂ))*realSingleCoeff k u
    rw [hcoef,hcoef, ((hg i).toHaarL2 le_rfl).fourierCoeff3]
    change _ * (_ * _) = _ * (_ * _)
    ring
  exact ⟨⟨f,hf⟩,rfl,fun _ => rfl⟩

/-- H¹ estimate for the local spectral expectation. Its derivative pairs the bounded
field `Du` with the weak first derivative of `u`. -/
theorem operator_expectation_H1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (u : PeriodicH2 H) (y : Lp H 2 haarTorus3)
    (hy : ∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ D.domain, D ⟨u.toL2 x,h⟩ = y x)
    (B : ℝ) (hb : ∀ᵐ x ∂haarTorus3, ‖y x‖ ≤ B) :
    ∃ f : PeriodicH1Real,
      (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => (⟪u.toL2 x,y x⟫_ℂ).re) ∧
      (∀ i, ⇑(f.d1 i) =ᵐ[lebesgueTorus3] fun x => 2*(⟪u.d1 i x,y x⟫_ℂ).re) ∧
      ‖f‖^2 ≤ torusVol * B^2 * (‖u.toL2‖^2 + 4*∑ i, ‖u.d1 i‖^2) := by
  let E (a : Lp H 2 haarTorus3) (r : ℝ) (x : Torus3) := r * (⟪a x,y x⟫_ℂ).re
  have normBound (a : Lp H 2 haarTorus3) (r : ℝ) :
      ∀ᵐ x ∂haarTorus3, ‖E a r x‖ ≤ (|r| * B) * ‖a x‖ := by
    filter_upwards [hb] with x hx
    dsimp only [E]
    rw [Real.norm_eq_abs,abs_mul]
    calc _ ≤ |r| * (‖a x‖*B) := mul_le_mul_of_nonneg_left
            (((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) _ _)).trans
            (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (abs_nonneg _)
         _ = _ := by ring
  have hphys (a : Lp H 2 haarTorus3) (r : ℝ) : MemLp (E a r) 2 lebesgueTorus3 :=
    ((Lp.memLp a).of_le_mul (aestronglyMeasurable_const.mul
      (Complex.continuous_re.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable a).inner (Lp.aestronglyMeasurable y))))
      (normBound a r)).smul_measure ENNReal.ofReal_ne_top
  let e a r := (hphys a r).toLp _
  have he a r : ⇑(e a r) =ᵐ[lebesgueTorus3] E a r := MemLp.coeFn_toLp _
  have hn (a : Lp H 2 haarTorus3) (r : ℝ) : ‖e a r‖^2 ≤ torusVol*(|r| * B)^2*‖a‖^2 := by
    have hI := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)
    have hhaar : MemLp (E a r) 2 haarTorus3 := ((Lp.memLp a).of_le_mul (aestronglyMeasurable_const.mul
      (Complex.continuous_re.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable a).inner (Lp.aestronglyMeasurable y))))
      (normBound a r))
    have hmeas : AEStronglyMeasurable (E a r) haarTorus3 := aestronglyMeasurable_const.mul
      (Complex.continuous_re.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable a).inner (Lp.aestronglyMeasurable y)))
    have hE := (memLp_two_iff_integrable_sq_norm hmeas).mp hhaar
    have hl := integral_mono_ae hE (hI.const_mul ((|r| * B)^2)) ((normBound a r).mono fun x hx => by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2)
    rw [integral_const_mul,integral_sq_norm_complexLp2] at hl
    have hv : ‖e a r‖^2 = ∫ x, ‖E a r x‖^2 ∂lebesgueTorus3 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((he a r).mono fun x hx => ?_)
      change ⟪e a r x,e a r x⟫_ℝ = ‖E a r x‖^2
      rw [real_inner_self_eq_norm_sq,hx]
    rw [hv,lebesgueTorus3,integral_smul_measure, ENNReal.toReal_ofReal torusVol_pos.le,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl torusVol_pos.le
  have hweak i : HasWeakPeriodicDerivLp (p:=2) one_le_two (e u.toL2 1) (e (u.d1 i) 2) i := by
    intro φ hφ
    have hf := integral_by_parts_operator_expectation D hD u.toL2 y (u.d1 i) (u.hasDeriv1 i) hy φ hφ
    have hi (a : Lp H 2 haarTorus3) r (h : Torus3 → ℝ) :
        (∫ x, h x • e a r x ∂lebesgueTorus3) =
          torusVol*r*(∫ x, h x * (⟪a x,y x⟫_ℂ).re ∂haarTorus3) := by
      calc
        _ = ∫ x, r*(h x*(⟪a x,y x⟫_ℂ).re) ∂lebesgueTorus3 := by
          apply integral_congr_ae
          filter_upwards [he a r] with x hx
          rw [hx,smul_eq_mul]; dsimp only [E]; ring
        _ = _ := by rw [lebesgueTorus3, integral_smul_measure, ENNReal.toReal_ofReal torusVol_pos.le,
                       smul_eq_mul,integral_const_mul,mul_assoc]
    rw [hi,hi,hf]; ring
  obtain ⟨f,hf,hg⟩ := exists_periodicH1Real_of_weak_derivatives _ _ hweak
  refine ⟨f,by rw [hf]; simpa only [E,one_mul] using he u.toL2 1,
    fun i => (hg i) ▸ he (u.d1 i) 2,?_⟩
  have hnorm : ‖f‖^2 = ‖f.toL2‖^2 + ∑ i, ‖f.d1 i‖^2 := by
    change ‖f.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]; rfl
  rw [hnorm,hf]; simp_rw [hg]
  refine (add_le_add (hn u.toL2 1) (Finset.sum_le_sum fun i _ => hn (u.d1 i) 2)).trans_eq ?_
  simp only [abs_one,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2), ← Finset.mul_sum]
  ring

section Spectrum

variable (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

/-- Common polynomial control for the counting function and the eigenfunction norms. -/
theorem exists_spectralBundle_bounds :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3),
        let s := periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam
        (∀ t : ℝ, (Nat.card {a : s.index // s.eigval a ≤ t} : ℝ) ≤
          C * (1 + ‖v‖ + max t 0)^d) ∧
        ∀ a, ‖s.eigvec a‖ ≤ C * (1 + ‖v‖ + |s.eigval a|)^d := by
  obtain ⟨C₁, d₁, hC₁, h₁⟩ := weyl_counting_8A5 (n+1) q hp2 hp3 w lam hlam
  obtain ⟨C₂, d₂, hC₂, h₂⟩ := eigvec_H2_bound_8A5 (n+1) q hp2 hp3 w lam hlam
  refine ⟨max C₁ C₂, max d₁ d₂, hC₁.trans_le (le_max_left ..), ?_⟩
  intro v
  constructor
  · intro t
    apply ((h₁ v t).2).trans
    exact mul_le_mul (le_max_left ..)
      (pow_le_pow_right₀ (by linarith [norm_nonneg v, le_max_right t 0]) (le_max_left ..))
      (by positivity) (hC₁.trans_le (le_max_left ..)).le
  · intro a
    apply (h₂ v a).trans
    exact mul_le_mul (le_max_right ..)
      (pow_le_pow_right₀ (by linarith [norm_nonneg v, abs_nonneg ((periodicSpectralDecomp
        (n+1) q hp2 hp3 v w lam hlam).eigval a)]) (le_max_right ..))
      (by positivity) (hC₂.trans_le (le_max_right ..)).le

/-- The bundle uses the chosen Hamiltonian eigenstates, with constants uniform in the potential. -/
def SpectralBundle.ofDecomp (hq : 0 < q)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :
    let bounds := exists_spectralBundle_bounds n q hp2 hp3 w lam hlam
    SpectralBundle n q ‖v‖ bounds.choose bounds.choose_spec.choose := by
  let s := periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam
  let bounds := exists_spectralBundle_bounds n q hp2 hp3 w lam hlam
  exact {
    index := s.index
    nonempty := periodicSpectralDecomp_nonempty n q hq hp2 hp3 v w lam hlam
    decEq := s.decEq
    countable := s.countable
    eigval := s.eigval
    eigvec := s.eigvec
    orthonormal := s.orthonormal
    bddBelow := s.bddBelow
    finite_below := s.finite_below
    weyl_counting := (bounds.choose_spec.choose_spec.2 v).1
    eigvec_H2_bound := (bounds.choose_spec.choose_spec.2 v).2 }

end Spectrum

private theorem linear_combination_image {X Y I : Type*} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (L : X →ₗ[ℂ] Y) (S : Finset I) (a : I → ℂ) (v : I → X) :
    L (∑ i ∈ S, a i • v i) = ∑ i ∈ S, a i • L (v i) := by simp only [map_sum,map_smul]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Expand a possibly complex ground vector in the finite real spectral subspace at its
eigenvalue. The equality holds in the graph Sobolev norm as well as in physical L². -/
theorem ground_vector_real_basis_expansion {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
    (s : PeriodicSpectralDecomp m q H) (hH : IsSelfAdjoint H) (E : ℝ) (z : H2AsTorus m q)
    (hz : H2AsTorus.toL2As (N:=m) (q:=q) z ∈ H.domain)
    (he : H ⟨_,hz⟩ = (E : ℂ) • H2AsTorus.toL2As (N:=m) (q:=q) z) :
    ∃ S : Finset s.index, (∀ i, i ∈ S ↔ s.eigval i = E) ∧
      z = ∑ i ∈ S, s.basis.repr (H2AsTorus.toL2As (N:=m) (q:=q) z) i • s.eigvec i := by
  classical
  let J := H2AsTorus.toL2As (N:=m) (q:=q)
  let x := J z
  have hf : {i : s.index | s.eigval i = E}.Finite :=
    (s.finite_below E).subset fun i hi => le_of_eq hi
  let S := hf.toFinset
  have hS i : i ∈ S ↔ s.eigval i = E := hf.mem_toFinset
  refine ⟨S,hS,?_⟩
  apply (H2AsTorus.toL2As_injective m q)
  change x = J (∑ i ∈ S, s.basis.repr x i • s.eigvec i)
  rw [show J (∑ i ∈ S, s.basis.repr x i • s.eigvec i) = _ from linear_combination_image J.toLinearMap S _ s.eigvec]
  simp only [ContinuousLinearMap.coe_coe,show ∀ i, J (s.eigvec i) = s.basis i from fun i => (s.basis_eq i).symm]
  change x = ∑ i ∈ S, s.basis.repr x i • s.basis i
  refine (s.basis.hasSum_repr x).tsum_eq.symm.trans (tsum_eq_sum ?_)
  intro i hi
  obtain ⟨hd,hed⟩ := s.hasEigenvector i
  have hh := hH.isFormalAdjoint ⟨s.basis i,hd⟩ ⟨x,hz⟩
  change ⟪H ⟨s.basis i,hd⟩,x⟫_ℂ = ⟪s.basis i,H ⟨x,hz⟩⟫_ℂ at hh
  rw [hed,he,inner_smul_left,inner_smul_right] at hh
  have hc : (s.eigval i : ℂ) ≠ (E : ℂ) := fun h => hi ((hS i).mpr (Complex.ofReal_injective h))
  have hz' : ⟪s.basis i,x⟫_ℂ = 0 :=
    (mul_eq_zero.mp (show ((s.eigval i : ℂ)-(E : ℂ))*⟪s.basis i,x⟫_ℂ = 0 by
      rw [sub_mul]; exact sub_eq_zero.mpr (by simpa [x,J] using hh))).resolve_left (sub_ne_zero.mpr hc)
  rw [s.basis.repr_apply_apply,hz',zero_smul]

/-- Diagonalize the real part of a finite complex ensemble matrix in a real orthonormal basis.
The coefficients on the left are in any real orthonormal basis of the eigenspace. -/
theorem realSymmetrizedEnsemble_matrix {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (hw : ∀ a, 0 ≤ w a) (z : I → J → ℂ) :
    ∃ (b : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (t : J → ℝ),
      (∀ i, 0 ≤ t i) ∧ ∀ j k,
        (∑ a, w a * ((z a j).re * (z a k).re + (z a j).im * (z a k).im)) =
          ∑ i, t i * b i j * b i k := by
  classical
  let U : Matrix J I ℝ := fun j a => Real.sqrt (w a) * (z a j).re
  let V : Matrix J I ℝ := fun j a => Real.sqrt (w a) * (z a j).im
  let M : Matrix J J ℝ := U * U.conjTranspose + V * V.conjTranspose
  have hp : M.PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose U).add (Matrix.posSemidef_self_mul_conjTranspose V)
  let B := hp.isHermitian.eigenvectorBasis
  let t := hp.isHermitian.eigenvalues
  refine ⟨B,t,hp.eigenvalues_nonneg,fun j k => ?_⟩
  calc
    _ = M j k := by
      change _ = (∑ a, U j a * U k a) + ∑ a, V j a * V k a
      rw [← Finset.sum_add_distrib]
      dsimp only [U,V]
      apply Finset.sum_congr rfl
      intro a _
      nlinarith only [Real.sq_sqrt (hw a),
        congrArg (· * ((z a j).re * (z a k).re + (z a j).im * (z a k).im))
          (Real.sq_sqrt (hw a))]
    _ = _ := by
      have he := congrArg (fun A : Matrix J J ℝ => A j k) hp.isHermitian.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply] at he
      rw [Matrix.mul_apply] at he
      simpa only [Matrix.mul_diagonal, ← Unitary.coe_star,
        Matrix.star_apply, star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply,
        Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, B, t, mul_comm, mul_left_comm, mul_assoc] using he

private theorem norm_sq_sum_of_real_gram {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype J] (b : J → H) (hb : ∀ j k, (⟪b j,b k⟫_ℂ).im = 0)
    (c : J → ℂ) :
    ‖∑ j, c j • b j‖^2 = ∑ j, ∑ k,
      ((c j).re*(c k).re + (c j).im*(c k).im) * (⟪b j,b k⟫_ℂ).re := by
  calc
    _ = (⟪∑ j, c j • b j,∑ k, c k • b k⟫_ℂ).re := norm_sq_eq_re_inner (𝕜:=ℂ) _
    _ = _ := by
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      have hr : (⟪b k,b j⟫_ℂ).re = (⟪b j,b k⟫_ℂ).re := inner_re_symm (𝕜:=ℂ) _ _
      simp only [Complex.mul_re,Complex.mul_im, Complex.conj_re,Complex.conj_im,hb,hr,
        mul_zero, sub_zero]
      ring

/-- Real symmetrization preserves every quadratic observable whose Gram matrix on the
real eigenspace is real. This includes norms of restrictions and the full Sobolev norm. -/
theorem realSymmetrizedEnsemble_quadratic {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (hw : ∀ a, 0 ≤ w a) (z : I → J → ℂ) :
    ∃ (b : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (t : J → ℝ), (∀ i, 0 ≤ t i) ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Y : J → H),
        (∀ j k, (⟪Y j,Y k⟫_ℂ).im = 0) →
        ∑ a, w a * ‖∑ j, z a j • Y j‖^2 = ∑ i, t i * ‖∑ j, (b i j : ℂ) • Y j‖^2 := by
  obtain ⟨b,t,ht,hmat⟩ := realSymmetrizedEnsemble_matrix w hw z
  refine ⟨b,t,ht,fun H _ _ Y hY => ?_⟩
  let G j k := (⟪Y j,Y k⟫_ℂ).re
  let R a j k := (z a j).re * (z a k).re + (z a j).im * (z a k).im
  have regroup {A : Type} [Fintype A] (p : A → ℝ) (g : A → J → J → ℝ) :
      (∑ a, p a * ∑ j, ∑ k, g a j k * G j k) = ∑ j, ∑ k, (∑ a, p a*g a j k) * G j k := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp_rw [norm_sq_sum_of_real_gram Y hY]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change (∑ a, w a * ∑ j, ∑ k, R a j k * G j k) =
    ∑ i, t i * ∑ j, ∑ k, (b i j * b i k) * G j k
  rw [regroup w R,regroup t (fun i j k => b i j * b i k)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show (∑ a, w a*R a j k) = _ from hmat j k]
  simp only [mul_assoc]

set_option maxHeartbeats 1100000 in
/-- Permutation symmetry lifts a bound on the distinguished particle's second derivatives
to the full many-body Sobolev norm, including mixed derivatives. -/
theorem h2_norm_sq_le_first_particle {n q : ℕ} (u : H2AsTorus (n+1) q) :
    let x := H2AsTorus.toL2 (N:=n+1) (q:=q) u
    ‖u‖^2 ≤ ((n+1 : ℕ) : ℝ)^2 *
      ∑' K : TorusMode (n+1), (1+freqSq (K 0))^2 * ‖physicalFourierCoeff K x‖^2 := by
  classical
  intro x
  let N : ℝ := (n+1 : ℕ)
  let P (j : Fin (n+1)) (K : TorusMode (n+1)) := (1+freqSq (K j))^2 * ‖physicalFourierCoeff K x‖^2
  have hu := H2Torus3N.hasSum_norm u.val
  have hs j : Summable (P j) := by
    refine hu.summable.of_nonneg_of_le (fun K => mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun K => ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [freqSq_nonneg (K j)])
      (add_le_add_right (Finset.single_le_sum (s:=Finset.univ) (fun j _ => freqSq_nonneg (K j)) (Finset.mem_univ j)) 1) 2)
      (sq_nonneg _)
  have hperm (π : Equiv.Perm (Fin (n+1))) (K : TorusMode (n+1)) :
      ‖physicalFourierCoeff (modePerm π K) x‖ = ‖physicalFourierCoeff K x‖ := by
    have he := fourierCoeff_of_map_modes (torusPermL2 ℂ (q:=q) π) (modePerm π)
      (spinPerm π).toContinuousLinearMap (torusPerm_mode π) x K
    have hx : torusPermL2 ℂ π x = (((Equiv.Perm.sign π : ℤ) : ℂ)) • x :=
      (mem_antisymmetric_iff x).mp u.property π
    have hsign : ‖(((Equiv.Perm.sign π : ℤ) : ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have h := congrArg norm he
    rw [hx,map_smul,norm_smul,hsign,one_mul] at h
    exact h.trans ((spinPerm π).norm_map _)
  have heq (j : Fin (n+1)) : ∑' K, P j K = ∑' K, P 0 K := by
    let π := Equiv.swap j 0
    rw [← (modePerm π).tsum_eq (P j)]
    apply tsum_congr
    intro K
    have hcoord : (modePerm π K) j = K 0 := by
      change K (π.symm j) = K 0
      simp [π]
    simp only [P,hcoord,hperm]
  have hle (K : TorusMode (n+1)) :
      (1+torusFreqSq K)^2 * ‖physicalFourierCoeff K x‖^2 ≤ N * ∑ j, P j K := by
    have hsum := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j => 1+freqSq (K j))
    have hN : 1 ≤ N := by dsimp [N]; norm_num
    have htor := torusFreqSq_nonneg K
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hsum
    change (N+torusFreqSq K)^2 ≤ N * ∑ j, (1+freqSq (K j))^2 at hsum
    have hpow := (pow_le_pow_left₀ (by linarith : 0 ≤ 1+torusFreqSq K) (by linarith : 1+torusFreqSq K ≤ N+torusFreqSq K) 2).trans hsum
    simpa only [P, ← Finset.sum_mul,mul_assoc] using mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖physicalFourierCoeff K x‖)
  have hh := hasSum_le hle hu ((hasSum_sum (s:=Finset.univ) (fun j _ => (hs j).hasSum)).mul_left N)
  change ‖u.val‖^2 ≤ N^2 * ∑' K, P 0 K
  simpa only [heq, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, ← mul_assoc, ← sq,N,P] using hh

section Shift

theorem eigenvector_add_constant {X : Type*} [AddCommGroup X] [Module ℂ X]
    (T : X →ₗ.[ℂ] X) (x : X) (a c : ℝ)
    (h : ∃ hx : x ∈ T.domain, T ⟨x,hx⟩ = (a : ℂ) • x) :
    let S := (c : ℂ) • (LinearMap.id : X →ₗ[ℂ] X) +ᵥ T
    ∃ hx : x ∈ S.domain, S ⟨x,hx⟩ = ((a+c : ℝ) : ℂ) • x := by
  obtain ⟨hx,he⟩ := h
  refine ⟨hx,?_⟩
  change (c : ℂ) • x + T ⟨x,hx⟩ = _
  rw [he,Complex.ofReal_add,add_smul,add_comm]


variable {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- A constant shift retains the actual eigenbasis, including its choice inside each eigenspace. -/
def PeriodicSpectralDecomp.addConstant (s : PeriodicSpectralDecomp m q H) (c : ℝ) :
    PeriodicSpectralDecomp m q ((c : ℂ) • (LinearMap.id : L2AsTorus m q →ₗ[ℂ] L2AsTorus m q) +ᵥ H) where
  index := s.index
  eigval a := s.eigval a + c
  eigvec := s.eigvec
  eigvec_real := s.eigvec_real
  basis := s.basis
  basis_eq := s.basis_eq
  eigen_eq a := eigenvector_add_constant H _ _ c (s.eigen_eq a)
  bddBelow := by
    obtain ⟨B,hB⟩ := s.bddBelow
    exact ⟨B+c, Set.forall_mem_range.mpr (fun a => add_le_add_left (hB ⟨a,rfl⟩) c)⟩
  finite_below t := (s.finite_below (t-c)).subset fun a ha => le_sub_iff_add_le.mpr ha

/-- Gibbs normalization cancels a constant shift for every mode. -/
theorem PeriodicSpectralDecomp.gibbsWeight_addConstant (s : PeriodicSpectralDecomp m q H)
    (c β : ℝ) (a : s.index) :
    Real.exp (-β*(s.eigval a+c)) / ((s.addConstant c).gibbsPartition β) =
      Real.exp (-β*s.eigval a) / s.gibbsPartition β := by
  have he (j : s.index) : Real.exp (-β*(s.eigval j+c)) =
      Real.exp (-β*s.eigval j) * Real.exp (-β*c) := by rw [mul_add, Real.exp_add]
  change Real.exp (-β*(s.eigval a+c)) / (∑' j, Real.exp (-β*(s.eigval j+c))) = _
  simp only [he, tsum_mul_right, gibbsPartition]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

def shiftedPairSpectralDecomp (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    PeriodicSpectralDecomp m q (periodicHamiltonianWithPair m q v.val w.shifted lam) :=
  (periodicHamiltonian_shifted m q hp2 hp3 v w lam hlam).symm ▸
    (periodicSpectralDecomp m q hp2 hp3 v w lam hlam).addConstant (-(lam*(m.choose 2 : ℝ)*w.lowerBound))

end Shift

section Ensembles

variable {n q : ℕ} {hq : 0 < q} {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam β : ℝ} {hlam : 0 ≤ lam} {hβ : 0 < β}

theorem tsum_positive_weights {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ι → ℝ) :
    ∑' a : {i // 0 < w i}, w a.val * f a.val = ∑' i, w i * f i := by
  classical
  refine (tsum_subtype (s:={i | 0 < w i}) (f:=fun i => w i*f i)).trans ?_
  apply tsum_congr
  intro i
  by_cases h : 0 < w i
  · exact Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h,le_antisymm (not_lt.mp h) (hw i),zero_mul]

/-- Construct the normalized conditional fiber from the actual wavefunctions of an
ensemble at almost every outer position. The coefficients include the distinguished spin. -/
theorem ae_normalized_ensemble_fiber {n q : ℕ} {ι : Type*} [Countable ι] (t : ι → ℝ)
    (ht : ∀ a, 0 ≤ t a) (ψ : ι → L2AsTorus (n+1) q) (ρ : Torus3 → ℝ)
    (hρ : ∀ᵐ x ∂lebesgueTorus3, 0 < ρ x)
    (hm : (fun x => ∑' a, t a * periodicDensity (ψ a) x) =ᵐ[lebesgueTorus3] ρ) :
    ∀ᵐ x ∂lebesgueTorus3, ∃ u : ActiveFiberH {a : ι // 0 < t a} n q,
      ‖u‖ = 1 ∧ ∀ a σ, ∀ᵐ Y ∂lebesgueTorus3N n, ∀ τ,
        (u (a,σ)).val Y τ =
          ((Real.sqrt (((n+1:ℕ):ℝ)*t a.val) / Real.sqrt (ρ x) : ℝ):ℂ) *
            (ψ a.val).toL2 ((torusSplit 0).symm (x,Y)) ((0:Fin (n+1)).insertNth σ τ) := by
  classical
  filter_upwards [ae_all_iff.mpr (fun a => ae_antisymmetric_spin_slices (ψ a)),hρ,hm] with x hs hx hr
  choose f hf hmass using hs
  let I := {a : ι // 0 < t a}
  have e (a : I) : ∑ σ : Fin q, ((n+1:ℕ):ℝ)*t a.val*‖f a.val σ‖^2 =
      t a.val * periodicDensity (ψ a.val) x := by
    rw [← hmass,← Finset.mul_sum]; ring
  have hpos (a : I) (σ : Fin q) : 0 ≤ ((n+1:ℕ):ℝ)*t a.val*‖f a.val σ‖^2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) a.property.le) (sq_nonneg _)
  have hP : (∑' a : I, t a.val * periodicDensity (ψ a.val) x) = ρ x :=
    (tsum_positive_weights t ht _).trans hr
  have hsum : Summable (fun a : I => t a.val * periodicDensity (ψ a.val) x) := by
    by_contra h
    exact hx.ne' (hP.symm.trans (tsum_eq_zero_of_not_summable h))
  let g (a : I × Fin q) := ((n+1:ℕ):ℝ)*t a.1.val*‖f a.1.val a.2‖^2
  have he a : ∑' σ : Fin q, g (a,σ) = t a.val * periodicDensity (ψ a.val) x :=
    (tsum_fintype _).trans (e a)
  have hgs : Summable g := (summable_prod_of_nonneg (fun a => hpos a.1 a.2)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, hsum.congr fun a => (he a).symm⟩
  have hmass' : ∑' a, g a = ρ x := hgs.tsum_prod.trans ((tsum_congr he).trans hP)
  let u := normalizedActiveFiber t f (ρ x) hx hmass'
  refine ⟨u,normalizedActiveFiber_norm _ _ _ _ _,fun a σ => ?_⟩
  let c : ℂ := ((Real.sqrt (((n+1:ℕ):ℝ)*t a.val) / Real.sqrt (ρ x) : ℝ):ℂ)
  filter_upwards [hf a.val σ,Lp.coeFn_smul c (f a.val σ).val] with Y hy hm τ
  change (c • (f a.val σ).val) Y τ = c * _
  rw [hm,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,hy]

def PeriodicGroundStateEnsemble.positiveSupport
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam where
  index := {a // 0 < Γ.weight a}
  countable := by let := Γ.countable; infer_instance
  weight a := Γ.weight a.val
  weight_nonneg a := a.property.le
  weight_tsum := by
    simpa only [mul_one] using
      (tsum_positive_weights Γ.weight Γ.weight_nonneg (fun _ => 1)).trans (by simpa only [mul_one] using Γ.weight_tsum)
  stateH2 a := Γ.stateH2 a.val
  orthonormal := Γ.orthonormal.comp Subtype.val Subtype.val_injective
  is_ground_eigen a := Γ.is_ground_eigen a.val

theorem PeriodicGroundStateEnsemble.positiveSupport_density
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    groundEnsembleDensity Γ.positiveSupport = groundEnsembleDensity Γ := by
  funext x
  exact tsum_positive_weights Γ.weight Γ.weight_nonneg
    (fun a => periodicDensity (H2AsTorus.toL2As (N:=n+1) (q:=q) (Γ.stateH2 a)) x)

theorem PeriodicGroundStateEnsemble.positiveSupport_H2
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    ∑' a, Γ.positiveSupport.weight a * ‖Γ.positiveSupport.stateH2 a‖^2 =
      ∑' a, Γ.weight a * ‖Γ.stateH2 a‖^2 :=
  tsum_positive_weights Γ.weight Γ.weight_nonneg (fun a => ‖Γ.stateH2 a‖^2)

/-- Compact resolvent makes every orthonormal family at the ground energy finite. -/
theorem PeriodicGroundStateEnsemble.finite_index
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) : Finite Γ.index := by
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  have hc := periodicHamiltonian_hasCompactResolvent (n+1) q hp2 hp3 v w lam hlam
  have h := hc.northcott_norm_of_orthonormal Γ.orthonormal
    (lam := fun _ => (E : ℂ)) Γ.is_ground_eigen
  have hf := h.finite_le ‖(E : ℂ)‖
  simpa only [le_refl, Set.ofPred_true, Set.finite_univ_iff] using hf

/-- View a ground-state ensemble as a trial ensemble for the constrained search. -/
def PeriodicGroundStateEnsemble.toEnsemble
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) : PeriodicEnsemble n q where
  index := Γ.index
  countable := Γ.countable
  weight := Γ.weight
  weight_nonneg := Γ.weight_nonneg
  weight_tsum := Γ.weight_tsum
  state a := H2AsTorus.toH1As (N := n+1) (q := q) (Γ.stateH2 a)
  orthonormal := Γ.orthonormal
  kinetic_summable := by
    let := Γ.finite_index
    let := Fintype.ofFinite Γ.index
    exact (hasSum_fintype _).summable

theorem groundEnsembleDensity_toEnsemble
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    ensembleDensity Γ.toEnsemble = groundEnsembleDensity Γ := rfl

set_option maxHeartbeats 1600000 in
/-- The Gibbs second Sobolev moment controls its mean kinetic energy. -/
theorem CanonicalGibbsState.kinetic_summable
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) :
    Summable (fun a => Γ.weight a *
      (H2AsTorus.toH1As (N := n+1) (q := q) (Γ.spec.eigvec a)).kineticEnergy) := by
  let J := H2AsTorus.toH1As (N := n+1) (q := q)
  have hw a : 0 ≤ Γ.weight a := by rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  refine ((canonicalGibbs_H2_summable Γ).mul_left (‖J‖^2)).of_nonneg_of_le
    (fun a => mul_nonneg (hw a) (h1as_kinetic_le_norm_sq (J (Γ.spec.eigvec a))).1) (fun a => ?_)
  calc
    _ ≤ Γ.weight a * ‖J (Γ.spec.eigvec a)‖^2 := mul_le_mul_of_nonneg_left (h1as_kinetic_le_norm_sq (J (Γ.spec.eigvec a))).2 (hw a)
    _ ≤ Γ.weight a * (‖J‖ * ‖Γ.spec.eigvec a‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm _) 2) (hw a)
    _ = _ := by ring

def CanonicalGibbsState.toEnsemble
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) : PeriodicEnsemble n q where
  index := Γ.spec.index
  weight := Γ.weight
  weight_nonneg a := by rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  weight_tsum := Γ.weight_tsum
  state a := H2AsTorus.toH1As (N := n+1) (q := q) (Γ.spec.eigvec a)
  orthonormal := Γ.spec.orthonormal
  kinetic_summable := Γ.kinetic_summable

theorem canonicalGibbsDensity_toEnsemble
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) :
    ensembleDensity Γ.toEnsemble = Γ.density := rfl

set_option maxHeartbeats 2500000 in
private theorem hasSum_ensemble_form (Γ : PeriodicEnsemble n q)
    (V σ : Lp ℝ 2 lebesgueTorus3) (hσ : ensembleDensity Γ =ᵐ[lebesgueTorus3] σ)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    HasSum (fun a => Γ.weight a * (periodicForm V w.pot lam (Γ.state a) (Γ.state a)).re)
      (ensembleKinetic Γ + lam * ensembleInteraction w.pot Γ + ⟪V,σ⟫_ℝ) := by
  classical
  let δ a := periodicDensity (H1AsTorus.toL2As (N:=n+1) (q:=q) (Γ.state a))
  let D a := (periodicDensity_H1_memLp (Γ.state a)).toLp (δ a)
  have hD a : ⇑(D a) =ᵐ[lebesgueTorus3] δ a := (periodicDensity_H1_memLp _).coeFn_toLp
  have hpos a x : 0 ≤ δ a x :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hpair (U : Lp ℝ 2 lebesgueTorus3) (a : Γ.index) :
      ⟪U,D a⟫_ℝ = ∫ x, U x * δ a x ∂lebesgueTorus3 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD a] with x hx
    change D a x * U x = _
    rw [hx, mul_comm]
  let F a x := Γ.weight a * (V x * δ a x)
  have hF a : Integrable (F a) lebesgueTorus3 := by
    apply Integrable.const_mul
    refine (L2.integrable_inner (𝕜:=ℝ) (D a) V).congr ?_
    filter_upwards [hD a] with x hx
    change V x * D a x = _
    rw [hx]
  obtain ⟨B,hB⟩ := exists_periodicForm (n+1) q |V| w 0
  have habs a : (∫ x, ‖F a x‖ ∂lebesgueTorus3) = Γ.weight a * ⟪|V|,D a⟫_ℝ := by
    rw [hpair, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_abs V] with x hx
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Γ.weight_nonneg a),
      abs_of_nonneg (hpos a x), hx]
  have hs : Summable (fun a => ∫ x, ‖F a x‖ ∂lebesgueTorus3) := by
    refine ((ensemble_hasSum_H1 Γ).summable.mul_left ‖B‖).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun a => ?_)
    rw [habs]
    have he := form_density_pairing (Γ.state a) |V| w.pot 0 (hD a).symm
    rw [zero_mul, add_zero, ← hB] at he
    have hb := (Complex.re_le_norm (B (Γ.state a) (Γ.state a))).trans ((B (Γ.state a)).le_opNorm (Γ.state a))
    have hb' := mul_le_mul_of_nonneg_right (B.le_opNorm (Γ.state a)) (norm_nonneg (Γ.state a))
    have hk := (h1as_kinetic_le_norm_sq (Γ.state a)).1
    calc
      _ ≤ Γ.weight a * (‖B‖ * ‖Γ.state a‖^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [he, hb.trans hb', hk]) (Γ.weight_nonneg a)
      _ = _ := by ring
  have hV : HasSum (fun a => Γ.weight a * ⟪V,D a⟫_ℝ) ⟪V,σ⟫_ℝ := by
    have hi := hasSum_integral_of_summable_integral_norm hF hs
    have he : (∫ x, ∑' a, F a x ∂lebesgueTorus3) = ⟪V,σ⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hσ] with x hx
      change (∑' a, Γ.weight a * (V x * δ a x)) = σ x * V x
      rw [← hx, show ensembleDensity Γ x = ∑' a, Γ.weight a * δ a x from rfl, ← tsum_mul_right]
      apply tsum_congr
      intro a
      ring
    rw [he] at hi
    apply hi.congr_fun
    intro a
    rw [hpair]
    exact (integral_const_mul ..).symm
  obtain ⟨ι, hf, hex⟩ := ensemble_intrinsic_operator n q w hlam
  let := hf
  obtain ⟨L, b, hL⟩ := hex
  have hint (a) : H1AsTorus.kineticEnergy (Γ.state a) +
      lam * pairInteractionEnergy w.pot (Γ.state a) = b + ‖L (Γ.state a)‖^2 := by
    simpa [ensembleKinetic, ensembleInteraction, PeriodicEnsemble.pure] using
      hL (PeriodicEnsemble.pure (Γ.state a) (Γ.orthonormal.norm_eq_one a))
  have hw : HasSum Γ.weight 1 := Γ.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  rw [hL Γ, ← one_mul b]
  apply (((hw.mul_right b).add (ensemble_quadratic_summable Γ L).hasSum).add hV).congr_fun
  intro a
  have he := form_density_pairing (Γ.state a) V w.pot lam (hD a).symm
  change Γ.weight a * _ = Γ.weight a * b + Γ.weight a * ‖L (Γ.state a)‖^2 + Γ.weight a * ⟪V,D a⟫_ℝ
  rw [← mul_add, ← hint, ← mul_add, he]
  ring

private theorem constrained_and_subdiff_of_energy_bound (w : Torus3 → ℝ) (lam : ℝ)
    (t : ℝ≥0) (V ρ : Lp ℝ 2 lebesgueTorus3) (Γ : PeriodicEnsemble n q)
    (hρ : ensembleDensity Γ =ᵐ[lebesgueTorus3] ρ) (E : ℝ)
    (hl : ∀ (Δ : PeriodicEnsemble n q) (σ : Lp ℝ 2 lebesgueTorus3),
      ensembleDensity Δ =ᵐ[lebesgueTorus3] σ → E ≤ ensembleKinetic Δ +
        lam * ensembleInteraction w Δ - (t : ℝ)*vonNeumannEntropy Δ + ⟪V,σ⟫_ℝ)
    (he : ensembleKinetic Γ + lam * ensembleInteraction w Γ -
      (t : ℝ)*vonNeumannEntropy Γ + ⟪V,ρ⟫_ℝ = E) :
    IsGibbsConstrainedMinimizer w lam t ρ Γ ∧ InGibbsSubdiff n q w lam t ρ (-V) := by
  have hF (σ : Lp ℝ 2 lebesgueTorus3) :
      ((E - ⟪V,σ⟫_ℝ : ℝ) : EReal) ≤ gibbsFreeEnergy n q w lam t σ := by
    apply le_sInf
    rintro _ ⟨Δ,hΔ,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (sub_le_iff_le_add.mpr (hl Δ σ hΔ))
  have hr := gibbsFreeEnergy_le_trial w lam t Γ hρ
  have eq := le_antisymm hr (by simpa only [← he, add_sub_cancel_right] using hF ρ)
  refine ⟨⟨hρ,eq.symm⟩, (hr.trans_lt (EReal.coe_lt_top _)).ne, fun σ => ?_⟩
  rw [eq, ← EReal.coe_add, inner_neg_left, inner_sub_right]
  apply le_trans _ (hF σ)
  exact EReal.coe_le_coe_iff.mpr (by linarith only [he])

set_option synthInstance.maxHeartbeats 210000 in
set_option maxHeartbeats 1400000 in
private theorem form_of_normalized_eigenvector (z : H2AsTorus (n+1) q) (E : ℝ)
    (h : H2AsTorus.toL2As (N:=n+1) (q:=q) z ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain)
    (he : periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,h⟩ =
      (E : ℂ) • H2AsTorus.toL2As (N:=n+1) (q:=q) z)
    (hn : ‖H2AsTorus.toL2As (N:=n+1) (q:=q) z‖ = 1) :
    let u := H2AsTorus.toH1As (N:=n+1) (q:=q) z
    (periodicForm (toL2Lp v.val hp2) w.pot lam u u).re = E := by
  intro u
  have hh := periodicHamiltonian_form_eq (n+1) q hp2 hp3 v w lam hlam u z
  change ⟪H2AsTorus.toL2As (N:=n+1) (q:=q) z,
    periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,h⟩⟫_ℂ =
    periodicForm (toL2Lp v.val hp2) w.pot lam u u at hh
  rw [← hh,he,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
  simp

set_option maxHeartbeats 1800000 in
private theorem groundEnsemble_variational
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam)
    (ρ : Lp ℝ 2 lebesgueTorus3) (hρ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ) :
    IsGibbsConstrainedMinimizer w.pot lam 0 ρ Γ.toEnsemble ∧
      InLiebSubdiff n q w.pot lam ρ (-toL2Lp v.val hp2) := by
  let V := toL2Lp v.val hp2
  let E := periodicGroundEnergy (n+1) q V w.pot lam
  obtain ⟨B,hB⟩ := exists_periodicForm (n+1) q V w lam
  have hb := complex_form_lower (n+1) q hp2 hp3 v w lam hlam B hB
  let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
  have lower (u : H1AsTorus (n+1) q) (hu : ‖J u‖ = 1) :
      E ≤ (periodicForm V w.pot lam u u).re := by
    apply csInf_le _ (show (periodicForm V w.pot lam u u).re ∈
      {r | ∃ z : H1AsTorus (n+1) q, ‖J z‖ = 1 ∧ r = (periodicForm V w.pot lam z z).re} from
      ⟨u,hu,rfl⟩)
    refine ⟨-(periodicHamiltonianBound hp2 hp3 v w lam (n+1) + 1), ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have h := hb z
    rw [hB, show ‖J z‖ = 1 from hz, one_pow, mul_one] at h
    linarith only [h, sq_nonneg ‖z‖]
  apply constrained_and_subdiff_of_energy_bound w.pot lam 0 V ρ Γ.toEnsemble hρ E
  · intro Δ σ hσ
    simp only [NNReal.coe_zero, zero_mul, sub_zero]
    have hw : HasSum Δ.weight 1 := Δ.summable_weight.hasSum_iff.mpr Δ.weight_tsum
    have hl := hw.mul_right E
    rw [one_mul] at hl
    exact hasSum_le (fun a => mul_le_mul_of_nonneg_left
      (lower (Δ.state a) (Δ.orthonormal.norm_eq_one a)) (Δ.weight_nonneg a)) hl
      (hasSum_ensemble_form Δ V σ hσ w lam hlam)
  · simp only [NNReal.coe_zero, zero_mul, sub_zero]
    have hs := hasSum_ensemble_form Γ.toEnsemble V ρ hρ w lam hlam
    have hw : HasSum Γ.weight 1 := Γ.toEnsemble.summable_weight.hasSum_iff.mpr Γ.weight_tsum
    have he (a : Γ.index) :
        (periodicForm V w.pot lam (Γ.toEnsemble.state a) (Γ.toEnsemble.state a)).re = E := by
      obtain ⟨ha,hea⟩ := Γ.is_ground_eigen a
      exact form_of_normalized_eigenvector _ _ ha hea (Γ.orthonormal.norm_eq_one a)
    have hs' : HasSum (fun a => Γ.weight a * E)
        (ensembleKinetic Γ.toEnsemble + lam * ensembleInteraction w.pot Γ.toEnsemble + ⟪V,ρ⟫_ℝ) :=
      hs.congr_fun fun a => congrArg (Γ.weight a * ·) (he a).symm
    simpa only [one_mul] using hs'.unique (hw.mul_right E)

theorem groundEnsemble_isConstrainedMinimizer
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam)
    (ρ : Lp ℝ 2 lebesgueTorus3) (hρ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ) :
    IsGibbsConstrainedMinimizer w.pot lam 0 ρ Γ.toEnsemble :=
  (groundEnsemble_variational Γ ρ hρ).1

theorem groundEnsemble_inLiebSubdiff
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam)
    (ρ : Lp ℝ 2 lebesgueTorus3) (hρ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ) :
    InLiebSubdiff n q w.pot lam ρ (-toL2Lp v.val hp2) :=
  (groundEnsemble_variational Γ ρ hρ).2

private theorem spectral_heat_form {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (b : HilbertBasis ι ℂ X) (g : ι → ℝ) (hg : Summable g)
    (hg₀ : ∀ i, 0 ≤ g i) :
    ∃ K : X → ℝ, Continuous K ∧
      ∀ x, HasSum (fun i => g i * ‖⟪b i,x⟫_ℂ‖^2) (K x) := by
  let F (i : ι) (x : X) := g i * ‖⟪b i,x⟫_ℂ‖^2
  have hb (i : ι) (x : X) : ‖⟪b i,x⟫_ℂ‖ ≤ ‖x‖ := by
    simpa only [b.orthonormal.norm_eq_one i, one_mul] using norm_inner_le_norm (𝕜:=ℂ) (b i) x
  have bound i x : ‖F i x‖ ≤ g i * ‖x‖^2 := by
    change ‖g i * ‖⟪b i,x⟫_ℂ‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hg₀ _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i x) 2) (hg₀ i)
  refine ⟨fun x => ∑' i, F i x, continuous_iff_continuousAt.mpr fun x => ?_,
    fun x => ((hg.mul_right (‖x‖^2)).of_norm_bounded (fun i => bound i x)).hasSum⟩
  let R := ‖x‖+1
  let U := {y : X | ‖y‖ < R}
  have hU : U ∈ nhds x := (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [R])
  apply ContinuousWithinAt.continuousAt _ hU
  apply (continuousOn_tsum (f:=F) (s:=U) (fun i => by dsimp [F]; fun_prop)
    (hg.mul_right (R^2)) (fun i y hy => (bound i y).trans ?_)) x (by simp [U,R])
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hy) 2) (hg₀ i)

private theorem heat_trace_bessel {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (b : HilbertBasis ι ℂ X) {g : ι → ℝ} (hg : Summable g)
    (hg₀ : ∀ i, 0 ≤ g i) {K : X → ℝ}
    (hK : ∀ x, HasSum (fun i => g i * ‖⟪b i,x⟫_ℂ‖^2) (K x))
    {ψ : κ → X} (hψ : Orthonormal ℂ ψ) :
    Summable (fun a => K (ψ a)) ∧ ∑' a, K (ψ a) ≤ ∑' i, g i := by
  have hp (x : X) : 0 ≤ K x := (hK x).nonneg (fun i => mul_nonneg (hg₀ i) (sq_nonneg _))
  have hfin (s : Finset κ) : ∑ a ∈ s, K (ψ a) ≤ ∑' i, g i := by
    apply hasSum_le _ (hasSum_sum (s:=s) (fun a _ => hK (ψ a))) hg.hasSum
    intro i
    rw [← Finset.mul_sum]
    apply mul_le_of_le_one_right (hg₀ i)
    simpa only [norm_inner_symm (b i) _, b.orthonormal.norm_eq_one i, one_pow]
      using (show ∑ a ∈ s, ‖⟪b i,ψ a⟫_ℂ‖^2 ≤ ‖b i‖^2 from by
        simpa only [norm_inner_symm (b i) _] using hψ.sum_inner_products_le (s:=s) (b i))
  exact ⟨summable_of_sum_le (fun a => hp _) hfin, Real.tsum_le_of_sum_le (fun a => hp _) hfin⟩

private theorem single_weight_entropy_bound (t E Z s : ℝ) (hZ : 0 < Z) (hs : 0 ≤ s) :
    Real.negMulLog s ≤ t*(s*E) + s*Real.log Z + Real.exp (-t*E)/Z - s := by
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    simp [div_nonneg (Real.exp_pos _).le hZ.le]
  · have hp := div_pos (Real.exp_pos (-t*E)) hZ
    have he := Real.log_le_sub_one_of_pos (div_pos hp h)
    rw [Real.log_div hp.ne' h.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at he
    have hh := mul_le_mul_of_nonneg_right he h.le
    rw [sub_mul (Real.exp (-t*E)/Z/s) 1, div_mul_cancel₀ _ h.ne', one_mul] at hh
    unfold Real.negMulLog
    linarith

set_option maxHeartbeats 2000000 in
private theorem spectral_entropy_plane (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v)
    {K : L2AsTorus (n+1) q → ℝ} (hc : Continuous K)
    (hK : ∀ x, HasSum (fun i => Real.exp (-β*Γ.spec.eigval i) * ‖⟪Γ.spec.basis i,x⟫_ℂ‖^2) (K x))
    {s : ℝ} (hs : 0 ≤ s) (u : H1AsTorus (n+1) q) :
    let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
    let Q := (periodicForm (toL2Lp v.val hp2) w.pot lam u u).re
    (Real.negMulLog s - s*Real.log Γ.partition + s)*‖J u‖^2 ≤
      (β*s)*Q + K (J u)/Γ.partition := by
  let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
  let Q (z : H1AsTorus (n+1) q) := (periodicForm (toL2Lp v.val hp2) w.pot lam z z).re
  let A := Real.negMulLog s - s*Real.log Γ.partition + s
  change A * ‖J u‖^2 ≤ (β*s)*Q u + K (J u)/Γ.partition
  have hQ : Continuous Q := Complex.continuous_re.comp (continuous_periodicForm_diag (n+1) q _ w lam)
  apply isClosed_property (denseRange_H2As_to_H1As (n+1) q)
    (p:=fun z => A * ‖J z‖^2 ≤ (β*s)*Q z + K (J z)/Γ.partition) ?_ ?_ u
  · exact isClosed_le (continuous_const.mul (J.continuous.norm.pow 2))
      ((continuous_const.mul hQ).add ((hc.comp J.continuous).div_const _))
  · intro z
    let L := H2AsTorus.toH1As (N:=n+1) (q:=q)
    let x := H2AsTorus.toL2As (N:=n+1) (q:=q) z
    let H := periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam
    have hx : x ∈ H.domain := by
      rw [periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam]; exact ⟨z,rfl⟩
    let y := H ⟨x,hx⟩
    let b := Γ.spec.basis
    let P i := ‖⟪b i,x⟫_ℂ‖^2
    have hform : Q (L z) = (⟪y,x⟫_ℂ).re :=
      (congrArg Complex.re (periodicHamiltonian_form_eq (n+1) q hp2 hp3 v w lam hlam (L z) z)).symm.trans
        (inner_re_symm (𝕜:=ℂ) x y)
    have hy (i) : ⟪y,b i⟫_ℂ * ⟪b i,x⟫_ℂ = ((Γ.spec.eigval i * P i : ℝ) : ℂ) := by
      obtain ⟨hi,he⟩ := Γ.spec.hasEigenvector i
      have hh := (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam (n+1) q).isFormalAdjoint
        ⟨x,hx⟩ ⟨b i,hi⟩
      change ⟪y,b i⟫_ℂ = ⟪x,H ⟨b i,hi⟩⟫_ℂ at hh
      rw [hh,he,inner_smul_right,← inner_conj_symm x (b i),mul_assoc,RCLike.conj_mul]
      dsimp only [P,b]
      push_cast
      ring_nf
      rfl
    have hmean : HasSum (fun i => Γ.spec.eigval i * P i) (Q (L z)) := by
      rw [hform]
      simpa only [hy, Complex.ofReal_re] using Complex.hasSum_re (b.hasSum_inner_mul_inner y x)
    apply hasSum_le _ ((b.hasSum_norm_sq_inner x).mul_left A)
      ((hmean.mul_left (β*s)).add ((hK x).div_const Γ.partition))
    intro i
    have he := single_weight_entropy_bound β (Γ.spec.eigval i) Γ.partition s Γ.partition_pos hs
    have hh : A ≤ (β*s)*Γ.spec.eigval i + Real.exp (-β*Γ.spec.eigval i)/Γ.partition := by
      dsimp only [A]; linarith
    change A * P i ≤ _ + _ / _
    convert mul_le_mul_of_nonneg_right hh (sq_nonneg _) using 1
    ring

set_option maxHeartbeats 2200000 in
private theorem gibbs_energy_lower (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v)
    (Δ : PeriodicEnsemble n q) (σ : Lp ℝ 2 lebesgueTorus3)
    (hσ : ensembleDensity Δ =ᵐ[lebesgueTorus3] σ) :
    -Real.log Γ.partition / β ≤ ensembleKinetic Δ + lam * ensembleInteraction w.pot Δ -
      β⁻¹ * vonNeumannEntropy Δ + ⟪toL2Lp v.val hp2,σ⟫_ℝ := by
  let V := toL2Lp v.val hp2
  let ψ a := H1AsTorus.toL2As (N:=n+1) (q:=q) (Δ.state a)
  let Q a := (periodicForm V w.pot lam (Δ.state a) (Δ.state a)).re
  let g i := Real.exp (-β * Γ.spec.eigval i)
  obtain ⟨K,hc,hK⟩ := spectral_heat_form Γ.spec.basis g
    (Γ.spec.summable_exp_neg_mul_eigval hβ) (fun i => (Real.exp_pos _).le)
  obtain ⟨hheat,htrace⟩ := heat_trace_bessel Γ.spec.basis
    (Γ.spec.summable_exp_neg_mul_eigval hβ) (fun i => (Real.exp_pos _).le) hK Δ.orthonormal
  have hw : HasSum Δ.weight 1 := Δ.summable_weight.hasSum_iff.mpr Δ.weight_tsum
  have hE := hasSum_ensemble_form Δ V σ hσ w lam hlam
  let M a := β * (Δ.weight a * Q a) + Δ.weight a * Real.log Γ.partition +
      K (ψ a)/Γ.partition - Δ.weight a
  have hM : HasSum M (β*(ensembleKinetic Δ + lam*ensembleInteraction w.pot Δ + ⟪V,σ⟫_ℝ) +
      Real.log Γ.partition + (∑' a, K (ψ a))/Γ.partition - 1) := by
    simpa only [one_mul] using
      ((((hE.mul_left β).add (hw.mul_right (Real.log Γ.partition))).add (hheat.hasSum.div_const _)).sub hw)
  have hle a : Real.negMulLog (Δ.weight a) ≤ M a := by
    have h := spectral_entropy_plane Γ hc hK (Δ.weight_nonneg a) (Δ.state a)
    change (_ - _ + _) * ‖ψ a‖^2 ≤ (β*Δ.weight a)*Q a + _ at h
    rw [show ‖ψ a‖ = 1 from Δ.orthonormal.norm_eq_one a,one_pow,mul_one] at h
    dsimp only [M]
    linarith
  have hpos a := Real.negMulLog_nonneg (Δ.weight_nonneg a)
    ((Δ.summable_weight.le_tsum a (fun i _ => Δ.weight_nonneg i)).trans_eq Δ.weight_tsum)
  have hent := hasSum_le hle (hM.summable.of_nonneg_of_le hpos hle).hasSum hM
  change vonNeumannEntropy Δ ≤ _ at hent
  have htr : (∑' a, K (ψ a))/Γ.partition ≤ 1 :=
    (div_le_one Γ.partition_pos).mpr (htrace.trans_eq Γ.partition_eq.symm)
  apply (div_le_iff₀ hβ).mpr
  have hinv := inv_mul_cancel₀ hβ.ne'
  dsimp only [V] at hent
  nlinarith only [hent, htr, congrArg (vonNeumannEntropy Δ * ·) hinv]

set_option maxHeartbeats 1300000 in
private theorem canonical_ensemble_energy (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v)
    (ρ : Lp ℝ 2 lebesgueTorus3) (hρ : Γ.density =ᵐ[lebesgueTorus3] ρ) :
    ensembleKinetic Γ.toEnsemble + lam*ensembleInteraction w.pot Γ.toEnsemble -
      β⁻¹*vonNeumannEntropy Γ.toEnsemble + ⟪toL2Lp v.val hp2,ρ⟫_ℝ = -Real.log Γ.partition / β := by
  let V := toL2Lp v.val hp2
  have he (a : Γ.spec.index) :
      (periodicForm V w.pot lam (Γ.toEnsemble.state a) (Γ.toEnsemble.state a)).re = Γ.spec.eigval a := by
    obtain ⟨ha,hea⟩ := Γ.spec.eigen_eq a
    exact form_of_normalized_eigenvector _ _ ha hea (Γ.spec.orthonormal.norm_eq_one a)
  have hE := hasSum_ensemble_form Γ.toEnsemble V ρ hρ w lam hlam
  have hE' : HasSum (fun a => Γ.weight a * Γ.spec.eigval a)
      (ensembleKinetic Γ.toEnsemble + lam*ensembleInteraction w.pot Γ.toEnsemble + ⟪V,ρ⟫_ℝ) :=
    hE.congr_fun fun a => congrArg (Γ.weight a * ·) (he a).symm
  have hw : HasSum Γ.weight 1 := Γ.toEnsemble.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  have hS := (hE'.mul_left β).add (hw.mul_right (Real.log Γ.partition))
  have heq (i) : Real.negMulLog (Γ.weight i) =
      β * (Γ.weight i * Γ.spec.eigval i) + Γ.weight i * Real.log Γ.partition := by
    have hl : Real.log (Γ.weight i) = -β*Γ.spec.eigval i - Real.log Γ.partition := by
      rw [Γ.weight_eq, Real.log_div (Real.exp_pos _).ne' Γ.partition_pos.ne', Real.log_exp]
    rw [Real.negMulLog,hl]
    ring
  have hh := (hS.congr_fun heq).tsum_eq
  change vonNeumannEntropy Γ.toEnsemble = _ at hh
  rw [hh, one_mul]
  dsimp only [V]
  field_simp
  ring

theorem canonicalGibbsState_isConstrainedMinimizer
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v)
    (ρ : Lp ℝ 2 lebesgueTorus3) (hρ : Γ.density =ᵐ[lebesgueTorus3] ρ) :
    IsGibbsConstrainedMinimizer w.pot lam ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩ ρ Γ.toEnsemble :=
  (constrained_and_subdiff_of_energy_bound w.pot lam ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
    (toL2Lp v.val hp2) ρ Γ.toEnsemble hρ _ (gibbs_energy_lower Γ) (canonical_ensemble_energy Γ ρ hρ)).1

theorem canonicalGibbsState_inGibbsSubdiff
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v)
    (ρ : Lp ℝ 2 lebesgueTorus3) (hρ : Γ.density =ᵐ[lebesgueTorus3] ρ) :
    InGibbsSubdiff n q w.pot lam ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩ ρ (-toL2Lp v.val hp2) :=
  (constrained_and_subdiff_of_energy_bound w.pot lam ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
    (toL2Lp v.val hp2) ρ Γ.toEnsemble hρ _ (gibbs_energy_lower Γ) (canonical_ensemble_energy Γ ρ hρ)).2

private theorem summable_spectral_second_moment {ι : Type*} (W X E f t : ι → ℝ)
    (K Z : ℝ) (hw : ∀ a, W a = t a / Z) (hW : ∀ a, 0 ≤ W a)
    (hf : ∀ a, 0 ≤ f a) (hX : ∀ a, 1+|E a| ≤ X a)
    (hK : ∀ a, f a ≤ K*(X a)^8) (hs : Summable (fun a => (X a)^18*t a)) :
    Summable (fun a => W a * (1+(E a)^2) * (f a)^2) := by
  apply (hs.mul_left (K^2/Z)).of_nonneg_of_le
    (fun a => mul_nonneg (mul_nonneg (hW a) (by positivity)) (sq_nonneg _))
  intro a
  have hx : 1+(E a)^2 ≤ (X a)^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) (hX a) 2,sq_abs (E a),abs_nonneg (E a)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx (hW a))
    (pow_le_pow_left₀ (hf a) (hK a) 2) (sq_nonneg _) (mul_nonneg (hW a) (sq_nonneg _))).trans_eq ?_
  rw [hw]; ring

set_option maxHeartbeats 1200000 in
/-- Polynomial eigenfunction control and the Boltzmann tail give a finite second energy
moment even after taking two spatial derivatives. -/
theorem canonicalGibbs_energy_H2_summable
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) :
    Summable (fun a => Γ.weight a * (1+(Γ.spec.eigval a)^2) * ‖Γ.spec.eigvec a‖^2) := by
  obtain ⟨C,hC,hcount⟩ := count_eigenvalues_le_polynomial (n+1) q hp2 hp3 w lam hlam
  obtain ⟨K,hK,hvec⟩ := normalized_eigenvector_h2_bound (n+1) q hp2 hp3 w lam hlam
  let X a := 1 + ‖v‖ + |Γ.spec.eigval a|
  apply summable_spectral_second_moment Γ.weight X Γ.spec.eigval (fun a => ‖Γ.spec.eigvec a‖)
    (fun a => Real.exp (-β*Γ.spec.eigval a)) K Γ.partition Γ.weight_eq
  · intro a; rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  · exact fun _ => norm_nonneg _
  · intro a; dsimp [X]; linarith [norm_nonneg v]
  · intro a
    obtain ⟨hd,he⟩ := Γ.spec.eigen_eq a
    exact hvec v _ _ hd (Γ.spec.orthonormal.norm_eq_one a) he
  · exact Γ.spec.summable_boltzmann_moment hC.le (norm_nonneg v) (12*(n+1)) (hcount v Γ.spec) 18 hβ

set_option maxHeartbeats 1200000 in
/-- The energy-weighted slice series converges uniformly in the distinguished position
for each fixed Hamiltonian and inverse temperature. -/
theorem canonicalGibbs_energy_slice_continuous
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) :
    Continuous (fun x : Torus3 => ∑' a, Γ.weight a * (1+(Γ.spec.eigval a)^2) *
      ‖sliceH2 (Γ.spec.eigvec a).val x‖^2) := by
  let D := ‖embedding_H2_C0L2 n q‖
  apply continuous_tsum (fun a => continuous_const.mul ((embedding_H2_C0L2 n q
    (Γ.spec.eigvec a).val).continuous.norm.pow 2)) ((canonicalGibbs_energy_H2_summable Γ).mul_left (D^2))
  intro a x
  have hw : 0 ≤ Γ.weight a := by rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  have hs : ‖sliceH2 (Γ.spec.eigvec a).val x‖ ≤ D*‖Γ.spec.eigvec a‖ :=
    (ContinuousMap.norm_coe_le_norm _ x).trans ((embedding_H2_C0L2 n q).le_opNorm _)
  change ‖Γ.weight a * (1+(Γ.spec.eigval a)^2) * ‖sliceH2 (Γ.spec.eigvec a).val x‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw (by positivity)) (sq_nonneg _))]
  calc _ ≤ Γ.weight a * (1+(Γ.spec.eigval a)^2) * (D*‖Γ.spec.eigvec a‖)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (mul_nonneg hw (by positivity))
       _ = _ := by ring


/-- The graph-norm estimate for the original ground ensemble. -/
theorem groundEnsemble_H2_moment_bound (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
        (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam),
        let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
        Real.sqrt (∑' a, Γ.weight a * ‖Γ.stateH2 a‖^2) ≤ C * (1+‖v‖+|E|)^8 := by
  obtain ⟨C,hC,he⟩ := normalized_eigenvector_h2_bound (n+1) q hp2 hp3 w lam hlam
  refine ⟨C,hC,?_⟩
  intro v Γ E
  let K := C * (1+‖v‖+|E|)^8
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hw : HasSum Γ.weight 1 := Γ.toEnsemble.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  have hle (i) : Γ.weight i * ‖Γ.stateH2 i‖^2 ≤ Γ.weight i * K^2 := by
    obtain ⟨hi,hiE⟩ := Γ.is_ground_eigen i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (he v _ E hi (Γ.orthonormal.norm_eq_one i) hiE) 2) (Γ.weight_nonneg i)
  apply (Real.sqrt_le_iff).mpr ⟨hk,?_⟩
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  simpa only [one_mul] using hasSum_le hle (hasSum_fintype _).summable.hasSum (hw.mul_right (K^2))

end Ensembles

set_option maxHeartbeats 1100000 in
/-- Uniform input estimates for an actual ground ensemble or canonical Gibbs ensemble
representing the prescribed density. One constant works throughout the density and temperature range. -/
theorem ground_or_gibbs_uniform_form_bounds (n q : ℕ) (hq : q=1 ∨ q=2) {p : ℝ≥0∞}
    (hp2 : 2 < p) (hp3 : p < 3) (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ}
    (hlam : 0 ≤ lam) (hβ₀ : 0 < β₀) (hM : 0 < M) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
      (Δ : PeriodicEnsemble n q),
      ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) → ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
      ensembleDensity Δ =ᵐ[lebesgueTorus3] ρ.toLp →
      ((∃ Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam, Δ = Γ.toEnsemble) ∨
        ∃ (β : ℝ) (hβ : β₀ ≤ β), Δ = (canonicalGibbsState n q (by omega) hp2.le hp3 w lam hlam β
          (hβ₀.trans_le hβ) v).toEnsemble) →
      ensembleKinetic Δ ≤ C ∧ vonNeumannEntropy Δ ≤ C ∧ ensembleInteraction w.pot Δ ≤ C ∧
      |periodicGroundEnergy (n+1) q (toL2Lp v.val hp2.le) w.pot lam| ≤ C ∧
      ∀ φ : PeriodicH1 ℂ, -C*‖φ.toL2‖^2 ≤ (1/2:ℝ)*(∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3 := by
  have hq' : 0 < q := by omega
  obtain ⟨K,hK,hkin⟩ := gibbs_kinetic_entropy_interaction_bounds n q hq' hp2 hp3 w hlam hβ₀ hM hc
  obtain ⟨G,hG,hground⟩ := gibbs_ground_energy_bound n q hq' hp2 hp3 w hlam hβ₀ hM hc
  obtain ⟨S,hS,hfloor⟩ := one_body_spectral_floor_8A4 n q hq hp2 hp3 w hlam hβ₀ hM hc
  let C := K+G+S
  have hkC : K ≤ C := by dsimp [C]; linarith
  have hgC : G ≤ C := by dsimp [C]; linarith
  have hsC : S ≤ C := by dsimp [C]; linarith
  refine ⟨C,hK.trans hkC,?_⟩
  intro v ρ Δ hρ hbound hlower hmatch hstate
  let σ := toL2Lp ρ.toLp hp2.le
  have hd : ensembleDensity Δ =ᵐ[lebesgueTorus3] σ :=
    hmatch.trans ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp.symm
  have hvar : ∃ t : ℝ≥0, (t:ℝ) ≤ β₀⁻¹ ∧
      IsGibbsConstrainedMinimizer w.pot lam t σ Δ ∧ InGibbsSubdiff n q w.pot lam t σ (-toL2Lp v.val hp2.le) := by
    rcases hstate with ⟨Γ,rfl⟩ | ⟨β,hβ,rfl⟩
    · exact ⟨0,inv_nonneg.mpr hβ₀.le,groundEnsemble_isConstrainedMinimizer Γ σ hd,
        groundEnsemble_inLiebSubdiff Γ σ hd⟩
    · let Γ := canonicalGibbsState n q hq' hp2.le hp3 w lam hlam β (hβ₀.trans_le hβ) v
      exact ⟨⟨β⁻¹,inv_nonneg.mpr (hβ₀.trans_le hβ).le⟩,inv_anti₀ hβ₀ hβ,
        canonicalGibbsState_isConstrainedMinimizer Γ σ hd, canonicalGibbsState_inGibbsSubdiff Γ σ hd⟩
  obtain ⟨t,ht,hm,hs⟩ := hvar
  obtain ⟨hk,he,hi⟩ := hkin t ht ρ hρ hbound hlower Δ hm
  refine ⟨hk.trans hkC,he.trans hkC,hi.trans hkC,(hground v t ht ρ hρ hbound hlower hs).trans hgC,fun φ => ?_⟩
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hsC) (sq_nonneg _)).trans
    (hfloor v t ht ρ hρ hbound hlower hs φ)

set_option maxHeartbeats 1200000 in
/-- The logarithmic cutoff evaluated on the physical canonical ensemble, uniformly in the
potential and in the temperature range. -/
theorem canonicalGibbsState_log_cutoff (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : 2 < p) (hp3 : p < 3) (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ}
    (hlam : 0 ≤ lam) (hβ₀ : 0 < β₀) (hM : 0 < M) (hc : 0 < c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (β : ℝ) (hβ : β₀ ≤ β)
      (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) → ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
      let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β (hβ₀.trans_le hβ) v
      Γ.density =ᵐ[lebesgueTorus3] ρ.toLp → ∀ x : Torus3,
        let L := C₁+C₂*Real.log (2+‖v‖)
        ∑' a : {a : Γ.spec.index // L < Γ.spec.eigval a}, Γ.weight a.val *
          (1+(Γ.spec.eigval a.val)^2) * ‖sliceH2 (Γ.spec.eigvec a.val).val x‖^2 ≤ 1 := by
  let h := exists_spectralBundle_bounds n q hp2.le hp3 w lam hlam
  obtain ⟨G,hG,hground⟩ := gibbs_ground_energy_bound n q hq hp2 hp3 w hlam hβ₀ hM hc
  obtain ⟨C₁,C₂,h₁,h₂,cut⟩ := exists_log_cutoff_8A6 n q h.choose_spec.choose
    h.choose_spec.choose_spec.1 hβ₀ hG
  refine ⟨C₁,C₂,h₁,h₂,?_⟩
  intro β hβ v ρ hρ hρM hρc Γ hd x
  let s := periodicSpectralDecomp (n+1) q hp2.le hp3 v w lam hlam
  let B := SpectralBundle.ofDecomp n q hp2.le hp3 w lam hlam hq v
  have hsub := canonicalGibbsState_inGibbsSubdiff Γ (toL2Lp ρ.toLp hp2.le) (hd.trans ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp.symm)
  have htemp : β⁻¹ ≤ β₀⁻¹ := inv_anti₀ hβ₀ hβ
  have hE := hground v ⟨β⁻¹, inv_nonneg.mpr (hβ₀.trans_le hβ).le⟩ htemp ρ hρ hρM hρc hsub
  rw [periodicGroundEnergy_eq_iInf_eigval (n+1) q hp2.le hp3 v w lam hlam] at hE
  change |⨅ a, s.eigval a| ≤ G at hE
  have hlo (a : B.index) : -G ≤ B.eigval a :=
    (abs_le.mp hE).1.trans (ciInf_le s.bddBelow a)
  obtain ⟨a₀,h₀⟩ := s.exists_eigval_eq_iInf (periodicSpectralDecomp_nonempty n q hq hp2.le hp3 v w lam hlam)
  exact cut (norm_nonneg v) hβ B hlo ⟨a₀,h₀.trans_le (abs_le.mp hE).2⟩ x


/-- The weak derivative of the square-root image is the square-root image of the derivative. -/
theorem hasWeakPeriodicDeriv_sqrtA_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : NonnegSelfAdjointWithSqrt H) (u : PeriodicH2 H) (Au : Lp H 2 haarTorus3)
    (hAu : ∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ A.op.domain, A.op ⟨u.toL2 x, h⟩ = Au x)
    (sqrtA_d1 : Fin 3 → Lp H 2 haarTorus3)
    (hmode : ∀ i k, ∃ hd : fourierCoeff3 (u.d1 i) k ∈ A.sqrtOp.domain,
      fourierCoeff3 (sqrtA_d1 i) k = A.sqrtOp ⟨fourierCoeff3 (u.d1 i) k, hd⟩) :
    ∃ sqrtA_u : Lp H 2 haarTorus3,
      (∀ᵐ x ∂haarTorus3, ∃ hx : u.toL2 x ∈ A.sqrtOp.domain,
        A.sqrtOp ⟨u.toL2 x, hx⟩ = sqrtA_u x) ∧
      (∀ i : Fin 3, HasWeakPeriodicDeriv sqrtA_u (sqrtA_d1 i) i) := by
  choose hm hop using fourierCoeff3_closedOp_comm A.op A.op_isClosed u.toL2 Au hAu
  let z k : A.sqrtOp.domain := ⟨fourierCoeff3 u.toL2 k, A.dom_le (hm k)⟩
  have hs : Summable (fun k => ‖A.sqrtOp (z k)‖ ^ 2) := by
    apply ((summable_norm_fourierCoeff3_sq u.toL2).add
      (summable_norm_fourierCoeff3_sq Au)).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro k
    rw [show ‖A.sqrtOp (z k)‖ ^ 2 = _ from A.sqrt_norm_sq_eq ⟨_, hm k⟩, hop]
    have h := re_inner_le_norm (𝕜 := ℂ) (fourierCoeff3 u.toL2 k) (fourierCoeff3 Au k)
    apply le_trans h
    nlinarith [sq_nonneg (‖fourierCoeff3 u.toL2 k‖ - ‖fourierCoeff3 Au k‖),
      sq_nonneg ‖fourierCoeff3 u.toL2 k‖, sq_nonneg ‖fourierCoeff3 Au k‖]
  let coeff : FourierL2 H := ⟨fun k => A.sqrtOp (z k), by
    change Memℓp (fun k => A.sqrtOp (z k)) 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_two] using hs⟩
  let f := (parsevalEquivTorus3 H).symm coeff
  have hf k : fourierCoeff3 f k = A.sqrtOp (z k) := by
    rw [← parsevalEquivTorus3_apply]
    exact congrArg (fun c : FourierL2 H => c k) ((parsevalEquivTorus3 H).apply_symm_apply coeff)
  refine ⟨f, ae_graph_of_fourierCoeff3_closedOp _ A.sqrt_selfAdjoint.isClosed _ _
    (fun k => ⟨(z k).property, (hf k).symm⟩), ?_⟩
  intro i
  apply fourierCoeff3_hasWeakPeriodicDeriv.mpr
  intro k
  obtain ⟨hd, he⟩ := hmode i k
  rw [he, hf]
  rw [← A.sqrtOp.map_smul]
  exact congrArg A.sqrtOp (Subtype.ext (u.fourierCoeff3_d1 i k))

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1800000 in
/-- With a lower bound on the shifted spectator Hamiltonian, its repeated operator on the
spin-resolved active fiber satisfies the physical square identity and the weak derivative rule. -/
theorem activeFiber_square_identity {n q : ℕ} {ι : Type*} [DecidableEq ι] {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (C_h : ℝ)
    (hfloor : ∀ x : (periodicHamiltonianWithPair n q v.val w.shifted lam).domain,
      -((n : ℝ)*C_h) * ‖(x : L2AsTorus n q)‖^2 ≤
        (⟪(x : L2AsTorus n q),periodicHamiltonianWithPair n q v.val w.shifted lam x⟫_ℂ).re) :
    let A := fiberOp_of_nonneg (shiftedPairSpectralDecomp n q hp2 hp3 v w lam hlam)
      ((n : ℝ)*C_h) hfloor (ι × Fin q)
    ∀ (u : PeriodicH2 (ActiveFiberH ι n q)) (Au : Lp (ActiveFiberH ι n q) 2 haarTorus3),
      (∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ A.op.domain, A.op ⟨u.toL2 x,h⟩ = Au x) →
      ∃ (f : Lp (ActiveFiberH ι n q) 2 haarTorus3) (g : Fin 3 → Lp (ActiveFiberH ι n q) 2 haarTorus3),
        (∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ A.sqrtOp.domain, A.sqrtOp ⟨u.toL2 x,h⟩ = f x) ∧
        (∀ i, ∀ᵐ x ∂haarTorus3, ∃ h : u.d1 i x ∈ A.sqrtOp.domain, A.sqrtOp ⟨u.d1 i x,h⟩ = g i x) ∧
        (∀ i, HasWeakPeriodicDeriv f (g i) i) ∧
        ‖u.negLaplacian + (2 : ℂ) • Au‖^2 = (∑ i, ∑ j, ‖u.d2 i j‖^2) +
          4*(∑ i, ‖g i‖^2) + 4*‖Au‖^2 := by
  intro A u Au hAu
  obtain ⟨g,hmode,hg,hs⟩ := fiber_operator_square_identity_8A9_physical A u Au hAu
  obtain ⟨f,hf,hd⟩ := hasWeakPeriodicDeriv_sqrtA_apply A u Au hAu g hmode
  exact ⟨f,g,hf,hg,hd,hs⟩

set_option maxHeartbeats 1200000 in
/-- An envelope in the spectator variable controls all first-coordinate values of an H² wave.
Its L² norm is controlled by the weighted outer Fourier norm. -/
theorem periodicH2_slice_envelope {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : PeriodicH2 (Lp H 2 ν)) :
    ∃ m : Lp ℝ 2 ν,
      (∀ᵐ x ∂haarTorus3, ∀ᵐ y ∂ν, ‖u.toL2 x y‖ ≤ m y) ∧
      ‖m‖ ≤ sliceEmbeddingConstant * Real.sqrt
        (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) := by
  let c := fourierCoeff3 u.toL2
  let W k := 1 + freqSq k
  have hw k : 0 < W k := by dsimp [W]; linarith [freqSq_nonneg k]
  have hweighted := (PeriodicH2.fourierEquiv u).property
  simp only [PeriodicH2.fourierEquiv,Equiv.coe_fn_mk,parsevalEquivTorus3_apply] at hweighted
  have h₂ : Summable (fun k => (W k * ‖c k‖) ^ (2:ℝ)) := by
    simpa only [W,c,Real.rpow_two,mul_pow] using hweighted
  have h₁ : Summable (fun k => (W k)⁻¹ ^ (2:ℝ)) := by
    simpa only [W,Real.rpow_two] using summable_inverse_freqSq_sq
  obtain ⟨hs,hb⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun k => (inv_pos.mpr (hw k)).le)
    (fun k => mul_nonneg (hw k).le (norm_nonneg (c k))) h₁ h₂
  simp only [← mul_assoc, inv_mul_cancel₀ (hw _).ne', one_mul] at hs hb
  let d k := ((Lp.memLp (c k)).norm).toLp (fun y => ‖c k y‖)
  have hd k : ⇑(d k) =ᵐ[ν] fun y => ‖c k y‖ := MemLp.coeFn_toLp _
  have hdn k : ‖d k‖ = ‖c k‖ := by rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hd k),eLpNorm_norm (c k) (Lp.aestronglyMeasurable (c k))]
  let m := ∑' k, d k
  have hds : Summable (fun k => ‖d k‖) := hs.congr fun k => (hdn k).symm
  have hm := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hds)
  let b k := smulCharLp k (c k)
  have hbn k : ‖b k‖ = ‖c k‖ := (modeIsometry k).norm_map _
  have hbs := hs.congr fun k => (hbn k).symm
  have hrep : ∑' k, b k = u.toL2 := (show HasSum b u.toL2 from tendsto_trigProj u.toL2).tsum_eq
  have hx := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hbs)
  rw [hrep] at hx
  refine ⟨m,?_,?_⟩
  · filter_upwards [hx,ae_all_iff.mpr fun k => coeFn_smulCharLp k (c k)] with x hx hb
    let f k := char3 k x • c k
    have hf k : ‖f k‖ = ‖c k‖ := by dsimp only [f]; rw [norm_smul,norm_char3,one_mul]
    have hu : ∑' k, f k = u.toL2 x := (hx.congr_fun fun k => (hb k).symm).tsum_eq
    have hxy := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr (hs.congr fun k => (hf k).symm))
    rw [hu] at hxy
    filter_upwards [hxy,hm,ae_all_iff.mpr hd,ae_all_iff.mpr fun k => Lp.coeFn_smul (char3 k x) (c k)]
      with y hfy hmy hdy hcy
    have hn (k) : ‖f k y‖ = d k y := by
      change ‖(char3 k x • c k) y‖ = d k y
      rw [hcy k,hdy k]; exact (norm_smul ..).trans (by rw [norm_char3,one_mul])
    have hn' := hmy.summable.congr fun k => (hn k).symm
    rw [← hfy.tsum_eq]
    exact (norm_tsum_le_tsum_norm hn').trans_eq ((tsum_congr hn).trans hmy.tsum_eq)
  · apply (norm_tsum_le_tsum_norm hds).trans
    rw [tsum_congr hdn]
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow,mul_pow,sliceEmbeddingConstant,W,c] using hb

/-- Minkowski's integral estimate for one translated pair multiplier. The envelope may
depend on every spectator coordinate and on the active state and spin. -/
theorem pair_marginal_minkowski {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤) (j : Y → Torus3) (hj : Measurable j)
    (w : Torus3 → ℝ) (hw : Measurable w) (m : Y → ℝ) (hm : Measurable m)
    (F : Torus3 → Y → ℝ) (hF : AEStronglyMeasurable (Function.uncurry F) (lebesgueTorus3.prod ν))
    (hbound : ∀ᵐ x ∂lebesgueTorus3, ∀ᵐ y ∂ν, ‖F x y‖ ≤ ‖w (x-j y)‖ * ‖m y‖^2) :
    eLpNorm (fun x => ∫ y, F x y ∂ν) p lebesgueTorus3 ≤
      (∫⁻ y, ‖m y‖ₑ^2 ∂ν) * eLpNorm w p lebesgueTorus3 := by
  let := torusInvariant
  let r := p.toReal
  have hr : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono ht hp
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let G (x : Torus3) (y : Y) := ‖m y‖ₑ^2 * ‖w (x-j y)‖ₑ
  have hG : Measurable (Function.uncurry G) :=
    ((hm.comp measurable_snd).eNorm.pow_const 2).mul ((hw.comp (measurable_fst.sub (hj.comp measurable_snd))).eNorm)
  have hi : ∀ᵐ x ∂lebesgueTorus3, ‖∫ y, F x y ∂ν‖ₑ ≤ ∫⁻ y, G x y ∂ν := by
    filter_upwards [hbound] with x hx
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hx] with y hy
    change ‖F x y‖ₑ ≤ ‖m y‖ₑ^2 * ‖w (x-j y)‖ₑ
    simpa only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _),mul_comm] using ENNReal.ofReal_le_ofReal hy
  have hmF : AEStronglyMeasurable (fun x => ∫ y, F x y ∂ν) lebesgueTorus3 := hF.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' ht hmF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans_le hp).ne' ht hw.aestronglyMeasurable]
  calc
    _ ≤ (∫⁻ x, (∫⁻ y, G x y ∂ν)^r ∂lebesgueTorus3)^(1/r) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae (hi.mono fun _ h => ENNReal.rpow_le_rpow h hr₀.le)) (by positivity)
    _ ≤ ∫⁻ y, (∫⁻ x, (G x y)^r ∂lebesgueTorus3)^(1/r) ∂ν :=
      TauCeti.lintegral_Lp_lintegral_le hG.aemeasurable hr
    _ = _ := by
      rw [← lintegral_mul_const'' _ ((hm.eNorm.pow_const 2).aemeasurable)]
      apply lintegral_congr
      intro y
      let a := ‖m y‖ₑ^2
      have ha : a^r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr₀.le (by dsimp [a]; finiteness)
      have h : (∫⁻ x, (G x y)^r ∂lebesgueTorus3) =
          a^r * (∫⁻ x, ‖w x‖ₑ^r ∂lebesgueTorus3) := by
        dsimp only [G,a]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀.le]
        rw [lintegral_const_mul' _ _ ha, lintegral_sub_right_eq_self (fun x => ‖w x‖ₑ^r) (j y)]
      rw [h,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,mul_one_div_cancel hr₀.ne',ENNReal.rpow_one]

/-- The translated pair expectation gains the full outer Lᵖ exponent from the H² norm in the
first position. The joint representative identifies the two successive L² equivalence classes. -/
theorem conditional_pair_expectation_8A13 {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : PeriodicH2 (Lp H 2 ν)) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (j : Y → Torus3) (hj : Measurable j) (w : Torus3 → ℝ) (hw : Measurable w)
    (F : Torus3 → Y → H) (hF : AEStronglyMeasurable (Function.uncurry F) (lebesgueTorus3.prod ν))
    (hrep : ∀ᵐ x ∂haarTorus3, ∀ᵐ y ∂ν, F x y = u.toL2 x y) :
    eLpNorm (fun x => ∫ y, w (x-j y) * ‖F x y‖^2 ∂ν) p lebesgueTorus3 ≤
      ENNReal.ofReal (sliceEmbeddingConstant^2 *
        ∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) * eLpNorm w p lebesgueTorus3 := by
  obtain ⟨m,henv,hM⟩ := periodicH2_slice_envelope u
  have hb : ∀ᵐ x ∂lebesgueTorus3, ∀ᵐ y ∂ν, ‖F x y‖ ≤ m y := by
    apply Measure.ae_smul_measure (μ:=haarTorus3)
    filter_upwards [hrep,henv] with x hx hm
    filter_upwards [hx,hm] with y hy hm
    rwa [hy]
  have hmeas : AEStronglyMeasurable (Function.uncurry (fun x y => w (x-j y)*‖F x y‖^2)) (lebesgueTorus3.prod ν) :=
    (hw.comp (measurable_fst.sub (hj.comp measurable_snd))).aestronglyMeasurable.mul (hF.norm.pow 2)
  have h := pair_marginal_minkowski hp ht j hj w hw m (Lp.stronglyMeasurable m).measurable
    _ hmeas (hb.mono fun x hx => hx.mono fun y hy => by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs (w _),Real.norm_eq_abs (m y)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hy.trans (le_abs_self _)) 2) (abs_nonneg _))
  refine h.trans (mul_le_mul_left ?_ (eLpNorm w p lebesgueTorus3))
  have hi : (∫⁻ y, ‖m y‖ₑ^2 ∂ν) = ‖m‖ₑ^2 := by
    have he := (eLpNorm_nnreal_pow_eq_lintegral (p:=(2:ℝ≥0)) (by norm_num) (Lp.aestronglyMeasurable m)).symm
    simpa only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_two,Lp.eNorm_def] using he
  rw [hi, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_pow,Real.sq_sqrt (tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    using pow_le_pow_left₀ (norm_nonneg _) hM 2

set_option maxHeartbeats 1200000 in
/-- Remove the positive regularizer in the square root without losing the Dirichlet
energy bound. The convergence of the values is strong in L². -/
theorem sqrt_energy_of_regularization {Q : Torus3 → ℝ} (hQ : Integrable Q lebesgueTorus3)
    (h₀ : ∀ᵐ x ∂lebesgueTorus3, 0 ≤ Q x) {B : ℝ}
    (hδ : ∀ δ : ℝ, 0 < δ → ∃ f : PeriodicH1Real,
      (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => Real.sqrt (Q x+δ^2)) ∧
      ∑ i, ‖f.d1 i‖^2 ≤ B) :
    ∃ f : PeriodicH1Real, (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => Real.sqrt (Q x)) ∧
      ∑ i, ‖f.d1 i‖^2 ≤ B := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hd n : 0 < δ n := by dsimp [δ]; positivity
  have hd1 n : δ n ≤ 1 := (one_div_le_one_div_of_le (by norm_num) (by
    change (1:ℝ) ≤ (n:ℝ)+1; linarith [Nat.cast_nonneg (α:=ℝ) n])).trans_eq (one_div_one)
  choose f hf hb using fun n => hδ (δ n) (hd n)
  have hm : MemLp (fun x => Real.sqrt (Q x)) 2 lebesgueTorus3 := by
    apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hQ.1)).mpr
    apply hQ.congr
    filter_upwards [h₀] with x hx
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]
  let g := hm.toLp _
  let V := (measureUnivNNReal lebesgueTorus3 : ℝ) ^ (2:ℝ≥0∞).toReal⁻¹
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hdiff n : ‖(f n).toL2 - g‖ ≤ V * δ n := by
    apply Lp.norm_le_of_ae_bound (hd n).le
    filter_upwards [hf n, hm.coeFn_toLp, h₀, Lp.coeFn_sub (f n).toL2 g] with x hfx hg hx hsub
    change g x = _ at hg
    rw [hsub,Pi.sub_apply,hfx,hg, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (δ n))))), sub_le_iff_le_add]
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith only [Real.sq_sqrt hx, mul_nonneg (hd n).le (Real.sqrt_nonneg (Q x))]
  have hstrong : Tendsto (fun n => (f n).toL2) atTop (nhds g) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) hdiff
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul V
  have hun n : ‖f n‖ ≤ Real.sqrt ((‖g‖+V)^2+B) := by
    have hv := norm_sub_le ((f n).toL2-g) (-g)
    rw [sub_neg_eq_add, sub_add_cancel,norm_neg] at hv
    have hnorm : ‖f n‖^2 = ‖(f n).toL2‖^2 + ∑ i, ‖(f n).d1 i‖^2 := by
      change ‖(f n).val‖^2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]; rfl
    have hv' : ‖(f n).toL2‖ ≤ ‖g‖+V := by
      linarith only [hv,hdiff n,mul_le_mul_of_nonneg_left (hd1 n) hV]
    apply Real.le_sqrt_of_sq_le
    rw [hnorm]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv' 2) (hb n)
  let R := Real.sqrt ((‖g‖+V)^2+B)
  have hc := TauCeti.isCompact_toWeakSpace_closedBall (𝕜:=ℝ) (E:=PeriodicH1Real)
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R
  have hmem n : toWeakSpace ℝ _ (f n) ∈ toWeakSpace ℝ _ '' Metric.closedBall 0 R :=
    ⟨_,by simpa using hun n,rfl⟩
  obtain ⟨_,⟨z,_,rfl⟩,s,hs,hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hc hmem
  have eval (T : PeriodicH1Real →L[ℝ] ℝ) :
      Tendsto (fun n => T (f (s n))) atTop (nhds (T z)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ PeriodicH1Real).flip T).tendsto _).comp hlim
  have hz : z.toL2 = g := by
    let d := z.toL2 - g
    let T := innerSL ℝ d
    have hl := eval (T.comp PeriodicH1Real.toL2)
    have hr := (T.continuous.tendsto g).comp (hstrong.comp hs.tendsto_atTop)
    have he : T z.toL2 = T g := tendsto_nhds_unique hl hr
    have hzero : ⟪d,d⟫_ℝ = 0 := by change T (z.toL2-g) = 0; rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  refine ⟨z,hz ▸ hm.coeFn_toLp,?_⟩
  have hv i := eval ((innerSL ℝ (z.d1 i)).comp (PeriodicH1Real.d1 i))
  have H := tendsto_finsetSum Finset.univ fun i _ =>
    ((hv i).const_mul 2).sub_const (‖z.d1 i‖^2)
  have heach n : ∑ i, (2*⟪z.d1 i,(f (s n)).d1 i⟫_ℝ - ‖z.d1 i‖^2) ≤ B := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hb (s n))
    have h := sq_nonneg ‖z.d1 i - (f (s n)).d1 i‖
    rw [norm_sub_sq_real] at h
    linarith
  have hh := le_of_tendsto_of_tendsto' H tendsto_const_nhds heach
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    two_mul,add_sub_cancel_right] using hh

/-- Test the one-body floor against the square root of the conditional energy.
The upper bound on the potential is the radial equation with its nonnegative interaction omitted. -/
theorem conditional_energy_floor_test {V U : Torus3 → ℝ} {C_h : ℝ}
    (hV : MemLp V 2 lebesgueTorus3) (hU : MemLp U 2 lebesgueTorus3)
    (hfloor : ∀ z : PeriodicH1 ℂ, -C_h*‖z.toL2‖^2 ≤ (1/2:ℝ)*(∑ i, ‖z.d1 i‖^2) +
      ∫ x, V x * ‖z.toL2 x‖^2 ∂lebesgueTorus3)
    (f : PeriodicH1 ℂ) (hrad : ∀ᵐ x ∂lebesgueTorus3, V x ≤ U x - ‖f.toL2 x‖^2/2) :
    ∫ x, (‖f.toL2 x‖^2)^2 ∂lebesgueTorus3 ≤ (∑ i, ‖f.d1 i‖^2) +
      2 * (∫ x, (U x + C_h) * ‖f.toL2 x‖^2 ∂lebesgueTorus3) := by
  let Q x := ‖f.toL2 x‖^2
  have hf : MemLp f.toL2 4 lebesgueTorus3 := (sobolev_periodic_H1_L6 f).1.mono_exponent (by norm_num)
  have hQ : MemLp Q 2 lebesgueTorus3 := by
    have h := hf.norm_rpow_div 2
    have ht : (4:ℝ≥0∞)/2 = 2 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
      norm_num [ENNReal.toReal_div]
    simpa only [ht,ENNReal.toReal_ofNat,Real.rpow_two] using h
  have hiV : Integrable (fun x => V x * Q x) lebesgueTorus3 := hV.integrable_mul hQ
  have hiU : Integrable (fun x => U x * Q x) lebesgueTorus3 := hU.integrable_mul hQ
  have hiQ : Integrable (fun x => (1/2:ℝ)*Q x^2) lebesgueTorus3 := by
    apply Integrable.const_mul
    rw [show (fun x => Q x^2) = Q*Q from funext (fun _ => sq _)]
    exact hQ.integrable_mul hQ
  have hi := integral_mono_ae hiV (hiU.sub hiQ) (by
    filter_upwards [hrad] with x hx
    change V x * Q x ≤ U x * Q x - (1/2:ℝ)*Q x^2
    have h := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖f.toL2 x‖)
    change V x*Q x ≤ (U x-Q x/2)*Q x at h
    linarith)
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hiU hiQ, integral_const_mul] at hi
  have hQi : Integrable Q lebesgueTorus3 := hQ.integrable (by norm_num)
  have he : (∫ x, (U x+C_h)*Q x ∂lebesgueTorus3) =
      (∫ x, U x*Q x ∂lebesgueTorus3) + C_h*‖f.toL2‖^2 := by
    simp_rw [add_mul]
    rw [integral_add hiU (hQi.const_mul C_h), integral_const_mul, integral_sq_norm_complexLp2]
  change (∫ x, Q x^2 ∂lebesgueTorus3) ≤ _ + 2 * (∫ x, (U x+C_h)*Q x ∂lebesgueTorus3)
  rw [he]
  have h := hfloor f
  change -C_h*‖f.toL2‖^2 ≤ _ + ∫ x, V x*Q x ∂lebesgueTorus3 at h
  linarith only [h,hi]

set_option maxHeartbeats 1000000 in
/-- Sobolev absorption after applying Hölder to (8A.10) and (8A.11).
Here the argument is the real H¹ representative of the square root of the conditional energy. -/
theorem conditional_energy_sobolev_absorption {p K : ℝ} (hp2 : 2 < p) (hp3 : p < 3)
    (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ (f : PeriodicH1Real) (L Y : ℝ), 0 ≤ L →
      ‖f.toL2‖^2 ≤ K →
      (let G := ∑ i, ‖f.d1 i‖^2
       let B := K * lpNorm f.toL2 (ENNReal.ofReal (2*p/(p-1))) lebesgueTorus3 ^ 2
       G ≤ 3/4 * Y + B + K*(1+L)^2 ∧ Y ≤ G+B+K*(1+L)^2) →
      ‖f‖^2 ≤ C * (1+L)^2 := by
  let η := (16 * (K+1))⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D,hD,hint⟩ := gagliardo_nirenberg_L2p'_H1_L1 hp2 hp3 hη
  let J := Lp.ofExponentLEL (ν:=lebesgueTorus3) ℝ ℝ (show (1:ℝ≥0∞) ≤ 2 by norm_num)
  let B := ‖J‖^2*K
  refine ⟨1 + K + 16*K*D*B + 16*K, by dsimp [B]; positivity, ?_⟩
  intro f L Y hL hmass h
  let G := ∑ i, ‖f.d1 i‖^2
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖f‖^2 = ‖f.toL2‖^2 + G := by
    change ‖f.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rfl
  have hj : ‖J f.toL2‖ = lpNorm f.toL2 1 lebesgueTorus3 := by
    rw [Lp.norm_def, show ⇑(J f.toL2) = ⇑f.toL2 from Lp.coeFn_ofExponentLEL _ _]
    rfl
  have hb : lpNorm f.toL2 1 lebesgueTorus3 ^ 2 ≤ B := by
    rw [← hj]
    calc
      _ ≤ (‖J‖ * ‖f.toL2‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm _) 2
      _ ≤ B := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
  have hηK : 16*K*η ≤ 1 := by
    change (16*K) * (16*(K+1))⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h1 : 1 ≤ (1+L)^2 := by nlinarith [sq_nonneg L]
  have hC : 0 ≤ 1+K+16*K*D*B := by dsimp [B]; positivity
  have hGN := (hint f).trans (add_le_add_right (mul_le_mul_of_nonneg_left hb hD.le) _)
  rw [hn]
  dsimp only at h
  change _ ≤ η*G + D*B at hGN
  change G ≤ _ ∧ Y ≤ G + _ + _ at h
  nlinarith only [h.1, h.2, mul_le_mul_of_nonneg_left hGN hK,
    mul_le_mul_of_nonneg_right hηK hG, hmass,
    mul_le_mul_of_nonneg_left h1 hC, hG, hK, mul_nonneg (mul_nonneg hK hD.le)
      (show 0 ≤ B by dsimp [B]; positivity)]

/-- Absorb the fourth power of the logarithmic spectral cutoff. -/
theorem exists_bound_of_le_mul_log_pow (C : ℝ) (hC : 0 < C) :
    ∃ R_max : ℝ, 0 < R_max ∧ ∀ R : ℝ, 0 ≤ R →
      R ≤ C * (1 + Real.log (2 + R))^4 → R ≤ R_max := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 4 (s := 1) one_pos).bound
    (show 0 < (64*C)⁻¹ by positivity)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hsmall.and (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max 2 b, lt_of_lt_of_le (by norm_num) (le_max_left ..), ?_⟩
  intro R hR h
  by_contra! hlarge
  have h₂ : 2 < R := (le_max_left ..).trans_lt hlarge
  have ⟨hlog, hlog₁⟩ := hb (2+R) (by linarith [le_max_right 2 b])
  simp only [Real.rpow_one, Real.rpow_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 + R),
    abs_of_nonneg (by positivity : 0 ≤ Real.log (2+R)^4)] at hlog
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log (2+R) by linarith)
    (show 1 + Real.log (2+R) ≤ 2 * Real.log (2+R) by linarith) 4
  have hlog' : (64*C) * Real.log (2+R)^4 ≤ 2+R := by
    calc
      _ ≤ (64*C) * ((64*C)⁻¹ * (2+R)) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hpow hC.le]

/-- A continuous monotone majorant for bounds obtained separately on each bounded set of
density data. The summands have locally finite support in the integer index. -/
theorem exists_continuous_monotone_density_bound (F : ℕ → ℝ) :
    ∃ Φ : ℝ → ℝ → ℝ, (∀ M c, 0 < Φ M c) ∧
      (∀ {M₁ M₂ c₁ c₂}, M₁ ≤ M₂ → c₁ ≤ c₂ → Φ M₁ c₁ ≤ Φ M₂ c₂) ∧
      Continuous (fun z : ℝ × ℝ => Φ z.1 z.2) ∧
      ∀ M c, 0 ≤ M → 0 ≤ c → F ⌈max M c⌉₊ ≤ Φ M c := by
  let A (t : ℝ) (k : ℕ) := max 0 (t+2-k) * max 0 (F k)
  have hA t k : 0 ≤ A t k := mul_nonneg (le_max_left ..) (le_max_left ..)
  let f (t : ℝ) := 1 + ∑' k, A t k
  have hfinite {t : ℝ} {b : ℕ} (ht : t+2 ≤ b) :
      (∑' k, A t k) = ∑ k ∈ Finset.range b, A t k := by
    refine tsum_eq_sum fun k hk => ?_
    have h : b ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    have hr : (b:ℝ) ≤ k := by exact_mod_cast h
    simp only [A, max_eq_left (show t+2-k ≤ 0 by linarith),zero_mul]
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let b := ⌈t+3⌉₊
    have hnear : f =ᶠ[nhds t] fun y => 1 + ∑ k ∈ Finset.range b, A y k := by
      filter_upwards [gt_mem_nhds (by linarith : t < t+1)] with y hy
      dsimp only [f]
      rw [hfinite (b:=b) (by dsimp [b]; linarith [Nat.le_ceil (t+3)])]
    apply ContinuousAt.congr_of_eventuallyEq _ hnear
    dsimp [A]; fun_prop
  have hmono : Monotone f := by
    intro t u htu
    let b := ⌈u+2⌉₊
    have hu : u+2 ≤ b := Nat.le_ceil _
    dsimp only [f]
    rw [hfinite (b:=b) (by linarith),hfinite hu]
    apply add_le_add_right
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (by linarith)) (le_max_left ..)
  refine ⟨fun M c => f (max M c), fun M c => by
    exact add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (hA (max M c))),
    fun h₁ h₂ => hmono (max_le_max h₁ h₂), hf.comp (continuous_fst.max continuous_snd), ?_⟩
  intro M c hM _
  let t := max M c
  let k := ⌈t⌉₊
  let b := ⌈t+2⌉₊
  have ht : 0 ≤ t := hM.trans (le_max_left ..)
  have hk : (k:ℝ) < t+1 := Nat.ceil_lt_add_one ht
  have hb : t+2 ≤ b := Nat.le_ceil _
  have hkb : k ∈ Finset.range b := Finset.mem_range.mpr (by exact_mod_cast (show (k:ℝ)<b by linarith))
  have hterm : F k ≤ A t k := by
    apply (le_max_right 0 (F k)).trans
    apply le_mul_of_one_le_left (le_max_left ..)
    exact (show 1 ≤ t+2-k by linarith).trans (le_max_right ..)
  change F k ≤ 1 + ∑' j, A t j
  rw [hfinite hb]
  linarith only [hterm, Finset.single_le_sum (fun i _ => hA t i) hkb]

end FormalChemPDE.Periodic
