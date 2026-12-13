/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.Theorem8A
import all FormalChemPDE.Periodic.PeriodicGibbs
import all FormalChemPDE.Periodic.FiberOperatorSquare8A9
import all FormalChemPDE.Periodic.Theorem8A
import all FormalChemPDE.Periodic.PeriodicSpectrum
import all FormalChemPDE.Periodic.PeriodicManyBody

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

private theorem spin_inner_im_of_real {m q : ℕ} {x y : SpinSpace m q}
    (hx : ∀ σ, (x σ).im = 0) (hy : ∀ σ, (y σ).im = 0) : (⟪x,y⟫_ℂ).im = 0 := by
  simp only [PiLp.inner_apply, Complex.im_sum, RCLike.inner_apply', Complex.mul_im,
    Complex.conj_im, hx, hy, neg_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

/-- The Sobolev inner product is real on real many-body wavefunctions. -/
private theorem h2_inner_im_of_real {m q : ℕ} {u v : H2AsTorus m q}
    (hu : IsRealValued u) (hv : IsRealValued v) : (⟪u,v⟫_ℂ).im = 0 := by
  let e := physicalFourierEquiv m q
  let J := e.symm.toLinearIsometry.comp (H2Torus3N.weightedCoeffs (N:=m) (q:=q))
  have fixed (z : H2AsTorus m q) (hz : IsRealValued z) :
      waveConjugation m q (J z.val) = J z.val := by
    let x := H2AsTorus.toL2 (N:=m) (q:=q) z
    have hfix : waveConjugation m q x = x := congrArg Subtype.val (asConjugation_of_real hz)
    have hc (k : TorusMode m) : physicalFourierCoeff k (J z.val) =
        ((1 + torusFreqSq k : ℝ) : ℂ) • physicalFourierCoeff k x := by
      change e (e.symm _) k = _
      rw [e.apply_symm_apply]
      rfl
    apply e.injective
    apply lp.ext
    funext l
    obtain ⟨k,rfl⟩ := (Equiv.neg (TorusMode m)).surjective l
    change physicalFourierCoeff (-k) (waveConjugation m q (J z.val)) = _
    rw [coefficient_conjugation, hc, Complex.coe_smul, map_smul, ← coefficient_conjugation,
      hfix]
    change _ = physicalFourierCoeff (-k) (J z.val)
    rw [hc,Complex.coe_smul]
    simp [torusFreqSq,freqSq]
  have realJ (z : H2AsTorus m q) (hz : IsRealValued z) :
      ∀ᵐ X ∂lebesgueTorus3N m, ∀ σ, ((J z.val) X σ).im = 0 := by
    filter_upwards [waveConjugation_ae (J z.val)] with X hX σ
    rw [fixed z hz] at hX
    have h := congrArg (fun v : SpinSpace m q => (v σ).im) hX
    change ((J z.val) X σ).im = -((J z.val) X σ).im at h
    linarith
  change (⟪u.val,v.val⟫_ℂ).im = 0
  rw [← J.inner_map_map, L2.inner_def, ← RCLike.im_eq_complex_im,
    ← integral_im (L2.integrable_inner (𝕜:=ℂ) (J u.val) (J v.val))]
  apply integral_eq_zero_of_ae
  filter_upwards [realJ u hu,realJ v hv] with X hx hy
  exact spin_inner_im_of_real hx hy

private theorem wave_sum_ae {m q : ℕ} {I : Type} [Fintype I]
    (c : I → ℂ) (z : I → H2AsTorus m q) :
    ⇑(H2AsTorus.toL2 (N:=m) (q:=q) (∑ i, c i • z i)) =ᵐ[lebesgueTorus3N m]
      fun X => ∑ i, c i • H2AsTorus.toL2 (N:=m) (q:=q) (z i) X := by
  let T := H2AsTorus.toL2 (N:=m) (q:=q)
  rw [show T (∑ i, c i • z i) = ∑ i, c i • T (z i) from linear_combination_image T.toLinearMap _ c z]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • T (z i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (T (z i)))] with X h hs
  exact h.trans (by simp only [Finset.sum_apply,hs,Pi.smul_apply,T])

private theorem isRealValued_sum {m q : ℕ} {J : Type} [Fintype J]
    (z : J → H2AsTorus m q) (hz : ∀ j, IsRealValued (z j)) (c : J → ℝ) :
    IsRealValued (∑ j, (c j : ℂ) • z j) := by
  filter_upwards [wave_sum_ae (fun j => (c j : ℂ)) z,ae_all_iff.mpr hz] with X he hr σ
  rw [he]
  let L := PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin m → Fin q => ℂ) σ
  change (L (∑ j, (c j : ℂ) • H2AsTorus.toL2 (N:=m) (q:=q) (z j) X)).im = 0
  rw [map_sum,Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  change ((c j : ℂ) * H2AsTorus.toL2 (N:=m) (q:=q) (z j) X σ).im = 0
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,hr j σ,mul_zero,zero_mul,add_zero]

private theorem real_spin_rotation {J : Type} [Fintype J] (b : OrthonormalBasis J ℝ (EuclideanSpace ℝ J))
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {u : J → X}
    (hu : Orthonormal ℂ u) : Orthonormal ℂ (fun a => ∑ j, (b a j : ℂ) • u j) := by
  classical
  rw [orthonormal_iff_ite]
  intro i k
  have h := orthonormal_iff_ite.mp b.orthonormal i k
  simp only [PiLp.inner_apply, Real.inner_apply] at h
  simp only [sum_inner, inner_sum, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    orthonormal_iff_ite.mp hu]
  simpa [Finset.mul_sum, mul_comm, apply_ite Complex.ofReal] using congrArg Complex.ofReal h

private theorem eigen_sum {X J : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Fintype J]
    (A : X →ₗ.[ℂ] X) (E : ℝ) (z : J → X) (c : J → ℂ)
    (h : ∀ j, ∃ d : z j ∈ A.domain, A ⟨z j,d⟩ = (E:ℂ) • z j) :
    ∃ d : (∑ j, c j • z j) ∈ A.domain,
      A ⟨_,d⟩ = (E:ℂ) • ∑ j, c j • z j := by
  choose d hd using h
  let y : J → A.domain := fun j => ⟨z j,d j⟩
  let x : A.domain := ∑ j, c j • y j
  have hx : (x:X) = ∑ j, c j • z j := by simp [x,y]
  have he : A x = (E:ℂ) • (x:X) := by
    rw [hx,Finset.smul_sum]
    change A.toFun (∑ j, c j • y j) = _
    rw [map_sum]
    simp only [map_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [show A.toFun (y j) = _ from hd j, smul_comm]
  exact ⟨hx ▸ x.property,by simpa only [← hx] using he⟩

private theorem ensemble_marginal_eq {n q : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (t : I → ℝ) (w : J → ℝ) (u : I → L2AsTorus (n+1) q) (v : J → L2AsTorus (n+1) q)
    (h : ∀ᵐ X ∂lebesgueTorus3N (n+1),
      ∑ i, t i * ‖(u i).toL2 X‖^2 = ∑ j, w j * ‖(v j).toL2 X‖^2) :
    ∀ᵐ x ∂lebesgueTorus3, ∑ i, t i * periodicDensity (u i) x =
      ∑ j, w j * periodicDensity (v j) x := by
  let e := (torusSplit (n:=n) 0).symm
  have hp := (measurePreserving_torusSplit (n:=n) 0).symm
  have integrableSlice (z : L2AsTorus (n+1) q) :
      ∀ᵐ x ∂lebesgueTorus3, Integrable (fun Y => ‖z.toL2 (e (x,Y))‖^2) (lebesgueTorus3N n) := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z.toL2)).mp (Lp.memLp _)
    exact (hp.integrable_comp_of_integrable hi).prod_right_ae
  have at_x {K : Type} [Fintype K] (a : K → ℝ) (z : K → L2AsTorus (n+1) q) (x : Torus3)
      (hx : ∀ i, Integrable (fun Y => ‖(z i).toL2 (e (x,Y))‖^2) (lebesgueTorus3N n)) :
      ∑ i, a i * periodicDensity (z i) x = ((n+1:ℕ):ℝ) *
        ∫ Y, ∑ i, a i * ‖(z i).toL2 (e (x,Y))‖^2 ∂lebesgueTorus3N n := by
    rw [integral_finsetSum _ fun i _ => (hx i).const_mul _]
    simp only [periodicDensity,integral_const_mul,Finset.mul_sum,e]
    apply Finset.sum_congr rfl
    intro i _
    ring
  filter_upwards [ae_all_iff.mpr (fun i => integrableSlice (u i)),
    ae_all_iff.mpr (fun j => integrableSlice (v j)), Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae h)]
    with x hu hv hxy
  rw [at_x t u x hu,at_x w v x hv,integral_congr_ae hxy]

set_option maxHeartbeats 5500000 in
/-- A finite real ground ensemble with strictly positive occupations has the same
one-particle density and full Sobolev second moment as the given ensemble. -/
theorem PeriodicGroundStateEnsemble.exists_real_positive {n q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    ∃ Δ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam,
      (∀ a, 0 < Δ.weight a ∧ IsRealValued (Δ.stateH2 a)) ∧
      groundEnsembleDensity Δ =ᵐ[lebesgueTorus3] groundEnsembleDensity Γ ∧
      ∑' a, Δ.weight a * ‖Δ.stateH2 a‖^2 = ∑' a, Γ.weight a * ‖Γ.stateH2 a‖^2 := by
  classical
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  let H := periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam
  let s := periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  let J := H2AsTorus.toL2As (N:=n+1) (q:=q)
  let T := H2AsTorus.toL2 (N:=n+1) (q:=q)
  have hfin : {i | s.eigval i = E}.Finite := (s.finite_below E).subset fun i hi => le_of_eq hi
  let S := hfin.toFinset
  have hS i : i ∈ S ↔ s.eigval i = E := Set.Finite.mem_toFinset _
  let y (i : S) := s.eigvec i.val
  let z (a : Γ.index) (i : S) := s.basis.repr (J (Γ.stateH2 a)) i.val
  have expansion (a : Γ.index) : Γ.stateH2 a = ∑ i, z a i • y i := by
    obtain ⟨ha,he⟩ := Γ.is_ground_eigen a
    obtain ⟨s',h',hz⟩ := ground_vector_real_basis_expansion s
      (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam (n+1) q) E _ ha he
    have hs : s' = S := Finset.ext fun i => (h' i).trans (hS i).symm
    subst s'
    exact hz.trans (Finset.sum_attach S (fun i => s.basis.repr (J (Γ.stateH2 a)) i • s.eigvec i)).symm
  obtain ⟨b,t,ht,hquad⟩ := realSymmetrizedEnsemble_quadratic Γ.weight Γ.weight_nonneg z
  let f (a : S) := ∑ i, (b a i : ℂ) • y i
  have lift (c : S → ℂ) : J (∑ i, c i • y i) = ∑ i, c i • J (y i) :=
    linear_combination_image J.toLinearMap _ c y
  have ho : Orthonormal ℂ (fun i : S => J (y i)) := s.orthonormal.comp (fun i : S => i.val) Subtype.val_injective
  have hor : Orthonormal ℂ (fun a => J (f a)) := by
    simp only [f,lift]
    exact real_spin_rotation b ho
  have hout (a : Γ.index) : ∑ j, z a j • J (y j) = J (Γ.stateH2 a) :=
    (lift _).symm.trans (congrArg J (expansion a).symm)
  have ht1 := hquad _ (fun j => J (y j)) (fun j k => by
    exact fixed_inner_im (asConjugation_of_real (s.isReal j.val)) (asConjugation_of_real (s.isReal k.val)))
  have hnormL a : ‖∑ j, z a j • J (y j)‖ = 1 := (congrArg norm (hout a)).trans (Γ.orthonormal.norm_eq_one a)
  have hnormR i : ‖∑ j, (b i j : ℂ) • J (y j)‖ = 1 := (congrArg norm (lift _).symm).trans (hor.norm_eq_one i)
  simp only [hnormL,hnormR,one_pow,mul_one] at ht1
  have hfReal (i : S) : IsRealValued (f i) := isRealValued_sum y (fun j => s.isReal j.val) (b i)
  let Δ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam := {
    index := S, weight := t, weight_nonneg := ht
    weight_tsum := (tsum_fintype t).trans (ht1.symm.trans ((tsum_fintype Γ.weight).symm.trans Γ.weight_tsum))
    stateH2 := f, orthonormal := hor
    is_ground_eigen := fun i => by
      change ∃ d : J (f i) ∈ H.domain, H ⟨_,d⟩ = (E:ℂ) • J (f i)
      simp only [f,lift]
      apply eigen_sum
      intro j
      simpa only [(hS j.val).mp j.property] using s.eigen_eq j.val }
  refine ⟨Δ.positiveSupport, fun a => ⟨a.property,hfReal a.val⟩,?_,?_⟩
  · rw [Δ.positiveSupport_density]
    have he : ∀ᵐ X ∂lebesgueTorus3N (n+1),
        ∑ a, Γ.weight a * ‖T (Γ.stateH2 a) X‖^2 = ∑ i, t i * ‖T (f i) X‖^2 := by
      have h₁ (a : Γ.index) : ⇑(T (Γ.stateH2 a)) =ᵐ[lebesgueTorus3N (n+1)]
          fun X => ∑ i, z a i • T (y i) X := by
        conv_lhs => rw [expansion a]
        exact wave_sum_ae _ _
      filter_upwards [ae_all_iff.mpr h₁,ae_all_iff.mpr (fun i : S => wave_sum_ae (fun j => (b i j : ℂ)) y),
        ae_all_iff.mpr (fun j : S => s.isReal j.val)] with X h₁ h₂ hr
      have h₂' (i : S) : T (f i) X = ∑ j, (b i j : ℂ) • T (y j) X := h₂ i
      simp only [h₁,h₂']
      exact hquad _ _ (fun j k => spin_inner_im_of_real (hr j) (hr k))
    have hm := ensemble_marginal_eq Γ.weight t (fun a => J (Γ.stateH2 a)) (fun i => J (f i)) he
    filter_upwards [hm] with x hx
    change ∑' i, t i * periodicDensity (J (f i)) x = ∑' a, Γ.weight a * periodicDensity (J (Γ.stateH2 a)) x
    simpa only [tsum_fintype] using hx.symm
  · rw [Δ.positiveSupport_H2]
    have h := hquad _ y (fun j k => h2_inner_im_of_real (s.isReal j.val) (s.isReal k.val))
    simpa only [Δ,tsum_fintype,← expansion,f] using h.symm

/-- The globally square-summable spin columns before division by the density amplitude.
The linear maps may include spin restriction and projection onto the antisymmetric fiber. -/
theorem exists_weighted_slice_H2 {n q : ℕ} {ι X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (t : ι → ℝ) (ht : ∀ a, 0 ≤ t a)
    (ψ : ι → H2AsTorus (n+1) q) (hs : Summable (fun a => t a * ‖ψ a‖^2))
    (R : Fin q → SliceL2 n q →L[ℂ] X) :
    ∃ f : PeriodicH2 (lp (fun _ : ι × Fin q => X) 2),
      ∀ a : ι × Fin q, f.mapCLM (lp.evalCLM ℂ _ 2 a) =
        (firstPositionH2 (ψ a.1).val).mapCLM
          (((Real.sqrt (t a.1) : ℝ) : ℂ) • R a.2) := by
  let col (a : ι × Fin q) := (firstPositionH2 (ψ a.1).val).mapCLM
    (((Real.sqrt (t a.1) : ℝ) : ℂ) • R a.2)
  apply exists_periodicH2_columns col
  let row (a : ι) (k : Fin 3 → ℤ) := modeRow (H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a)) k
  let W (k : Fin 3 → ℤ) := (1 + freqSq k)^2
  have hrow a : Summable (fun k => W k * ‖row a k‖^2) ∧
      ∑' k, W k * ‖row a k‖^2 ≤ ‖ψ a‖^2 := modeRow_H2_weighted (ψ a).val
  have normRow (a : ι) (k : Fin 3 → ℤ) : ‖fourierCoeff3 (firstPositionH2 (ψ a).val).toL2 k‖ =
      ‖row a k‖ := by
    rw [← parsevalEquivTorus3_apply]
    change ‖normalizedFourierCoeff _ k (outerWave n q (H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a)))‖ = _
    rw [outerWave_fourier,LinearIsometryEquiv.norm_map]
  let g (a : ι × Fin q) := t a.1 * ‖R a.2‖^2 * ‖ψ a.1‖^2
  have hg : Summable g := by
    apply (summable_prod_of_nonneg (fun a => mul_nonneg (mul_nonneg (ht _) (sq_nonneg _)) (sq_nonneg _))).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    have h := hs.mul_right (∑ σ, ‖R σ‖^2)
    apply h.congr
    intro a
    rw [tsum_fintype,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [g]; ring
  refine hg.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun a => ?_
  let K := t a.1 * ‖R a.2‖^2
  have hK : 0 ≤ K := mul_nonneg (ht _) (sq_nonneg _)
  have hb k : W k * ‖fourierCoeff3 (col a).toL2 k‖^2 ≤ K * (W k * ‖row a.1 k‖^2) := by
    change W k * ‖fourierCoeff3 ((((Real.sqrt (t a.1):ℝ):ℂ) • R a.2).compLp _) k‖^2 ≤ _
    rw [fourierCoeff3_compLp,smul_apply,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (ht _)]
    have hh := pow_le_pow_left₀ (norm_nonneg _) ((R a.2).le_opNorm
      (fourierCoeff3 (firstPositionH2 (ψ a.1).val).toL2 k)) 2
    rw [mul_pow,normRow] at hh
    calc _ ≤ W k * (t a.1 * (‖R a.2‖^2 * ‖row a.1 k‖^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (ht _)) (sq_nonneg _)
         _ = _ := by dsimp [K]; ring
  have hsum := (hrow a.1).1.mul_left K
  exact (((hsum.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hb).tsum_le_tsum
    hb hsum).trans_eq (tsum_mul_left ..)).trans (mul_le_mul_of_nonneg_left (hrow a.1).2 hK)

private theorem memLp_inner_re {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {μ : Measure Torus3} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] {f g : Torus3 → X}
    (hf : MemLp f p μ) (hg : MemLp g q μ) : MemLp (fun x => (⟪f x,g x⟫_ℂ).re) r μ := by
  apply (hf.norm.fun_mul hg.norm (r:=r)).mono'
    (Complex.continuous_re.comp_aestronglyMeasurable (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable))
  exact .of_forall fun x => (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The real inner product of periodic Hilbert-valued H¹ fields lies in the periodic Sobolev space with exponent 3/2,
with the distributional product rule in each physical coordinate. -/
theorem periodic_inner_H1_leibniz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f g : Lp H 2 haarTorus3) (df dg : Fin 3 → Lp H 2 haarTorus3)
    (hf : ∀ i, HasWeakPeriodicDeriv f (df i) i) (hg : ∀ i, HasWeakPeriodicDeriv g (dg i) i) :
    ∃ (v : Lp ℝ (3/2) lebesgueTorus3) (d : Fin 3 → Lp ℝ (3/2) lebesgueTorus3),
      (⇑v =ᵐ[lebesgueTorus3] fun x => (⟪f x,g x⟫_ℂ).re) ∧
      (∀ i, ⇑(d i) =ᵐ[lebesgueTorus3] fun x => (⟪f x,dg i x⟫_ℂ).re + (⟪df i x,g x⟫_ℂ).re) ∧
      ∀ i, HasWeakPeriodicDerivLp (by apply (ENNReal.toReal_le_toReal (by norm_num) (by finiteness)).mp; norm_num [ENNReal.toReal_div] : (1:ℝ≥0∞) ≤ 3/2) v (d i) i := by
  let : ENNReal.HolderTriple 2 6 (3/2) := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num [Real.holderTriple_iff]
  have mem2 (a : Lp H 2 haarTorus3) : MemLp a 2 lebesgueTorus3 :=
    (Lp.memLp a).smul_measure ENNReal.ofReal_ne_top
  have mem6 (a : Lp H 2 haarTorus3) (da : Fin 3 → Lp H 2 haarTorus3)
      (ha : ∀ i, HasWeakPeriodicDeriv a (da i) i) : MemLp a 6 lebesgueTorus3 := by
    refine (eLpNorm_haar_wave_le a da ha).trans_lt ?_
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top smoothTorusSobolevConstant_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) ?_
    rw [Fin.sum_univ_three]
    exact ENNReal.add_lt_top.mpr ⟨eNorm_lt_top,ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨eNorm_lt_top,eNorm_lt_top⟩,eNorm_lt_top⟩⟩
  have hfg := memLp_inner_re (r:=3/2) (mem2 f) (mem6 g dg hg)
  have h₁ i := memLp_inner_re (r:=3/2) (mem6 f df hf) (mem2 (dg i))
  have h₂ i := memLp_inner_re (r:=3/2) (mem2 (df i)) (mem6 g dg hg)
  let v := hfg.toLp _
  let d i := ((h₁ i).add (h₂ i)).toLp _
  refine ⟨v,d,hfg.coeFn_toLp,fun i => ((h₁ i).add (h₂ i)).coeFn_toLp,?_⟩
  intro i φ hφ
  let r (a b : Lp H 2 haarTorus3) (x : Torus3) := (⟪a x,b x⟫_ℂ).re
  have hi (a b : Lp H 2 haarTorus3) :
      Integrable (fun x => φ x * r a b x) haarTorus3 := by
    have hφ' : MemLp φ ⊤ haarTorus3 := (continuous_of_contDiff_torusLift hφ).memLp_of_hasCompactSupport (.of_compactSpace _)
    exact memLp_one_iff_integrable.mp (hφ'.fun_mul (memLp_inner_re (r:=1) (Lp.memLp a) (Lp.memLp b)) (r:=1))
  have h := integral_by_parts_periodic_inner (hf i) (hg i) φ hφ
  change _ = -((∫ x, φ x * r f (dg i) x ∂haarTorus3) + ∫ x, φ x * r (df i) g x ∂haarTorus3) at h
  rw [← integral_add (hi f (dg i)) (hi (df i) g)] at h
  have hl := integral_congr_ae ((hfg.coeFn_toLp).mono fun x hx => congrArg (periodicPartialReal i φ x * ·) hx)
  have hr := integral_congr_ae ((((h₁ i).add (h₂ i)).coeFn_toLp).mono fun x hx => congrArg (φ x * ·) hx)
  change (∫ x, periodicPartialReal i φ x * v x ∂lebesgueTorus3) = -(∫ x, φ x * d i x ∂lebesgueTorus3)
  rw [hl,hr]
  simp only [lebesgueTorus3,integral_smul_measure,smul_eq_mul,Pi.add_apply,mul_add]
  rw [h]
  ring

private theorem second_moment_of_cutoff {I : Type} (e m : I → ℝ) {G L : ℝ}
    (hG : 0 ≤ G) (hL : 0 ≤ L) (lower : ∀ a, -G ≤ e a) (hm : ∀ a, 0 ≤ m a)
    (hs' : Summable (fun a => (1+(e a)^2) * m a))
    (tail : ∑' a : {a // L < e a}, (1 + e a.val ^ 2) * m a.val ≤ 1) :
    ∑' a, e a ^ 2 * m a ≤ (G+L)^2 * (∑' a, m a) + 1 := by
  have sm : Summable m := hs'.of_nonneg_of_le hm fun a => le_mul_of_one_le_left (hm _) (by nlinarith [sq_nonneg (e a)])
  have se : Summable (fun a => e a ^ 2 * m a) := hs'.of_nonneg_of_le
    (fun a => mul_nonneg (sq_nonneg _) (hm a)) fun a => mul_le_mul_of_nonneg_right (by linarith) (hm a)
  let U := {a : I | L < e a}
  have hhi : ∑' a : U, e a.val ^ 2 * m a.val ≤ 1 := by
    refine ((se.subtype (· ∈ U)).tsum_le_tsum (fun (a : U) => mul_le_mul_of_nonneg_right (by linarith : e a.val^2 ≤ 1+e a.val^2) (hm a.val))
      (hs'.subtype (· ∈ U))).trans ?_
    exact tail
  have hlo (a : ↥(Uᶜ : Set I)) : e a.val ^ 2 ≤ (G+L)^2 := by
    have ha : e a.val ≤ L := le_of_not_gt a.property
    have hb : |e a.val| ≤ G+L := abs_le.mpr ⟨by linarith [lower a.val],by linarith⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hlow := (se.subtype (· ∈ Uᶜ)).tsum_le_tsum (fun (a : ↥(Uᶜ : Set I)) => mul_le_mul_of_nonneg_right (hlo a) (hm a.val))
    ((sm.subtype (· ∈ Uᶜ)).mul_left ((G+L)^2))
  rw [tsum_mul_left] at hlow
  have htotal := sm.tsum_subtype_le m Uᶜ hm
  rw [← se.tsum_subtype_add_tsum_subtype_compl U]
  calc _ ≤ 1 + (G+L)^2 * (∑' a, m a) := add_le_add hhi
              (hlow.trans (mul_le_mul_of_nonneg_left htotal (sq_nonneg _)))
       _ = _ := by ring


/-- The local second energy moment is bounded by its low-energy mass plus the
logarithmic tail, with a cutoff and constants common to the whole Gibbs family. -/
theorem canonicalGibbsState_slice_energy_bound (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : 2 < p) (hp3 : p < 3) (w : AdmissiblePairInteraction) {lam β₀ M c : ℝ}
    (hlam : 0 ≤ lam) (hβ₀ : 0 < β₀) (hM : 0 < M) (hc : 0 < c) :
    ∃ G C₁ C₂ : ℝ, 0 ≤ G ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ (β : ℝ) (hβ : β₀ ≤ β)
      (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) → ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
      let Γ := canonicalGibbsState n q hq hp2.le hp3 w lam hlam β (hβ₀.trans_le hβ) v
      Γ.density =ᵐ[lebesgueTorus3] ρ.toLp → ∀ x : Torus3,
        let e := Γ.spec.eigval
        let m a := Γ.weight a * ‖sliceH2 (Γ.spec.eigvec a).val x‖^2
        ∑' a, e a ^ 2 * m a ≤ (G + C₁ + C₂ * Real.log (2+‖v‖))^2 * (∑' a, m a) + 1 := by
  obtain ⟨C₁,C₂,h₁,h₂,hcut⟩ := canonicalGibbsState_log_cutoff n q hq hp2 hp3 w hlam hβ₀ hM hc
  obtain ⟨G,hG,hground⟩ := gibbs_ground_energy_bound n q hq hp2 hp3 w hlam hβ₀ hM hc
  refine ⟨G,C₁,C₂,hG,h₁,h₂,?_⟩
  intro β hβ v ρ hρ hρM hρc Γ hd x e m
  let L := C₁+C₂*Real.log (2+‖v‖)
  have hL : 0 ≤ L := add_nonneg h₁.le (mul_nonneg h₂.le (Real.log_nonneg (by linarith [norm_nonneg v])))
  have hsub := canonicalGibbsState_inGibbsSubdiff Γ (toL2Lp ρ.toLp hp2.le)
    (hd.trans ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp.symm)
  have hE := hground v ⟨β⁻¹,inv_nonneg.mpr (hβ₀.trans_le hβ).le⟩ (inv_anti₀ hβ₀ hβ) ρ hρ hρM hρc hsub
  rw [periodicGroundEnergy_eq_iInf_eigval (n+1) q hp2.le hp3 v w lam hlam] at hE
  have lower a : -G ≤ e a := (abs_le.mp hE).1.trans (ciInf_le Γ.spec.bddBelow a)
  have hw a : 0 ≤ Γ.weight a := Γ.toEnsemble.weight_nonneg a
  have hm a : 0 ≤ m a := mul_nonneg (hw a) (sq_nonneg _)
  let D := ‖embedding_H2_C0L2 n q‖
  have hs a : ‖sliceH2 (Γ.spec.eigvec a).val x‖^2 ≤ D^2 * ‖Γ.spec.eigvec a‖^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (ContinuousMap.norm_coe_le_norm _ x).trans ((embedding_H2_C0L2 n q).le_opNorm _)
  have hs' : Summable (fun a => (1+(e a)^2) * m a) := by
    apply ((canonicalGibbs_energy_H2_summable Γ).mul_left (D^2)).of_nonneg_of_le
      (fun a => mul_nonneg (by positivity) (hm a))
    intro a
    have h := mul_le_mul_of_nonneg_left (hs a) (mul_nonneg (hw a) (by positivity : 0 ≤ 1+(e a)^2))
    dsimp only [m]
    linarith only [h]
  change ∑' a, e a ^ 2 * m a ≤ (G+C₁+C₂*Real.log (2+‖v‖))^2 * (∑' a, m a) + 1
  rw [add_assoc G]
  apply second_moment_of_cutoff e m hG hL lower hm hs'
  have cut := hcut β hβ v ρ hρ hρM hρc hd x
  simpa only [m,e,L,mul_left_comm,mul_assoc] using cut

open scoped ContDiff Topology in
private theorem chain_product_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (U Z dU dZ : ι → C(Torus3,ℝ)) (u : C(Torus3,ℝ)) (z du dz : Lp ℝ 2 haarTorus3)
    (hu : Tendsto U l (𝓝 u))
    (hz : Tendsto (fun s => haarRealContinuousL2 (Z s)) l (𝓝 z))
    (hdu : Tendsto (fun s => haarRealContinuousL2 (dU s)) l (𝓝 du))
    (hdz : Tendsto (fun s => haarRealContinuousL2 (dZ s)) l (𝓝 dz))
    (F : C(ℝ,ℝ)) (hF : ContDiff ℝ ∞ F) (j : Fin 3)
    (hU : ∀ s, ContDiff ℝ ∞ (U s ∘ torusLift)) (hZ : ∀ s, ContDiff ℝ ∞ (Z s ∘ torusLift))
    (hUj : ∀ s, periodicPartialReal j (U s) = dU s) (hZj : ∀ s, periodicPartialReal j (Z s) = dZ s)
    (φ : C(Torus3,ℝ)) (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    (∫ x, periodicPartialReal j φ x * F (u x) * z x ∂haarTorus3) =
      -((∫ x, φ x * deriv F (u x) * (du x * z x) ∂haarTorus3) +
        ∫ x, φ x * F (u x) * dz x ∂haarTorus3) := by
  let dφ : C(Torus3,ℝ) := ⟨_,continuous_periodicPartialReal hφ j⟩
  let F₁ : C(ℝ,ℝ) := ⟨deriv F,(contDiff_infty_iff_deriv.mp hF).2.continuous⟩
  let one := (1 : C(Torus3,ℝ))
  have hone := ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℝ) one
  have hweight (a : C(Torus3,ℝ)) (G : C(ℝ,ℝ)) :
      Tendsto (fun s => a * G.comp (U s)) l (𝓝 (a * G.comp u)) :=
    tendsto_const_nhds.mul (((ContinuousMap.continuous_postcomp G).tendsto _).comp hu)
  have hL := tendsto_integral_weighted_continuous _ (hweight dφ F) Z (fun _ => one)
    z (haarRealContinuousL2 one) hz tendsto_const_nhds
  have hR := ((tendsto_integral_weighted_continuous _ (hweight φ F₁) dU Z du z hdu hz).add
    (tendsto_integral_weighted_continuous _ (hweight φ F) dZ (fun _ => one) dz
      (haarRealContinuousL2 one) hdz tendsto_const_nhds)).neg
  have he (s : ι) :
      (∫ x, (dφ * F.comp (U s)) x * (Z s x * one x) ∂haarTorus3) =
        -((∫ x, (φ * F₁.comp (U s)) x * (dU s x * Z s x) ∂haarTorus3) +
        ∫ x, (φ * F.comp (U s)) x * (dZ s x * one x) ∂haarTorus3) := by
    have hh := integral_by_parts_periodicReal (ψ:=(F ∘ U s) * ⇑(Z s)) hφ ((hF.comp (hU s)).mul (hZ s)) j
    have hD := hF.differentiable (by simp)
    simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply,one,ContinuousMap.one_apply,mul_one]
    rw [← integral_add (f:=fun x => φ x * F₁ (U s x) * (dU s x * Z s x))
      (g:=fun x => φ x * F (U s x) * dZ s x)
      (by exact ((φ.continuous.mul (F₁.continuous.comp (U s).continuous)).mul
         ((dU s).continuous.mul (Z s).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _))
      (by exact ((φ.continuous.mul (F.continuous.comp (U s).continuous)).mul (dZ s).continuous).integrable_of_hasCompactSupport (.of_compactSpace _))]
    convert hh using 2
    · funext x
      exact mul_assoc _ _ _
    · apply integral_congr_ae
      refine .of_forall fun x => ?_
      dsimp only
      rw [periodicPartialReal_mul (φ:=F ∘ U s) (ψ:=⇑(Z s)) (hF.comp (hU s)) (hZ s),periodicPartialReal_comp (hU s) F hD,hUj,hZj]
      dsimp [F₁]; ring
  have h := tendsto_nhds_unique hL (hR.congr fun s => (he s).symm)
  have hconst (w : C(Torus3,ℝ)) (a : Lp ℝ 2 haarTorus3) :
      (∫ x, w x * (a x * haarRealContinuousL2 one x) ∂haarTorus3) =
        ∫ x, w x * a x ∂haarTorus3 := by
    apply integral_congr_ae
    filter_upwards [hone] with x hx
    rw [show haarRealContinuousL2 one x = 1 from hx,mul_one]
  rw [hconst,hconst] at h
  exact h

open scoped ContDiff Topology in
private theorem weak_deriv_chain_product {p : ℝ≥0∞} (hp : 1 ≤ p)
    (F : C(ℝ,ℝ)) (u : C(Torus3,ℝ)) (z du dz : Lp ℝ 2 haarTorus3) (j : Fin 3)
    (v d : Lp ℝ p lebesgueTorus3)
    (hv : ∀ᵐ x ∂haarTorus3, v x = F (u x) * z x)
    (hd : ∀ᵐ x ∂haarTorus3, d x = deriv F (u x) * (du x * z x) + F (u x) * dz x)
    (hF : ContDiff ℝ ∞ F)
    (h : ∀ (φ : C(Torus3,ℝ)), ContDiff ℝ ∞ (φ ∘ torusLift) →
      (∫ x, periodicPartialReal j φ x * F (u x) * z x ∂haarTorus3) =
        -((∫ x, φ x * deriv F (u x) * (du x * z x) ∂haarTorus3) +
          ∫ x, φ x * F (u x) * dz x ∂haarTorus3)) :
    HasWeakPeriodicDerivLp hp v d j := by
  intro φ hφ
  let φc : C(Torus3,ℝ) := ⟨φ,continuous_of_contDiff_torusLift hφ⟩
  have hi (G : C(ℝ,ℝ)) (a : Torus3 → ℝ) (ha : Integrable a haarTorus3) :
      Integrable (fun x => (φ x * G (u x)) * a x) haarTorus3 := by
    have hm : MemLp (fun x => φ x * G (u x)) ⊤ haarTorus3 :=
      (φc.continuous.mul (G.continuous.comp u.continuous)).memLp_of_hasCompactSupport (.of_compactSpace _)
    exact memLp_one_iff_integrable.mp (hm.fun_mul (memLp_one_iff_integrable.mpr ha) (r:=1))
  let F₁ : C(ℝ,ℝ) := ⟨deriv F,(contDiff_infty_iff_deriv.mp hF).2.continuous⟩
  have he := h φc hφ
  have ha : Integrable (fun x => φc x * deriv F (u x) * (du x * z x)) haarTorus3 := hi F₁ _ ((Lp.memLp du).integrable_mul (Lp.memLp z))
  have hb : Integrable (fun x => φc x * F (u x) * dz x) haarTorus3 := hi F _ ((Lp.memLp dz).integrable one_le_two)
  rw [← integral_add ha hb] at he
  have hl : (∫ x, periodicPartialReal j φ x * v x ∂haarTorus3) =
      ∫ x, periodicPartialReal j φc x * F (u x) * z x ∂haarTorus3 := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx,mul_assoc]
    rfl
  have hr : (∫ x, φ x * d x ∂haarTorus3) =
      ∫ x, φc x * deriv F (u x) * (du x * z x) + φc x * F (u x) * dz x ∂haarTorus3 := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx]
    change φ x * _ = φ x * _ * _ + φ x * _ * _
    ring
  simp only [lebesgueTorus3CZ,integral_smul_measure,smul_eq_mul]
  rw [hl,hr,he,mul_neg]

open scoped ContDiff Topology in
/-- Smooth composition on the range of a periodic W²ᵖ field, including mixed
second derivatives for exponents strictly between two and three. -/
theorem PeriodicW2p.exists_comp_smooth {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (u : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (F : C(ℝ,ℝ)) (hF : ContDiff ℝ ∞ F) :
    ∃ v : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      ⇑v.toLp =ᵐ[lebesgueTorus3] F ∘ u.contRep hp2 ∧
      (∀ i, ⇑(v.d1 i) =ᵐ[lebesgueTorus3] fun x => deriv F (u.contRep hp2 x) * u.d1 i x) ∧
      ∀ i j, ⇑(v.d2 i j) =ᵐ[lebesgueTorus3] fun x =>
        deriv (deriv F) (u.contRep hp2 x) * (u.d1 j x * u.d1 i x) +
          deriv F (u.contRep hp2 x) * u.d2 i j x := by
  let hp : (1:ℝ≥0∞) < p := lt_trans (by norm_num) hp2
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let r := u.contRep hp2
  let F₁ : C(ℝ,ℝ) := ⟨deriv F,(contDiff_infty_iff_deriv.mp hF).2.continuous⟩
  have hF₁ : ContDiff ℝ ∞ F₁ := (contDiff_infty_iff_deriv.mp hF).2
  let F₂ : C(ℝ,ℝ) := ⟨deriv F₁,(contDiff_infty_iff_deriv.mp hF₁).2.continuous⟩
  have top (G : C(ℝ,ℝ)) : MemLp (fun x => G (r x)) ⊤ lebesgueTorus3 :=
    (G.continuous.comp r.continuous).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h₀ := (top F).mono_exponent (p:=p) le_top
  have h₁ i := (top F₁).fun_mul (Lp.memLp (u.d1 i)) (r:=p)
  have hgrad i j : MemLp (fun x => u.d1 j x * u.d1 i x) p lebesgueTorus3 := by
    apply (u.gradNormSq_memLp hp2 hp3).mono' ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _))
    refine .of_forall fun x => ?_
    have hb k : (u.d1 k x)^2 ≤ u.gradNormSq x :=
      Finset.single_le_sum (s:=Finset.univ) (fun k _ => sq_nonneg (u.d1 k x)) (Finset.mem_univ k)
    change ‖u.d1 j x * u.d1 i x‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    nlinarith only [sq_nonneg (|u.d1 j x|-|u.d1 i x|),sq_abs (u.d1 i x),sq_abs (u.d1 j x),hb i,hb j]
  have h₂ i j := ((top F₂).fun_mul (hgrad i j) (r:=p)).add
    ((top F₁).fun_mul (Lp.memLp (u.d2 i j)) (r:=p))
  let v := h₀.toLp _
  let v₁ i := (h₁ i).toLp _
  let v₂ i j := (h₂ i j).toLp _
  let H := u.toComplexH2 hp2.le
  let U s := realModeSum s H.toL2
  let D i s := realModeSum s (H.d1 i)
  let B i j s := realModeSum s (H.d2 i j)
  let d i := Complex.reCLM.compLp (H.d1 i)
  let b i j := Complex.reCLM.compLp (H.d2 i j)
  have hd i : ⇑(d i) =ᵐ[haarTorus3] u.d1 i := by
    filter_upwards [Complex.reCLM.coeFn_compLp (H.d1 i),coeFn_complexHaarL2OfLp hp2.le (u.d1 i)] with x hx hx'
    exact hx.trans (congrArg Complex.re hx')
  have hb i j : ⇑(b i j) =ᵐ[haarTorus3] u.d2 i j := by
    filter_upwards [Complex.reCLM.coeFn_compLp (H.d2 i j),coeFn_complexHaarL2OfLp hp2.le (u.d2 i j)] with x hx hx'
    exact hx.trans (congrArg Complex.re hx')
  have ht := u.realModeSum_tendsto_contRep hp2
  let one := (1 : C(Torus3,ℝ))
  let zero := (0 : C(Torus3,ℝ))
  have hone := ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℝ) one
  have hzero := ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℝ) zero
  have hj₁ (j : Fin 3) : HasWeakPeriodicDerivLp hp.le v (v₁ j) j := by
    apply weak_deriv_chain_product hp.le F r (haarRealContinuousL2 one) (d j) (haarRealContinuousL2 zero) j
    · filter_upwards [ae_mono haarTorus3_le_lebesgueTorus3CZ h₀.coeFn_toLp,hone] with x hx hh
      rw [show haarRealContinuousL2 one x = 1 from hh,mul_one]; exact hx
    · filter_upwards [ae_mono haarTorus3_le_lebesgueTorus3CZ (h₁ j).coeFn_toLp,hone,hzero,hd j] with x hx ho hz hy
      rw [show haarRealContinuousL2 one x = 1 from ho,show haarRealContinuousL2 zero x = 0 from hz,hy,mul_one,mul_zero,add_zero]
      exact hx
    · exact hF
    · apply chain_product_limit U (fun _ => one) (D j) (fun _ => zero) r _ _ _ ht
        tendsto_const_nhds (realModeSum_tendsto_lp _) tendsto_const_nhds F hF j
        (fun _ => realModeSum_smooth _ _) (fun _ => contDiff_const)
        (fun _ => periodicPartialReal_modeSum _ (H.hasDeriv1 j))
      intro _
      funext x
      simp [one,zero,periodicPartialReal,Function.comp_def]
  have hj₂ (i j : Fin 3) : HasWeakPeriodicDerivLp hp.le (v₁ i) (v₂ i j) j := by
    apply weak_deriv_chain_product hp.le F₁ r (d i) (d j) (b i j) j
    · filter_upwards [ae_mono haarTorus3_le_lebesgueTorus3CZ (h₁ i).coeFn_toLp,hd i] with x hx hy
      rw [hy]; exact hx
    · filter_upwards [ae_mono haarTorus3_le_lebesgueTorus3CZ (h₂ i j).coeFn_toLp,hd j,hd i,hb i j] with x hx h₁ h₂ h₃
      rw [h₁,h₂,h₃]; exact hx
    · exact hF₁
    · exact chain_product_limit U (D i) (D j) (B i j) r _ _ _ ht
        (realModeSum_tendsto_lp _) (realModeSum_tendsto_lp _) (realModeSum_tendsto_lp _) F₁ hF₁ j
        (fun _ => realModeSum_smooth _ _) (fun _ => realModeSum_smooth _ _)
        (fun _ => periodicPartialReal_modeSum _ (H.hasDeriv1 j))
        (fun _ => periodicPartialReal_modeSum _ (H.hasDeriv2 i j))
  let V : PeriodicW2p p hp (ne_top_of_lt hp3) :=
    ⟨WithLp.toLp 2 (v, WithLp.toLp 2 v₁, WithLp.toLp 2 v₂), by
      change _ ∈ periodicW2pClosed p
      simp only [periodicW2pClosed,ClosedSubmodule.mem_inf,ClosedSubmodule.mem_iInf,mem_periodicWeakGraph]
      exact ⟨hj₁,hj₂⟩⟩
  exact ⟨V,h₀.coeFn_toLp,fun i => (h₁ i).coeFn_toLp,fun i j => (h₂ i j).coeFn_toLp⟩

open scoped ContDiff Topology in
/-- Reciprocal density amplitude as an actual periodic W²ᵖ multiplier. -/
theorem DensityConeWPlus.exists_inv_sqrt {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N) :
    ∃ v : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      ∀ x, v.contRep hp2 x = (Real.sqrt (ρ.contRep hp2 x))⁻¹ := by
  let c := sInf (Set.range (ρ.contRep hp2))
  have hc : 0 < c := hρ.2
  have hr x : c ≤ ρ.contRep hp2 x := csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩
  let θ : ContDiffBump (0 : ℝ) := ⟨c/4,c/2,by positivity,by linarith⟩
  let F (x : ℝ) := (1-θ x)*x^(-(1/2):ℝ)
  have hs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [θ.eventuallyEq_one] with t ht
      simp only [F,show θ t = 1 from ht,sub_self,zero_mul]
    · exact (contDiffAt_const.sub θ.contDiffAt).mul (Real.contDiffAt_rpow_const_of_ne hx)
  let f : C(ℝ,ℝ) := ⟨F,hs.continuous⟩
  obtain ⟨v,hv,_,_⟩ := ρ.exists_comp_smooth hp2 hp3 f hs
  have he : ⇑(v.contRep hp2) =ᵐ[lebesgueTorus3] ⇑(f.comp (ρ.contRep hp2)) :=
    (v.contRep_ae_eq hp2).trans hv
  have : lebesgueTorus3.IsOpenPosMeasure := by change lebesgueTorus3CZ.IsOpenPosMeasure; rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
  have hh := Measure.eq_of_ae_eq he (v.contRep hp2).continuous (f.comp (ρ.contRep hp2)).continuous
  refine ⟨v,fun x => ?_⟩
  have hz : θ (ρ.contRep hp2 x) = 0 := θ.zero_of_le_dist (by
    change c/2 ≤ dist (ρ.contRep hp2 x) 0
    rw [Real.dist_eq,sub_zero,abs_of_pos (hc.trans_le (hr x))]
    linarith [hr x])
  calc _ = F (ρ.contRep hp2 x) := congrFun hh x
       _ = _ := by dsimp only [F]; rw [hz,sub_zero,one_mul,Real.rpow_neg (hc.trans_le (hr x)).le,Real.sqrt_eq_rpow]

/-- Boundedness of Hilbert-valued H² fields on the normalized three-torus. -/
theorem PeriodicH2.memLp_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : PeriodicH2 H) : MemLp u.toL2 ⊤ haarTorus3 := by
  let c := fourierCoeff3 u.toL2
  let W k := 1 + freqSq k
  have hW k : 0 < W k := by dsimp [W]; linarith [freqSq_nonneg k]
  have hs : Summable (fun k => W k ^ 2 * ‖c k‖ ^ 2) := by
    simpa only [W,c,PeriodicH2.fourierEquiv,Equiv.coe_fn_mk,parsevalEquivTorus3_apply] using (PeriodicH2.fourierEquiv u).property
  have hc : Summable (fun k => ‖c k‖) := by
    apply (summable_inverse_freqSq_sq.add hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    have hprod : (W k)⁻¹ * (W k * ‖c k‖) = ‖c k‖ := by rw [← mul_assoc,inv_mul_cancel₀ (hW k).ne',one_mul]
    change ‖c k‖ ≤ (W k)⁻¹^2 + W k^2 * ‖c k‖^2
    nlinarith only [sq_nonneg ((W k)⁻¹-W k*‖c k‖),hprod,norm_nonneg (c k)]
  let a (k : Fin 3 → ℤ) := char3C k • ContinuousMap.const Torus3 (c k)
  have ha : Summable a := Summable.of_norm_bounded hc fun k => by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖char3 k x • c k‖ ≤ ‖c k‖
    rw [norm_smul,norm_char3,one_mul]
  let T := ContinuousMap.toLp (E:=H) 2 haarTorus3 ℂ
  have hT k : T (a k) = smulCharLp k (c k) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℂ) (a k),coeFn_smulCharLp k (c k)] with x hx hy
    exact hx.trans hy.symm
  have hv := isHilbertSum_modeIsometry.hasSum_linearIsometryEquiv_symm (parsevalEquivTorus3 H u.toL2)
  change HasSum (fun k => modeIsometry k (parsevalEquivTorus3 H u.toL2 k))
    ((parsevalEquivTorus3 H).symm (parsevalEquivTorus3 H u.toL2)) at hv
  simp only [LinearIsometryEquiv.symm_apply_apply,parsevalEquivTorus3_apply,modeIsometry_apply] at hv
  have he := ((ha.hasSum.mapL T).congr_fun fun k => (hT k).symm).unique hv
  have hrep : ⇑u.toL2 =ᵐ[haarTorus3] ⇑(∑' k, a k) := by
    rw [← he]
    exact ContinuousMap.coeFn_toLp ..
  exact (memLp_congr_ae hrep).mpr ((∑' k, a k).continuous.memLp_of_hasCompactSupport (.of_compactSpace _))

open scoped Topology in
private theorem tendsto_test_smul_poly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (w : C(Torus3,ℂ)) (f : Lp ℂ 2 haarTorus3) (u : Lp H 2 haarTorus3) :
    Tendsto (fun s => ∫ x, (w x * periodicPoly s (fourierCoeff3 f) x) • u x ∂haarTorus3)
      atTop (𝓝 (∫ x, (w x * f x) • u x ∂haarTorus3)) := by
  have hw : MemLp (fun x => w x • u x) 2 haarTorus3 :=
    (w.continuous.memLp_of_hasCompactSupport (p:=⊤) (.of_compactSpace _)).smul (Lp.memLp u)
  let L := (ContinuousLinearMap.lsmul ℂ ℂ (E:=H)).lpPairing haarTorus3 2 2
  let T := L.flip (hw.toLp _)
  have hT (a : Lp ℂ 2 haarTorus3) : T a = ∫ x, (w x * a x) • u x ∂haarTorus3 := by
    change L a (hw.toLp _) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with x hx
    change a x • (hw.toLp _) x = _
    rw [hx,← mul_smul,mul_comm]
  rw [← hT]
  apply ((T.continuous.tendsto f).comp (tendsto_trigProj f)).congr
  intro s
  rw [Function.comp_apply,hT,← periodicPoly_toLp_haar]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℂ) (periodicPoly s (fourierCoeff3 f))]
    with x hx
  rw [hx]

open scoped ContDiff Topology in
private theorem weak_smul_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {j : Fin 3} {f df : Lp ℂ 2 haarTorus3} {u du : Lp H 2 haarTorus3}
    (hf : HasWeakPeriodicDeriv f df j) (hu : HasWeakPeriodicDeriv u du j)
    (v dv : Lp H 2 haarTorus3) (hv : v =ᵐ[haarTorus3] fun x => f x • u x)
    (hdv : dv =ᵐ[haarTorus3] fun x => df x • u x + f x • du x) :
    HasWeakPeriodicDeriv v dv j := by
  intro φ hφ
  let w : C(Torus3,ℂ) := ⟨φ,test_continuous hφ⟩
  let dw : C(Torus3,ℂ) := ⟨_,partial_continuous hφ j⟩
  let P (s : Finset (Fin 3 → ℤ)) (a : Lp ℂ 2 haarTorus3) := periodicPoly s (fourierCoeff3 a)
  have hi (a : C(Torus3,ℂ)) (b : Lp ℂ 2 haarTorus3) (y : Lp H 2 haarTorus3) :
      Integrable (fun x => (a x * b x) • y x) haarTorus3 := by
    have ha := a.continuous.memLp_of_hasCompactSupport (p:=⊤) (μ:=haarTorus3) (.of_compactSpace _)
    exact memLp_one_iff_integrable.mp ((ha.fun_mul (Lp.memLp b) (r:=2)).smul (Lp.memLp y))
  have hiP (a b : C(Torus3,ℂ)) (y : Lp H 2 haarTorus3) :
      Integrable (fun x => (a x * b x) • y x) haarTorus3 := by
    exact memLp_one_iff_integrable.mp (((a.continuous.mul b.continuous).memLp_of_hasCompactSupport
      (p:=2) (.of_compactSpace _)).smul (Lp.memLp y))
  have he (s : Finset (Fin 3 → ℤ)) :
      (∫ x, (dw x * P s f x) • u x ∂haarTorus3) + (∫ x, (w x * P s df x) • u x ∂haarTorus3) =
        -(∫ x, (w x * P s f x) • du x ∂haarTorus3) := by
    have hs := smooth_periodicPoly s (fourierCoeff3 f)
    have hp : IsSmoothPeriodic (fun x => φ x * P s f x) := hφ.mul hs
    have hd x : periodicPartial j (fun y => φ y * P s f y) x = dw x * P s f x + w x * P s df x := by
      have h := ((partial_along hφ j x 0).mul (partial_along (φ:=P s f) hs j x 0)).unique
        (partial_along hp j x 0)
      simp only [zero_smul,show torusLift 0 = 0 from rfl,add_zero] at h
      rw [← h]
      congr 2
      obtain ⟨t,rfl⟩ := (show Function.Surjective torusLift from fun x => ⟨_,torusLift_rep x⟩) x
      rw [periodicPartial_torusLift,periodicPoly_lift_partial,← funext hf.fourierCoeff3]
    have ht := hu _ hp
    simp_rw [hd,add_smul] at ht
    rw [integral_add (hiP dw (P s f) u) (hiP w (P s df) u)] at ht
    exact ht
  have hL := (tendsto_test_smul_poly dw f u).add (tendsto_test_smul_poly w df u)
  have hR := (tendsto_test_smul_poly w f du).neg
  have h := tendsto_nhds_unique hL (hR.congr fun s => (he s).symm)
  have hv' : (∫ x, periodicPartial j φ x • v x ∂haarTorus3) = ∫ x, (dw x * f x) • u x ∂haarTorus3 := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx,mul_smul]; rfl
  have hdv' : (∫ x, φ x • dv x ∂haarTorus3) =
      (∫ x, (w x * df x) • u x ∂haarTorus3) + ∫ x, (w x * f x) • du x ∂haarTorus3 := by
    rw [← integral_add (hi w df u) (hi w f du)]
    apply integral_congr_ae
    filter_upwards [hdv] with x hx
    simp only [hx,smul_add,mul_smul,w,ContinuousMap.coe_mk]
  rw [hv',hdv']
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc,h,neg_add_cancel])

private theorem h1_memLp_four {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : Lp H 2 haarTorus3) (d : Fin 3 → Lp H 2 haarTorus3)
    (hd : ∀ i, HasWeakPeriodicDeriv u (d i) i) : MemLp u 4 haarTorus3 := by
  have hs : MemLp u 6 lebesgueTorus3 := by
    refine (eLpNorm_haar_wave_le u d hd).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top smoothTorusSobolevConstant_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) ?_)
    rw [Fin.sum_univ_three]
    exact ENNReal.add_lt_top.mpr ⟨eNorm_lt_top,ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨eNorm_lt_top,eNorm_lt_top⟩,eNorm_lt_top⟩⟩
  exact (hs.mono_measure haarTorus3_le_lebesgueTorus3CZ).mono_exponent (by norm_num)

/-- Multiplication by a scalar H² field preserves periodic Hilbert-valued H².
Both first and all nine second weak derivatives obey the product rule. -/
theorem PeriodicH2.exists_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : PeriodicH2 ℂ) (u : PeriodicH2 H) :
    ∃ v : PeriodicH2 H,
      (v.toL2 =ᵐ[haarTorus3] fun x => f.toL2 x • u.toL2 x) ∧
      (∀ i, v.d1 i =ᵐ[haarTorus3] fun x => f.d1 i x • u.toL2 x + f.toL2 x • u.d1 i x) ∧
      ∀ i j, v.d2 i j =ᵐ[haarTorus3] fun x => (f.d2 i j x • u.toL2 x + f.d1 i x • u.d1 j x) +
        (f.d1 j x • u.d1 i x + f.toL2 x • u.d2 i j x) := by
  let : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num [Real.holderTriple_iff]
  have hf i := h1_memLp_four (f.d1 i) (f.d2 i) (f.hasDeriv2 i)
  have hu i := h1_memLp_four (u.d1 i) (u.d2 i) (u.hasDeriv2 i)
  have h₀ := f.memLp_top.smul (Lp.memLp u.toL2) (r:=2)
  have ha i := (Lp.memLp (f.d1 i)).smul u.memLp_top (r:=2)
  have hb i := f.memLp_top.smul (Lp.memLp (u.d1 i)) (r:=2)
  have hda i j := ((Lp.memLp (f.d2 i j)).smul u.memLp_top (r:=2)).add ((hf i).smul (hu j) (r:=2))
  have hdb i j := ((hf j).smul (hu i) (r:=2)).add (f.memLp_top.smul (Lp.memLp (u.d2 i j)) (r:=2))
  let V := h₀.toLp _
  let a i := (ha i).toLp _
  let b i := (hb i).toLp _
  let da i j := (hda i j).toLp _
  let db i j := (hdb i j).toLp _
  have hv : V =ᵐ[haarTorus3] fun x => f.toL2 x • u.toL2 x := h₀.coeFn_toLp
  have hd i : (a i + b i : Lp H 2 haarTorus3) =ᵐ[haarTorus3]
      fun x => f.d1 i x • u.toL2 x + f.toL2 x • u.d1 i x :=
    (Lp.coeFn_add ..).trans ((ha i).coeFn_toLp.add (hb i).coeFn_toLp)
  have ht i j : (da i j + db i j : Lp H 2 haarTorus3) =ᵐ[haarTorus3] fun x =>
      (f.d2 i j x • u.toL2 x + f.d1 i x • u.d1 j x) + (f.d1 j x • u.d1 i x + f.toL2 x • u.d2 i j x) :=
    (Lp.coeFn_add ..).trans ((hda i j).coeFn_toLp.add (hdb i j).coeFn_toLp)
  have hfirst i := weak_smul_prod (f.hasDeriv1 i) (u.hasDeriv1 i) V _ hv (hd i)
  have hsecond i j : HasWeakPeriodicDeriv (a i + b i) (da i j + db i j) j := by
    have h₁ := weak_smul_prod (f.hasDeriv2 i j) (u.hasDeriv1 j) (a i) (da i j)
      (ha i).coeFn_toLp (hda i j).coeFn_toLp
    have h₂ := weak_smul_prod (f.hasDeriv1 j) (u.hasDeriv2 i j) (b i) (db i j)
      (hb i).coeFn_toLp (hdb i j).coeFn_toLp
    exact fourierCoeff3_hasWeakPeriodicDeriv.mpr fun k => by
      rw [← parsevalEquivTorus3_apply,← parsevalEquivTorus3_apply,map_add,map_add]
      simp only [lp.coeFn_add,Pi.add_apply,parsevalEquivTorus3_apply]
      rw [smul_add,h₁.fourierCoeff3,h₂.fourierCoeff3]
  exact ⟨⟨V,fun i => a i + b i,fun i j => da i j + db i j,hfirst,hsecond⟩,hv,hd,ht⟩

private theorem slice_mode_ae {n q : ℕ} (k : TorusMode n) (v : SpinSpace (n+1) q) :
    ⇑((sliceFourierEquiv n q).symm (lp.single 2 k v)) =ᵐ[lebesgueTorus3N n]
      fun Y => (Real.sqrt (torusVol ^ n))⁻¹ • (characterN k Y • v) := by
  let μ := haarTorus3N n
  let ν := lebesgueTorus3N n
  have hm : ν = μ.withDensity (fun _ => ENNReal.ofReal (torusVol ^ n)) := by
    rw [withDensity_const,ENNReal.ofReal_pow torusVol_pos.le]; exact lebesgueTorus3N_eq_smul_haarTorus3N n
  let T := physicalHaarTransport (H:=SpinSpace (n+1) q) μ _ (pow_pos torusVol_pos n) ν hm
  let a := (sliceFourierEquiv n q).symm (lp.single 2 k v)
  have he : T a = (haarSpinFourier n (n+1) q).symm (lp.single 2 k v) :=
    T.apply_symm_apply _
  have ht := physicalHaarTransport_ae μ _ (pow_pos torusVol_pos n) ν hm a
  change ⇑(T a) =ᵐ[μ] _ at ht
  rw [he] at ht
  apply (show ν ≪ μ by rw [show ν = _ from lebesgueTorus3N_eq_smul_haarTorus3N n]; exact Measure.smul_absolutelyContinuous).ae_le
  filter_upwards [ht,haarSpinFourier_single_ae k v] with Y hx hy
  change a Y = _
  rw [← hy,hx,inv_smul_smul₀ (Real.sqrt_pos.mpr (pow_pos torusVol_pos _)).ne']

private theorem spinMode_outerWave_ae {n q : ℕ} (k : TorusMode (n+1)) (v : SpinSpace (n+1) q) :
    ∀ᵐ x ∂lebesgueTorus3, ∀ᵐ Y ∂lebesgueTorus3N n,
      outerWave n q (spinFourierMode k v) x Y = spinFourierMode k v ((torusSplit 0).symm (x,Y)) := by
  classical
  obtain ⟨⟨l,r⟩,rfl⟩ := (splitMode (n:=n)).surjective k
  let k := splitMode (l,r)
  let a := (sliceFourierEquiv n q).symm (lp.single 2 r v)
  let z := outerWave n q (spinFourierMode k v)
  have he : lebesgueToHaarSingle _ z = smulCharLp l a := by
    apply (parsevalEquivTorus3 _).injective
    apply lp.ext
    funext b
    change normalizedFourierCoeff _ b (outerWave n q (spinFourierMode k v)) = _
    rw [outerWave_fourier,← parsevalEquivTorus3_symm_single,LinearIsometryEquiv.apply_symm_apply]
    have hr : modeRow (spinFourierMode k v) b = if b = l then lp.single 2 r v else 0 := by
      apply lp.ext
      funext s
      change physicalFourierCoeff (splitMode (b,s)) (spinFourierMode (splitMode (l,r)) v) = _
      simp only [coeff_spinFourierMode,splitMode.injective.eq_iff,Prod.mk.injEq]
      by_cases hb : b = l <;> by_cases hs : s = r <;> simp [hb,hs,lp.single_apply]
    rw [hr]
    by_cases hb : b = l <;> simp [hb,lp.single_apply,a]
  have hx := lebesgueToHaarSingle_ae z
  rw [he] at hx
  have hx' : ∀ᵐ x ∂haarTorus3, Real.sqrt torusVol • z x = char3 l x • a := hx.symm.trans (coeFn_smulCharLp l a)
  have hxy := Measure.ae_ae_of_ae_prod ((measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae (spinFourierMode_ae k v))
  filter_upwards [Measure.ae_smul_measure hx' _,hxy] with x hx hy
  have hz : z x = (Real.sqrt torusVol)⁻¹ • (char3 l x • a) := by
    rw [← hx,inv_smul_smul₀ (Real.sqrt_pos.mpr torusVol_pos).ne']
  change ∀ᵐ Y ∂lebesgueTorus3N n, z x Y = _
  rw [hz]
  filter_upwards [Lp.coeFn_smul (Real.sqrt torusVol)⁻¹ (char3 l x • a), Lp.coeFn_smul (char3 l x) a,
    slice_mode_ae r v,hy] with Y h₁ h₂ h₃ h₄
  change _ = spinFourierMode k v ((torusSplit 0).symm (x,Y))
  rw [h₄]
  have hchar : characterN k ((torusSplit 0).symm (x,Y)) = char3 l x * characterN r Y := by
    rw [characterN,Fin.prod_univ_succAbove _ (0:Fin (n+1))]
    simp [k,splitMode,torusSplit,Fin.insertNthEquiv,characterN]
  change a Y = _ at h₃
  rw [h₁, Pi.smul_apply,h₂,Pi.smul_apply,h₃,hchar,pow_succ torusVol n,
    Real.sqrt_mul (pow_nonneg torusVol_pos.le n),mul_inv_rev]
  simp only [← Complex.coe_smul,smul_smul,Complex.ofReal_mul]
  congr 1
  ring

open scoped Topology in
/-- The Fourier construction of the first-position L² field agrees with physical
Fubini slices, including the Lebesgue-to-Haar normalization. -/
theorem outerWave_ae_physical {n q : ℕ} (u : L2Torus3N (n+1) q) :
    ∀ᵐ x ∂lebesgueTorus3, ∀ᵐ Y ∂lebesgueTorus3N n, outerWave n q u x Y = u ((torusSplit 0).symm (x,Y)) := by
  let E := physicalFourierEquiv (n+1) q
  let U k := spinFourierMode k (E u k)
  let Z (s : Finset (TorusMode (n+1))) := ∑ k ∈ s, U k
  have hs := E.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (E u))
  change HasSum U (E.symm (E u)) at hs
  rw [E.symm_apply_apply] at hs
  have hz : Tendsto Z atTop (𝓝 u) := hs
  have hp (s : Finset (TorusMode (n+1))) : ∀ᵐ x ∂lebesgueTorus3, ∀ᵐ Y ∂lebesgueTorus3N n,
      outerWave n q (Z s) x Y = Z s ((torusSplit 0).symm (x,Y)) := by
    have hh := Measure.ae_ae_of_ae_prod ((measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae
      (Lp.coeFn_fun_finsetSum s U))
    rw [show outerWave n q (Z s) = ∑ k ∈ s, outerWave n q (U k) from map_sum ..]
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun k => outerWave n q (U k)),hh,
      ae_all_iff.mpr (fun k => spinMode_outerWave_ae k (E u k))] with x hx hg hxy
    rw [hx]
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun k => outerWave n q (U k) x),hg,ae_all_iff.mpr hxy] with Y hy hg hxy'
    exact hy.trans ((Finset.sum_congr rfl fun k _ => hxy' k).trans hg.symm)
  obtain ⟨s,hs',hu⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae'
  obtain ⟨a,ha,hx⟩ := (tendstoInMeasure_of_tendsto_Lp (((outerWave n q).continuous.tendsto u).comp (hz.comp hs'))).exists_seq_tendsto_ae
  have hxy := Measure.ae_ae_of_ae_prod ((measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae hu)
  filter_upwards [hx,hxy,ae_all_iff.mpr (fun i => hp (s (a i)))] with x hx hy he
  obtain ⟨b,hb,hY⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  filter_upwards [hY,hy,ae_all_iff.mpr he] with Y hY hu hxy'
  exact tendsto_nhds_unique hY (((hu.comp ha.tendsto_atTop).comp hb.tendsto_atTop).congr fun i => (hxy' (b i)).symm)

private def antisymmetricSpinSlice {n q : ℕ} (σ : Fin q) : SliceL2 n q →L[ℂ] L2AsTorus n q :=
  (antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto.comp (spinSliceComponent σ)

private theorem antisymmetricSpinSlice_ae {n q : ℕ} (ψ : H2AsTorus (n+1) q) (σ : Fin q) :
    let z := H2AsTorus.toL2 (N:=n+1) (q:=q) ψ
    ∀ᵐ x ∂lebesgueTorus3, ∀ᵐ Y ∂lebesgueTorus3N n, ∀ τ,
      (antisymmetricSpinSlice σ (outerWave n q z x)).val Y τ =
        z ((torusSplit 0).symm (x,Y)) ((0:Fin (n+1)).insertNth σ τ) := by
  intro z
  let S := (antisymmetricL2TorusSubspace ℂ n q).toSubmodule
  let Z := H2AsTorus.toL2As (N:=n+1) (q:=q) ψ
  filter_upwards [ae_antisymmetric_spin_slices Z,outerWave_ae_physical z] with x hx hg
  obtain ⟨y,hy,_⟩ := hx
  let g := outerWave n q z x
  have he : spinSliceComponent σ g = (y σ).val := by
    apply Lp.ext
    have hs := ((PiLp.proj 2 (fun _ : Fin q => SpinSpace n q) σ).comp
      (spinSpaceSplit (n:=n) (q:=q) 0).toContinuousLinearMap).coeFn_compLpL (p:=2) g
    filter_upwards [hs,hg,hy σ] with Y h₁ h₂ h₃
    change spinSliceComponent σ g Y = (spinSpaceSplit 0 (g Y)) σ at h₁
    ext τ
    rw [h₁,show g Y = _ from h₂,h₃ τ]
    rfl
  have hy' : antisymmetricSpinSlice σ g = y σ := by
    change S.orthogonalProjectionOnto (spinSliceComponent σ g) = _
    rw [he]
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self _
  change ∀ᵐ Y ∂lebesgueTorus3N n, ∀ τ, (antisymmetricSpinSlice σ g).val Y τ = _
  rw [hy']
  exact hy σ

set_option maxHeartbeats 6500000 in
/-- The normalized physical conditional state, on precisely the positive occupations,
is a global Hilbert-valued periodic H² field. -/
theorem exists_normalized_ensemble_H2 {n q : ℕ} {ι : Type} [Countable ι]
    (t : ι → ℝ) (ht : ∀ a, 0 ≤ t a) (ψ : ι → H2AsTorus (n+1) q)
    (hs : Summable (fun a => t a * ‖ψ a‖^2)) {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3}
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (hm : (fun x => ∑' a, t a * periodicDensity (H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)) x)
      =ᵐ[lebesgueTorus3] ρ.toLp) :
    ∃ u : PeriodicH2 (ActiveFiberH {a // 0 < t a} n q),
      ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1 ∧ ∀ a σ, ∀ᵐ Y ∂lebesgueTorus3N n, ∀ τ,
        (u.toL2 x (a,σ)).val Y τ =
          ((Real.sqrt (((n+1:ℕ):ℝ)*t a.val) / Real.sqrt (ρ.contRep hp2 x) : ℝ):ℂ) *
            H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a.val) ((torusSplit 0).symm (x,Y)) ((0:Fin (n+1)).insertNth σ τ) := by
  let I := {a // 0 < t a}
  let K : ℂ := ((Real.sqrt (n+1:ℕ) / Real.sqrt torusVol : ℝ):ℂ)
  let V : ℂ := Real.sqrt torusVol
  let R (σ : Fin q) := K • antisymmetricSpinSlice (n:=n) σ
  let z a := H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a)
  let w a := H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)
  let r x := Real.sqrt (ρ.contRep hp2 x)
  have hpos x : 0 < ρ.contRep hp2 x := hρ.2.trans_le
    (csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩)
  obtain ⟨g,hg⟩ := DensityConeWPlus.exists_inv_sqrt hρ
  obtain ⟨U,hU⟩ := exists_weighted_slice_H2 (fun a : I => t a.val) (fun a => ht a.val)
    (fun a => ψ a.val) (hs.subtype (fun a => 0 < t a)) R
  let f := g.toComplexH2 hp2.le
  obtain ⟨u,hu,_,_⟩ := f.exists_smul U
  have hf : ∀ᵐ x ∂haarTorus3, f.toL2 x = ((r x)⁻¹:ℝ) := by
    filter_upwards [coeFn_complexHaarL2OfLp hp2.le g.toLp,ae_mono haarTorus3_le_lebesgueTorus3CZ (g.contRep_ae_eq hp2)]
      with x hx hy
    exact hx.trans (congrArg Complex.ofReal (hy.symm.trans (hg x)))
  have col (a : I × Fin q) : ∀ᵐ x ∂haarTorus3, U.toL2 x a =
      (((Real.sqrt (t a.1.val):ℝ):ℂ)*K*V) •
        antisymmetricSpinSlice a.2 (outerWave n q (z a.1.val) x) := by
    let L := lp.evalCLM ℂ (fun _ : I × Fin q => L2AsTorus n q) 2 a
    let T := ((Real.sqrt (t a.1.val):ℝ):ℂ) • R a.2
    let A := firstPositionH2 (ψ a.1.val).val
    have he : L.compLp U.toL2 = T.compLp A.toL2 := congrArg PeriodicH2.toL2 (hU a)
    have h₁ := L.coeFn_compLp U.toL2
    rw [he] at h₁
    filter_upwards [h₁,T.coeFn_compLp A.toL2,lebesgueToHaarSingle_ae (outerWave n q (z a.1.val))] with x hx hy hz
    change A.toL2 x = V • outerWave n q (z a.1.val) x at hz
    change _ = U.toL2 x a at hx
    rw [← hx,hy,hz]
    simp only [T,R,smul_apply,map_smul,smul_smul]
    congr 1
    ring
  have unit := ae_normalized_ensemble_fiber t ht w (ρ.contRep hp2) (.of_forall hpos)
    (hm.trans (ρ.contRep_ae_eq hp2).symm)
  refine ⟨u,?_⟩
  filter_upwards [hu,hf,ae_all_iff.mpr col,ae_mono haarTorus3_le_lebesgueTorus3CZ unit,
    ae_all_iff.mpr (fun a : I × Fin q => ae_mono haarTorus3_le_lebesgueTorus3CZ
      (antisymmetricSpinSlice_ae (ψ a.1.val) a.2))] with x hx hfx hc hn hslice
  let b (a : I) : ℂ := ((Real.sqrt (((n+1:ℕ):ℝ)*t a.val) / r x : ℝ):ℂ)
  have hval (a : I × Fin q) : (u.toL2 x) a =
      b a.1 • antisymmetricSpinSlice a.2 (outerWave n q (z a.1.val) x) := by
    rw [hx,hfx]
    simp only [lp.coeFn_smul,Pi.smul_apply,Complex.ofReal_inv]
    rw [hc,smul_smul]
    congr 1
    dsimp only [K,V,b]
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    field_simp [show ((Real.sqrt torusVol:ℝ):ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr torusVol_pos).ne']
  have hphys (a : I) (σ : Fin q) : ∀ᵐ Y ∂lebesgueTorus3N n, ∀ τ,
      (u.toL2 x (a,σ)).val Y τ = b a * z a.val ((torusSplit 0).symm (x,Y)) ((0:Fin (n+1)).insertNth σ τ) := by
    rw [hval]
    let y := antisymmetricSpinSlice σ (outerWave n q (z a.val) x)
    filter_upwards [Lp.coeFn_smul (b a) y.val,hslice (a,σ)] with Y hy hy' τ
    change (b a • y.val) Y τ = _
    rw [hy,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,hy' τ]
  obtain ⟨y,hy,hy'⟩ := hn
  have he : u.toL2 x = y := by
    apply lp.ext
    funext a
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hphys a.1 a.2,hy' a.1 a.2] with Y h₁ h₂
    ext τ
    exact (h₁ τ).trans (h₂ τ).symm
  exact ⟨(congrArg norm he).trans hy,hphys⟩

/-- The continuous slice used by the logarithmic cutoff represents the
physical L² wave at almost every distinguished position. -/
theorem sliceH2_ae_outerWave {n q : ℕ} (ψ : H2Torus3N (n+1) q) :
    sliceH2 ψ =ᵐ[lebesgueTorus3] outerWave n q (H2Torus3N.toL2 (N:=n+1) (q:=q) ψ) := by
  let z := H2Torus3N.toL2 (N:=n+1) (q:=q) ψ
  let f := outerWave n q z
  let g := lebesgueToHaarSingle _ f
  let S := sliceSeries ψ
  let T := ContinuousMap.toLp (E:=SliceL2 n q) 2 haarTorus3 ℂ
  have hT k : T (sliceMonomial k z) = smulCharLp k (fourierCoeff3 g k) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℂ) (sliceMonomial k z),
      coeFn_smulCharLp k (fourierCoeff3 g k)] with x hx hy
    rw [hx,hy,← parsevalEquivTorus3_apply]
    change char3 k x • _ = char3 k x • normalizedFourierCoeff _ k (outerWave n q z)
    rw [outerWave_fourier]
    rfl
  have he : T S = g := ((summable_sliceMonomial ψ).hasSum.mapL T |>.congr_fun fun k => (hT k).symm).unique
    (show HasSum (fun k => smulCharLp k (fourierCoeff3 g k)) g from tendsto_trigProj g)
  have hg := ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℂ) S
  change ⇑(T S) =ᵐ[haarTorus3] S at hg
  rw [he] at hg
  apply Measure.ae_smul_measure (μ:=haarTorus3)
  filter_upwards [hg,lebesgueToHaarSingle_ae f] with x hx hy
  change g x = _ at hy
  change (((Real.sqrt torusVol)⁻¹:ℝ):ℂ) • S x = f x
  rw [← hx,hy,Complex.coe_smul]
  exact inv_smul_smul₀ (Real.sqrt_pos.mpr torusVol_pos).ne' _

/-- Identification of the continuous squared slice norm with the physical density. -/
theorem periodicDensity_ae_sliceH2 {n q : ℕ} (ψ : H2AsTorus (n+1) q) :
    periodicDensity (H2AsTorus.toL2As (N:=n+1) (q:=q) ψ) =ᵐ[lebesgueTorus3]
      fun x => ((n+1:ℕ):ℝ) * ‖sliceH2 ψ.val x‖^2 := by
  let z := H2AsTorus.toL2 (N:=n+1) (q:=q) ψ
  filter_upwards [sliceH2_ae_outerWave ψ.val,outerWave_ae_physical z] with x hx hy
  rw [hx,← integral_sq_norm_complexLp2]
  exact congrArg (((n+1:ℕ):ℝ) * ·) (integral_congr_ae (hy.mono fun Y h => congrArg (fun v => ‖v‖^2) h.symm))

open scoped Topology in
/-- Signed integral form of Parseval for a countable fiber basis. -/
private theorem hasSum_integral_basis_norm_sq {α H I : Type*} [MeasurableSpace α] {μ : Measure α}
    [Countable I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis I ℂ H)
    (u : Lp H 2 μ) (V : α → ℝ) (hV : AEStronglyMeasurable V μ)
    (hI : Integrable (fun x => |V x| * ‖u x‖^2) μ) :
    HasSum (fun a => ∫ x, V x * ‖b.repr (u x) a‖^2 ∂μ) (∫ x, V x * ‖u x‖^2 ∂μ) := by
  classical
  let c (a : I) (x : α) := ‖b.repr (u x) a‖^2
  have hm a : AEStronglyMeasurable (c a) μ := by
    let P := (lp.evalCLM ℂ _ 2 a).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
    exact (P.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).norm.pow 2
  have hp x : HasSum (fun a => c a x) (‖u x‖^2) := by
    have h := (mem_l2_iff_sq _).mp (b.repr (u x)).property
    simpa only [c,sum_sq_l2,b.repr.norm_map] using h.hasSum
  have hi a : Integrable (fun x => V x * c a x) μ := by
    apply hI.mono' (hV.mul (hm a))
    refine .of_forall fun x => ?_
    change ‖V x * c a x‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ c a x from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Finset.sum_singleton] using ((hp x).summable.sum_le_tsum {a} (fun i _ => sq_nonneg _)).trans_eq (hp x).tsum_eq) (abs_nonneg _)
  apply Tendsto.congr _ (tendsto_integral_filter_of_dominated_convergence
    (F:=fun (S : Finset I) x => V x * ∑ a ∈ S, c a x) (fun x => |V x| * ‖u x‖^2)
    (.of_forall fun S => hV.mul (Finset.aestronglyMeasurable_fun_sum S fun a _ => hm a))
    (.of_forall fun S => .of_forall fun x => ?_) hI (.of_forall fun x => tendsto_const_nhds.mul (hp x)))
  · intro S
    simp only [Finset.mul_sum,integral_finsetSum S fun a _ => hi a,c]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ ∑ a ∈ S, c a x from Finset.sum_nonneg fun a _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (((hp x).summable.sum_le_tsum S (fun a _ => sq_nonneg _)).trans_eq (hp x).tsum_eq) (abs_nonneg _)

private theorem scalar_floor_haar {V : Torus3 → ℝ} {C : ℝ}
    (h : ∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
      ∫ x, V x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) (u : PeriodicH2 ℂ) :
    -C * ‖u.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖u.d1 i‖^2) + ∫ x, V x * ‖u.toL2 x‖^2 ∂haarTorus3 := by
  let φ := physicalSingleH1OfHaarH2 u
  let J := (lebesgueToHaarSingle ℂ).symm
  let S : ℂ := Real.sqrt torusVol
  have hn (a : Lp ℂ 2 haarTorus3) : ‖J (S • a)‖^2 = torusVol * ‖a‖^2 := by
    rw [J.norm_map,norm_smul,mul_pow,show ‖S‖ = Real.sqrt torusVol by simp [S],Real.sq_sqrt torusVol_pos.le]
  have he : (∫ x, V x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) =
      torusVol * ∫ x, V x * ‖u.toL2 x‖^2 ∂haarTorus3 := by
    rw [integral_congr_ae ((physicalSingleH1OfHaarH2_ae u).mono fun x hx => congrArg (fun z : ℂ => V x * ‖z‖^2) hx)]
    rw [lebesgueTorus3,integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,smul_eq_mul]
  have hh := h φ
  rw [he,show ‖φ.toL2‖^2 = _ from hn u.toL2] at hh
  simp_rw [show ∀ i, ‖φ.d1 i‖^2 = torusVol * ‖u.d1 i‖^2 from fun i => hn (u.d1 i),← Finset.mul_sum] at hh
  apply (mul_le_mul_iff_right₀ torusVol_pos).mp
  linarith only [hh]

/-- A one-body form lower bound also holds for a Hilbert-valued field with a
countable spectator basis; the potential acts on its distinguished position. -/
theorem hilbert_valued_one_body_floor {H I : Type*} [Countable I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis I ℂ H) {V : Torus3 → ℝ}
    (hV : MemLp V 2 haarTorus3) {C : ℝ}
    (h : ∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
      ∫ x, V x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) (u : PeriodicH2 H) :
    -C * ‖u.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖u.d1 i‖^2) + ∫ x, V x * ‖u.toL2 x‖^2 ∂haarTorus3 := by
  let L a := (lp.evalCLM ℂ _ 2 a).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let z a := u.mapCLM (L a)
  have he a (v : Lp H 2 haarTorus3) : (L a).compLp v =ᵐ[haarTorus3] fun x => b.repr (v x) a :=
    (L a).coeFn_compLp v
  have hn (v : Lp H 2 haarTorus3) : HasSum (fun a => ‖(L a).compLp v‖^2) (‖v‖^2) := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    have H := hasSum_integral_basis_norm_sq b v (fun _ => 1) aestronglyMeasurable_const (by simpa only [abs_one,one_mul] using hi)
    simp only [one_mul,integral_sq_norm_complexLp2] at H
    apply H.congr_fun
    intro a
    rw [← integral_sq_norm_complexLp2]
    exact integral_congr_ae ((he a v).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)
  have hi : Integrable (fun x => |V x| * ‖u.toL2 x‖^2) haarTorus3 := by
    have htop := u.memLp_top.norm.fun_mul u.memLp_top.norm (r:=⊤)
    simpa only [sq,Real.norm_eq_abs,Pi.mul_def] using (hV.norm.integrable_mul (htop.mono_exponent (p:=2) le_top))
  have H := hasSum_integral_basis_norm_sq b u.toL2 V hV.aestronglyMeasurable hi
  have hpot : HasSum (fun a => ∫ x, V x * ‖(z a).toL2 x‖^2 ∂haarTorus3)
      (∫ x, V x * ‖u.toL2 x‖^2 ∂haarTorus3) := by
    apply H.congr_fun
    intro a
    exact integral_congr_ae ((he a u.toL2).mono fun x hx => congrArg (fun z : ℂ => V x * ‖z‖^2) hx)
  exact hasSum_le (fun a => scalar_floor_haar h (z a)) ((hn u.toL2).mul_left (-C))
    (((hasSum_sum (s:=Finset.univ) (fun i _ => hn (u.d1 i))).mul_left (1/2:ℝ)).add hpot)

private theorem antisymmetric_d1_particle_norm {n q : ℕ} (u : H1AsTorus (n+1) q) (j : Fin (n+1)) (i : Fin 3) :
    ‖H1AsTorus.d1 (q:=q) j i u‖^2 = ‖H1AsTorus.d1 (q:=q) 0 i u‖^2 := by
  let π := Equiv.swap j 0
  let z := H1AsTorus.toL2 (N:=n+1) (q:=q) u
  have he (k : TorusMode (n+1)) : ‖physicalFourierCoeff (modePerm π k) z‖ = ‖physicalFourierCoeff k z‖ := by
    have h := congrArg norm (fourierCoeff_of_map_modes (torusPermL2 ℂ (q:=q) π) (modePerm π)
      (spinPerm π).toContinuousLinearMap (torusPerm_mode π) z k)
    have hz := (mem_antisymmetric_iff z).mp u.property π
    have hs : ‖(((Equiv.Perm.sign π : ℤ):ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hz,map_smul,norm_smul,hs,one_mul] at h
    exact h.trans ((spinPerm π).norm_map _)
  let d a := H1AsTorus.d1 (q:=q) a i u
  have hnorm a : ‖d a‖^2 = ∑' k : TorusMode (n+1), ‖Complex.I*(k a i:ℂ)‖^2 * ‖physicalFourierCoeff k z‖^2 := by
    rw [← (hasSum_physicalFourierCoeff_sq (d a)).tsum_eq]
    apply tsum_congr
    intro k
    rw [show physicalFourierCoeff k (d a) = _ from u.val.fourierCoeff_d1 (a,i) k,norm_smul,mul_pow]
    rfl
  change ‖d j‖^2 = ‖d 0‖^2
  rw [hnorm,hnorm,← (modePerm π).tsum_eq (fun k => ‖Complex.I*(k j i:ℂ)‖^2 * ‖physicalFourierCoeff k z‖^2)]
  apply tsum_congr
  intro k
  rw [he]
  have hk : (modePerm π k) j = k 0 := by change k (π.symm j) = _; simp [π]
  rw [hk]

private theorem antisymmetric_one_body_floor {n q : ℕ} (ψ : H2AsTorus (n+1) q)
    (V : Lp ℝ 2 lebesgueTorus3) {C : ℝ}
    (h : ∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
      ∫ x, V x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) :
    let u := H2AsTorus.toH1As (N:=n+1) (q:=q) ψ
    let z := H2AsTorus.toL2 (N:=n+1) (q:=q) ψ;
    -(((n+1:ℕ):ℝ)*C) * ‖z‖^2 ≤ u.kineticEnergy +
      ∑ j : Fin (n+1), ∫ X, V (X j) * ‖z X‖^2 ∂lebesgueTorus3N (n+1) := by
  intro u z
  let a := firstPositionH2 ψ.val
  let b : HilbertBasis (TorusMode n × (Fin (n+1) → Fin q)) ℂ (SliceL2 n q) :=
    ⟨(sliceFourierEquiv n q).trans (fiberDiagonalEquiv (TorusMode n) (EuclideanSpace.basisFun _ _).toHilbertBasis)⟩
  have hl := hilbert_valued_one_body_floor b ((Lp.memLp V).mono_measure haarTorus3_le_lebesgueTorus3CZ) h a
  let f := outerWave n q z
  have hn : ‖a.toL2‖ = ‖z‖ := ((lebesgueToHaarSingle _).norm_map f).trans ((outerWave n q).norm_map z)
  have hd i : ‖a.d1 i‖ = ‖H1AsTorus.d1 (q:=q) 0 i u‖ := by
    let d := H2Torus3N.d1 (N:=n+1) (q:=q) 0 i ψ.val
    change ‖lebesgueToHaarSingle _ (outerWave n q (H1Torus3N.toL2 (q:=q) d))‖ = _
    rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,show H1Torus3N.toL2 (q:=q) d = _ from ψ.val.d1_toL2 (0,i)]
    rfl
  have hI : Integrable (fun X : Torus3N (n+1) => V (X 0) * ‖z X‖^2) (lebesgueTorus3N (n+1)) := by
    apply (external_form_bound u V 0).1.mono'
    · exact ((Lp.stronglyMeasurable V).measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable z).norm.pow 2)
    · exact .of_forall fun X => by change ‖V (X 0) * ‖z X‖^2‖ ≤ |V (X 0)| * ‖z X‖^2; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖z X‖)]
  have hm : (∫ X : Torus3N (n+1), V (X 0) * ‖z X‖^2 ∂lebesgueTorus3N (n+1)) =
      ∫ x, V x * ‖f x‖^2 ∂lebesgueTorus3 := by
    refine (marginal_pairing (H2AsTorus.toL2As (N:=n+1) (q:=q) ψ) V hI).2.symm.trans ?_
    apply integral_congr_ae
    filter_upwards [outerWave_ae_physical z] with x hx
    rw [← integral_sq_norm_complexLp2]
    exact congrArg (V x * ·) (integral_congr_ae (hx.mono fun _ hy => congrArg (fun v => ‖v‖^2) hy.symm))
  have hv : (∫ x, V x * ‖a.toL2 x‖^2 ∂haarTorus3) =
      ∫ x, V x * ‖f x‖^2 ∂lebesgueTorus3 := by
    change _ = ∫ x, V x * ‖f x‖^2 ∂(ENNReal.ofReal torusVol • haarTorus3)
    rw [integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [lebesgueToHaarSingle_ae f] with x hx
    rw [show a.toL2 x = ((Real.sqrt torusVol:ℝ):ℂ) • f x from hx,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt torusVol_pos.le]
    ring
  rw [hn,hv,← hm] at hl
  simp only [hd] at hl
  have hall := Finset.sum_le_sum (s:=Finset.univ (α:=Fin (n+1))) (fun j _ =>
    show -C*‖z‖^2 ≤ 1/2*(∑ i, ‖H1AsTorus.d1 (q:=q) j i u‖^2) +
      ∫ X : Torus3N (n+1), V (X j)*‖z X‖^2 ∂lebesgueTorus3N (n+1) by
        simp only [antisymmetric_d1_particle_norm u j]
        exact hl.trans_eq (congrArg (_ + ·) (marginal_coordinate_swap (H2AsTorus.toL2As (N:=n+1) (q:=q) ψ) j V).symm))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hall
  change _ ≤ (1/2:ℝ) * _ + _
  linarith only [hall]

set_option maxHeartbeats 3500000 in
private theorem pair_form_floor {m q : ℕ} (w : AdmissiblePairInteraction) (ψ : H2AsTorus m q) :
    let z := H2AsTorus.toL2 (N:=m) (q:=q) ψ
    (m.choose 2:ℝ) * w.lowerBound * ‖z‖^2 ≤ pairInteractionEnergy w.pot (H2AsTorus.toH1As (N:=m) (q:=q) ψ) := by
  intro z
  have hw : ⇑(complexPairL2 w) =ᵐ[lebesgueTorus3] fun r => (w.pot r : ℂ) := by
    let h := w.pot_memLp one_le_two (by norm_num : (2:ℝ≥0∞)<3)
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (h.toLp w.pot),h.coeFn_toLp] with r h₁ h₂
    exact h₁.trans (congrArg Complex.ofReal h₂)
  have hI := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  rw [mul_assoc,← sum_pair_const]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  have hij := (Finset.mem_Ioi.mp hj).ne
  have hi := (physical_terms_integrable ψ.val z (complexPairL2 w) w.pot hw).2 i j hij
  have hi' : Integrable (fun X => w.pot (X i-X j) * ‖z X‖^2) (lebesgueTorus3N m) := by
    have hh := Complex.reCLM.integrable_comp hi
    apply hh.congr
    exact .of_forall fun X => by change ((w.pot (X i-X j):ℂ)*⟪z X,z X⟫_ℂ).re = _
                                 rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; exact congrArg Complex.re (Complex.ofReal_mul _ _).symm
  rw [← integral_sq_norm_complexLp2 z,← integral_const_mul]
  apply integral_mono_ae (hI.const_mul w.lowerBound) hi'
  filter_upwards [(quasiMeasurePreserving_pairDifference i j hij).ae w.ae_ge] with X hx
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

private theorem periodic_form_diag_real {m q : ℕ} (V : Lp ℝ 2 lebesgueTorus3)
    (w : Torus3 → ℝ) (lam : ℝ) (u : H1AsTorus m q) :
    let z := H1AsTorus.toL2 (N:=m) (q:=q) u
    (periodicForm V w lam u u).re = u.kineticEnergy +
      (∑ j, ∫ X, V (X j) * ‖z X‖^2 ∂lebesgueTorus3N m) + lam * pairInteractionEnergy w u := by
  intro z
  have he (b : Torus3N m → ℝ) :
      (∫ X, (b X:ℂ)*⟪z X,z X⟫_ℂ ∂lebesgueTorus3N m) = ((∫ X, b X * ‖z X‖^2 ∂lebesgueTorus3N m : ℝ):ℂ) := by
    simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    exact (integral_congr_ae (.of_forall fun X => (Complex.ofReal_mul (b X) (‖z X‖^2)).symm)).trans (integral_ofReal (𝕜:=ℂ) (μ:=lebesgueTorus3N m) (f:=fun X => b X * ‖z X‖^2))
  have hx j := he (fun X => V (X j))
  have hw i j := he (fun X => w (X i-X j))
  change ((1/2:ℂ) * (∑ j, ∑ i, ⟪H1AsTorus.d1 (q:=q) j i u,H1AsTorus.d1 (q:=q) j i u⟫_ℂ) +
    (∑ j, ∫ X, (V (X j):ℂ)*⟪z X,z X⟫_ℂ ∂lebesgueTorus3N m) +
    (lam:ℂ) * ∑ i, ∑ j ∈ Finset.Ioi i, ∫ X, (w (X i-X j):ℂ)*⟪z X,z X⟫_ℂ ∂lebesgueTorus3N m).re = _
  simp_rw [hx,hw]
  simp only [inner_self_eq_norm_sq_to_K,Complex.add_re,Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re,
    H1AsTorus.kineticEnergy,pairInteractionEnergy]
  norm_cast
  congr 2
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]
  rfl

/-- Summing the one-particle spectral floor in the shifted spectator Hamiltonian.
The shift vanishes on the vacuum sector. -/
theorem shifted_spectator_floor (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) {C : ℝ}
    (h : ∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
      ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) :
    ∀ x : (periodicHamiltonianWithPair m q v.val w.shifted lam).domain,
      -((m:ℝ)*C) * ‖(x:L2AsTorus m q)‖^2 ≤
        (⟪(x:L2AsTorus m q),periodicHamiltonianWithPair m q v.val w.shifted lam x⟫_ℂ).re := by
  rw [periodicHamiltonian_shifted m q hp2 hp3 v w lam hlam]
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let V := toL2Lp v.val hp2
  let S : ℝ := -(lam * (m.choose 2 : ℝ) * w.lowerBound)
  have h' (φ : PeriodicH1 ℂ) : -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
      ∫ x, V x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3 := by
    have he := integral_congr_ae (((Lp.memLp v.val).mono_exponent hp2).coeFn_toLp.mono fun x hx =>
      congrArg (· * ‖φ.toL2 x‖^2) hx)
    exact (h φ).trans_eq (congrArg (_ + ·) he.symm)
  intro x
  have hd : (x:L2AsTorus m q) ∈ H.domain := x.property
  have hmem := hd
  change _ ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).domain at hmem
  rw [periodicHamiltonian_domain_eq_H2As] at hmem
  obtain ⟨ψ,hψ⟩ := hmem
  let z := H2AsTorus.toL2 (N:=m) (q:=q) ψ
  let u := H2AsTorus.toH1As (N:=m) (q:=q) ψ
  have hv : -((m:ℝ)*C)*‖z‖^2 ≤ u.kineticEnergy + ∑ j, ∫ X, V (X j)*‖z X‖^2 ∂lebesgueTorus3N m := by
    cases m with
    | zero => simp [u,H1AsTorus.kineticEnergy]
    | succ n => exact antisymmetric_one_body_floor ψ V h'
  have hw := mul_le_mul_of_nonneg_left (pair_form_floor w ψ) hlam
  have hform := periodicHamiltonian_form_eq m q hp2 hp3 v w lam hlam u ψ
  have he : (⟪(x:L2AsTorus m q), H ⟨x.val,hd⟩⟫_ℂ).re = (periodicForm V w.pot lam u u).re := by
    have hx : H2AsTorus.toL2As (N:=m) (q:=q) ψ = x.val := hψ
    have hz : H2AsTorus.toL2As (N:=m) (q:=q) ψ ∈ H.domain := hx ▸ hd
    have hd' : (⟨x.val,hd⟩ : H.domain) = ⟨_,hz⟩ := Subtype.ext hx.symm
    rw [hd']
    exact (congrArg (fun a => (⟪a,H ⟨_,hz⟩⟫_ℂ).re) hx.symm).trans (congrArg Complex.re hform)
  rw [periodic_form_diag_real] at he
  have hn : ‖(x:L2AsTorus m q)‖ = ‖z‖ := (congrArg norm hψ).symm
  change -((m:ℝ)*C) * ‖(x:L2AsTorus m q)‖^2 ≤ (⟪(x:L2AsTorus m q), (S:ℂ) • x.val + H ⟨x.val,hd⟩⟫_ℂ).re
  rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,Complex.add_re,he,
    Complex.re_ofReal_mul,hn]
  change -((m:ℝ)*C)*‖z‖^2 ≤ S * ‖z‖^2 +
    (u.kineticEnergy + (∑ j, ∫ X, V (X j) * ‖z X‖^2 ∂lebesgueTorus3N m) +
      lam * pairInteractionEnergy w.pot u)
  change lam * ((m.choose 2:ℝ)*w.lowerBound*‖z‖^2) ≤ lam * pairInteractionEnergy w.pot u at hw
  dsimp only [S]
  linarith only [hv,hw]

private def fixedSpin {n q : ℕ} (σ : Fin q) : SpinSpace (n+1) q →L[ℂ] SpinSpace n q :=
  (PiLp.proj 2 (fun _ : Fin q => SpinSpace n q) σ).comp (spinSpaceSplit (n:=n) (q:=q) 0).toContinuousLinearMap

/-- Restricting a spin component commutes with the spectator Fourier transform. -/
private theorem spinSlice_fourier {n q : ℕ} (σ : Fin q) (g : SliceL2 n q) (k : TorusMode n) :
    physicalFourierCoeff k (spinSliceComponent σ g) = fixedSpin σ (sliceFourierEquiv n q g k) := by
  classical
  let E := sliceFourierEquiv n q
  let L := fixedSpin (n:=n) σ
  let c := E g
  let f j := E.symm (lp.single 2 j (c j))
  have hs := E.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) c)
  change HasSum f (E.symm (E g)) at hs
  rw [E.symm_apply_apply] at hs
  have hmode j : spinSliceComponent σ (f j) = spinFourierMode j (L (c j)) := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (p:=2) (f j),slice_mode_ae j (c j),spinFourierMode_ae j (L (c j))] with Y hL hz hy
    change spinSliceComponent σ (f j) Y = L (f j Y) at hL
    change f j Y = _ at hz
    rw [hL,hz,hy,← Complex.coe_smul,map_smul,map_smul,Complex.coe_smul]
  apply ((physicalFourierCoeff k).hasSum ((spinSliceComponent σ).hasSum hs)).unique
  apply (hasSum_ite_eq k (L (c k))).congr_fun
  intro j
  rw [hmode,coeff_spinFourierMode]
  by_cases hj : j = k <;> simp [hj,Ne.symm]

private theorem projected_spin_fourier {n q : ℕ} (ψ : H2AsTorus (n+1) q) (σ : Fin q)
    (l : Fin 3 → ℤ) :
    let row := fourierCoeff3 (firstPositionH2 ψ.val).toL2 l
    (antisymmetricSpinSlice σ row).val = spinSliceComponent σ row := by
  let z := H2AsTorus.toL2 (N:=n+1) (q:=q) ψ
  let f := outerWave n q z
  let A := H2AsTorus.toL2As (N:=n+1) (q:=q) ψ
  let L := (L2AsTorus.toL2 (N:=n) (q:=q)).comp (antisymmetricSpinSlice σ)
  let R := spinSliceComponent (n:=n) σ
  let u := (firstPositionH2 ψ.val).toL2
  have he : L.compLp u = R.compLp u := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLp u,R.coeFn_compLp u,lebesgueToHaarSingle_ae f,
      ae_mono haarTorus3_le_lebesgueTorus3CZ (antisymmetricSpinSlice_ae ψ σ),
      ae_mono haarTorus3_le_lebesgueTorus3CZ (outerWave_ae_physical z)] with x hl hr hx h₁ h₂
    rw [hl,hr,show u x = (Real.sqrt torusVol : ℂ) • f x from hx,L.map_smul,R.map_smul]
    congr 1
    apply Lp.ext
    filter_upwards [h₁,h₂,(fixedSpin σ).coeFn_compLpL (p:=2) (f x)] with Y h₁ h₂ h₃
    change R (f x) Y = fixedSpin σ (f x Y) at h₃
    rw [h₃,show f x Y = _ from h₂]
    ext τ
    exact h₁ τ
  have h := congrArg (fun w => fourierCoeff3 w l) he
  change L (fourierCoeff3 u l) = R (fourierCoeff3 u l)
  simpa only [fourierCoeff3_compLp] using h

/-- H² regularity in the spectator coordinates of each distinguished-position
Fourier mode, with a summable graph-norm bound over all outer modes. -/
private theorem spectator_modes_H2 {n q : ℕ} (ψ : H2AsTorus (n+1) q) (σ : Fin q) :
    let F := firstPositionH2 ψ.val
    ∃ y : (Fin 3 → ℤ) → H2AsTorus n q,
      (∀ l, H2AsTorus.toL2As (N:=n) (q:=q) (y l) =
        antisymmetricSpinSlice σ (fourierCoeff3 F.toL2 l)) ∧
      Summable (fun l => ‖y l‖^2) ∧ ∑' l, ‖y l‖^2 ≤ ‖fixedSpin (n:=n) σ‖^2 * ‖ψ‖^2 := by
  intro F
  let L := fixedSpin (n:=n) σ
  let z := H2AsTorus.toL2 (N:=n+1) (q:=q) ψ
  let c (l : Fin 3 → ℤ) (k : TorusMode n) := physicalFourierCoeff (splitMode (l,k)) z
  let G (a : (Fin 3 → ℤ) × TorusMode n) := (1+torusFreqSq a.2)^2 * ‖L (c a.1 a.2)‖^2
  let W (a : (Fin 3 → ℤ) × TorusMode n) := (1+torusFreqSq (splitMode a))^2 * ‖c a.1 a.2‖^2
  have hW : HasSum W (‖ψ‖^2) := splitMode.hasSum_iff.mpr ψ.val.hasSum_norm
  have hb a : G a ≤ ‖L‖^2 * W a := by
    obtain ⟨l,k⟩ := a
    have h₁ : 1+torusFreqSq k ≤ 1+torusFreqSq (splitMode (l,k)) := by rw [splitMode_freqSq]; linarith [freqSq_nonneg l]
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (c l k)) 2
    dsimp only [W,G]
    rw [mul_pow] at h₂
    exact (mul_le_mul (pow_le_pow_left₀ (by linarith [torusFreqSq_nonneg k]) h₁ 2) h₂
      (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hnon : 0 ≤ G := fun a => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG := (hW.summable.mul_left (‖L‖^2)).of_nonneg_of_le hnon hb
  obtain ⟨h₁,h₂⟩ := (summable_prod_of_nonneg hnon).mp hG
  let w (l : Fin 3 → ℤ) : SpinModes n q := ⟨fun k => ((1+torusFreqSq k:ℝ):ℂ) • L (c l k), by
    apply (mem_l2_iff_sq _).mpr
    refine (h₁ l).congr fun k => ?_
    simp only [G,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]⟩
  choose y hy using fun l => H2Torus3N.weightedCoeffs_surjective n q (w l)
  let x l := antisymmetricSpinSlice σ (fourierCoeff3 F.toL2 l)
  have hr l : fourierCoeff3 F.toL2 l = (sliceFourierEquiv n q).symm (modeRow z l) := by
    rw [← parsevalEquivTorus3_apply]
    exact outerWave_fourier z l
  have hj l : H2Torus3N.toL2 (N:=n) (q:=q) (y l) = (x l).val := by
    apply (physicalFourierEquiv n q).injective
    apply lp.ext
    funext k
    change physicalFourierCoeff k _ = physicalFourierCoeff k _
    rw [projected_spin_fourier ψ σ l,spinSlice_fourier,hr,(sliceFourierEquiv n q).apply_symm_apply]
    have h := congrArg (fun a : SpinModes n q => a k) (hy l)
    change ((1+torusFreqSq k:ℝ):ℂ) • physicalFourierCoeff k (H2Torus3N.toL2 (N:=n) (q:=q) (y l)) =
      ((1+torusFreqSq k:ℝ):ℂ) • L (c l k) at h
    exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr (by linarith [torusFreqSq_nonneg k])) ) h
  let Y (l : Fin 3 → ℤ) : H2AsTorus n q := ⟨y l,by change H2Torus3N.toL2 (N:=n) (q:=q) (y l) ∈ antisymmetricL2TorusSubspace ℂ n q; rw [hj l]; exact (x l).property⟩
  have hn l : ‖Y l‖^2 = ∑' k, G (l,k) := by
    change ‖y l‖^2 = _
    rw [← (H2Torus3N.weightedCoeffs (N:=n) (q:=q)).norm_map,hy,← sum_sq_l2]
    apply tsum_congr
    intro k
    change ‖((1+torusFreqSq k:ℝ):ℂ) • L (c l k)‖^2 = _
    simp only [G,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  refine ⟨Y,fun l => Subtype.ext (hj l),h₂.congr fun l => (hn l).symm,?_⟩
  rw [tsum_congr hn,← hG.tsum_prod]
  exact hasSum_le hb hG.hasSum (hW.mul_left _)

private theorem exists_L2_columns {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : I → Lp H 2 haarTorus3) (hs : Summable (fun a => ‖f a‖^2)) :
    ∃ U : Lp (lp (fun _ : I => H) 2) 2 haarTorus3, ∀ a, (lp.evalCLM ℂ _ 2 a).compLp U = f a := by
  let c a := parsevalEquivTorus3 H (f a)
  let g (a : I × (Fin 3 → ℤ)) := ‖c a.1 a.2‖^2
  have hG : Summable g := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun a => (mem_l2_iff_sq _).mp (c a).property,hs.congr fun a => by
      change ‖f a‖^2 = ∑' k, ‖c a k‖^2
      rw [sum_sq_l2]; exact congrArg (·^2) ((parsevalEquivTorus3 H).norm_map _).symm⟩
  have hswap := (Equiv.prodComm _ _).summable_iff.mpr hG
  obtain ⟨h₁,h₂⟩ := (summable_prod_of_nonneg (f:=fun a : (Fin 3 → ℤ) × I => g (a.2,a.1)) (fun _ => sq_nonneg _)).mp hswap
  let C (k : Fin 3 → ℤ) : lp (fun _ : I => H) 2 := ⟨fun a => c a k,(mem_l2_iff_sq _).mpr (h₁ k)⟩
  let y : FourierL2 (lp (fun _ : I => H) 2) := ⟨C,(mem_l2_iff_sq _).mpr (h₂.congr fun k => sum_sq_l2 (C k))⟩
  let U := (parsevalEquivTorus3 _).symm y
  refine ⟨U,fun a => ?_⟩
  apply (parsevalEquivTorus3 _).injective
  apply lp.ext
  funext k
  rw [parsevalEquivTorus3_apply,fourierCoeff3_compLp,← parsevalEquivTorus3_apply,
    show parsevalEquivTorus3 _ U = y from LinearIsometryEquiv.apply_symm_apply ..]
  rfl

private theorem spectator_H2_column {n q : ℕ} (ψ : H2AsTorus (n+1) q) (σ : Fin q) :
    ∃ y : Lp (H2AsTorus n q) 2 haarTorus3,
      (H2AsTorus.toL2As (N:=n) (q:=q)).compLp y =
        (antisymmetricSpinSlice σ).compLp (firstPositionH2 ψ.val).toL2 ∧
      ‖y‖^2 ≤ ‖fixedSpin (n:=n) σ‖^2 * ‖ψ‖^2 := by
  obtain ⟨Y,hY,hs,hb⟩ := spectator_modes_H2 ψ σ
  let c : FourierL2 (H2AsTorus n q) := ⟨Y,(mem_l2_iff_sq _).mpr hs⟩
  let y := (parsevalEquivTorus3 _).symm c
  refine ⟨y,?_,?_⟩
  · apply (parsevalEquivTorus3 _).injective
    apply lp.ext
    funext l
    simp only [parsevalEquivTorus3_apply,fourierCoeff3_compLp]
    rw [← parsevalEquivTorus3_apply,show parsevalEquivTorus3 _ y = c from LinearIsometryEquiv.apply_symm_apply ..]
    exact hY l
  · change ‖(parsevalEquivTorus3 _).symm c‖^2 ≤ _
    rw [LinearIsometryEquiv.norm_map,← sum_sq_l2]
    exact hb

private def mapFiber {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) :
    lp (fun _ : I => E) 2 →L[ℂ] lp (fun _ : I => F) 2 :=
  lp.mapCLM 2 (fun _ => L) (norm_nonneg L) (fun _ => le_rfl)

private theorem shifted_spectator_action (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (s : ℝ) :
    let H := periodicHamiltonianWithPair m q v.val w.shifted lam
    let A := (s:ℂ) • (LinearMap.id : L2AsTorus m q →ₗ[ℂ] L2AsTorus m q) +ᵥ H
    IsSelfAdjoint H ∧ ∃ T : H2AsTorus m q →L[ℂ] L2AsTorus m q, ∀ y,
      ∃ h : H2AsTorus.toL2As (N:=m) (q:=q) y ∈ A.domain, A ⟨_,h⟩ = T y := by
  let D := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
  let J := H2AsTorus.toL2As (N:=m) (q:=q)
  let c : ℝ := -(lam * (m.choose 2:ℝ) * w.lowerBound)
  let A := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let T := hamiltonianH2 m q hp2 hp3 v w lam hlam
  let hA := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
  dsimp only
  rw [periodicHamiltonian_shifted m q hp2 hp3 v w lam hlam]
  refine ⟨?_,⟨(s:ℂ) • J + ((c:ℂ) • J + T),fun y => ?_⟩⟩
  · rw [← D.shiftedDiagonal_eq c hA]
    exact LinearPMap.isSelfAdjoint_unitaryConj (Diagonal.diagOp_selfAdjoint _)
  · have hy : J y ∈ A.domain := (periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam m q).symm ▸
      (show J y ∈ J.toLinearMap.range from ⟨y,rfl⟩)
    exact ⟨hy,rfl⟩

abbrev SpectatorColumns (I E : Type) [NormedAddCommGroup E] :=
  Lp (lp (fun _ : I => E) 2) 2 haarTorus3

def spectatorColumn {I E : Type} [NormedAddCommGroup E]
    (B : SpectatorColumns I E) (x : Torus3) (i : I) := B x i

private theorem scaled_columns {E I : Type} [Countable I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (c : I → ℂ) (y : I → Lp E 2 haarTorus3)
    (hs : Summable (fun i => ‖c i‖^2 * ‖y i‖^2)) (k : Torus3 → ℂ) (hk : MemLp k ⊤ haarTorus3) :
    ∃ Y : Lp (lp (fun _ : I => E) 2) 2 haarTorus3, ∀ᵐ x ∂haarTorus3, ∀ i,
      Y x i = (k x * c i) • y i x := by
  let g i := c i • y i
  obtain ⟨B,hB⟩ := exists_L2_columns g (hs.congr (fun i => by simp only [g,norm_smul,mul_pow]))
  have hY := hk.smul (Lp.memLp B) (r:=2)
  refine ⟨hY.toLp _,?_⟩
  have hcol (i : I) : ∀ᵐ x ∂haarTorus3, B x i = c i • y i x := by
    have he := (lp.evalCLM ℂ (fun _ : I => E) 2 i).coeFn_compLp B
    rw [hB] at he
    filter_upwards [he,Lp.coeFn_smul (c i) (y i)] with x hx hy
    exact hx.symm.trans hy
  filter_upwards [hY.coeFn_toLp,ae_all_iff.mpr hcol] with x hx hy i
  rw [hx]
  change k x • B x i = _
  rw [hy,mul_smul]

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 300000 in
private theorem weighted_spectator_columns {n q : ℕ} {I : Type} [Countable I]
    (t : I → ℝ) (ht : ∀ a, 0 ≤ t a) (ψ : I → H2AsTorus (n+1) q)
    (hs : Summable (fun a => t a * ‖ψ a‖^2)) (k : Torus3 → ℂ) (hk : MemLp k ⊤ haarTorus3) :
    ∃ B : SpectatorColumns (I × Fin q) (H2AsTorus n q),
      ∀ᵐ x ∂haarTorus3, ∀ a : I × Fin q,
        H2AsTorus.toL2As (N:=n) (q:=q) (spectatorColumn B x a) =
          (k x * (Real.sqrt (t a.1):ℂ) * (Real.sqrt torusVol:ℂ)) •
            antisymmetricSpinSlice a.2 (outerWave n q (H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a.1)) x) := by
  let J := H2AsTorus.toL2As (N:=n) (q:=q)
  let F a := firstPositionH2 (ψ a).val
  let c (a : I) : ℂ := Real.sqrt (t a)
  let z a := H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a)
  choose y hy hb using fun (a : I × Fin q) => spectator_H2_column (ψ a.1) a.2
  have hwt (a : I × Fin q) : ‖c a.1‖^2 * ‖y a‖^2 ≤ ‖fixedSpin (n:=n) a.2‖^2 * (t a.1 * ‖ψ a.1‖^2) := by
    rw [show ‖c a.1‖^2 = t a.1 by
      dsimp [c]; rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ht _)]]
    exact (mul_le_mul_of_nonneg_left (hb a) (ht _)).trans_eq (by ring)
  have hsum : Summable (fun a : I × Fin q => ‖fixedSpin (n:=n) a.2‖^2 * (t a.1 * ‖ψ a.1‖^2)) := by
    refine (summable_prod_of_nonneg ?_).mpr ?_
    · exact fun a => mul_nonneg (sq_nonneg _) (mul_nonneg (ht a.1) (sq_nonneg _))
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    apply (hs.mul_left (∑ σ : Fin q, ‖fixedSpin (n:=n) σ‖^2)).congr
    intro a
    rw [tsum_fintype,Finset.sum_mul]
  obtain ⟨B,hB⟩ := scaled_columns (fun a : I × Fin q => c a.1) y
    (hsum.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hwt) k hk
  refine ⟨B,ae_all_iff.mpr fun a => ?_⟩
  have h₂ := J.coeFn_compLp (y a)
  rw [show J.compLp (y a) = _ from hy a] at h₂
  filter_upwards [hB,h₂,(antisymmetricSpinSlice a.2).coeFn_compLp (F a.1).toL2,
    lebesgueToHaarSingle_ae (outerWave n q (z a.1))] with x h₁ h₂ h₃ h₅
  change (F a.1).toL2 x = (Real.sqrt torusVol:ℂ) • outerWave n q (z a.1) x at h₅
  change J (spectatorColumn B x a) = (k x * c a.1 * (Real.sqrt torusVol:ℂ)) • antisymmetricSpinSlice a.2 (outerWave n q (z a.1) x)
  change (antisymmetricSpinSlice a.2).compLp (F a.1).toL2 x = J (y a x) at h₂
  have hy' : spectatorColumn B x a = (k x * c a.1) • y a x := h₁ a
  rw [hy',J.map_smul,← h₂,h₃,h₅,map_smul,← mul_smul]

private theorem normalization_coeff (n : ℕ) (t r : ℝ) :
    ((Real.sqrt (n+1:ℕ) / Real.sqrt torusVol / r : ℝ):ℂ) *
      ((Real.sqrt t:ℂ)*(Real.sqrt torusVol:ℂ)) =
        ((Real.sqrt (((n+1:ℕ):ℝ)*t) / r:ℝ):ℂ) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  have hv : (Real.sqrt torusVol:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr torusVol_pos).ne'
  simp only [div_eq_mul_inv]
  calc
    _ = (((Real.sqrt (n+1:ℕ):ℂ) * (Real.sqrt t:ℂ)) * (r:ℂ)⁻¹) *
          ((Real.sqrt torusVol:ℂ) * (Real.sqrt torusVol:ℂ)⁻¹) := by push_cast; ring
    _ = _ := by rw [mul_inv_cancel₀ hv,mul_one]; push_cast; rfl

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- The normalized conditional state has an L² field of full spectator H²
representatives, even for countably many active occupations. -/
theorem exists_conditional_spectator_lift {n q : ℕ} {ι : Type} [Countable ι]
    (t : ι → ℝ) (ht : ∀ a, 0 ≤ t a) (ψ : ι → H2AsTorus (n+1) q)
    (hs : Summable (fun a => t a * ‖ψ a‖^2)) {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3}
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (hm : (fun x => ∑' a, t a * periodicDensity (H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)) x)
      =ᵐ[lebesgueTorus3] ρ.toLp) :
    let I := {a // 0 < t a}
    ∃ (u : PeriodicH2 (ActiveFiberH I n q)) (Y : SpectatorColumns (I × Fin q) (H2AsTorus n q)),
      (∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1 ∧ ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
        (u.toL2 x (a,σ)).val Z τ =
          ((Real.sqrt (((n+1:ℕ):ℝ)*t a.val) / Real.sqrt (ρ.contRep hp2 x) : ℝ):ℂ) *
            H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a.val) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ)) ∧
      ∀ᵐ x ∂haarTorus3, ∀ i, H2AsTorus.toL2As (N:=n) (q:=q) (spectatorColumn Y x i) = u.toL2 x i := by
  intro I
  let J := H2AsTorus.toL2As (N:=n) (q:=q)
  let z a := H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a)
  let r x := Real.sqrt (ρ.contRep hp2 x)
  let k (x : Torus3) : ℂ := ((Real.sqrt (n+1:ℕ) / Real.sqrt torusVol / r x : ℝ):ℂ)
  have hp x : 0 < r x := Real.sqrt_pos.mpr (hρ.2.trans_le
    (csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩))
  have hk : MemLp k ⊤ haarTorus3 :=
    (Complex.continuous_ofReal.comp (continuous_const.div
      (Real.continuous_sqrt.comp (ρ.contRep hp2).continuous) (fun x => (hp x).ne'))).memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨B,hB⟩ := weighted_spectator_columns (fun a : I => t a.val) (fun a => ht a.val)
    (fun a => ψ a.val) (hs.subtype (fun a => 0 < t a)) k hk
  obtain ⟨u,hu⟩ := exists_normalized_ensemble_H2 t ht ψ hs ρ hρ hm
  refine ⟨u,B,hu,?_⟩
  filter_upwards [hu,hB,
    ae_all_iff.mpr (fun a : I × Fin q => ae_mono haarTorus3_le_lebesgueTorus3CZ (antisymmetricSpinSlice_ae (ψ a.1.val) a.2))]
    with x hu hcol hslice a
  let b : ℂ := ((Real.sqrt (((n+1:ℕ):ℝ)*t a.1.val) / r x:ℝ):ℂ)
  have hcol_a := hcol a
  change J (spectatorColumn B x a) = (k x * (Real.sqrt (t a.1.val):ℂ) * (Real.sqrt torusVol:ℂ)) •
    antisymmetricSpinSlice a.2 (outerWave n q (z a.1.val) x) at hcol_a
  have hcoeff : k x * (Real.sqrt (t a.1.val):ℂ) * (Real.sqrt torusVol:ℂ) = b :=
    (mul_assoc ..).trans (normalization_coeff n (t a.1.val) (r x))
  rw [hcoeff] at hcol_a
  refine hcol_a.trans ?_
  apply Subtype.ext
  apply Lp.ext
  let v := antisymmetricSpinSlice a.2 (outerWave n q (z a.1.val) x)
  filter_upwards [Lp.coeFn_smul b v.val,hslice a,hu.2 a.1 a.2] with Z hm h₁ h₂
  ext τ
  change (b • v.val) Z τ = _
  rw [hm,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,h₂ τ,show v.val Z τ = _ from h₁ τ]

set_option synthInstance.maxHeartbeats 300000 in
/-- On a lifted physical conditional state the shifted Hamiltonian acts in
every spectator slot, including infinite multiplicity. -/
theorem conditional_fiber_operator_graph {I : Type} [Countable I] [DecidableEq I] {n q : ℕ}
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) {C : ℝ}
    (h : ∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
      ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3)
    (u : PeriodicH2 (ActiveFiberH I n q)) (Y : Lp (lp (fun _ : I × Fin q => H2AsTorus n q) 2) 2 haarTorus3)
    (hu : ∀ᵐ x ∂haarTorus3, ∀ i, H2AsTorus.toL2As (N:=n) (q:=q) (Y x i) = u.toL2 x i) :
    let hf := shifted_spectator_floor n q hp2 hp3 v w lam hlam h
    let A := fiberOp_of_nonneg (shiftedPairSpectralDecomp n q hp2 hp3 v w lam hlam) ((n:ℝ)*C) hf (I × Fin q)
    ∃ Au : Lp (ActiveFiberH I n q) 2 haarTorus3,
      ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨u.toL2 x,d⟩ = Au x := by
  intro hf A
  let s := (n:ℝ)*C
  let H := periodicHamiltonianWithPair n q v.val w.shifted lam
  let K := (s:ℂ) • (LinearMap.id : L2AsTorus n q →ₗ[ℂ] L2AsTorus n q) +ᵥ H
  let spec := shiftedPairSpectralDecomp n q hp2 hp3 v w lam hlam
  obtain ⟨hself,T,hT⟩ := shifted_spectator_action n q hp2 hp3 v w lam hlam s
  let M := mapFiber (I:=I × Fin q) T
  refine ⟨M.compLp Y,?_⟩
  filter_upwards [M.coeFn_compLp Y,hu] with x hy hx
  have hg i : ∃ d : u.toL2 x i ∈ K.domain, K ⟨_,d⟩ = T (Y x i) := by
    rw [← hx i]
    exact hT _
  choose d hd using hg
  have hcomp := fiberOp_of_nonneg_shiftedHamiltonian spec s hf (I × Fin q) hself (u.toL2 x)
  have hm : u.toL2 x ∈ A.op.domain := hcomp.1.mpr ⟨d,by
    have hh := (mem_l2_iff_sq _).mp (M (Y x)).property
    exact hh.congr fun i => congrArg (fun y => ‖y‖^2) (hd i).symm⟩
  refine ⟨hm,?_⟩
  rw [hy]
  apply lp.ext
  funext i
  obtain ⟨hi,ha⟩ := hcomp.2 hm i
  exact ha.trans (hd i)


section UnitDerivatives

open scoped ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inner_constant_deriv (f g : Lp H 2 haarTorus3)
    (df dg : Fin 3 → Lp H 2 haarTorus3)
    (hf : ∀ i, HasWeakPeriodicDeriv f (df i) i) (hg : ∀ i, HasWeakPeriodicDeriv g (dg i) i)
    {c : ℝ} (hc : ∀ᵐ x ∂haarTorus3, (⟪f x,g x⟫_ℂ).re = c) (j : Fin 3) :
    ∀ᵐ x ∂haarTorus3, (⟪f x,dg j x⟫_ℂ).re + (⟪df j x,g x⟫_ℂ).re = 0 := by
  let p : ℝ≥0∞ := 3/2
  have hp : 1 < p := by
    apply (ENNReal.toReal_lt_toReal (by norm_num) (by unfold p; finiteness)).mp
    norm_num [p,ENNReal.toReal_div]
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨v,d,hv,hd,h⟩ := periodic_inner_H1_leibniz f g df dg hf hg
  have hw : HasWeakPeriodicDerivLp (p:=p) hp.le 0 (d j) j := by
    intro φ hφ
    rw [← h j φ hφ]
    have he (a : ℝ) (z : Lp ℝ p lebesgueTorus3) (hz : ∀ᵐ x ∂lebesgueTorus3, z x = a) :
        (∫ x, periodicPartialReal j φ x • z x ∂lebesgueTorus3) = 0 := by
      simp only [smul_eq_mul]
      rw [integral_congr_ae (hz.mono fun x hx => congrArg (periodicPartialReal j φ x * ·) hx),
        integral_mul_const,integral_periodicPartialReal_eq_zero hφ j,zero_mul]
    exact (he 0 _ (Lp.coeFn_zero ..)).trans (he c v
      (hv.trans (Measure.ae_smul_measure hc (ENNReal.ofReal torusVol)))).symm
  have he : d j = 0 := by
    apply eq_zero_of_physicalFourierMoment (p:=p) hp (by unfold p; finiteness)
    intro k
    rw [hw.fourierMoment,map_zero,mul_zero]
  apply ae_mono haarTorus3_le_lebesgueTorus3CZ
  filter_upwards [hd j,Lp.coeFn_zero ℝ (p:=p) (μ:=lebesgueTorus3)] with x hx hz
  rw [← hx,he]
  exact hz

/-- Real orthogonality and the normal component of the Hessian for unit fields. -/
theorem PeriodicH2.unit_derivatives (u : PeriodicH2 H)
    (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) :
    ∀ᵐ x ∂haarTorus3, ∀ i, (⟪u.toL2 x,u.d1 i x⟫_ℂ).re = 0 ∧
      ∀ j, (⟪u.toL2 x,u.d2 i j x⟫_ℂ).re = -(⟪u.d1 j x,u.d1 i x⟫_ℂ).re := by
  have hc : ∀ᵐ x ∂haarTorus3, (⟪u.toL2 x,u.toL2 x⟫_ℂ).re = 1 := by
    filter_upwards [hu] with x hx
    change RCLike.re (⟪u.toL2 x,u.toL2 x⟫_ℂ) = 1
    rw [← InnerProductSpace.norm_sq_eq_re_inner,hx,one_pow]
  apply ae_all_iff.mpr
  intro i
  have hi : ∀ᵐ x ∂haarTorus3, (⟪u.toL2 x,u.d1 i x⟫_ℂ).re = 0 := by
    filter_upwards [inner_constant_deriv _ _ _ _ u.hasDeriv1 u.hasDeriv1 hc i] with x hx
    have h : (⟪u.d1 i x,u.toL2 x⟫_ℂ).re = (⟪u.toL2 x,u.d1 i x⟫_ℂ).re := inner_re_symm (𝕜:=ℂ) _ _
    linarith
  filter_upwards [hi,ae_all_iff.mpr (inner_constant_deriv _ _ _ _ u.hasDeriv1 (u.hasDeriv2 i) hi)]
    with x hx hy
  exact ⟨hx, fun j => eq_neg_of_add_eq_zero_left (hy j)⟩

end UnitDerivatives

section EnergyChain

open scoped ContDiff Topology

variable {H : Type*} [NormedAddCommGroup H]

private def regNorm (δ : ℝ) (z : H) := Real.sqrt (‖z‖^2 + δ^2)

private theorem regNorm_bounds (δ : ℝ) (z : H) : ‖z‖ ≤ regNorm δ z ∧ δ ≤ regNorm δ z :=
  ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
   Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

private theorem regNorm_lip (δ : ℝ) :
    LipschitzWith 1 (fun z : H => regNorm δ z - δ) := by
  have h (x y : H) : regNorm δ x ≤ regNorm δ y + ‖x-y‖ := by
    have hb := (regNorm_bounds δ y).1
    have hs : regNorm δ y ^ 2 = ‖y‖^2 + δ^2 := Real.sq_sqrt (by positivity)
    refine (Real.sqrt_le_iff).mpr ⟨add_nonneg ((norm_nonneg _).trans hb) (norm_nonneg _),?_⟩
    have he : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
    nlinarith only [hs,pow_le_pow_left₀ (norm_nonneg _) he 2,
      mul_le_mul_of_nonneg_right hb (norm_nonneg (x-y))]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul, dist_eq_norm]
  have hy := h y x
  rw [norm_sub_rev] at hy
  exact abs_le.mpr ⟨by linarith,by linarith [h x y]⟩

variable [InnerProductSpace ℂ H]

private def regDirection (δ : ℝ) (z : H) := (regNorm δ z)⁻¹ • z

private theorem regDirection_lip {δ : ℝ} (hd : 0 < δ) :
    LipschitzWith ⟨2 / δ, by positivity⟩ (regDirection (H:=H) δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := regNorm δ x
  let b := regNorm δ y
  have ha : 0 < a := hd.trans_le (regNorm_bounds δ x).2
  have hb : 0 < b := hd.trans_le (regNorm_bounds δ y).2
  have he : |a-b| ≤ ‖x-y‖ := by
    simpa only [Real.norm_eq_abs,sub_sub_sub_cancel_right,NNReal.coe_one,one_mul,dist_eq_norm]
      using (regNorm_lip δ).dist_le_mul x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖a⁻¹ • x - b⁻¹ • y‖ ≤ 2 / δ * ‖x-y‖
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [← Real.norm_of_nonneg ha.le,← norm_smul,Real.norm_of_nonneg ha.le,smul_sub,
      smul_inv_smul₀ ha.ne',smul_smul]
  calc
    _ = ‖(x-y) + (1-a*b⁻¹) • y‖ := by rw [sub_smul,one_smul]; abel_nf
    _ ≤ ‖x-y‖ + ‖(1-a*b⁻¹) • y‖ := norm_add_le ..
    _ ≤ ‖x-y‖ + |a-b| := by
      rw [norm_smul,Real.norm_eq_abs]
      apply add_le_add_right
      refine (mul_le_mul_of_nonneg_left (regNorm_bounds δ y).1 (abs_nonneg _)).trans_eq ?_
      change |1-a*b⁻¹| * b = _
      rw [← abs_of_pos hb,← abs_mul,abs_of_pos hb,sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ hb.ne',mul_one,abs_sub_comm]
    _ ≤ a * (2 / δ * ‖x-y‖) := by
      have h := mul_le_mul_of_nonneg_right (regNorm_bounds δ x).2
        (show 0 ≤ 2 / δ * ‖x-y‖ by positivity)
      rw [← mul_assoc,mul_div_cancel₀ _ hd.ne'] at h
      exact le_trans (by linarith only [he]) h

private theorem tendsto_real_pair {ι : Type*} {l : Filter ι} {a b : ι → Lp H 2 haarTorus3}
    {A B : Lp H 2 haarTorus3} (w : C(Torus3,ℝ)) (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    Tendsto (fun s => ∫ x, w x * (⟪a s x,b s x⟫_ℂ).re ∂haarTorus3)
      l (𝓝 (∫ x, w x * (⟪A x,B x⟫_ℂ).re ∂haarTorus3)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let M := (innerSL ℝ (E:=H)).holderL haarTorus3 2 2 1
  let T := haarL1Pair (haarRealContinuousLinf w)
  have hpair (u v : Lp H 2 haarTorus3) :
      T (M u v) = ∫ x, w x * (⟪u x,v x⟫_ℂ).re ∂haarTorus3 := by
    unfold T M haarL1Pair
    rw [ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.holderL_apply_apply]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=⊤) haarTorus3 (𝕜:=ℝ) w,
      (innerSL ℝ (E:=H)).coeFn_holder (r:=1) u v] with x h₁ h₂
    change (haarRealContinuousLinf w x) * _ = _
    rw [show haarRealContinuousLinf w x = w x from h₁, h₂]
    rfl
  simp_rw [← hpair]
  exact (T.continuous.tendsto _).comp (tendsto_bilinear_torus M ha hb)

variable [CompleteSpace H]

private theorem regNorm_by_parts {δ : ℝ} (hd : 0 < δ) {f g : Lp H 2 haarTorus3}
    {i : Fin 3} (hg : HasWeakPeriodicDeriv f g i) (φ : Torus3 → ℝ)
    (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    (∫ x, periodicPartialReal i φ x * regNorm δ (f x) ∂haarTorus3) =
      -(∫ x, φ x * (⟪regDirection δ (f x),g x⟫_ℂ).re ∂haarTorus3) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let w : C(Torus3,ℝ) := ⟨φ,continuous_of_contDiff_torusLift hφ⟩
  let dw : C(Torus3,ℝ) := ⟨_,continuous_periodicPartialReal hφ i⟩
  let D := regDirection_lip (H:=H) hd
  let R := regNorm_lip (H:=H) δ
  have d0 : regDirection δ (0:H) = 0 := by simp [regDirection]
  have r0 : regNorm δ (0:H) - δ = 0 := by simp [regNorm,Real.sqrt_sq hd.le]
  let T (a : Lp H 2 haarTorus3) := R.compLp r0 a + haarRealContinuousL2 (ContinuousMap.const Torus3 δ)
  have ht : Continuous T := (R.continuous_compLp r0).add continuous_const
  have hT (a : Lp H 2 haarTorus3) : ∀ᵐ x ∂haarTorus3, T a x = regNorm δ (a x) := by
    filter_upwards [R.coeFn_compLp r0 a,ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℝ)
      (ContinuousMap.const Torus3 δ),Lp.coeFn_add (R.compLp r0 a) (haarRealContinuousL2 (ContinuousMap.const Torus3 δ))]
      with x ha hb hc
    rw [show T a x = _ from hc, Pi.add_apply, ha,
      show haarRealContinuousL2 (ContinuousMap.const Torus3 δ) x = δ from hb]
    exact sub_add_cancel _ _
  have hL (a : Lp H 2 haarTorus3) : ⟪haarRealContinuousL2 dw,T a⟫_ℝ =
      ∫ x, periodicPartialReal i φ x * regNorm δ (a x) ∂haarTorus3 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) haarTorus3 (𝕜:=ℝ) dw,hT a] with x hx hy
    rw [Real.inner_apply,hy,show haarRealContinuousL2 dw x = dw x from hx]
    rfl
  have hR (a b : Lp H 2 haarTorus3) :
      (∫ x, w x * (⟪D.compLp d0 a x,b x⟫_ℂ).re ∂haarTorus3) =
      ∫ x, φ x * (⟪regDirection δ (a x),b x⟫_ℂ).re ∂haarTorus3 := by
    apply integral_congr_ae
    filter_upwards [D.coeFn_compLp d0 a] with x hx
    rw [hx]; rfl
  have hl := (innerSL ℝ (haarRealContinuousL2 dw)).continuous.tendsto (T f) |>.comp
    ((ht.tendsto f).comp (tendsto_trigProj f))
  have hr := (tendsto_real_pair w (((D.continuous_compLp d0).tendsto f).comp
    (tendsto_trigProj f)) (tendsto_trigProj g)).neg
  rw [← hL,← hR]
  apply tendsto_nhds_unique hl (hr.congr fun s => ?_)
  change -(∫ x, w x * (⟪D.compLp d0 (trigProj s f) x,trigProj s g x⟫_ℂ).re ∂haarTorus3) =
    ⟪haarRealContinuousL2 dw,T (trigProj s f)⟫_ℝ
  rw [hL,hR]
  let P (a : Lp H 2 haarTorus3) := periodicPoly s (fourierCoeff3 a)
  have hp (a : Lp H 2 haarTorus3) : ⇑(trigProj s a) =ᵐ[haarTorus3] P a := by
    rw [← periodicPoly_toLp_haar]
    exact ContinuousMap.coeFn_toLp ..
  have hs := smooth_periodicPoly s (fourierCoeff3 f)
  have hpg : ContDiff ℝ ∞ ((fun x => regNorm δ (P f x)) ∘ torusLift) :=
    ((hs.norm_sq ℝ).add contDiff_const).sqrt (fun _ => by dsimp; positivity)
  have he (x : Torus3) : periodicPartialReal i (fun y => regNorm δ (P f y)) x =
      (⟪regDirection δ (P f x),P g x⟫_ℂ).re := by
    let t : Fin 3 → ℝ := fun j => (x j).out
    have ht' : torusLift t = x := funext fun j => Quotient.out_eq _
    rw [← ht',periodicPartialReal_torusLift]
    let U := ⇑(P f) ∘ torusLift
    have hu : DifferentiableAt ℝ U t := hs.differentiable (by simp) t
    have hpos : 0 < ‖U t‖^2 + δ^2 := by positivity
    change fderiv ℝ (fun y => Real.sqrt (‖U y‖^2 + δ^2)) t _ = ⟪regDirection δ (U t),P g (torusLift t)⟫_ℝ
    rw [((hu.hasFDerivAt.norm_sq.add_const (δ^2)).sqrt hpos.ne').fderiv]
    have hu' : fderiv ℝ U t (Pi.single i 1) = P g (torusLift t) := by
      simp only [U,P,periodicPoly_lift_partial,← funext hg.fourierCoeff3]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
      hu',regDirection,regNorm,real_inner_smul_left,smul_eq_mul]
    simp only [two_smul]
    field_simp
    ring
  have h := integral_by_parts_periodicReal hφ hpg i
  simp_rw [he] at h
  rw [integral_congr_ae ((hp f).mono fun x hx => congrArg (fun y => periodicPartialReal i φ x * regNorm δ y) hx),h]
  congr 1
  apply integral_congr_ae
  filter_upwards [hp f,hp g] with x hx hy
  rw [hx,hy]

omit [CompleteSpace H] in
private theorem regDirection_bound {δ : ℝ} (hd : 0 < δ) (z y : H) :
    |(⟪regDirection δ z,y⟫_ℂ).re| ≤ ‖y‖ := by
  have hp := hd.trans_le (regNorm_bounds δ z).2
  have hn : ‖regDirection δ z‖ ≤ 1 := by
    rw [regDirection,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
    exact (regNorm_bounds δ z).1
  exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans (mul_le_of_le_one_left
    (norm_nonneg _) hn)

private theorem integral_sq_realLp (f : Lp ℝ 2 lebesgueTorus3) :
    ∫ x, (f x)^2 ∂lebesgueTorus3 = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

/-- The square root of a sum of squares has a weak gradient controlled by
any pointwise bound for the projections of the differentiated field. -/
private theorem periodic_sqrt_energy (F : Lp H 2 haarTorus3) (G : Fin 3 → Lp H 2 haarTorus3)
    (hG : ∀ j, HasWeakPeriodicDeriv F (G j) j)
    (B : Torus3 → ℝ) (hB : Integrable B haarTorus3)
    (hb : ∀ᵐ x ∂haarTorus3, ∀ δ : ℝ, 0 < δ →
      (∑ j, ((⟪(regNorm δ (F x))⁻¹ • F x,G j x⟫_ℂ).re)^2) ≤ B x) :
    ∃ f : PeriodicH1Real, (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => ‖F x‖) ∧
      (∑ j, ‖f.d1 j‖^2) ≤ torusVol * ∫ x, B x ∂haarTorus3 := by
  let Q x := ‖F x‖^2
  have hF : MemLp F 2 lebesgueTorus3 := (Lp.memLp F).smul_measure ENNReal.ofReal_ne_top
  have hQ : Integrable Q lebesgueTorus3 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  suffices hh : ∃ f : PeriodicH1Real, (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => Real.sqrt (Q x)) ∧
      (∑ j, ‖f.d1 j‖^2) ≤ torusVol * ∫ x, B x ∂haarTorus3 by
    simpa only [Q,Real.sqrt_sq (norm_nonneg _)] using hh
  apply sqrt_energy_of_regularization hQ (.of_forall fun x => sq_nonneg _)
  intro δ hd
  have hm : MemLp (fun x => regNorm δ (F x)) 2 lebesgueTorus3 := by
    have h := hQ.add (integrable_const (δ^2))
    apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable h.1)).mpr
    exact h.congr (.of_forall fun x => by
      simp only [Pi.add_apply,Real.norm_eq_abs,sq_abs,Q,Real.sq_sqrt (by positivity : 0 ≤ ‖F x‖^2 + δ^2)])
  let d (j : Fin 3) x := (⟪regDirection δ (F x),G j x⟫_ℂ).re
  have hdj j : MemLp (d j) 2 lebesgueTorus3 := by
    refine MemLp.smul_measure (μ:=haarTorus3) ?_ ENNReal.ofReal_ne_top
    apply (Lp.memLp (G j)).norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable
      (((regDirection_lip hd).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)).inner
        (Lp.aestronglyMeasurable (G j))))
    exact .of_forall fun x => by rw [Real.norm_eq_abs]; exact regDirection_bound hd _ _
  let u := hm.toLp _
  let v j := (hdj j).toLp _
  have hw j : HasWeakPeriodicDerivLp (p:=2) one_le_two u (v j) j := by
    intro φ hφ
    have hl := integral_congr_ae (hm.coeFn_toLp.mono fun x hx => congrArg (periodicPartialReal j φ x * ·) hx)
    have hr := integral_congr_ae ((hdj j).coeFn_toLp.mono fun x hx => congrArg (φ x * ·) hx)
    change (∫ x, periodicPartialReal j φ x * u x ∂lebesgueTorus3) = -(∫ x, φ x * v j x ∂lebesgueTorus3)
    rw [hl,hr]
    simp only [lebesgueTorus3,integral_smul_measure,smul_eq_mul,d,regNorm_by_parts hd (hG j) φ hφ,mul_neg]
  obtain ⟨f,hf,hv⟩ := exists_periodicH1Real_of_weak_derivatives u v hw
  refine ⟨f,by rw [hf]; exact hm.coeFn_toLp,?_⟩
  have hi j : Integrable (fun x => (v j x)^2) lebesgueTorus3 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v j))).mp (Lp.memLp _)
  simp_rw [hv,← integral_sq_realLp]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  have hb' : Integrable B lebesgueTorus3 := hB.smul_measure ENNReal.ofReal_ne_top
  refine (integral_mono_ae (integrable_finsetSum _ (fun j _ => hi j)) hb' ?_).trans_eq ?_
  · filter_upwards [Measure.ae_smul_measure hb (ENNReal.ofReal torusVol),
      ae_all_iff.mpr fun j => (hdj j).coeFn_toLp] with x hx hy
    simp only [v,hy]
    exact hx δ hd
  · rw [lebesgueTorus3,integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,smul_eq_mul]

end EnergyChain


section ConditionalGradient

variable {H : Type*} [NormedAddCommGroup H]

private abbrev JetIndex := Option (Option (Fin 3))
private abbrev EnergyJet (H : Type*) [NormedAddCommGroup H] :=
  PiLp 2 (fun _ : JetIndex => H)

private def jetEntries {E : Type*} (v : Fin 3 → E) (z : E) : JetIndex → E
  | none | some none => z
  | some (some i) => v i

private def energyJet (v : Fin 3 → H) (z : H) : EnergyJet H :=
  WithLp.toLp 2 (jetEntries v z)

private theorem energyJet_sq (v : Fin 3 → H) (z : H) :
    ‖energyJet v z‖^2 = (∑ i, ‖v i‖^2) + 2 * ‖z‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_option]
  change ‖z‖^2 + (‖z‖^2 + ∑ i, ‖v i‖^2) = _
  ring

variable [InnerProductSpace ℂ H]

private theorem projection_sq_le (v w : Fin 3 → H) (z y u : H)
    (hu : ‖u‖ = 1) (hv : ∀ i, (⟪u,v i⟫_ℂ).re = 0)
    {δ : ℝ} (hd : 0 < δ) :
    (⟪regDirection δ (energyJet v z),energyJet w y⟫_ℂ).re^2 +
      (∑ i, (⟪u,w i⟫_ℂ).re^2) ≤ (∑ i, ‖w i‖^2) + 2 * ‖y‖^2 := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let a i := ⟪u,w i⟫_ℝ
  let b i := w i - a i • u
  have hs i : ‖b i‖^2 + a i ^ 2 = ‖w i‖^2 := by
    dsimp only [b]
    rw [norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
    dsimp [a]; ring
  have he : (⟪energyJet v z,energyJet w y⟫_ℂ).re = (⟪energyJet v z,energyJet b y⟫_ℂ).re := by
    simp only [PiLp.inner_apply,Complex.re_sum]
    simp only [Fintype.sum_option]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    change ⟪v i,w i⟫_ℝ = ⟪v i,w i - a i • u⟫_ℝ
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm u (v i)]
    have h : ⟪u,v i⟫_ℝ = 0 := hv i
    rw [h,mul_zero,sub_zero]
  have he' : (⟪regDirection δ (energyJet v z),energyJet w y⟫_ℂ).re =
      (⟪regDirection δ (energyJet v z),energyJet b y⟫_ℂ).re := by
    simp only [regDirection,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
      Complex.re_ofReal_mul,he]
  rw [he']
  have hl := pow_le_pow_left₀ (abs_nonneg _) (regDirection_bound hd (energyJet v z) (energyJet b y)) 2
  rw [sq_abs,energyJet_sq] at hl
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => hs i
  rw [Finset.sum_add_distrib] at hsum
  change _ + (∑ i, a i ^ 2) ≤ _
  linarith only [hl,hsum]

variable [CompleteSpace H]

private theorem jet_weak (v : Fin 3 → Lp H 2 haarTorus3) (z : Lp H 2 haarTorus3)
    (w : Fin 3 → Fin 3 → Lp H 2 haarTorus3) (y : Fin 3 → Lp H 2 haarTorus3)
    (hv : ∀ i j, HasWeakPeriodicDeriv (v i) (w i j) j)
    (hz : ∀ j, HasWeakPeriodicDeriv z (y j) j) :
    ∃ (F : Lp (EnergyJet H) 2 haarTorus3) (G : Fin 3 → Lp (EnergyJet H) 2 haarTorus3),
      (∀ j, HasWeakPeriodicDeriv F (G j) j) ∧
      (∀ᵐ x ∂haarTorus3, F x = energyJet (fun i => v i x) (z x)) ∧
      ∀ᵐ x ∂haarTorus3, ∀ j, G j x = energyJet (fun i => w i j x) (y j x) := by
  let V := jetEntries v z
  let W j := jetEntries (fun i => w i j) (y j)
  let J (a : JetIndex → Lp H 2 haarTorus3) (x : Torus3) : EnergyJet H :=
    WithLp.toLp 2 (fun i => a i x)
  have hm a : MemLp (J a) 2 haarTorus3 := memLp_piLp_iff.mpr fun i => Lp.memLp (a i)
  let L a := (hm a).toLp _
  let P := PiLp.proj (𝕜:=ℂ) 2 (fun _ : JetIndex => H)
  have he a i : (P i).compLp (L a) = a i := by
    apply Lp.ext
    filter_upwards [(P i).coeFn_compLp (L a),(hm a).coeFn_toLp] with x hx hy
    rw [hx,show L a x = J a x from hy]
    rfl
  have hd i j : HasWeakPeriodicDeriv (V i) (W j i) j := by
    rcases i with _|(_|i)
    · exact hz j
    · exact hz j
    · exact hv i j
  refine ⟨L V,fun j => L (W j),?_,?_,?_⟩
  · intro j
    apply fourierCoeff3_hasWeakPeriodicDeriv.mpr
    intro k
    ext i
    change P i (fourierCoeff3 (L (W j)) k) = P i ((Complex.I * (k j:ℂ)) • fourierCoeff3 (L V) k)
    rw [map_smul,← fourierCoeff3_compLp,← fourierCoeff3_compLp,he,he,(hd i j).fourierCoeff3]
  · filter_upwards [(hm V).coeFn_toLp] with x hx
    rw [show L V x = J V x from hx]
    ext i
    rcases i with _|(_|i) <;> rfl
  · apply ae_all_iff.mpr
    intro j
    filter_upwards [(hm (W j)).coeFn_toLp] with x hx
    rw [show L (W j) x = J (W j) x from hx]
    ext i
    rcases i with _|(_|i) <;> rfl

/-- Conditional energy with the nonnegative shifted spectator energy included. -/
def conditionalEnergy (u : PeriodicH2 H) (z : Lp H 2 haarTorus3) (x : Torus3) : ℝ :=
  (∑ i, ‖u.d1 i x‖^2) + 2 * ‖z x‖^2

theorem conditionalEnergy_nonneg (u : PeriodicH2 H) (z : Lp H 2 haarTorus3) (x : Torus3) :
    0 ≤ conditionalEnergy u z x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem haar_sq_integrable (a : Lp H 2 haarTorus3) :
    Integrable (fun x => ‖a x‖^2) haarTorus3 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)

private theorem energy_gradient_pointwise (A : NonnegSelfAdjointWithSqrt H)
    (u : A.op.domain) (v : Fin 3 → H) (w : Fin 3 → Fin 3 → H) (z : H) (y : Fin 3 → H)
    (hu : ‖(u:H)‖ = 1) (hz : A.sqrtOp ⟨u.val,A.dom_le u.property⟩ = z)
    (hv : ∀ i, (⟪(u:H),v i⟫_ℂ).re = 0 ∧
      ∀ j, (⟪(u:H),w i j⟫_ℂ).re = -(⟪v j,v i⟫_ℂ).re) {δ : ℝ} (hd : 0 < δ) :
    (∑ j, (⟪regDirection δ (energyJet v z),energyJet (fun i => w i j) (y j)⟫_ℂ).re^2) ≤
      (∑ i, ∑ j, ‖w i j‖^2) + 4*(∑ j, ‖y j‖^2) + 4*‖A.op u‖^2 -
        ((∑ i, ‖v i‖^2) + 2*‖z‖^2)^2 / 4 := by
  have he j := projection_sq_le v (fun i => w i j) z (y j) (u:H) hu (fun i => (hv i).1) hd
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => he j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,fun i j => (hv i).2 j,neg_sq] at h
  have hq := conditional_radial_square_bound A u hu v
  rw [hz] at hq
  rw [Finset.sum_comm (f:=fun i j => ‖w i j‖^2)]
  linarith only [h,hq,show 0 ≤ ∑ j, ‖y j‖^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _]

set_option maxHeartbeats 850000 in
/-- The physical square identity controls the weak derivative of √Q and
one quarter of the L² mass of Q, in Lebesgue normalization. -/
theorem conditional_energy_gradient (A : NonnegSelfAdjointWithSqrt H)
    (u : PeriodicH2 H) (Au : Lp H 2 haarTorus3)
    (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1)
    (hAu : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x) :
    ∃ (z : Lp H 2 haarTorus3) (g : Fin 3 → Lp H 2 haarTorus3) (f : PeriodicH1Real),
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.sqrtOp.domain, A.sqrtOp ⟨_,d⟩ = z x) ∧
      (∀ j, HasWeakPeriodicDeriv z (g j) j) ∧
      (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => Real.sqrt (conditionalEnergy u z x)) ∧
      ‖u.negLaplacian + (2:ℂ) • Au‖^2 = (∑ i, ∑ j, ‖u.d2 i j‖^2) +
        4*(∑ j, ‖g j‖^2) + 4*‖Au‖^2 ∧
      (∑ j, ‖f.d1 j‖^2) + (∫ x, (conditionalEnergy u z x)^2 ∂lebesgueTorus3)/4 ≤
        torusVol * ‖u.negLaplacian + (2:ℂ) • Au‖^2 := by
  obtain ⟨g,hmode,_,hs⟩ := fiber_operator_square_identity_8A9_physical A u Au hAu
  obtain ⟨z,hz,hg⟩ := hasWeakPeriodicDeriv_sqrtA_apply A u Au hAu g hmode
  obtain ⟨F,G,hG,hF,hdG⟩ := jet_weak u.d1 z u.d2 g u.hasDeriv2 hg
  let Q := conditionalEnergy u z
  have hQ : ∀ᵐ x ∂haarTorus3, ‖F x‖^2 = Q x := by
    filter_upwards [hF] with x hx
    rw [hx,energyJet_sq]; rfl
  have hiQ : Integrable (fun x => Q x ^ 2) haarTorus3 := by
    have h4 := h1_memLp_four F G hG
    let : ENNReal.HolderTriple 4 4 2 := by
      apply ENNReal.HolderTriple.of_toReal
      norm_num [Real.holderTriple_iff]
    have h2 : MemLp Q 2 haarTorus3 := (h4.norm.fun_mul h4.norm (r:=2)).ae_eq (by
      filter_upwards [hQ] with x hx
      exact (sq _).symm.trans hx)
    exact (h2.integrable_mul h2).congr (.of_forall fun x => (sq _).symm)
  let S x := ∑ i, ∑ j, ‖u.d2 i j x‖^2
  let T x := ∑ j, ‖g j x‖^2
  let B x := S x + 4*T x + 4*‖Au x‖^2 - Q x^2/4
  have hiS : Integrable S haarTorus3 := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => haar_sq_integrable (u.d2 i j)
  have hiT : Integrable T haarTorus3 := integrable_finsetSum _ fun j _ => haar_sq_integrable (g j)
  have hiB : Integrable B haarTorus3 := ((hiS.fun_add (hiT.const_mul 4)).add
    ((haar_sq_integrable Au).const_mul 4)).sub (hiQ.div_const 4)
  have heS : (∫ x, S x ∂haarTorus3) = ∑ i, ∑ j, ‖u.d2 i j‖^2 := by
    unfold S
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => haar_sq_integrable (u.d2 i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => haar_sq_integrable (u.d2 i j))]
    simp only [integral_sq_norm_complexLp2]
  have heT : (∫ x, T x ∂haarTorus3) = ∑ j, ‖g j‖^2 := by
    unfold T
    rw [integral_finsetSum _ (fun j _ => haar_sq_integrable (g j))]
    simp only [integral_sq_norm_complexLp2]
  have heB : (∫ x, B x ∂haarTorus3) = ‖u.negLaplacian + (2:ℂ) • Au‖^2 -
      (∫ x, Q x ^ 2 ∂haarTorus3)/4 := by
    unfold B
    rw [integral_sub ((hiS.fun_add (hiT.const_mul 4)).fun_add ((haar_sq_integrable Au).const_mul 4))
          (hiQ.div_const 4),integral_add (hiS.fun_add (hiT.const_mul 4)) ((haar_sq_integrable Au).const_mul 4),
        integral_add hiS (hiT.const_mul 4),integral_const_mul,integral_const_mul,
        integral_div,heS,heT,integral_sq_norm_complexLp2,hs]
  obtain ⟨f,hf,hb⟩ := periodic_sqrt_energy F G hG B hiB (by
    filter_upwards [hAu,hu,u.unit_derivatives hu,hz,hF,hdG] with x hA hx hv hZ hF hdG δ hd
    obtain ⟨d,ha⟩ := hA
    obtain ⟨_,hz'⟩ := hZ
    rw [hF]
    simp only [hdG]
    have h := energy_gradient_pointwise A ⟨_,d⟩ (fun i => u.d1 i x)
      (fun i j => u.d2 i j x) (z x) (fun j => g j x) hx hz' hv hd
    rw [ha] at h
    exact h)
  refine ⟨z,g,f,hz,hg,?_,hs,?_⟩
  · filter_upwards [hf,Measure.ae_smul_measure hQ (ENNReal.ofReal torusVol)] with x hx he
    rw [hx,← show ‖F x‖^2 = conditionalEnergy u z x from he,Real.sqrt_sq (norm_nonneg _)]
  · rw [heB] at hb
    have he : (∫ x, Q x ^ 2 ∂lebesgueTorus3) = torusVol * (∫ x, Q x ^ 2 ∂haarTorus3) := by
      rw [lebesgueTorus3,integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,smul_eq_mul]
    rw [show (∫ x, conditionalEnergy u z x ^ 2 ∂lebesgueTorus3) = _ from he]
    linarith only [hb]

end ConditionalGradient


section ScalarEnergyBounds

private theorem physical_real_sq (f : PeriodicH1Real) :
    (∀ᵐ x ∂lebesgueTorus3, ‖(complexifySingleH1 f).toL2 x‖^2 = f.toL2 x ^ 2) ∧
    ∀ i, ‖(complexifySingleH1 f).d1 i‖^2 = ‖f.d1 i‖^2 := by
  have h (a : Lp ℝ 2 lebesgueTorus3) :
      ∀ᵐ x ∂lebesgueTorus3, ‖Complex.ofRealCLM.compLp a x‖^2 = a x ^ 2 := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp a] with x hx
    rw [hx]
    change ‖(a x:ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine ⟨h f.toL2,fun i => ?_⟩
  change ‖Complex.ofRealCLM.compLp (f.d1 i)‖^2 = _
  rw [← integral_sq_norm_complexLp2,← integral_sq_realLp]
  exact integral_congr_ae (h _)

private theorem sqrt_floor_test (V U Q : Torus3 → ℝ) (C : ℝ) (f : PeriodicH1Real)
    (hV : MemLp V 2 lebesgueTorus3) (hU : MemLp U 2 lebesgueTorus3)
    (hfloor : ∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
      ∫ x, V x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3)
    (hQ : ∀ᵐ x ∂lebesgueTorus3, f.toL2 x^2 = Q x)
    (hrad : ∀ᵐ x ∂lebesgueTorus3, V x ≤ U x - Q x/2) :
    (∫ x, Q x^2 ∂lebesgueTorus3) ≤ (∑ i, ‖f.d1 i‖^2) +
      2 * (∫ x, (U x + C) * Q x ∂lebesgueTorus3) := by
  obtain ⟨he,hd⟩ := physical_real_sq f
  have he' : ∀ᵐ x ∂lebesgueTorus3, ‖(complexifySingleH1 f).toL2 x‖^2 = Q x := by
    filter_upwards [he,hQ] with x hx hy
    exact hx.trans hy
  have h := conditional_energy_floor_test hV hU hfloor (complexifySingleH1 f) (by
    filter_upwards [hrad,he'] with x hx hy
    rwa [hy])
  simp_rw [hd] at h
  rw [integral_congr_ae (he'.mono fun x hx => congrArg (·^2) hx),
    integral_congr_ae (he'.mono fun x hx => congrArg ((U x+C)*·) hx)] at h
  exact h

private theorem realH1_sq_bound {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 6)
    (f : PeriodicH1Real) :
    MemLp f.toL2 r lebesgueTorus3 ∧
    lpNorm f.toL2 r lebesgueTorus3 ^ 2 ≤ ‖singleRealLp hr‖^2 * ‖f‖^2 := by
  have h := singleRealLp_ae hr f
  refine ⟨(Lp.memLp _).ae_eq h,?_⟩
  have he : lpNorm f.toL2 r lebesgueTorus3 = ‖singleRealLp hr f‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae h]
    rfl
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((singleRealLp hr).le_opNorm _) 2

private theorem density_weight_holder {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3)
    (U : Torus3 → ℝ) (hU : MemLp U (ENNReal.ofReal p) lebesgueTorus3)
    (f : PeriodicH1Real) {Q : Torus3 → ℝ} (hQ : ∀ᵐ x ∂lebesgueTorus3, f.toL2 x^2 = Q x) :
    (∫ x, U x * Q x ∂lebesgueTorus3) ≤
      lpNorm U (ENNReal.ofReal p) lebesgueTorus3 *
        lpNorm f.toL2 (ENNReal.ofReal (2*p/(p-1))) lebesgueTorus3 ^ 2 := by
  let q := p/(p-1)
  have hp : 1 < p := by linarith
  have hq : 1 < q := (one_lt_div (by linarith)).mpr (by linarith)
  have hq3 : q < 3 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq6 : ENNReal.ofReal (2*q) ≤ 6 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (show 2*q ≤ 6 by linarith)
  let : Fact (1 ≤ ENNReal.ofReal (2*q)) := ⟨by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ 2*q by linarith)⟩
  have hf := (realH1_sq_bound hq6 f).1
  let g x := ‖f.toL2 x‖^2
  have hg : MemLp g (ENNReal.ofReal q) lebesgueTorus3 := by
    have h := hf.norm_rpow_div 2
    have he : ENNReal.ofReal (2*q)/2 = ENNReal.ofReal q := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_ofReal (by linarith)]
      ring
    simpa only [g,he,ENNReal.toReal_ofNat,Real.rpow_two] using h
  have he : ∀ᵐ x ∂lebesgueTorus3, g x = Q x := by
    filter_upwards [hQ] with x hx
    simpa only [g,Real.norm_eq_abs,sq_abs] using hx
  rw [← integral_congr_ae (he.mono fun x hx => congrArg (U x * ·) hx),
    show 2*p/(p-1) = 2*q by dsimp [q]; ring]
  have hh := integral_mul_norm_le_Lp_mul_Lq hpq hU hg
  have hi' := (le_abs_self _).trans (abs_integral_le_integral_abs (μ:=lebesgueTorus3) (f:=fun x => U x * g x))
  simp only [abs_mul] at hi'
  have hi'' : (∫ x, U x*g x ∂lebesgueTorus3) ≤ ∫ x, ‖U x‖ * ‖g x‖ ∂lebesgueTorus3 := by
    simpa only [Real.norm_eq_abs] using hi'
  refine hi''.trans (hh.trans_eq ?_)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hU.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  have hgg x : ‖g x‖ ^ q = ‖f.toL2 x‖ ^ (2*q) := by
    dsimp only [g]
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.rpow_mul (norm_nonneg _),Real.rpow_two]
  simp_rw [hgg,one_div]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => by positivity)]
  congr 2
  push_cast
  field_simp

private theorem scaled_energy_absorption {p K : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PeriodicH1Real) (L Y : ℝ), 0 ≤ L →
      ‖f.toL2‖^2 ≤ K*(1+L) →
      (let G := ∑ i, ‖f.d1 i‖^2
       let B := K * lpNorm f.toL2 (ENNReal.ofReal (2*p/(p-1))) lebesgueTorus3 ^ 2
       G ≤ 3/4 * Y + B + K*(1+L)^2 ∧ Y ≤ G+B+K*(1+L)^2) →
      ‖f‖^2 ≤ C * (1+L)^2 := by
  obtain ⟨C,hC,h⟩ := conditional_energy_sobolev_absorption hp2 hp3 hK
  refine ⟨C,hC,?_⟩
  intro f L Y hL hmass hE
  let a := (1+L)⁻¹
  let r := ENNReal.ofReal (2*p/(p-1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hmul : a^2 * (1+L)^2 = 1 := by
    rw [← mul_pow,show a*(1+L) = 1 from inv_mul_cancel₀ (by positivity),one_pow]
  have hm : ‖(a • f).toL2‖^2 ≤ K := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
    refine (mul_le_mul_of_nonneg_left (hmass.trans (mul_le_mul_of_nonneg_left (show 1+L ≤ (1+L)^2 by
      nlinarith [sq_nonneg L]) hK)) (sq_nonneg _)).trans_eq ?_
    rw [mul_left_comm,hmul,mul_one]
  have he : lpNorm (a • f).toL2 r lebesgueTorus3 = a * lpNorm f.toL2 r lebesgueTorus3 := by
    rw [map_smul,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul a f.toL2),toReal_eLpNorm,
      lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg ha.le]
  have hd : (∑ i, ‖(a • f).d1 i‖^2) = a^2 * ∑ i, ‖f.d1 i‖^2 := by
    simp only [map_smul,norm_smul,Real.norm_of_nonneg ha.le,mul_pow,Finset.mul_sum]
  have hh := h (a • f) 0 (a^2*Y) le_rfl hm (by
    dsimp only
    rw [hd,show lpNorm (a • f).toL2 (ENNReal.ofReal (2*p/(p-1))) lebesgueTorus3 = _ from he,mul_pow]
    dsimp only [r] at *
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hE.1 (sq_nonneg a),congrArg (K*·) hmul]
    · linarith only [mul_le_mul_of_nonneg_left hE.2 (sq_nonneg a),congrArg (K*·) hmul])
  rw [norm_smul,Real.norm_of_nonneg ha.le,mul_pow,add_zero,one_pow,mul_one] at hh
  apply (mul_le_mul_iff_right₀ (pow_pos ha 2)).mp
  rw [mul_left_comm _ C,hmul,mul_one]
  exact hh

/-- Uniform (8A.12) from the radial upper bound and the integrated
tangential error in (8A.10). The constant is independent of the cutoff L. -/
theorem theorem_8A_Q_H1_bound {p K : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hK : 0 ≤ K) :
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
      ‖f‖^2 ≤ C*(1+L)^2 ∧ lpNorm Q 3 lebesgueTorus3 ≤ C*(1+L)^2 ∧ E ≤ C*(1+L)^2 := by
  obtain ⟨D,hD,hd⟩ := scaled_energy_absorption hp2 hp3 hK
  let r := ENNReal.ofReal (2*p/(p-1))
  have hr₂ : (2:ℝ) ≤ 2*p/(p-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hr₆ : r ≤ 6 := by
    have h : 2*p/(p-1) ≤ 6 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h
  let : Fact (1 ≤ r) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (show 1 ≤ 2*p/(p-1) by linarith)⟩
  let J := ‖singleRealLp hr₆‖^2
  let S := ‖singleRealLp (r:=6) le_rfl‖^2
  have hJ : 0 ≤ J := sq_nonneg _
  have hS : 0 ≤ S := sq_nonneg _
  let C := D + S*D + 2*K*J*D + 2*K
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro V U b Q f c L E hL hV hU hUc hUcK hb hbK hfloor hrad hQ hmass hlo hhi
  have hmass' : ‖f.toL2‖^2 ≤ K*(1+L) := by
    rw [← integral_sq_realLp,integral_congr_ae hQ]
    exact hmass
  let X := lpNorm f.toL2 r lebesgueTorus3 ^ 2
  let Y := ∫ x, Q x^2 ∂lebesgueTorus3
  let G := ∑ j, ‖f.d1 j‖^2
  let P := (1+L)^2
  have hP : 0 ≤ P := sq_nonneg _
  have hX : 0 ≤ X := sq_nonneg _
  have h₁ : (∫ x, b x * Q x ∂lebesgueTorus3) ≤ K*X :=
    (density_weight_holder hp2 hp3 b hb f hQ).trans (mul_le_mul_of_nonneg_right hbK hX)
  have h₂ : 2*(∫ x, (U x+c) * Q x ∂lebesgueTorus3) ≤ K*X := by
    refine (mul_le_mul_of_nonneg_left (density_weight_holder hp2 hp3 _ hUc f hQ)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hUcK hX
  have hY : Y ≤ G + K*X + K*P := by
    let : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    have h4 := (realH1_sq_bound (r:=4) (by norm_num) f).1
    let : ENNReal.HolderTriple 4 4 2 := by
      apply ENNReal.HolderTriple.of_toReal
      norm_num [Real.holderTriple_iff]
    have hiQ : MemLp Q 2 lebesgueTorus3 := (h4.fun_mul h4 (r:=2)).ae_eq (by
      filter_upwards [hQ] with x hx
      exact (sq _).symm.trans hx)
    have h' := sqrt_floor_test V (fun x => U x + (1+L)/2) Q c f hV
      (hU.add (memLp_const _)) hfloor hQ hrad
    have he : (∫ x, (U x+(1+L)/2+c)*Q x ∂lebesgueTorus3) =
        (∫ x, (U x+c)*Q x ∂lebesgueTorus3) + (1+L)/2 * (∫ x, Q x ∂lebesgueTorus3) := by
      have hi : Integrable (fun x => (U x+c)*Q x) lebesgueTorus3 :=
        (hU.add (memLp_const _)).integrable_mul hiQ
      simp_rw [show ∀ x, (U x+(1+L)/2+c)*Q x = (U x+c)*Q x + (1+L)/2*Q x from fun x => by ring]
      rw [integral_add hi ((hiQ.integrable one_le_two).const_mul _),integral_const_mul]
    rw [he] at h'
    change Y ≤ G + _ at h'
    dsimp only [P]
    linarith only [h',h₂,mul_le_mul_of_nonneg_left hmass (show 0 ≤ 1+L by positivity)]
  have hE : E ≤ Y + K*X + K*P := hhi.trans (add_le_add_left (add_le_add_right h₁ _) _)
  have hG : G ≤ 3/4*Y + K*X + K*P := by
    change G + Y/4 ≤ E at hlo
    linarith only [hlo,hE]
  have hf : ‖f‖^2 ≤ D*P := hd f L Y hL hmass'
    ⟨hG,hY⟩
  have hG' : G ≤ ‖f‖^2 := by
    change _ ≤ ‖f.val‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hX' : X ≤ J*(D*P) := (realH1_sq_bound hr₆ f).2.trans (mul_le_mul_of_nonneg_left hf hJ)
  have hQ' : lpNorm Q 3 lebesgueTorus3 ≤ S*(D*P) := by
    have hsq : Q =ᵐ[lebesgueTorus3] fun x => ‖f.toL2 x‖^(2:ℝ) := by
      filter_upwards [hQ] with x hx
      rw [Real.rpow_two,Real.norm_eq_abs,sq_abs,hx]
    have he := eLpNorm_norm_rpow (p:=3) f.toL2 (Lp.aestronglyMeasurable _) (by norm_num : (0:ℝ)<2)
    have hm : (3:ℝ≥0∞) * ENNReal.ofReal 2 = 6 := by norm_num
    rw [hm,ENNReal.rpow_two] at he
    rw [← toReal_eLpNorm,eLpNorm_congr_ae hsq,he,ENNReal.toReal_pow]
    exact (realH1_sq_bound (r:=6) le_rfl f).2.trans (mul_le_mul_of_nonneg_left hf hS)
  have hp0 := mul_nonneg hK hP
  have hp1 := mul_nonneg hS (mul_nonneg hD.le hP)
  have hp2' := mul_nonneg hK (mul_nonneg hJ (mul_nonneg hD.le hP))
  change _ ≤ C*P ∧ _ ≤ C*P ∧ E ≤ C*P
  dsimp only [C]
  refine ⟨by linarith only [hf,hp0,hp1,hp2'],by linarith only [hQ',hp0,hp2',mul_nonneg hD.le hP],?_⟩
  linarith only [hE,hY,hG',hf,hp1,mul_le_mul_of_nonneg_left hX' hK]


end ScalarEnergyBounds


section FiberBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pairing the full operator with the conditional state gives Q. -/
theorem conditionalEnergy_eq_inner (A : NonnegSelfAdjointWithSqrt H)
    (u : PeriodicH2 H) (Au z : Lp H 2 haarTorus3)
    (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1)
    (hAu : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x)
    (hz : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.sqrtOp.domain, A.sqrtOp ⟨_,d⟩ = z x) :
    ∀ᵐ x ∂haarTorus3,
      (⟪u.toL2 x,(u.negLaplacian + (2:ℂ) • Au : Lp H 2 haarTorus3) x⟫_ℂ).re = conditionalEnergy u z x := by
  filter_upwards [u.unit_derivatives hu,hAu,hz,Lp.coeFn_add u.negLaplacian ((2:ℂ) • Au),
    Lp.coeFn_smul (2:ℂ) Au,Lp.coeFn_neg (∑ i, u.d2 i i),Lp.coeFn_finsetSum Finset.univ
      (fun i => u.d2 i i)] with x hd hA hZ ha hs hn he
  obtain ⟨d,ha'⟩ := hA
  obtain ⟨_,hz'⟩ := hZ
  have hE : (⟪u.toL2 x,Au x⟫_ℂ).re = ‖z x‖^2 := by
    rw [← ha',← A.sqrt_norm_sq_eq ⟨_,d⟩,hz']
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,PeriodicH2.negLaplacian,hn,Pi.neg_apply,he,
    Finset.sum_apply,inner_add_right,inner_neg_right,inner_sum,inner_smul_right]
  have hdiag i : (⟪u.toL2 x,u.d2 i i x⟫_ℂ).re = -‖u.d1 i x‖^2 := by
    rw [(hd i).2 i]
    exact congrArg Neg.neg (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  simp [hdiag,Complex.mul_re,hE,conditionalEnergy]

omit [CompleteSpace H] in
private theorem conditional_projection (u b d w : H) (hu : ‖u‖ = 1) (Q v g : ℝ)
    (hb : (⟪u,b⟫_ℂ).re = 0) (t : H)
    (ht : t = ((2*(g-v):ℝ):ℂ) • u + b + (2:ℂ) • d - (2:ℂ) • w)
    (hq : (⟪u,t⟫_ℂ).re = Q) :
    v = g + (⟪u,d⟫_ℂ).re - (⟪u,w⟫_ℂ).re - Q/2 ∧
    t = (Q:ℂ) • u + b + (2:ℂ) • (d - ((⟪u,d⟫_ℂ).re:ℂ) • u) -
      (2:ℂ) • (w - ((⟪u,w⟫_ℂ).re:ℂ) • u) ∧
    ‖t‖^2 ≤ Q^2 + 3*‖b‖^2 + 12*‖d‖^2 + 12*‖w‖^2 := by
  let r := b + (2:ℂ) • d - (2:ℂ) • w
  let a := 2*(g-v)
  have ht' : t = (a:ℂ) • u + r := by rw [ht]; dsimp [a,r]; abel
  have hx : (⟪u,u⟫_ℂ).re = 1 := by
    change RCLike.re (⟪u,u⟫_ℂ) = 1
    rw [← InnerProductSpace.norm_sq_eq_re_inner,hu,one_pow]
  have hq' : a + (⟪u,r⟫_ℂ).re = Q := by
    rw [ht',inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,hx,mul_one] at hq
    exact hq
  have hr : (⟪u,r⟫_ℂ).re = 2*(⟪u,d⟫_ℂ).re - 2*(⟪u,w⟫_ℂ).re := by
    simp [r,inner_sub_right,inner_add_right,inner_smul_right,Complex.mul_re,hb]
  have hv : v = g + (⟪u,d⟫_ℂ).re - (⟪u,w⟫_ℂ).re - Q/2 := by
    dsimp only [a] at hq'
    linarith only [hq',hr]
  refine ⟨hv,?_,?_⟩
  · rw [ht,hv]
    push_cast
    module
  · have hnorm : ‖r‖ ≤ ‖b‖ + 2*‖d‖ + 2*‖w‖ := by
      calc
        _ ≤ ‖b + (2:ℂ) • d‖ + ‖(2:ℂ) • w‖ := norm_sub_le ..
        _ ≤ ‖b‖ + ‖(2:ℂ) • d‖ + ‖(2:ℂ) • w‖ := by gcongr; exact norm_add_le ..
        _ = _ := by simp [norm_smul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [ht',norm_add_sq (𝕜:=ℂ),inner_smul_left,Complex.conj_ofReal,norm_smul,hu,
      mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,← hq']
    change a^2 + 2*((a:ℂ)*⟪u,r⟫_ℂ).re + ‖r‖^2 ≤ _
    rw [Complex.re_ofReal_mul]
    nlinarith only [hsq,sq_nonneg (⟪u,r⟫_ℂ).re,sq_nonneg (‖b‖-2*‖d‖),
      sq_nonneg (‖b‖-2*‖w‖),sq_nonneg (2*‖d‖-2*‖w‖)]

/-- The distinguished-coordinate Fourier H² bound, including the radial
and tangential equations (8A.7). The scalar g is the density contribution
Δr/(2r) in the expanded equation. -/
theorem theorem_8A_u_H2_bound (A : NonnegSelfAdjointWithSqrt H)
    (u : PeriodicH2 H) (Au z : Lp H 2 haarTorus3)
    (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1)
    (hAu : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x)
    (hz : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.sqrtOp.domain, A.sqrtOp ⟨_,d⟩ = z x)
    (v g : Torus3 → ℝ) (b D W : Torus3 → H)
    (hb : ∀ᵐ x ∂haarTorus3, (⟪u.toL2 x,b x⟫_ℂ).re = 0)
    (he : ∀ᵐ x ∂haarTorus3, (u.negLaplacian + (2:ℂ) • Au : Lp H 2 haarTorus3) x =
      ((2*(g x-v x):ℝ):ℂ) • u.toL2 x + b x + (2:ℂ) • D x - (2:ℂ) • W x) :
    let Q := conditionalEnergy u z
    let Dbar x := (⟪u.toL2 x,D x⟫_ℂ).re
    let Wbar x := (⟪u.toL2 x,W x⟫_ℂ).re
    let T := u.negLaplacian + (2:ℂ) • Au
    (∀ᵐ x ∂lebesgueTorus3, v x = g x + Dbar x - Wbar x - Q x / 2 ∧
      T x = (Q x:ℂ) • u.toL2 x + b x + (2:ℂ) • (D x - (Dbar x:ℂ) • u.toL2 x) -
        (2:ℂ) • (W x - (Wbar x:ℂ) • u.toL2 x) ∧
      ‖T x‖^2 ≤ Q x^2 + 3*‖b x‖^2 + 12*‖D x‖^2 + 12*‖W x‖^2) ∧
    (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) ≤ 2*(1+‖T‖^2) := by
  intro Q Dbar Wbar T
  constructor
  · apply Measure.ae_smul_measure
    filter_upwards [hu,hb,he,conditionalEnergy_eq_inner A u Au z hu hAu hz] with x hx hb he hq
    exact conditional_projection _ _ _ _ hx _ _ _ hb _ he hq
  · obtain ⟨y,_,_,hs⟩ := fiber_operator_square_identity_8A9_physical A u Au hAu
    have hmass : ‖u.toL2‖^2 = 1 := by
      rw [← integral_sq_norm_complexLp2,integral_congr_ae (hu.mono fun x hx => congrArg (·^2) hx)]
      simp
    have hessian : (∑ i, ∑ j, ‖u.d2 i j‖^2) ≤ ‖T‖^2 := by
      change _ ≤ ‖u.negLaplacian + (2:ℂ) • Au‖^2
      rw [hs]
      exact (le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans (le_add_of_nonneg_right (by positivity))
    have hsum := ((summable_norm_fourierCoeff3_sq u.toL2).add u.summable_freqSq_sq).mul_left 2
    have hl (k : Fin 3 → ℤ) : (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2 ≤
        2*(‖fourierCoeff3 u.toL2 k‖^2 + freqSq k^2 * ‖fourierCoeff3 u.toL2 k‖^2) := by
      have hw : (1+freqSq k)^2 ≤ 2*(1+freqSq k^2) := by nlinarith [sq_nonneg (freqSq k-1)]
      exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_eq (by ring)
    refine ((hsum.of_nonneg_of_le (fun _ => by positivity) hl).tsum_le_tsum hl hsum).trans ?_
    rw [tsum_mul_left,(summable_norm_fourierCoeff3_sq u.toL2).tsum_add u.summable_freqSq_sq,
      tsum_norm_fourierCoeff3_sq,hmass,← u.hessian_parseval]
    gcongr

/-- A uniform H¹ bound for the local diagonal-energy expectation. Only the
L² mass of Q's square root and the pointwise bound for Du enter. -/
theorem theorem_8A_Dbar_H1_bound (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (u : PeriodicH2 H) (Du z : Lp H 2 haarTorus3) (B K : ℝ)
    (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1)
    (hDu : ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ D.domain, D ⟨_,d⟩ = Du x)
    (hb : ∀ᵐ x ∂haarTorus3, ‖Du x‖ ≤ B)
    (hK : (∫ x, conditionalEnergy u z x ∂lebesgueTorus3) ≤ K) :
    ∃ f : PeriodicH1Real,
      (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => (⟪u.toL2 x,Du x⟫_ℂ).re) ∧
      (∀ i, ⇑(f.d1 i) =ᵐ[lebesgueTorus3] fun x => 2*(⟪u.d1 i x,Du x⟫_ℂ).re) ∧
      ‖f‖^2 ≤ B^2 * (torusVol + 4*K) := by
  obtain ⟨f,hf,hd,hn⟩ := operator_expectation_H1 D hD u Du hDu B hb
  refine ⟨f,hf,hd,hn.trans ?_⟩
  have hmass : ‖u.toL2‖^2 = 1 := by
    rw [← integral_sq_norm_complexLp2,integral_congr_ae (hu.mono fun x hx => congrArg (·^2) hx)]
    simp
  have hi := integrable_finsetSum Finset.univ (fun i _ => haar_sq_integrable (u.d1 i))
  have he : (∫ x, conditionalEnergy u z x ∂lebesgueTorus3) =
      torusVol * ((∑ i, ‖u.d1 i‖^2) + 2*‖z‖^2) := by
    unfold conditionalEnergy
    rw [lebesgueTorus3,integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,smul_eq_mul,
      integral_add hi ((haar_sq_integrable z).const_mul 2),integral_const_mul,
      integral_finsetSum _ (fun i _ => haar_sq_integrable (u.d1 i))]
    simp only [integral_sq_norm_complexLp2]
  rw [he] at hK
  rw [hmass]
  have h : torusVol * (1 + 4 * ∑ i, ‖u.d1 i‖^2) ≤ torusVol + 4*K := by
    linarith only [hK,mul_nonneg torusVol_pos.le (sq_nonneg ‖z‖)]
  exact (show _ = B^2 * (torusVol * (1 + 4 * ∑ i, ‖u.d1 i‖^2)) by ring).trans_le
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))

end FiberBounds


/-- Closed graph and Dirichlet estimate for a unit conditional state. -/
def HasConditionalEnergyEstimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : NonnegSelfAdjointWithSqrt H)
    (u : PeriodicH2 H) : Prop :=
    ∃ (Au z : Lp H 2 haarTorus3) (g : Fin 3 → Lp H 2 haarTorus3) (f : PeriodicH1Real),
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x) ∧
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.sqrtOp.domain, A.sqrtOp ⟨_,d⟩ = z x) ∧
      (∀ j, HasWeakPeriodicDeriv z (g j) j) ∧
      (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => Real.sqrt (conditionalEnergy u z x)) ∧
      ‖u.negLaplacian + (2:ℂ) • Au‖^2 = (∑ i, ∑ j, ‖u.d2 i j‖^2) +
        4*(∑ j, ‖g j‖^2) + 4*‖Au‖^2 ∧
      (∑ j, ‖f.d1 j‖^2) + (∫ x, (conditionalEnergy u z x)^2 ∂lebesgueTorus3)/4 ≤
        torusVol * ‖u.negLaplacian + (2:ℂ) • Au‖^2

theorem hasConditionalEnergyEstimate_of_graph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : NonnegSelfAdjointWithSqrt H)
    (u : PeriodicH2 H) (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1)
    (h : ∃ Au : Lp H 2 haarTorus3,
      ∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x) :
    HasConditionalEnergyEstimate A u := by
  obtain ⟨Au,hAu⟩ := h
  obtain ⟨z,g,f,hz,hg⟩ := conditional_energy_gradient A u Au hu hAu
  exact ⟨Au,z,g,f,hAu,hz,hg⟩

set_option maxSynthPendingDepth 1 in
set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- The physical conditional state, the shifted operator graph, and the
gradient estimate in the same fiber with all active occupations and spins. -/
theorem exists_conditional_energy_8A {n q : ℕ} {ι : Type} [Countable ι] [DecidableEq ι]
    (t : ι → ℝ) (ht : ∀ a, 0 ≤ t a) (ψ : ι → H2AsTorus (n+1) q)
    (hs : Summable (fun a => t a * ‖ψ a‖^2)) {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3}
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (hm : (fun x => ∑' a, t a * periodicDensity (H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)) x)
      =ᵐ[lebesgueTorus3] ρ.toLp)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) {C : ℝ}
    (h : ∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
      ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) :
    let I := {a // 0 < t a}
    let hf := shifted_spectator_floor n q hp2.le hp3 v w lam hlam h
    let A := fiberOp_of_nonneg (shiftedPairSpectralDecomp n q hp2.le hp3 v w lam hlam) ((n:ℝ)*C) hf (I × Fin q)
    ∃ (u : PeriodicH2 (ActiveFiberH I n q)),
      (∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1 ∧ ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
        (u.toL2 x (a,σ)).val Z τ =
          ((Real.sqrt (((n+1:ℕ):ℝ)*t a.val) / Real.sqrt (ρ.contRep hp2 x) : ℝ):ℂ) *
            H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a.val) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ)) ∧
      HasConditionalEnergyEstimate A u := by
  intro I hf A
  obtain ⟨u,Y,hu,hy⟩ := exists_conditional_spectator_lift (n:=n) (q:=q) (ι:=ι) (hp2:=hp2) (hp3:=hp3) t ht ψ hs ρ hρ hm
  refine ⟨u,hu,hasConditionalEnergyEstimate_of_graph A u (hu.mono fun _ hx => hx.1) ?_⟩
  apply conditional_fiber_operator_graph (I:=I) (n:=n) (q:=q) hp2.le hp3 v w lam hlam h u Y
  exact hy

/-- A common potential bound for every radial equation whose individual
terms satisfy the cutoff estimates. The constant does not depend on v. -/
theorem potential_bound_of_radial_8A {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤)
    {K : ℝ} (hK : 0 < K) :
    ∃ R : ℝ, 0 < R ∧ ∀ (v : Lp0Torus3 p hp ht) (g D W Q : Torus3 → ℝ) (L : ℝ),
      0 ≤ L → L ≤ K*(1+Real.log (2+‖v‖)) →
      (∀ᵐ x ∂lebesgueTorus3, v.val x = g x + D x - W x - Q x / 2) →
      MemLp g p lebesgueTorus3 → MemLp D p lebesgueTorus3 → MemLp W p lebesgueTorus3 →
      lpNorm g p lebesgueTorus3 ≤ K → lpNorm D p lebesgueTorus3 ≤ K*(1+L) →
      lpNorm W p lebesgueTorus3 ≤ K*(1+L)^4 → lpNorm Q p lebesgueTorus3 ≤ K*(1+L)^2 →
      ‖v‖ ≤ R := by
  obtain ⟨R,hR,hr⟩ := exists_bound_of_le_mul_log_pow (4*K*(1+K)^4) (by positivity)
  refine ⟨R,hR,?_⟩
  intro v g D W Q L hL hL' hv hg hD hW hg' hD' hW' hQ'
  let : Fact (1 ≤ p) := ⟨hp⟩
  have he : ‖v‖ = lpNorm (g+D-W-(fun x => Q x/2)) p lebesgueTorus3 := by
    change ‖v.val‖ = _
    rw [Lp.norm_def,eLpNorm_congr_ae (show ⇑v.val =ᵐ[lebesgueTorus3] g+D-W-(fun x => Q x/2) from hv)]
    rfl
  have hq : lpNorm (fun x => Q x/2) p lebesgueTorus3 = lpNorm Q p lebesgueTorus3 / 2 := by
    simpa using lpNorm_fun_div_natCast (𝕜:=ℝ) (n:=2) (by norm_num) Q p lebesgueTorus3
  apply hr _ (norm_nonneg _)
  let t := 1+Real.log (2+‖v‖)
  have ht' : 1 ≤ t := le_add_of_nonneg_right (Real.log_nonneg (by linarith [norm_nonneg v]))
  have h₁ : 1 ≤ 1+L := le_add_of_nonneg_right hL
  have hl : 1+L ≤ (1+K)*t := by
    change L ≤ K*t at hL'
    linarith only [ht',hL']
  have hl' : 1+L ≤ (1+L)^4 := le_self_pow₀ h₁ (by norm_num)
  have hl₂ : (1+L)^2 ≤ (1+L)^4 := pow_le_pow_right₀ h₁ (by norm_num)
  calc
    ‖v‖ ≤ 4*K*(1+L)^4 := by
      rw [he]
      have hs := lpNorm_sub_le (g:=fun x => Q x/2) ((hg.add hD).sub hW) hp
      rw [hq] at hs
      linarith only [hs,lpNorm_sub_le (g:=W) (hg.add hD) hp,lpNorm_add_le (g:=D) hg hp,
        hg',hD',hW',hQ',mul_le_mul_of_nonneg_left hl' hK.le,
        mul_le_mul_of_nonneg_left hl₂ hK.le,mul_le_mul_of_nonneg_left (h₁.trans hl') hK.le,
        mul_nonneg hK.le (pow_nonneg (by linarith : 0 ≤ 1+L) 4)]
    _ ≤ 4*K*((1+K)*t)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hl 4) (by positivity)
    _ = _ := by rw [mul_pow,← mul_assoc]


/-- Sum the Minkowski estimates over a countable Parseval family of
spectator components. For the active fiber this includes every spin and
occupation, with no dimension factor. -/
theorem conditional_pair_sum_8A13 {I X Y H : Type*} [Countable I]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : PeriodicH2 X) (P : I → X →L[ℂ] Lp H 2 ν)
    (hP : ∀ a, HasSum (fun i => ‖P i a‖^2) (‖a‖^2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (j : Y → Torus3) (hj : Measurable j) (w : Torus3 → ℝ) (hw : Measurable w)
    (hw' : MemLp w p lebesgueTorus3)
    (F : I → Torus3 → Y → H)
    (hF : ∀ i, AEStronglyMeasurable (Function.uncurry (F i)) (lebesgueTorus3.prod ν))
    (hrep : ∀ i, ∀ᵐ x ∂haarTorus3, ∀ᵐ y ∂ν, F i x y = P i (u.toL2 x) y) :
    let W x := ∑' i, ∫ y, w (x-j y) * ‖F i x y‖^2 ∂ν
    MemLp W p lebesgueTorus3 ∧
      lpNorm W p lebesgueTorus3 ≤ sliceEmbeddingConstant^2 *
        (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) * lpNorm w p lebesgueTorus3 := by
  intro W
  let : Fact (1 ≤ p) := ⟨hp⟩
  let v i := u.mapCLM (P i)
  let E (f : PeriodicH2 (Lp H 2 ν)) :=
    ∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 f.toL2 k‖^2
  let G (a : (Fin 3 → ℤ) × I) := (1+freqSq a.1)^2 * ‖P a.2 (fourierCoeff3 u.toL2 a.1)‖^2
  have hs k : HasSum (fun i => G (k,i)) ((1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) :=
    (hP _).mul_left _
  have hweighted := (PeriodicH2.fourierEquiv u).property
  simp only [PeriodicH2.fourierEquiv,Equiv.coe_fn_mk,parsevalEquivTorus3_apply] at hweighted
  have hG : Summable G := (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
    ⟨fun k => (hs k).summable, hweighted.congr fun k => (hs k).tsum_eq.symm⟩
  have htotal : HasSum (fun i => E (v i))
      (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) := by
    have h := hG.prod_symm
    have he : ∑' a, G a = ∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2 :=
      hG.tsum_prod.trans (tsum_congr fun k => (hs k).tsum_eq)
    rw [← he,← (Equiv.prodComm I (Fin 3 → ℤ)).tsum_eq G]
    change HasSum _ (∑' a : I × (Fin 3 → ℤ), G a.swap)
    rw [h.tsum_prod]
    apply h.prod.hasSum.congr_fun
    intro i
    apply tsum_congr
    intro k
    dsimp only [v,PeriodicH2.mapCLM,G]
    rw [fourierCoeff3_compLp]
    rfl
  let A i := sliceEmbeddingConstant^2 * E (v i) * lpNorm w p lebesgueTorus3
  let g (i : I) (x : Torus3) := ∫ y, w (x-j y) * ‖F i x y‖^2 ∂ν
  have hb i : eLpNorm (g i) p lebesgueTorus3 ≤ ENNReal.ofReal (A i) := by
    have hh := conditional_pair_expectation_8A13 (v i) hp ht j hj w hw (F i) (hF i) (by
      filter_upwards [hrep i,(P i).coeFn_compLp u.toL2] with x hx hy
      change ∀ᵐ y ∂ν, F i x y = (P i).compLp u.toL2 x y
      rwa [hy])
    rw [← ofReal_lpNorm hw',← ENNReal.ofReal_mul (by positivity)] at hh
    exact hh
  have hm i : MemLp (g i) p lebesgueTorus3 := (hb i).trans_lt ENNReal.ofReal_lt_top
  let f i := (hm i).toLp _
  have hA := (htotal.mul_left (sliceEmbeddingConstant^2)).mul_right (lpNorm w p lebesgueTorus3)
  have hle i : ‖f i‖ ≤ A i := by
    have hnn : 0 ≤ A i := mul_nonneg
      (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) lpNorm_nonneg
    rw [Lp.norm_def,eLpNorm_congr_ae (hm i).coeFn_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb i)).trans_eq (ENNReal.toReal_ofReal hnn)
  have hnorm := hA.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have he : ⇑(∑' i, f i) =ᵐ[lebesgueTorus3] W := by
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hnorm),
      ae_all_iff.mpr fun i => (hm i).coeFn_toLp] with x hx hy
    exact hx.tsum_eq.symm.trans (tsum_congr fun i => hy i)
  refine ⟨(Lp.memLp _).ae_eq he,?_⟩
  rw [← toReal_eLpNorm,← eLpNorm_congr_ae he,← Lp.norm_def]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hasSum_le hle hnorm.hasSum hA)

/-- Equation (8A.13) for the full shifted interaction, including all n
spectators. The sum vanishes for the vacuum spectator sector. -/
theorem active_pair_expectation_8A13 {I : Type} [Countable I] {n q : ℕ}
    (u : PeriodicH2 (ActiveFiberH I n q))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (F : I × Fin q → Torus3 → Torus3N n → SpinSpace n q)
    (hF : ∀ a, AEStronglyMeasurable (Function.uncurry (F a)) (lebesgueTorus3.prod (lebesgueTorus3N n)))
    (hrep : ∀ a, ∀ᵐ x ∂haarTorus3, ∀ᵐ Y ∂lebesgueTorus3N n, F a x Y = (u.toL2 x a).val Y) :
    let W x := lam * ∑ j : Fin n, ∑' a, ∫ Y, w.shifted (x-Y j) * ‖F a x Y‖^2 ∂lebesgueTorus3N n
    MemLp W p lebesgueTorus3 ∧ lpNorm W p lebesgueTorus3 ≤
      lam * (n * (sliceEmbeddingConstant^2 *
        (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) * lpNorm w.shifted p lebesgueTorus3)) := by
  intro W
  let P (a : I × Fin q) := (L2AsTorus.toL2 (N:=n) (q:=q)).comp
    (lp.evalCLM ℂ (fun _ : I × Fin q => L2AsTorus n q) 2 a)
  have hP (v : ActiveFiberH I n q) : HasSum (fun i => ‖P i v‖^2) (‖v‖^2) :=
    ((mem_l2_iff_sq _).mp v.property).hasSum_iff.mpr (sum_sq_l2 v)
  have hw : Measurable w.shifted := w.measurable.sub measurable_const
  have hw' : MemLp w.shifted p lebesgueTorus3 := (w.pot_memLp hp hp3).sub (memLp_const _)
  let g (j : Fin n) (x : Torus3) := ∑' a, ∫ Y, w.shifted (x-Y j) * ‖F a x Y‖^2 ∂lebesgueTorus3N n
  have hj (j : Fin n) := conditional_pair_sum_8A13 u P hP hp (ne_top_of_lt hp3)
    (fun Y => Y j) (measurable_pi_apply j) w.shifted hw hw' F hF hrep
  have hg : MemLp (∑ j, g j) p lebesgueTorus3 := memLp_finsetSum' (f:=g) Finset.univ fun j _ => (hj j).1
  have he : W = lam • ∑ j, g j := by
    funext x
    rw [Pi.smul_apply,Finset.sum_apply]
    rfl
  rw [he]
  refine ⟨hg.const_smul lam,?_⟩
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg hlam]
  apply mul_le_mul_of_nonneg_left _ hlam
  refine (lpNorm_sum_le (f:=g) (s:=Finset.univ) (fun j _ => (hj j).1) hp).trans ?_
  simpa only [g,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hj j).2)


section OccupationEnergy

variable {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Multiplication by the occupation energies on a Hilbert direct sum. -/
theorem exists_occupation_operator (b : HilbertBasis J ℂ H) (d : I → ℝ) :
    ∃ D : lp (fun _ : I => H) 2 →ₗ.[ℂ] lp (fun _ : I => H) 2, IsSelfAdjoint D ∧
      ∀ x y : lp (fun _ : I => H) 2, (∀ i, y i = (d i:ℂ) • x i) →
        ∃ h : x ∈ D.domain, D ⟨_,h⟩ = y := by
  classical
  let e := fiberDiagonalEquiv I b
  let μ (a : I × J) := d a.1
  let T := LinearPMap.unitaryConj e.symm (Diagonal.diagOp μ)
  refine ⟨T,LinearPMap.isSelfAdjoint_unitaryConj (Diagonal.diagOp_selfAdjoint _),?_⟩
  intro x y h
  have he (a : I × J) : (μ a:ℂ) * e x a = e y a := by
    obtain ⟨i,j⟩ := a
    change (d i:ℂ) * b.repr (x i) j = b.repr (y i) j
    rw [h,map_smul]; rfl
  have hx : x ∈ T.domain := by
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    change Memℓp (fun a => (μ a:ℂ) * e x a) 2
    rw [funext he]; exact (e y).property
  refine ⟨hx,e.injective ?_⟩
  change e (LinearPMap.unitaryConj e.symm _ ⟨x,hx⟩) = _
  rw [LinearPMap.unitaryConj_apply,e.apply_symm_apply]
  exact lp.ext (funext he)

variable [Countable I]

/-- A pointwise second-moment bound suffices for the full L² operator graph,
without bounding the occupation energies themselves. -/
theorem occupation_graph_of_local_moment (b : HilbertBasis J ℂ H) (d : I → ℝ)
    (u : Lp (lp (fun _ : I => H) 2) 2 haarTorus3) {B : ℝ}
    (hm : ∀ᵐ x ∂haarTorus3, ∃ c ≤ B, HasSum (fun i => d i ^ 2 * ‖u x i‖^2) c) :
    ∃ (D : lp (fun _ : I => H) 2 →ₗ.[ℂ] lp (fun _ : I => H) 2)
      (y : Lp (lp (fun _ : I => H) 2) 2 haarTorus3),
      IsSelfAdjoint D ∧ (∀ᵐ x ∂haarTorus3, ∃ h : u x ∈ D.domain, D ⟨_,h⟩ = y x) ∧
      (∀ᵐ x ∂haarTorus3, ∀ i, y x i = (d i:ℂ) • u x i) ∧
      ∀ᵐ x ∂haarTorus3, ‖y x‖ ≤ Real.sqrt B := by
  obtain ⟨D,hD,hact⟩ := exists_occupation_operator b d
  let P := lp.evalCLM ℂ (fun _ : I => H) 2
  let f i := (d i:ℂ) • (P i).compLp u
  have hf i : ∀ᵐ x ∂haarTorus3, f i x = (d i:ℂ) • u x i := by
    filter_upwards [Lp.coeFn_smul (d i:ℂ) ((P i).compLp u),(P i).coeFn_compLp u] with x hx hy
    rw [show f i x = _ from hx,Pi.smul_apply,hy]; rfl
  have he : ∀ᵐ x ∂haarTorus3, ∃ c ≤ B, HasSum (fun i => ‖f i x‖^2) c := by
    filter_upwards [hm,ae_all_iff.mpr hf] with x hx hx'
    obtain ⟨c,hc,hs⟩ := hx
    exact ⟨c,hc,hs.congr_fun fun i => by
      rw [hx',norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]⟩
  have hs : Summable (fun i => ‖f i‖^2) := by
    apply summable_of_sum_le (c:=B) (fun _ => sq_nonneg _)
    intro s
    simp_rw [← integral_sq_norm_complexLp2]
    rw [← integral_finsetSum _ (fun i _ => haar_sq_integrable (f i))]
    have hi := integrable_finsetSum s (fun i _ => haar_sq_integrable (f i))
    refine (integral_mono_ae hi (integrable_const B) ?_).trans_eq (by simp)
    filter_upwards [he] with x hx
    obtain ⟨c,hc,hh⟩ := hx
    exact (hh.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans (hh.tsum_eq.trans_le hc)
  obtain ⟨y,hy⟩ := exists_L2_columns f hs
  have hcol i : ∀ᵐ x ∂haarTorus3, y x i = f i x := by
    have h := (P i).coeFn_compLp y
    rw [show (P i).compLp y = f i from hy i] at h
    exact h.mono fun _ hx => hx.symm
  have hact' : ∀ᵐ x ∂haarTorus3, ∀ i, y x i = (d i:ℂ) • u x i := by
    filter_upwards [ae_all_iff.mpr hcol,ae_all_iff.mpr hf] with x h₁ h₂ i
    exact (h₁ i).trans (h₂ i)
  refine ⟨D,y,hD,hact'.mono fun x hx => hact _ _ hx,hact',?_⟩
  filter_upwards [he,ae_all_iff.mpr hcol] with x hx hy
  obtain ⟨c,hc,hh⟩ := hx
  apply Real.le_sqrt_of_sq_le
  rw [← sum_sq_l2]
  simp_rw [hy]
  exact hh.tsum_eq.trans_le hc
end OccupationEnergy


/-- The square-summed occupation moments can be shifted by any fixed
energy, including the spectator floor and the constant pair shift. -/
theorem shifted_occupation_moment {I H : Type*} [NormedAddCommGroup H] {q : ℕ}
    (u : lp (fun _ : I × Fin q => H) 2) (hu : ‖u‖ = 1) (e m : I → ℝ)
    {R B : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ i, ∑ σ : Fin q, ‖u (i,σ)‖^2 = R * m i)
    (hs : Summable (fun i => (e i)^2 * m i))
    (hb : ∑' i, (e i)^2 * m i ≤ B^2 * (∑' i, m i) + 1) (s : ℝ) :
    ∃ c ≤ 2*(B^2 + R) + 2*s^2,
      HasSum (fun i : I × Fin q => (e i.1 + s)^2 * ‖u i‖^2) c := by
  have hm : HasSum (fun i => ‖u i‖^2) 1 :=
    ((mem_l2_iff_sq _).mp u.property).hasSum_iff.mpr (by rw [sum_sq_l2,hu,one_pow])
  have hm' : R*(∑' i, m i) = 1 := by
    rw [← tsum_mul_left,← hm.tsum_eq,hm.summable.tsum_prod]
    exact tsum_congr fun i => by rw [tsum_fintype,hrow]
  let F (i : I × Fin q) := (e i.1)^2 * ‖u i‖^2
  have hrow' i : ∑' σ, F (i,σ) = R * ((e i)^2 * m i) := by
    rw [tsum_fintype]
    dsimp only [F]
    rw [← Finset.mul_sum,hrow,mul_left_comm]
  have hF : Summable F := (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
    ⟨fun _ => (hasSum_fintype _).summable,(hs.mul_left R).congr fun i => (hrow' i).symm⟩
  have hle : (∑' i, F i) ≤ B^2 + R := by
    rw [hF.tsum_prod,tsum_congr hrow',tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hb hR).trans_eq ?_
    rw [mul_add,mul_one,mul_left_comm,hm',mul_one]
  let G (i : I × Fin q) := (e i.1 + s)^2 * ‖u i‖^2
  have hupper := (hF.hasSum.mul_left 2).add (hm.mul_left (2*s^2))
  have hg i : G i ≤ 2*F i + 2*s^2*‖u i‖^2 :=
    (mul_le_mul_of_nonneg_right (show (e i.1 + s)^2 ≤ 2*(e i.1)^2 + 2*s^2 by
      nlinarith [sq_nonneg (e i.1-s)]) (sq_nonneg ‖u i‖)).trans_eq (by dsimp only [F]; ring)
  have hG : Summable G := hupper.summable.of_nonneg_of_le
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hg
  refine ⟨_,?_,hG.hasSum⟩
  exact (hasSum_le hg hG.hasSum hupper).trans (by linarith only [hle])

set_option maxHeartbeats 950000 in
/-- Row masses in the spin-resolved conditional state. -/
theorem conditional_row_mass {n q : ℕ} {I : Type} [Countable I]
    (t : I → ℝ) (ht : ∀ a, 0 ≤ t a) (ψ : I → H2AsTorus (n+1) q)
    (ρ : Torus3 → ℝ) (hρ : ∀ x, 0 < ρ x)
    (u : PeriodicH2 (ActiveFiberH I n q))
    (hu : ∀ᵐ x ∂haarTorus3, ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
      (u.toL2 x (a,σ)).val Z τ =
        ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / Real.sqrt (ρ x) : ℝ):ℂ) *
          H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ)) :
    ∀ᵐ x ∂haarTorus3, ∀ a, (∑ σ : Fin q, ‖u.toL2 x (a,σ)‖^2) =
      (((n+1:ℕ):ℝ) / ρ x) * (t a * ‖sliceH2 (ψ a).val x‖^2) := by
  let z a := H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)
  apply ae_all_iff.mpr
  intro a
  filter_upwards [hu,ae_mono haarTorus3_le_lebesgueTorus3CZ (ae_antisymmetric_spin_slices (z a)),
    ae_mono haarTorus3_le_lebesgueTorus3CZ (periodicDensity_ae_sliceH2 (ψ a))] with x hu hs hd
  obtain ⟨f,hf,hm⟩ := hs
  let c : ℂ := ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / Real.sqrt (ρ x):ℝ):ℂ)
  have he (σ : Fin q) : u.toL2 x (a,σ) = c • f σ := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hu a σ,hf σ,Lp.coeFn_smul c (f σ).val] with Y hx hy hz
    ext τ
    change _ = (c • (f σ).val) Y τ
    rw [hz,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,hx τ,hy τ]
    rfl
  have hm' : ∑ σ, ‖f σ‖^2 = ‖sliceH2 (ψ a).val x‖^2 :=
    mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity) (hm.trans hd)
  have hc : ‖c‖^2 = ((n+1:ℕ):ℝ)*t a / ρ x := by
    dsimp only [c]
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt
      (mul_nonneg (Nat.cast_nonneg _) (ht _)),Real.sq_sqrt (hρ x).le]
  simp only [he,norm_smul,mul_pow,← Finset.mul_sum,hm',hc]
  ring


set_option maxHeartbeats 1600000 in
/-- A local energy cutoff on the physical slices gives the shifted
diagonal action on the positive occupations, as an actual L² field. -/
theorem conditional_diagonal_bound {n q : ℕ} {I J : Type} [Countable I]
    (basis : HilbertBasis J ℂ (L2AsTorus n q))
    (t e : I → ℝ) (ht : ∀ a, 0 ≤ t a) (ψ : I → H2AsTorus (n+1) q)
    (hs : Summable (fun a => t a * (1+(e a)^2) * ‖ψ a‖^2))
    (ρ : Torus3 → ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ x, c ≤ ρ x) (L s : ℝ)
    (hcut : ∀ x, let m a := t a * ‖sliceH2 (ψ a).val x‖^2
                 ∑' a, e a^2 * m a ≤ L^2 * (∑' a, m a) + 1)
    (u : PeriodicH2 (ActiveFiberH {a // 0 < t a} n q))
    (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1 ∧ ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
      (u.toL2 x (a,σ)).val Z τ =
        ((Real.sqrt (((n+1:ℕ):ℝ)*t a.val) / Real.sqrt (ρ x) : ℝ):ℂ) *
          H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a.val) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ)) :
    let A := ActiveFiberH {a // 0 < t a} n q
    ∃ (D : A →ₗ.[ℂ] A) (y : Lp A 2 haarTorus3), IsSelfAdjoint D ∧
      (∀ᵐ x ∂haarTorus3, ∃ h : u.toL2 x ∈ D.domain, D ⟨_,h⟩ = y x) ∧
      (∀ᵐ x ∂haarTorus3, ∀ i, y x i = ((e i.1.val + s:ℝ):ℂ) • u.toL2 x i) ∧
      ∀ᵐ x ∂haarTorus3, ‖y x‖ ≤ Real.sqrt (2*(L^2 + ((n+1:ℕ):ℝ)/c) + 2*s^2) := by
  intro A
  let S := {a // 0 < t a}
  let N := ((n+1:ℕ):ℝ)
  let d (i : S × Fin q) := e i.1.val + s
  have hr := conditional_row_mass (fun a : S => t a.val) (fun a => ht a.val)
    (fun a => ψ a.val) ρ (fun x => hc.trans_le (hρ x)) u (hu.mono fun _ hx => hx.2)
  refine occupation_graph_of_local_moment basis d u.toL2 ?_
  filter_upwards [hu,hr] with x hu hr
  let m (a : I) := t a * ‖sliceH2 (ψ a).val x‖^2
  have hp : 0 < ρ x := hc.trans_le (hρ x)
  have htotal : ∑' a : S, m a.val = ∑' a, m a :=
    tsum_positive_weights t ht (fun a => ‖sliceH2 (ψ a).val x‖^2)
  have he : ∑' a : S, e a.val^2 * m a.val = ∑' a, e a^2 * m a := by
    simpa only [m,mul_left_comm] using
      tsum_positive_weights t ht (fun a => e a^2 * ‖sliceH2 (ψ a).val x‖^2)
  have hcut' : ∑' a : S, e a.val^2 * m a.val ≤ L^2 * (∑' a : S, m a.val) + 1 := by
    rw [htotal,he]; exact hcut x
  have hsum : Summable (fun a => e a^2 * m a) := by
    let C := ‖embedding_H2_C0L2 n q‖
    refine (hs.mul_left (C^2)).of_nonneg_of_le
      (fun a => mul_nonneg (sq_nonneg _) (mul_nonneg (ht a) (sq_nonneg _))) ?_
    intro a
    have h1 : ‖sliceH2 (ψ a).val x‖ ≤ C*‖ψ a‖ :=
      (ContinuousMap.norm_coe_le_norm _ x).trans ((embedding_H2_C0L2 n q).le_opNorm _)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (mul_nonneg (sq_nonneg (e a)) (ht a))
    dsimp only [m]
    linarith only [h2,mul_nonneg (sq_nonneg C) (mul_nonneg (ht a) (sq_nonneg ‖ψ a‖))]
  obtain ⟨v,hv,hv'⟩ := shifted_occupation_moment (u.toL2 x) hu.1
    (fun a : S => e a.val) (fun a : S => m a.val) (show 0 ≤ N/ρ x by dsimp [N]; positivity)
    hr (hsum.subtype (fun a => 0 < t a)) hcut' s
  refine ⟨v,hv.trans ?_,hv'⟩
  have h := div_le_div_of_nonneg_left (show 0 ≤ N by dsimp [N]; positivity) hc (hρ x)
  change 2*(L^2+N/ρ x)+2*s^2 ≤ 2*(L^2+N/c)+2*s^2
  linarith only [h]


set_option maxHeartbeats 3400000 in
/-- Before division by the density, the interaction with the distinguished
particle has a square moment controlled by the ensemble kinetic energy. -/
theorem ensemble_first_pair_second_moment (n q : ℕ) (w : AdmissiblePairInteraction) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Γ : PeriodicEnsemble n q,
      ∃ Y : Γ.index → L2Torus3N (n+1) q,
        (∀ a, ∀ᵐ X ∂lebesgueTorus3N (n+1), Y a X =
          ((lam * ∑ j : Fin n, w.shifted (X 0 - X j.succ) : ℝ):ℂ) •
            H1AsTorus.toL2 (N:=n+1) (q:=q) (Γ.state a) X) ∧
        Summable (fun a => Γ.weight a * ‖Y a‖^2) ∧
        (∑' a, Γ.weight a * ‖Y a‖^2) ≤ C * (1+2*ensembleKinetic Γ) := by
  obtain ⟨b,hb,h⟩ := periodic_pair_bound_8A3_antisymmetric w
  let C := (‖lam‖*((n:ℝ)*b))^2
  refine ⟨C,sq_nonneg _,?_⟩
  intro Γ
  let x a := H1AsTorus.toL2 (N:=n+1) (q:=q) (Γ.state a)
  let K a := H1AsTorus.kineticEnergy (Γ.state a)
  have hk a : 0 ≤ K a := by dsimp only [K,H1AsTorus.kineticEnergy]; positivity
  let F (a : Γ.index) (j : Fin n) (X : Torus3N (n+1)) :=
    (w.shifted (X 0-X j.succ):ℂ) • x a X
  have hm a j : MemLp (F a j) 2 (lebesgueTorus3N (n+1)) :=
    (h 0 j.succ (Fin.succ_ne_zero _).symm (Γ.state a)).1
  let f a j := (hm a j).toLp _
  let Y a := (lam:ℂ) • ∑ j, f a j
  have hf a j : ‖f a j‖ ≤ b * Real.sqrt (1+2*K a) := by
    have he : ‖f a j‖ = lpNorm (F a j) 2 (lebesgueTorus3N (n+1)) := by
      rw [Lp.norm_def,eLpNorm_congr_ae (hm a j).coeFn_toLp]; rfl
    rw [he]
    refine (h 0 j.succ (Fin.succ_ne_zero _).symm (Γ.state a)).2.trans ?_
    apply mul_le_mul_of_nonneg_left _ hb
    apply Real.sqrt_le_sqrt
    have hn : ‖H1AsTorus.toL2 (N:=n+1) (q:=q) (Γ.state a)‖ = 1 := Γ.orthonormal.norm_eq_one a
    rw [hn,one_pow]
    dsimp only [K,H1AsTorus.kineticEnergy]
    rw [← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    exact add_le_add_right (Finset.single_le_sum (f:=fun j => ∑ i, ‖H1AsTorus.d1 (q:=q) j i (Γ.state a)‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ j.succ)) _
  have hY a : ‖Y a‖^2 ≤ C*(1+2*K a) := by
    have hh : ‖Y a‖ ≤ ‖lam‖*((n:ℝ)*b) * Real.sqrt (1+2*K a) := by
      rw [show Y a = (lam:ℂ) • ∑ j, f a j from rfl,norm_smul,Complex.norm_real,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hf a j)).trans_eq ?_)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    simpa only [C,mul_pow, Real.sq_sqrt (by linarith [hk a] : 0 ≤ 1+2*K a)] using
      pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hw : HasSum Γ.weight 1 := Γ.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  have hsum := (hw.add (Γ.kinetic_summable.hasSum.mul_left 2)).mul_left C
  have hle a : Γ.weight a * ‖Y a‖^2 ≤ C * (Γ.weight a + 2*(Γ.weight a * K a)) :=
    (mul_le_mul_of_nonneg_left (hY a) (Γ.weight_nonneg a)).trans_eq (by ring)
  have hs := hsum.summable.of_nonneg_of_le (fun a => mul_nonneg (Γ.weight_nonneg a) (sq_nonneg _)) hle
  refine ⟨Y,?_,hs,hasSum_le hle hs.hasSum hsum⟩
  intro a
  filter_upwards [Lp.coeFn_smul (lam:ℂ) (∑ j, f a j), Lp.coeFn_fun_finsetSum Finset.univ (f a),
    ae_all_iff.mpr fun j => (hm a j).coeFn_toLp] with X hx hy hz
  rw [show Y a X = _ from hx,Pi.smul_apply,hy]
  simp only [f,hz,F,Complex.ofReal_mul,Complex.ofReal_sum,mul_smul,Finset.sum_smul]
  rfl

private theorem sum_columns_norm_sq {I E : Type*} [Countable I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (B : Lp (lp (fun _ : I => E) 2) 2 haarTorus3) :
    HasSum (fun i => ∫ x, ‖B x i‖^2 ∂haarTorus3) (‖B‖^2) := by
  classical
  let c (a : I) (x : Torus3) := ‖B x a‖^2
  have hm a : AEStronglyMeasurable (c a) haarTorus3 :=
    ((lp.evalCLM ℂ (fun _ : I => E) 2 a).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable B)).norm.pow 2
  have hp x : HasSum (fun i => c i x) (‖B x‖^2) :=
    ((mem_l2_iff_sq _).mp (B x).property).hasSum_iff.mpr (sum_sq_l2 _)
  have hi := haar_sq_integrable B
  have hle (S : Finset I) x : ‖∑ a ∈ S, c a x‖ ≤ ‖B x‖^2 := by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact ((hp x).summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq (hp x).tsum_eq
  have hI i : Integrable (c i) haarTorus3 := hi.mono' (hm i) (.of_forall fun x => by
    simpa only [Finset.sum_singleton] using hle {i} x)
  rw [← integral_sq_norm_complexLp2]
  apply Tendsto.congr _ (tendsto_integral_filter_of_dominated_convergence
    (F:=fun (S : Finset I) x => ∑ a ∈ S, c a x) (fun x => ‖B x‖^2)
    (.of_forall fun S => Finset.aestronglyMeasurable_fun_sum S fun a _ => hm a)
    (.of_forall fun S => .of_forall (hle S)) hi (.of_forall hp))
  intro S
  exact integral_finsetSum _ (fun i _ => hI i)

/-- Assemble a spin-resolved L² field with a controlled normalization.
The bound uses the physical measure for the many-body waves. -/
theorem normalized_columns_bound {I E X : Type} [Countable I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {q : ℕ} (t : I → ℝ) (ht : ∀ a, 0 ≤ t a)
    (f : I → Lp X 2 lebesgueTorus3) (hs : Summable (fun i => t i * ‖f i‖^2))
    (R : Fin q → X →L[ℂ] E) (k : Torus3 → ℂ) (hk : MemLp k ⊤ haarTorus3)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, torusVol * ‖k x‖^2 ≤ M) :
    ∃ B : Lp (lp (fun _ : I × Fin q => E) 2) 2 haarTorus3,
      (∀ᵐ x ∂haarTorus3, ∀ a, B x a = (k x * (Real.sqrt (t a.1):ℂ) * (Real.sqrt torusVol:ℂ)) •
        R a.2 (f a.1 x)) ∧
      (∫ x, ‖B x‖^2 ∂lebesgueTorus3) ≤
        M * ((∑ σ, ‖R σ‖^2) * ∑' i, t i * ‖f i‖^2) := by
  let U i := lebesgueToHaarSingle X (f i)
  let y (a : I × Fin q) := (R a.2).compLp (U a.1)
  let c (a : I × Fin q) : ℂ := Real.sqrt (t a.1)
  let g (a : I × Fin q) := ‖R a.2‖^2 * (t a.1 * ‖f a.1‖^2)
  have hg : Summable g := by
    apply (summable_prod_of_nonneg (fun a => mul_nonneg (sq_nonneg _) (mul_nonneg (ht _) (sq_nonneg _)))).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    apply (hs.mul_left (∑ σ : Fin q, ‖R σ‖^2)).congr
    intro a
    rw [tsum_fintype,Finset.sum_mul]
  have hle a : ‖c a‖^2 * ‖y a‖^2 ≤ g a := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((R a.2).norm_compLp_le (U a.1)) 2
    rw [mul_pow,show ‖U a.1‖ = ‖f a.1‖ from LinearIsometryEquiv.norm_map ..] at h
    have hc : ‖c a‖^2 = t a.1 := by
      dsimp only [c]
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ht _)]
    rw [hc]
    exact (mul_le_mul_of_nonneg_left h (ht a.1)).trans_eq (by dsimp only [g]; ring)
  obtain ⟨B,hB⟩ := scaled_columns c y
    (hg.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hle) k hk
  refine ⟨B,?_,?_⟩
  · apply ae_all_iff.mpr
    intro a
    filter_upwards [hB,(R a.2).coeFn_compLp (U a.1),lebesgueToHaarSingle_ae (f a.1)] with x hx hy hz
    change U a.1 x = (Real.sqrt torusVol : ℂ) • f a.1 x at hz
    rw [hx,show y a x = _ from hy,hz,map_smul,← mul_smul]
  · have ht' : (∑' a, g a) = (∑ σ, ‖R σ‖^2) * ∑' i, t i * ‖f i‖^2 := by
      rw [hg.tsum_prod,← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [tsum_fintype,Finset.sum_mul]
    rw [← ht',lebesgueTorus3,integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,
      smul_eq_mul,integral_sq_norm_complexLp2]
    apply hasSum_le _ ((sum_columns_norm_sq B).mul_left torusVol) (hg.hasSum.mul_left M)
    intro a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hle a) hM)
    rw [← integral_sq_norm_complexLp2 (y a),← mul_assoc,← integral_const_mul,← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg torusVol_pos.le (sq_nonneg _))
      ((haar_sq_integrable (y a)).const_mul _) ?_
    filter_upwards [hB] with x hx
    rw [hx,norm_smul,norm_mul,mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (hb x)
      (mul_nonneg (sq_nonneg ‖c a‖) (sq_nonneg ‖y a x‖))]


/-- In the zero-mean gauge the first radial equation controls the mass of
Q, even when the spectral cutoff is temperature dependent. -/
theorem conditional_mass_bound {p : ℝ≥0∞} {hp : 1 ≤ p} {ht : p ≠ ⊤}
    (v : Lp0Torus3 p hp ht) (g Q : Torus3 → ℝ)
    (hg : Integrable g lebesgueTorus3) (hQ : Integrable Q lebesgueTorus3)
    {L : ℝ} (h : ∀ᵐ x ∂lebesgueTorus3, v.val x ≤ g x + (1+L)/2 - Q x/2) :
    (∫ x, Q x ∂lebesgueTorus3) ≤ 2 * (∫ x, g x ∂lebesgueTorus3) + torusVol*(1+L) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hmean : (∫ x, v.val x ∂lebesgueTorus3) = 0 :=
    (integralTorus3CLM_apply p ht v.val).symm.trans v.property
  have hi := (Lp.memLp v.val).integrable hp
  have hc : Integrable (fun _ : Torus3 => (1+L)/2) lebesgueTorus3 := integrable_const _
  have hv := integral_mono_ae hi ((hg.fun_add hc).sub (hQ.div_const 2)) h
  have hvol : (∫ _ : Torus3, (1+L)/2 ∂lebesgueTorus3) = torusVol*((1+L)/2) := by
    rw [lebesgueTorus3,integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,smul_eq_mul]
    simp
  change (∫ x, v.val x ∂lebesgueTorus3) ≤ (∫ x, g x+(1+L)/2-Q x/2 ∂lebesgueTorus3) at hv
  rw [hmean,integral_sub (hg.fun_add hc) (hQ.div_const 2),integral_add hg hc,hvol,integral_div] at hv
  linarith only [hv]


/-- The shifted pair terms involving the first coordinate are precisely
the n additional first-to-spectator interactions. -/
theorem configurationPotential_first {n : ℕ} (v w : Torus3 → ℝ) (lam : ℝ)
    (x : Torus3) (Y : Torus3N n) :
    configurationPotential v w lam ((torusSplit 0).symm (x,Y)) =
      v x + configurationPotential v w lam Y + lam * ∑ j, w (x-Y j) := by
  let X := (torusSplit (n:=n) 0).symm (x,Y)
  have hsplit : torusSplit 0 X = (x,Y) := MeasurableEquiv.apply_symm_apply ..
  have h0 : X 0 = x := congrArg Prod.fst hsplit
  have h1 (j : Fin n) : X j.succ = Y j := by
    rw [← Fin.succAbove_zero]
    exact congrArg (fun p => p.2 j) hsplit
  have he {m : ℕ} (X : Torus3N m) (i : Fin m) :
      (∑ j ∈ Finset.Ioi i, w (X i-X j)) = ∑ j, if i < j then w (X i-X j) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext; simp
  unfold configurationPotential
  change (∑ i, v (X i)) + lam * (∑ i, ∑ j ∈ Finset.Ioi i, w (X i-X j)) = _
  simp_rw [he]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f:=fun i => ∑ j, if i < j then w (X i-X j) else 0)]
  simp only [Fin.sum_univ_succ (n:=n),h0,h1,Fin.succ_lt_succ_iff,Fin.not_lt_zero,
    Fin.succ_pos,ite_true,ite_false,zero_add]
  ring

/-- A spin-resolved partial Fourier transform is a row of the full transform. -/
private theorem spin_outer_coefficient {n q : ℕ} (σ : Fin q) (z : L2Torus3N (n+1) q)
    (l : Fin 3 → ℤ) (k : TorusMode n) :
    physicalFourierCoeff k (fourierCoeff3 ((spinSliceComponent σ).compLp
      (lebesgueToHaarSingle _ (outerWave n q z))) l) =
        fixedSpin σ (physicalFourierCoeff (splitMode (l,k)) z) := by
  rw [fourierCoeff3_compLp,spinSlice_fourier,← parsevalEquivTorus3_apply]
  change fixedSpin σ (sliceFourierEquiv n q
    (normalizedFourierCoeff _ l (outerWave n q z)) k) = _
  rw [outerWave_fourier,LinearIsometryEquiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 1400000 in
/-- Splitting the full kinetic operator into its distinguished Laplacian
and the spectator kinetic operator, on the physical closed graph. -/
theorem spin_kinetic_disintegration {n q : ℕ} (σ : Fin q) (ψ : H2Torus3N (n+1) q)
    (hψ : H2Torus3N.toL2 (N:=n+1) (q:=q) ψ ∈ (spinKinetic (n+1) q).domain) :
    let T := spinKinetic (n+1) q ⟨_,hψ⟩
    let U := (firstPositionH2 ψ).mapCLM (spinSliceComponent σ)
    let V := (spinSliceComponent σ).compLp (lebesgueToHaarSingle _ (outerWave n q T))
    ∀ᵐ x ∂haarTorus3, ∃ h : U.toL2 x ∈ (spinKinetic n q).domain,
      spinKinetic n q ⟨_,h⟩ = V x - (1/2:ℂ) • U.negLaplacian x := by
  intro T U V
  let z := H2Torus3N.toL2 (N:=n+1) (q:=q) ψ
  let G := V - (1/2:ℂ) • U.negLaplacian
  have hmode (l : Fin 3 → ℤ) (k : TorusMode n) :
      physicalFourierCoeff k (fourierCoeff3 G l) =
        ((torusFreqSq k / 2 : ℝ):ℂ) • physicalFourierCoeff k (fourierCoeff3 U.toL2 l) := by
    have hu : physicalFourierCoeff k (fourierCoeff3 U.toL2 l) =
        fixedSpin σ (physicalFourierCoeff (splitMode (l,k)) z) := spin_outer_coefficient σ z l k
    have hv : physicalFourierCoeff k (fourierCoeff3 V l) =
        fixedSpin σ (physicalFourierCoeff (splitMode (l,k)) T) := spin_outer_coefficient σ T l k
    have ht : physicalFourierCoeff (splitMode (l,k)) T =
        ((torusFreqSq (splitMode (l,k))/2:ℝ):ℂ) • physicalFourierCoeff (splitMode (l,k)) z :=
      spinKinetic_fourierCoeff ⟨_,hψ⟩ _
    have hg : fourierCoeff3 G l = fourierCoeff3 V l - (1/2:ℂ) • fourierCoeff3 U.negLaplacian l := by
      simp only [G,← parsevalEquivTorus3_apply,map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,
        Pi.sub_apply,Pi.smul_apply]
    rw [hg,U.fourierCoeff3_negLaplacian,map_sub,map_smul,map_smul,hv,hu,ht,map_smul,splitMode_freqSq]
    push_cast
    module
  have hg := ae_graph_of_fourierCoeff3_closedOp (spinKinetic n q)
    (spinKinetic_isSelfAdjoint n q).isClosed U.toL2 G (by
      intro l
      have hl := (spinKinetic_mem_iff_fourier _).mpr ⟨fourierCoeff3 G l,hmode l⟩
      refine ⟨hl,(physicalFourierEquiv n q).injective (lp.ext (funext fun k => ?_))⟩
      exact (spinKinetic_fourierCoeff ⟨_,hl⟩ k).trans (hmode l k).symm)
  filter_upwards [hg,Lp.coeFn_sub V ((1/2:ℂ) • U.negLaplacian),
    Lp.coeFn_smul (1/2:ℂ) U.negLaplacian] with x hx hy hz
  obtain ⟨h,he⟩ := hx
  refine ⟨h,he.trans ?_⟩
  rw [show G x = _ from hy,Pi.sub_apply,hz,Pi.smul_apply]


set_option maxHeartbeats 2000000 in
/-- The first-particle interaction field in the normalized, spin-resolved
fiber. Its L² estimate is uniform on ensembles of bounded kinetic energy
whose prescribed density is bounded below by c. -/
theorem normalized_first_pair_8A8 (n q : ℕ) (w : AdmissiblePairInteraction) (lam : ℝ)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Γ : PeriodicEnsemble n q) (ρ : C(Torus3,ℝ)), (∀ x, c ≤ ρ x) →
      let I := {a // 0 < Γ.weight a}
      ∃ (Y : Γ.index → L2Torus3N (n+1) q) (W : Lp (ActiveFiberH I n q) 2 haarTorus3),
        (∀ a, ∀ᵐ X ∂lebesgueTorus3N (n+1), Y a X =
          ((lam * ∑ j : Fin n, w.shifted (X 0 - X j.succ) : ℝ):ℂ) •
            H1AsTorus.toL2 (N:=n+1) (q:=q) (Γ.state a) X) ∧
        (∀ᵐ x ∂haarTorus3, ∀ a : I × Fin q,
          (W x a).val =
            ((Real.sqrt (((n+1:ℕ):ℝ)*Γ.weight a.1.val) / Real.sqrt (ρ x):ℝ):ℂ) •
              ((antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto
                (spinSliceComponent a.2 (outerWave n q (Y a.1.val) x))).val) ∧
        (∫ x, ‖W x‖^2 ∂lebesgueTorus3) ≤ C * (1+2*ensembleKinetic Γ) := by
  obtain ⟨K,hK,h⟩ := ensemble_first_pair_second_moment n q w lam
  let N := ((n+1:ℕ):ℝ)
  let R (σ : Fin q) := antisymmetricSpinSlice (n:=n) σ
  let A := ∑ σ, ‖R σ‖^2
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨N/c * (A*K),by positivity,?_⟩
  intro Γ ρ hρ I
  obtain ⟨Y,hY,hs,hk⟩ := h Γ
  let k (x : Torus3) := ((Real.sqrt N / Real.sqrt torusVol / Real.sqrt (ρ x):ℝ):ℂ)
  have hp x := hc.trans_le (hρ x)
  have hm : MemLp k ⊤ haarTorus3 :=
    (Complex.continuous_ofReal.comp ((continuous_const (y:=Real.sqrt N / Real.sqrt torusVol)).div
      (Real.continuous_sqrt.comp ρ.continuous) (fun x => (Real.sqrt_pos.mpr (hp x)).ne'))).memLp_of_hasCompactSupport
        (.of_compactSpace _)
  have hb x : torusVol * ‖k x‖^2 ≤ N/c := by
    dsimp only [k]
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,div_pow,Real.sq_sqrt hN.le,
      Real.sq_sqrt torusVol_pos.le,Real.sq_sqrt (hp x).le,← mul_div_assoc,
      mul_div_cancel₀ _ torusVol_pos.ne']
    exact div_le_div_of_nonneg_left hN.le hc (hρ x)
  let t (a : I) := Γ.weight a.val
  let f (a : I) := outerWave n q (Y a.val)
  have hnorm a : ‖f a‖ = ‖Y a.val‖ := (outerWave n q).norm_map _
  have hs' : Summable (fun a : I => t a * ‖f a‖^2) := by
    simp_rw [hnorm]
    exact hs.subtype (fun a => 0 < Γ.weight a)
  have he : ∑' a : I, t a * ‖f a‖^2 = ∑' a, Γ.weight a * ‖Y a‖^2 := by
    simp_rw [hnorm]
    exact tsum_positive_weights _ Γ.weight_nonneg (fun a => ‖Y a‖^2)
  obtain ⟨W,hW,hb'⟩ := normalized_columns_bound t (fun a => a.property.le) f hs' R k hm
    (div_nonneg hN.le hc.le) hb
  refine ⟨Y,W,hY,?_,hb'.trans ?_⟩
  · filter_upwards [hW] with x hx a
    have hcoeff : k x * (Real.sqrt (t a.1):ℂ) * (Real.sqrt torusVol:ℂ) =
        ((Real.sqrt (N*t a.1)/Real.sqrt (ρ x):ℝ):ℂ) :=
      (mul_assoc ..).trans (normalization_coeff n (t a.1) (Real.sqrt (ρ x)))
    rw [hx,hcoeff]
    rfl
  · rw [he]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk ha)
      (div_nonneg hN.le hc.le)).trans_eq (by dsimp only [A]; ring)


/-- Pointwise configuration-space formula on the Hamiltonian domain. -/
theorem periodicHamiltonianWithPair_action_ae {m q : ℕ} (v w : Torus3 → ℝ) (lam : ℝ)
    (u : (periodicHamiltonianWithPair m q v w lam).domain) :
    let z := (u : L2AsTorus m q).val
    ∃ h : z ∈ (spinKinetic m q).domain,
      ∀ᵐ X ∂lebesgueTorus3N m, (periodicHamiltonianWithPair m q v w lam u).val X =
        spinKinetic m q ⟨z,h⟩ X + (configurationPotential v w lam X:ℂ) • z X := by
  intro z
  let V := potentialMultiplication (E:=SpinSpace m q) (lebesgueTorus3N m)
    (fun X => (configurationPotential v w lam X:ℂ))
  let T := spinKinetic m q
  have hg := operatorPart_action_graph (antisymmetricL2TorusSubspace ℂ m q).toSubmodule (T+V) u
  have hd : z ∈ (T+V).domain := LinearPMap.mem_domain_of_mem_graph hg
  have he : (periodicHamiltonianWithPair m q v w lam u).val = T ⟨z,hd.1⟩ + V ⟨z,hd.2⟩ :=
    (T+V).mem_graph_snd_inj hg ((T+V).mem_graph ⟨_,hd⟩) rfl
  refine ⟨hd.1,?_⟩
  rw [he]
  filter_upwards [Lp.coeFn_add (T ⟨z,hd.1⟩) (V ⟨z,hd.2⟩),
    potentialMultiplication_apply_ae (lebesgueTorus3N m)
      (fun X => (configurationPotential v w lam X:ℂ)) (E:=SpinSpace m q) ⟨z,hd.2⟩]
    with X hx hy
  rw [hx,Pi.add_apply,show V ⟨z,hd.2⟩ X = _ from hy]

/-- The full kinetic term of an eigenstate is multiplication by E minus the
configuration potential. This holds before fixing the spin. -/
theorem eigenstate_kinetic_ae {m q : ℕ} (v w : Torus3 → ℝ) (lam E : ℝ)
    (ψ : H2AsTorus m q)
    (h : ∃ d : H2AsTorus.toL2As (N:=m) (q:=q) ψ ∈ (periodicHamiltonianWithPair m q v w lam).domain,
      periodicHamiltonianWithPair m q v w lam ⟨_,d⟩ = (E:ℂ) • H2AsTorus.toL2As (N:=m) (q:=q) ψ) :
    let z := H2AsTorus.toL2 (N:=m) (q:=q) ψ
    ∃ d : z ∈ (spinKinetic m q).domain, ∀ᵐ X ∂lebesgueTorus3N m,
      spinKinetic m q ⟨_,d⟩ X = ((E - configurationPotential v w lam X:ℝ):ℂ) • z X := by
  intro z
  obtain ⟨d,hd⟩ := h
  obtain ⟨hT,h⟩ := periodicHamiltonianWithPair_action_ae v w lam (m:=m) (q:=q) ⟨_,d⟩
  refine ⟨hT,?_⟩
  rw [hd] at h
  filter_upwards [h,Lp.coeFn_smul (E:ℂ) z] with X hx hy
  change ((E:ℂ) • z) X = spinKinetic m q ⟨_,hT⟩ X + (configurationPotential v w lam X:ℂ) • z X at hx
  rw [hy,Pi.smul_apply] at hx
  rw [Complex.ofReal_sub,sub_smul,hx,add_sub_cancel_right]
  rfl

private theorem spin_outer_ae {n q : ℕ} (σ : Fin q) (z : L2Torus3N (n+1) q) :
    let v := (spinSliceComponent σ).compLp (lebesgueToHaarSingle _ (outerWave n q z))
    ∀ᵐ x ∂haarTorus3, ∀ᵐ Y ∂lebesgueTorus3N n,
      v x Y = (Real.sqrt torusVol:ℂ) • fixedSpin σ (z ((torusSplit 0).symm (x,Y))) := by
  intro v
  let f := outerWave n q z
  let g := lebesgueToHaarSingle _ f
  filter_upwards [(spinSliceComponent σ).coeFn_compLp g,lebesgueToHaarSingle_ae f,
    ae_mono haarTorus3_le_lebesgueTorus3CZ (outerWave_ae_physical z)] with x hx hy hz
  change v x = spinSliceComponent σ (g x) at hx
  change g x = (Real.sqrt torusVol:ℂ) • f x at hy
  rw [hx,hy,map_smul]
  filter_upwards [hz,(fixedSpin σ).coeFn_compLpL (p:=2) (f x),
    Lp.coeFn_smul (Real.sqrt torusVol:ℂ) (spinSliceComponent σ (f x))] with Y h₁ h₂ h₃
  change spinSliceComponent σ (f x) Y = fixedSpin σ (f x Y) at h₂
  change f x Y = _ at h₁
  rw [h₃,Pi.smul_apply,h₂,h₁]

set_option maxHeartbeats 2000000 in
/-- Disintegrated eigenvalue equation before division by the amplitude.
The kinetic term is evaluated on the spectator closed graph. -/
theorem spin_eigenstate_disintegration {n q : ℕ} (σ : Fin q) (v w : Torus3 → ℝ)
    (lam E : ℝ) (ψ : H2AsTorus (n+1) q)
    (h : ∃ d : H2AsTorus.toL2As (N:=n+1) (q:=q) ψ ∈ (periodicHamiltonianWithPair (n+1) q v w lam).domain,
      periodicHamiltonianWithPair (n+1) q v w lam ⟨_,d⟩ = (E:ℂ) • H2AsTorus.toL2As (N:=n+1) (q:=q) ψ) :
    let U := (firstPositionH2 ψ.val).mapCLM (spinSliceComponent σ)
    ∀ᵐ x ∂haarTorus3, ∃ d : U.toL2 x ∈ (spinKinetic n q).domain,
      ∀ᵐ Y ∂lebesgueTorus3N n, (1/2:ℂ) • U.negLaplacian x Y + spinKinetic n q ⟨_,d⟩ Y =
        ((E - (v x + configurationPotential v w lam Y + lam * ∑ j, w (x-Y j)):ℝ):ℂ) • U.toL2 x Y := by
  intro U
  let z := H2AsTorus.toL2 (N:=n+1) (q:=q) ψ
  obtain ⟨hT,hE⟩ := eigenstate_kinetic_ae v w lam E ψ h
  let T := spinKinetic (n+1) q ⟨z,hT⟩
  let V := (spinSliceComponent σ).compLp (lebesgueToHaarSingle _ (outerWave n q T))
  have he := Measure.ae_ae_of_ae_prod ((measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae hE)
  filter_upwards [spin_kinetic_disintegration σ ψ.val hT,spin_outer_ae σ z,spin_outer_ae σ T,
    ae_mono haarTorus3_le_lebesgueTorus3CZ he] with x hk hz ht hV
  obtain ⟨d,hd⟩ := hk
  refine ⟨d,?_⟩
  change spinKinetic n q ⟨U.toL2 x,d⟩ = V x - (1/2:ℂ) • U.negLaplacian x at hd
  rw [hd]
  filter_upwards [hz,ht,hV,Lp.coeFn_sub (V x) ((1/2:ℂ) • U.negLaplacian x),
    Lp.coeFn_smul (1/2:ℂ) (U.negLaplacian x)] with Y hu hv hY h₁ h₂
  let X := (torusSplit (n:=n) 0).symm (x,Y)
  change U.toL2 x Y = _ at hu
  change V x Y = _ at hv
  change T X = ((E-configurationPotential v w lam X:ℝ):ℂ) • z X at hY
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,add_sub_cancel,hv,hu]
  change (Real.sqrt torusVol:ℂ) • fixedSpin σ (T X) = _
  rw [hY,map_smul,show configurationPotential v w lam X = _ from
    configurationPotential_first v w lam x Y,smul_comm]


/-- The gradient embedding into L^(2p) is a bounded linear map.
Its graph is closed by comparison with the defining L^p derivative. -/
theorem exists_d1_L2p {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3) (i : Fin 3) :
    let : Fact (1 ≤ 2*p) := ⟨by
      exact one_le_mul_of_one_le_of_one_le one_le_two ((by norm_num : (1:ℝ≥0∞) ≤ 2).trans hp2.le)⟩
    ∃ T : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3) →L[ℝ] Lp ℝ (2*p) lebesgueTorus3,
      ∀ u, ⇑(T u) =ᵐ[lebesgueTorus3] ⇑(u.d1 i) := by
  intro inst
  let hp : 1 < p := lt_trans (by norm_num) hp2
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let X := PeriodicW2p p hp (ne_top_of_lt hp3)
  let J := Lp.ofExponentLEL (ν:=lebesgueTorus3) ℝ ℝ
    (show p ≤ 2*p from le_mul_of_one_le_left (by positivity) one_le_two)
  let L : X →L[ℝ] Lp ℝ p lebesgueTorus3 :=
    (W2pAmbient.firstL p i).comp (PeriodicW2pSubmodule p hp (ne_top_of_lt hp3)).subtypeL
  have hi : Function.Injective J := by
    intro a b hab
    apply Lp.ext
    rw [← show ⇑(J a) = ⇑a from Lp.coeFn_ofExponentLEL _ _,hab]
    exact (show ⇑(J b) = ⇑b from Lp.coeFn_ofExponentLEL _ _) ▸ EventuallyEq.rfl
  have hm (u : X) : MemLp (u.d1 i) (2*p) lebesgueTorus3 := by
    apply (u.grad_memLp_sobolev hp2 hp3 i).mono_exponent
    simpa only [mul_comm] using (periodicSobolevExponent_spec hp2 hp3).2
  let G (u : X) := (hm u).toLp _
  have hG (u : X) : J (G u) = L u := by
    apply Lp.ext
    rw [show ⇑(J (G u)) = ⇑(G u) from Lp.coeFn_ofExponentLEL _ _]
    exact (hm u).coeFn_toLp
  let F : X →ₗ[ℝ] Lp ℝ (2*p) lebesgueTorus3 := {
    toFun := G
    map_add' := fun a b => hi (by rw [map_add,hG,hG,hG,map_add])
    map_smul' := fun r a => hi (by simp only [RingHom.id_apply,map_smul,hG]) }
  have hc : IsClosed (F.graph : Set (X × Lp ℝ (2*p) lebesgueTorus3)) := by
    have he : (F.graph : Set (X × Lp ℝ (2*p) lebesgueTorus3)) =
        {z | L z.1 = J z.2} := by
      ext z
      change z.2 = G z.1 ↔ L z.1 = J z.2
      rw [← hG,hi.eq_iff,eq_comm]
    rw [he]
    exact isClosed_eq (L.continuous.comp continuous_fst) (J.continuous.comp continuous_snd)
  exact ⟨⟨F,F.continuous_of_isClosed_graph hc⟩,fun u => (hm u).coeFn_toLp⟩

/-- Uniform control of the scalar coefficients in the conditional
equation on bounded subsets with density bounded away from zero. -/
theorem density_coefficients_8A {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    {M c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ}
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ρ ∈ DensityConeWPlus p hp2 hp3 N → ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
      let b x := ρ.gradNormSq x / (ρ.contRep hp2 x)^2
      let g x := (∑ i, ρ.d2 i i x) / (4*ρ.contRep hp2 x) - b x / 8
      MemLp b p lebesgueTorus3 ∧ MemLp g p lebesgueTorus3 ∧
      lpNorm b p lebesgueTorus3 ≤ K ∧ lpNorm g p lebesgueTorus3 ≤ K := by
  let hp : 1 < p := lt_trans (by norm_num) hp2
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact (1 ≤ 2*p) := ⟨one_le_mul_of_one_le_of_one_le one_le_two hp.le⟩
  let X := PeriodicW2p p hp (ne_top_of_lt hp3)
  choose T hT using exists_d1_L2p hp2 hp3
  let S (i : Fin 3) : X →L[ℝ] Lp ℝ p lebesgueTorus3 :=
    (W2pAmbient.secondL p i i).comp (PeriodicW2pSubmodule p hp (ne_top_of_lt hp3)).subtypeL
  let B := (c^2)⁻¹ * ∑ i, (‖T i‖ * M)^2
  let A := (4*c)⁻¹ * ∑ i, ‖S i‖ * M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1+B+A,by positivity,?_⟩
  intro N ρ hρ hρM hρc b g
  have hlow x : c ≤ ρ.contRep hp2 x := hρc.trans
    (csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩)
  have H x := hc.trans_le (hlow x)
  have hscale {a : ℝ} (ha : 0 ≤ a) {f : Torus3 → ℝ} :
      lpNorm (a • f) p lebesgueTorus3 = a * lpNorm f p lebesgueTorus3 := by
    rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg ha]
  have hb : MemLp b p lebesgueTorus3 := grad_div_rho_sq_memLp hρ
  let d (i : Fin 3) x := (ρ.d1 i x)^2
  have hd i : MemLp (d i) p lebesgueTorus3 ∧ lpNorm (d i) p lebesgueTorus3 ≤ (‖T i‖*M)^2 := by
    have he : d i =ᵐ[lebesgueTorus3] fun x => ‖T i ρ x‖^(2:ℝ) := by
      filter_upwards [hT i ρ] with x hx
      rw [hx,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    have hh := eLpNorm_norm_rpow (p:=p) (T i ρ) (Lp.aestronglyMeasurable _) (by norm_num : (0:ℝ)<2)
    rw [ENNReal.ofReal_ofNat,mul_comm p,ENNReal.rpow_two] at hh
    have he' := (eLpNorm_congr_ae he).trans hh
    refine ⟨he'.trans_lt (ENNReal.pow_lt_top (Lp.memLp (T i ρ))),?_⟩
    rw [← toReal_eLpNorm,he',ENNReal.toReal_pow,← Lp.norm_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (((T i).le_opNorm ρ).trans
      (mul_le_mul_of_nonneg_left hρM (norm_nonneg _))) 2
  have hG : MemLp (∑ i, d i) p lebesgueTorus3 := memLp_finsetSum' _ fun i _ => (hd i).1
  have hb' : lpNorm b p lebesgueTorus3 ≤ B := by
    have hl x : ‖b x‖ ≤ ((c^2)⁻¹ • (∑ i, d i)) x := by
      rw [Pi.smul_apply,Finset.sum_apply,Real.norm_eq_abs,smul_eq_mul,mul_comm,← div_eq_mul_inv]
      have hn : 0 ≤ ρ.gradNormSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [abs_of_nonneg (div_nonneg hn (sq_nonneg _))]
      exact div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_left₀ hc.le (hlow x) 2)
    refine (lpNorm_mono_real (hG.const_smul _) hl).trans ?_
    rw [hscale (by positivity)]
    exact mul_le_mul_of_nonneg_left ((lpNorm_sum_le (f:=d) (fun i _ => (hd i).1) hp.le).trans
      (Finset.sum_le_sum fun i _ => (hd i).2)) (by positivity)
  let z i := ⇑(S i ρ)
  have hz : MemLp (∑ i, z i) p lebesgueTorus3 := memLp_finsetSum' _ fun i _ => Lp.memLp (S i ρ)
  let f x := (∑ i, ρ.d2 i i x)/(4*ρ.contRep hp2 x)
  have hf : lpNorm f p lebesgueTorus3 ≤ A := by
    have hl x : ‖f x‖ ≤ ((4*c)⁻¹ • (fun y => ‖(∑ i, z i) y‖)) x := by
      rw [Pi.smul_apply,smul_eq_mul,mul_comm,← div_eq_mul_inv,Finset.sum_apply]
      dsimp only [f]
      rw [norm_div,Real.norm_of_nonneg (by linarith [H x] : 0 ≤ 4*ρ.contRep hp2 x)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (hlow x) (by norm_num))
    refine (lpNorm_mono_real (hz.norm.const_smul _) hl).trans ?_
    rw [hscale (by positivity),lpNorm_norm hz.aestronglyMeasurable]
    refine mul_le_mul_of_nonneg_left ((lpNorm_sum_le (f:=z) (fun i _ => Lp.memLp (S i ρ)) hp.le).trans
      (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
    change (eLpNorm (S i ρ) p lebesgueTorus3).toReal ≤ _
    rw [← Lp.norm_def]
    exact ((S i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hρM (norm_nonneg _))
  have he : g = f - ((1/8:ℝ) • b) := by
    funext x
    simp only [g,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,f]
    ring
  have hg : MemLp g p lebesgueTorus3 := by
    refine (laplacian_sqrt_memLp hρ).ae_eq (.of_forall fun x => ?_)
    dsimp only [g,b]
    ring
  have hfm : MemLp f p lebesgueTorus3 := by
    rw [he] at hg
    simpa only [sub_add_cancel] using hg.add (hb.const_smul (1/8:ℝ))
  refine ⟨hb,hg,hb'.trans (by linarith),?_⟩
  rw [he]
  refine (lpNorm_sub_le hfm hp.le).trans ?_
  rw [hscale (by norm_num)]
  linarith


theorem PeriodicH2.negLaplacian_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (u : PeriodicH2 H) :
    ∀ᵐ x ∂haarTorus3, u.negLaplacian x = -∑ i, u.d2 i i x := by
  filter_upwards [Lp.coeFn_neg (∑ i, u.d2 i i),Lp.coeFn_fun_finsetSum
    Finset.univ (fun i => u.d2 i i)] with x hx hy
  exact hx.trans (congrArg Neg.neg hy)

/-- The density amplitude with its physical first derivatives and Laplacian. -/
theorem DensityConeWPlus.exists_sqrt_H2 {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N) :
    let r x := Real.sqrt (ρ.contRep hp2 x)
    let g x := (∑ i, ρ.d2 i i x) / (4*ρ.contRep hp2 x) -
      (ρ.gradNormSq x / (ρ.contRep hp2 x)^2)/8
    ∃ f : PeriodicH2 ℂ, ∀ᵐ x ∂haarTorus3, f.toL2 x = (r x:ℂ) ∧
      (∀ i, f.d1 i x = ((r x * (ρ.d1 i x/ρ.contRep hp2 x)/2:ℝ):ℂ)) ∧
      f.negLaplacian x = ((-2 * r x * g x:ℝ):ℂ) := by
  intro r g
  let c := sInf (Set.range (ρ.contRep hp2))
  have hc : 0 < c := hρ.2
  have hr x : c ≤ ρ.contRep hp2 x := csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩
  obtain ⟨F,hF,hf⟩ := exists_smooth_sqrt_extension hc
  let φ : C(ℝ,ℝ) := ⟨F,hF.continuous⟩
  obtain ⟨v,hv,hd,hdd⟩ := ρ.exists_comp_smooth hp2 hp3 φ hF
  let f := v.toComplexH2 hp2.le
  refine ⟨f,?_⟩
  filter_upwards [coeFn_complexHaarL2OfLp hp2.le v.toLp,
    ae_mono haarTorus3_le_lebesgueTorus3CZ hv,
    ae_all_iff.mpr (fun i => coeFn_complexHaarL2OfLp hp2.le (v.d1 i)),
    ae_all_iff.mpr (fun i => coeFn_complexHaarL2OfLp hp2.le (v.d2 i i)),
    ae_all_iff.mpr (fun i => ae_mono haarTorus3_le_lebesgueTorus3CZ (hd i)),
    ae_all_iff.mpr (fun i => ae_mono haarTorus3_le_lebesgueTorus3CZ (hdd i i)),
    f.negLaplacian_ae] with x h₀ hval h₁ h₂ hd hdd hl
  obtain ⟨hfx,hf',hf''⟩ := hf _ (hr x)
  have hx := hc.trans_le (hr x)
  have hs : r x ^ 2 = ρ.contRep hp2 x := Real.sq_sqrt hx.le
  have hp : 0 < r x := Real.sqrt_pos.mpr hx
  refine ⟨h₀.trans (congrArg Complex.ofReal (hval.trans hfx)),?_,?_⟩
  · intro i
    refine (h₁ i).trans (congrArg Complex.ofReal ((hd i).trans ?_))
    change deriv F _ * _ = _
    rw [hf']
    change 1/(2*r x) * ρ.d1 i x = _
    rw [← hs]
    field_simp
  · have he i : f.d2 i i x =
        ((2*r x * (ρ.d2 i i x/(4*ρ.contRep hp2 x) -
          ((ρ.d1 i x)^2/(ρ.contRep hp2 x)^2)/8):ℝ):ℂ) := by
      refine (h₂ i).trans (congrArg Complex.ofReal ((hdd i).trans ?_))
      change deriv (deriv F) _ * _ + deriv F _ * _ = _
      rw [hf',hf'']
      change -(1/(4*(r x)^3)) * _ + 1/(2*r x)*_ = _
      rw [← hs]
      field_simp
      ring
    rw [hl]
    simp only [he,← Complex.ofReal_sum,← Complex.ofReal_neg,← Finset.mul_sum,
      Finset.sum_sub_distrib,← Finset.sum_div,g,PeriodicW2p.gradNormSq]
    congr 1
    ring


/-- Product rule for the scalar amplitude, expressed as an identity
between the two weak Laplacians. -/
theorem conditional_laplacian_product {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : PeriodicH2 ℂ) (r g : Torus3 → ℝ) (b : Fin 3 → Torus3 → ℝ)
    (hf : ∀ᵐ x ∂haarTorus3, f.toL2 x = (r x:ℂ) ∧
      (∀ i, f.d1 i x = ((r x * b i x/2:ℝ):ℂ)) ∧ f.negLaplacian x = ((-2 * r x * g x:ℝ):ℂ))
    (u U : PeriodicH2 H) (c : ℂ)
    (hu : ∀ᵐ x ∂haarTorus3, (r x:ℂ) • u.toL2 x = c • U.toL2 x) :
    ∀ᵐ x ∂haarTorus3, c • U.negLaplacian x =
      (r x:ℂ) • (u.negLaplacian x - ((2*g x:ℝ):ℂ) • u.toL2 x -
        ∑ i, (b i x:ℂ) • u.d1 i x) := by
  obtain ⟨w,hw,_,hdd⟩ := f.exists_smul u
  have he : w.toL2 = c • U.toL2 := by
    apply Lp.ext
    filter_upwards [hw,hf,hu,Lp.coeFn_smul c U.toL2] with x hw hf hu hc
    rw [hw,hf.1,hu,hc]; rfl
  have hl : w.negLaplacian = c • U.negLaplacian := by
    apply (parsevalEquivTorus3 H).injective
    apply lp.ext
    funext k
    rw [parsevalEquivTorus3_apply,w.fourierCoeff3_negLaplacian,he]
    simp only [← parsevalEquivTorus3_apply,map_smul,lp.coeFn_smul,Pi.smul_apply]
    rw [parsevalEquivTorus3_apply,parsevalEquivTorus3_apply,U.fourierCoeff3_negLaplacian,smul_comm]
  have hl' := Lp.coeFn_smul c U.negLaplacian
  rw [← hl] at hl'
  filter_upwards [hl',w.negLaplacian_ae,u.negLaplacian_ae,f.negLaplacian_ae,hf,
    ae_all_iff.mpr fun i => hdd i i] with x hc hw hu hf' hf hd
  have hs : (∑ i, f.d2 i i x) = -((-2*r x*g x:ℝ):ℂ) := by
    rw [← hf.2.2,hf',neg_neg]
  rw [← show w.negLaplacian x = c • U.negLaplacian x from hc,hw,hu]
  simp only [hd,hf.1,hf.2.1,Finset.sum_add_distrib,← Finset.sum_smul,← Finset.smul_sum,hs]
  simp only [Fin.sum_univ_three]
  push_cast
  module

/-- Radial normalization of one spin column in the disintegrated
eigenvalue equation. Here L and B are the negative Laplacian and drift. -/
theorem normalized_column_equation {n q : ℕ} (v w : Torus3 → ℝ) (lam s E : ℝ)
    (x : Torus3) (r g : ℝ) (hr : 0 < r) (c : ℂ)
    (u a L B : L2AsTorus n q) (U T W : L2Torus3N n q)
    (hK : ∃ d : U ∈ (spinKinetic n q).domain,
      ∀ᵐ Y ∂lebesgueTorus3N n, (1/2:ℂ) • T Y + spinKinetic n q ⟨_,d⟩ Y =
        ((E - (v x + configurationPotential v w lam Y + lam * ∑ j, w (x-Y j)):ℝ):ℂ) • U Y)
    (ha : ∃ d : u ∈ (periodicHamiltonianWithPair n q v w lam).domain,
      a = (s:ℂ) • u + periodicHamiltonianWithPair n q v w lam ⟨u,d⟩)
    (hu : (r:ℂ) • u.val = c • U)
    (hL : c • T = (r:ℂ) • (L.val - ((2*g:ℝ):ℂ) • u.val - B.val))
    (hW : ∀ᵐ Y ∂lebesgueTorus3N n, W Y = ((lam * ∑ j, w (x-Y j):ℝ):ℂ) • u.val Y) :
    L.val + (2:ℂ) • a.val = ((2*(g-v x):ℝ):ℂ) • u.val + B.val +
      (2:ℂ) • (((E+s:ℝ):ℂ) • u.val) - (2:ℂ) • W := by
  let A := periodicHamiltonianWithPair n q v w lam
  obtain ⟨d,hd⟩ := ha
  let y := A ⟨u,d⟩
  obtain ⟨du,hdu⟩ := periodicHamiltonianWithPair_action_ae v w lam (m:=n) (q:=q) ⟨u,d⟩
  obtain ⟨dU,hdU⟩ := hK
  let K := spinKinetic n q
  let k := K ⟨u.val,du⟩
  let k' := K ⟨U,dU⟩
  have hk : (r:ℂ) • k = c • k' := by
    rw [show k = K ⟨u.val,du⟩ from rfl,show k' = K ⟨U,dU⟩ from rfl,← K.map_smul,← K.map_smul]
    exact congrArg K (Subtype.ext hu)
  have he : c • ((1/2:ℂ) • T + k') = (r:ℂ) • (((E-v x:ℝ):ℂ) • u.val - (y.val-k) - W) := by
    have hu' := Lp.coeFn_smul (r:ℂ) u.val
    rw [hu] at hu'
    apply Lp.ext
    filter_upwards [hu',Lp.coeFn_smul c U,hdu,hdU,hW,
      Lp.coeFn_smul c ((1/2:ℂ) • T+k'),Lp.coeFn_add ((1/2:ℂ) • T) k',
      Lp.coeFn_smul (1/2:ℂ) T,Lp.coeFn_smul (r:ℂ) (((E-v x:ℝ):ℂ) • u.val - (y.val-k) - W),
      Lp.coeFn_sub (((E-v x:ℝ):ℂ) • u.val - (y.val-k)) W,
      Lp.coeFn_sub (((E-v x:ℝ):ℂ) • u.val) (y.val-k),Lp.coeFn_sub y.val k,
      Lp.coeFn_smul ((E-v x:ℝ):ℂ) u.val] with Y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    have hui : c • U Y = (r:ℂ) • u.val Y := h2.symm.trans h1
    change y.val Y = k Y + (configurationPotential v w lam Y:ℂ) • u.val Y at h3
    change (1/2:ℂ) • T Y + k' Y = _ at h4
    rw [h6,h9,Pi.smul_apply,Pi.smul_apply,h7,Pi.add_apply,h8,Pi.smul_apply,h4,h10,Pi.sub_apply,
      h11,Pi.sub_apply,h12,Pi.sub_apply,h13,Pi.smul_apply,h3,h5,smul_comm c,hui]
    push_cast
    module
  rw [smul_add,← hk,smul_comm c,hL,smul_comm (1/2:ℂ) (r:ℂ),← smul_add] at he
  have he' := smul_right_injective _ (Complex.ofReal_ne_zero.mpr hr.ne') he
  have hay : a.val = (s:ℂ) • u.val + y.val := congrArg Subtype.val hd
  rw [hay]
  push_cast at he' ⊢
  linear_combination (norm:=module) (2:ℂ) • he'

/-- One component of the expanded equation (8A.7). The normalization
coefficient c may depend on the occupation and spin, but not on x. -/
theorem expanded_conditional_column {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n q : ℕ} (P : H →L[ℂ] L2AsTorus n q)
    (v w : Torus3 → ℝ) (lam s E : ℝ) (c : ℂ)
    (u : PeriodicH2 H) (Au : Lp H 2 haarTorus3) (U : PeriodicH2 (L2Torus3N n q))
    (f : PeriodicH2 ℂ) (r g : Torus3 → ℝ) (b : Fin 3 → Torus3 → ℝ)
    (hr : ∀ x, 0 < r x)
    (hf : ∀ᵐ x ∂haarTorus3, f.toL2 x = (r x:ℂ) ∧
      (∀ i, f.d1 i x = ((r x * b i x/2:ℝ):ℂ)) ∧ f.negLaplacian x = ((-2 * r x * g x:ℝ):ℂ))
    (hK : ∀ᵐ x ∂haarTorus3, ∃ d : U.toL2 x ∈ (spinKinetic n q).domain,
      ∀ᵐ Y ∂lebesgueTorus3N n, (1/2:ℂ) • U.negLaplacian x Y + spinKinetic n q ⟨_,d⟩ Y =
        ((E - (v x + configurationPotential v w lam Y + lam * ∑ j, w (x-Y j)):ℝ):ℂ) • U.toL2 x Y)
    (ha : ∀ᵐ x ∂haarTorus3, ∃ d : P (u.toL2 x) ∈ (periodicHamiltonianWithPair n q v w lam).domain,
      P (Au x) = (s:ℂ) • P (u.toL2 x) + periodicHamiltonianWithPair n q v w lam ⟨_,d⟩)
    (hu : ∀ᵐ x ∂haarTorus3, (r x:ℂ) • (P (u.toL2 x)).val = c • U.toL2 x)
    (W : Torus3 → L2Torus3N n q)
    (hW : ∀ᵐ x ∂haarTorus3, ∀ᵐ Y ∂lebesgueTorus3N n,
      W x Y = ((lam * ∑ j, w (x-Y j):ℝ):ℂ) • (P (u.toL2 x)).val Y) :
    ∀ᵐ x ∂haarTorus3,
      P (u.negLaplacian x) + (2:ℂ) • P (Au x) =
      ((2*(g x-v x):ℝ):ℂ) • P (u.toL2 x) +
        P (∑ i, (b i x:ℂ) • u.d1 i x) + (2:ℂ) • (((E+s:ℝ):ℂ) • P (u.toL2 x)) -
        (2:ℂ) • (antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto (W x) := by
  let J := (L2AsTorus.toL2 (N:=n) (q:=q)).comp P
  let z := u.mapCLM J
  have he : ∀ᵐ x ∂haarTorus3, z.toL2 x = J (u.toL2 x) := J.coeFn_compLp _
  have hl : ∀ᵐ x ∂haarTorus3, z.negLaplacian x = J (u.negLaplacian x) := by
    filter_upwards [z.negLaplacian_ae,u.negLaplacian_ae,
      ae_all_iff.mpr fun i => J.coeFn_compLp (u.d2 i i)] with x hz hx h
    rw [hx,hz,map_neg,map_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => h i)
  have hprod := conditional_laplacian_product f r g b hf z U c (by
    filter_upwards [he,hu] with x he hu
    rw [he]; exact hu)
  filter_upwards [hK,ha,hu,hW,hprod,he,hl,ae_all_iff.mpr fun i => J.coeFn_compLp (u.d1 i)]
    with x hk ha hu hw hprod he hl hd
  have hb : (∑ i, (b i x:ℂ) • z.d1 i x) = J (∑ i, (b i x:ℂ) • u.d1 i x) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,show z.d1 i x = _ from hd i]
  rw [hb,he,hl] at hprod
  have h := normalized_column_equation v w lam s E x (r x) (g x) (hr x) c
    (P (u.toL2 x)) (P (Au x)) (P (u.negLaplacian x)) (P (∑ i, (b i x:ℂ) • u.d1 i x))
    (U.toL2 x) (U.negLaplacian x) (W x) hk ha hu hprod hw
  let S := (antisymmetricL2TorusSubspace ℂ n q).toSubmodule
  have hp := congrArg S.orthogonalProjectionOnto h
  simp only [map_add,map_sub,map_smul,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hp
  exact hp


/-- The slice used by the kinetic equation and the first-particle
interaction are represented by the same physical spin wave. -/
theorem conditional_spin_column {n q : ℕ} (σ : Fin q) (ψ : H2AsTorus (n+1) q)
    (Y : L2Torus3N (n+1) q) (u : Torus3 → L2AsTorus n q)
    (t : ℝ) (r : Torus3 → ℝ) (hr : ∀ x, 0 < r x) (w : Torus3 → ℝ) (lam : ℝ)
    (hu : ∀ᵐ x ∂haarTorus3, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
      (u x).val Z τ = ((Real.sqrt (((n+1:ℕ):ℝ)*t) / r x:ℝ):ℂ) *
        H2AsTorus.toL2 (N:=n+1) (q:=q) ψ ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ))
    (hY : ∀ᵐ X ∂lebesgueTorus3N (n+1), Y X =
      ((lam * ∑ j : Fin n, w (X 0-X j.succ):ℝ):ℂ) • H2AsTorus.toL2 (N:=n+1) (q:=q) ψ X) :
    let U := (firstPositionH2 ψ.val).mapCLM (spinSliceComponent σ)
    let b x := ((Real.sqrt (((n+1:ℕ):ℝ)*t) / r x:ℝ):ℂ)
    let c := ((Real.sqrt (((n+1:ℕ):ℝ)*t) / Real.sqrt torusVol:ℝ):ℂ)
    let W x := b x • spinSliceComponent σ (outerWave n q Y x)
    (∀ᵐ x ∂haarTorus3, (r x:ℂ) • (u x).val = c • U.toL2 x) ∧
      ∀ᵐ x ∂haarTorus3, ∀ᵐ Z ∂lebesgueTorus3N n, W x Z =
        ((lam * ∑ j, w (x-Z j):ℝ):ℂ) • (u x).val Z := by
  intro U b c W
  let z := H2AsTorus.toL2 (N:=n+1) (q:=q) ψ
  constructor
  · filter_upwards [hu,spin_outer_ae σ z] with x hu hx
    have hc : (r x:ℂ) * b x = c * (Real.sqrt torusVol:ℂ) := by
      dsimp only [b,c]
      rw [Complex.ofReal_div,Complex.ofReal_div,mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (hr x).ne'),div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr torusVol_pos).ne')]
    apply Lp.ext
    filter_upwards [hu,hx,Lp.coeFn_smul (r x:ℂ) (u x).val,Lp.coeFn_smul c (U.toL2 x)]
      with Z hu hx hl hr
    change U.toL2 x Z = _ at hx
    rw [hl,hr,Pi.smul_apply,Pi.smul_apply,hx,smul_smul,← hc,mul_smul]
    congr 1
    ext τ
    rw [PiLp.smul_apply,smul_eq_mul,hu τ]
    rfl
  · have hy := Measure.ae_ae_of_ae_prod ((measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae hY)
    filter_upwards [hu,ae_mono haarTorus3_le_lebesgueTorus3CZ hy,
      ae_mono haarTorus3_le_lebesgueTorus3CZ (outerWave_ae_physical Y)] with x hu hy hx
    let g := outerWave n q Y x
    filter_upwards [hu,hy,hx,(fixedSpin σ).coeFn_compLpL (p:=2) g,
      Lp.coeFn_smul (b x) (spinSliceComponent σ g)] with Z hu hy hx h₁ h₂
    let X := (torusSplit (n:=n) 0).symm (x,Z)
    have hsplit : torusSplit 0 X = (x,Z) := MeasurableEquiv.apply_symm_apply ..
    have h0 : X 0 = x := congrArg Prod.fst hsplit
    have h1 (j : Fin n) : X j.succ = Z j := by
      rw [← Fin.succAbove_zero]
      exact congrArg (fun p => p.2 j) hsplit
    change g Z = Y X at hx
    change Y X = ((lam * ∑ j : Fin n, w (X 0-X j.succ):ℝ):ℂ) • z X at hy
    change spinSliceComponent σ g Z = fixedSpin σ (g Z) at h₁
    simp only [h0,h1] at hy
    rw [show W x Z = _ from h₂,Pi.smul_apply,h₁,hx,hy,map_smul,smul_comm]
    congr 1
    ext τ
    rw [PiLp.smul_apply,smul_eq_mul,hu τ]
    rfl


private theorem shifted_pair_slice_nonneg (n : ℕ) (w : AdmissiblePairInteraction) :
    ∀ᵐ x ∂lebesgueTorus3, ∀ᵐ Y ∂lebesgueTorus3N n, ∀ j, 0 ≤ w.shifted (x-Y j) := by
  have h j := (quasiMeasurePreserving_pairDifference (m:=n+1) 0 (Fin.succ j)
    (Fin.succ_ne_zero _).symm).ae w.shifted_nonneg
  have he := Measure.ae_ae_of_ae_prod ((measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae
    (ae_all_iff.mpr h))
  filter_upwards [he] with x hx
  filter_upwards [hx] with Y hy j
  let X := (torusSplit (n:=n) 0).symm (x,Y)
  have hsplit : torusSplit 0 X = (x,Y) := MeasurableEquiv.apply_symm_apply ..
  have h0 : X 0 = x := congrArg Prod.fst hsplit
  have h1 : X j.succ = Y j := by
    rw [← Fin.succAbove_zero]
    exact congrArg (fun p => p.2 j) hsplit
  rw [← h0,← h1]
  exact hy j

private theorem projected_pair_inner {n q : ℕ} (x : Torus3) (w : AdmissiblePairInteraction)
    (hw : ∀ᵐ Y ∂lebesgueTorus3N n, ∀ j, 0 ≤ w.shifted (x-Y j))
    (lam : ℝ) (hlam : 0 ≤ lam) (u : L2AsTorus n q) (W : L2Torus3N n q)
    (hW : ∀ᵐ Y ∂lebesgueTorus3N n,
      W Y = ((lam * ∑ j, w.shifted (x-Y j):ℝ):ℂ) • u.val Y) :
    let P := (antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto
    (⟪u,P W⟫_ℂ).re = ∑ j, lam * (∫ Y, w.shifted (x-Y j) * ‖u.val Y‖^2 ∂lebesgueTorus3N n) := by
  intro P
  let f (j : Fin n) (Y : Torus3N n) := lam * (w.shifted (x-Y j) * ‖u.val Y‖^2)
  have he : (fun Y => (⟪u.val Y,W Y⟫_ℂ).re) =ᵐ[lebesgueTorus3N n] fun Y => ∑ j, f j Y := by
    filter_upwards [hW] with Y hx
    rw [hx,inner_smul_right,Complex.re_ofReal_mul]
    have hu : (⟪u.val Y,u.val Y⟫_ℂ).re = ‖u.val Y‖^2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    simp only [hu,mul_assoc,Finset.sum_mul,Finset.mul_sum,f]
  have hi : Integrable (fun Y => ∑ j, f j Y) (lebesgueTorus3N n) :=
    (L2.integrable_inner (𝕜:=ℂ) u.val W).re.congr he
  have hj j : Integrable (f j) (lebesgueTorus3N n) := by
    have hm : Measurable w.shifted := w.measurable.sub measurable_const
    refine hi.mono' (aestronglyMeasurable_const.mul
      ((hm.comp (measurable_const.sub (measurable_pi_apply j))).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.val).norm.pow 2))) ?_
    filter_upwards [hw] with Y h
    have hp k : 0 ≤ f k Y := mul_nonneg hlam (mul_nonneg (h k) (sq_nonneg _))
    rw [Real.norm_of_nonneg (hp j)]
    exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def,← RCLike.re_eq_complex_re,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) u.val W)]
  change (∫ Y, (⟪u.val Y,W Y⟫_ℂ).re ∂lebesgueTorus3N n) = _
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ => hj i)]
  simp only [f,integral_const_mul]

private theorem sum_nonnegative_rows {I : Type*} {n : ℕ} (a : Fin n → I → ℝ)
    (ha : ∀ j i, 0 ≤ a j i) {L : ℝ} (hs : HasSum (fun i => ∑ j, a j i) L) :
    0 ≤ L ∧ L = ∑ j, ∑' i, a j i := by
  have hh j : Summable (a j) := hs.summable.of_nonneg_of_le (ha j)
    (fun i => Finset.single_le_sum (fun k _ => ha k i) (Finset.mem_univ j))
  have he := hs.unique (hasSum_sum (s:=Finset.univ) fun j _ => (hh j).hasSum)
  exact ⟨he.symm ▸ (show 0 ≤ ∑ j, ∑' i, a j i from
    Finset.sum_nonneg fun j _ => tsum_nonneg (ha j)),he⟩

set_option maxHeartbeats 1100000 in
/-- The radial expectation of the projected interaction has the physical
marginal formula and is nonnegative. -/
theorem active_pair_radial {I : Type} [Countable I] {n q : ℕ}
    (u : PeriodicH2 (ActiveFiberH I n q)) (W : Lp (ActiveFiberH I n q) 2 haarTorus3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (F : I × Fin q → Torus3 → Torus3N n → SpinSpace n q)
    (hF : ∀ i, ∀ᵐ x ∂haarTorus3, ∀ᵐ Y ∂lebesgueTorus3N n, F i x Y = (u.toL2 x i).val Y)
    (hW : ∀ᵐ x ∂haarTorus3, ∀ i, ∃ z : L2Torus3N n q,
      W x i = (antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto z ∧
        ∀ᵐ Y ∂lebesgueTorus3N n, z Y =
          ((lam * ∑ j, w.shifted (x-Y j):ℝ):ℂ) • (u.toL2 x i).val Y) :
    ∀ᵐ x ∂lebesgueTorus3, 0 ≤ (⟪u.toL2 x,W x⟫_ℂ).re ∧
      (⟪u.toL2 x,W x⟫_ℂ).re =
        lam * ∑ j : Fin n, ∑' i, ∫ Y, w.shifted (x-Y j) * ‖F i x Y‖^2 ∂lebesgueTorus3N n := by
  filter_upwards [shifted_pair_slice_nonneg n w,Measure.ae_smul_measure hW (ENNReal.ofReal torusVol),
    Measure.ae_smul_measure (ae_all_iff.mpr hF) (ENNReal.ofReal torusVol)] with x hw hW hF
  let a (j : Fin n) (i : I × Fin q) := lam * (∫ Y, w.shifted (x-Y j) * ‖F i x Y‖^2 ∂lebesgueTorus3N n)
  have ha j i : 0 ≤ a j i := mul_nonneg hlam
    (integral_nonneg_of_ae (hw.mono fun _ hx => mul_nonneg (hx j) (sq_nonneg _)))
  have he i : (⟪u.toL2 x i,W x i⟫_ℂ).re = ∑ j, a j i := by
    obtain ⟨z,hz,hz'⟩ := hW i
    rw [hz,projected_pair_inner x w hw lam hlam _ z hz']
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (lam*·) (integral_congr_ae ((hF i).mono fun Y hy =>
      congrArg (fun v => w.shifted (x-Y j) * ‖v‖^2) hy.symm))
  have hs := Complex.hasSum_re (lp.hasSum_inner (𝕜:=ℂ) (u.toL2 x) (W x))
  have h := sum_nonnegative_rows a ha (hs.congr_fun fun i => (he i).symm)
  simpa only [a,tsum_mul_left,Finset.mul_sum] using h


section IntegratedEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem drift_control_8A (u : PeriodicH2 H) (z : Lp H 2 haarTorus3)
    (hu : ∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) (d : Fin 3 → Torus3 → ℝ) :
    ∀ᵐ x ∂haarTorus3,
      let B := ∑ i, (d i x:ℂ) • u.d1 i x
      (⟪u.toL2 x,B⟫_ℂ).re = 0 ∧
        ‖B‖^2 ≤ (∑ i, (d i x)^2) * conditionalEnergy u z x := by
  filter_upwards [u.unit_derivatives hu] with x hx
  constructor
  · rw [inner_sum,Complex.re_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [inner_smul_right,Complex.re_ofReal_mul,(hx i).1,mul_zero]
  · have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le Finset.univ (fun i => (d i x:ℂ) • u.d1 i x)) 2
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs] at h
    refine h.trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    simp only [sq_abs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_square_lp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : PeriodicH1Real) (Q : Torus3 → ℝ),
      (∀ᵐ x ∂lebesgueTorus3, f.toL2 x^2 = Q x) →
      MemLp Q p lebesgueTorus3 ∧ lpNorm Q p lebesgueTorus3 ≤ C*‖f‖^2 := by
  let : Fact (1 ≤ 2*p) := ⟨one_le_mul_of_one_le_of_one_le one_le_two hp⟩
  have h6 : 2*p ≤ 6 := (mul_le_mul_right hp3 2).trans_eq (by norm_num)
  refine ⟨‖singleRealLp h6‖^2,sq_nonneg _,?_⟩
  intro f Q hQ
  obtain ⟨hf,hb⟩ := realH1_sq_bound h6 f
  have he : Q =ᵐ[lebesgueTorus3] fun x => ‖f.toL2 x‖^(2:ℝ) := by
    filter_upwards [hQ] with x hx
    rw [Real.rpow_two,Real.norm_eq_abs,sq_abs,hx]
  have hh := eLpNorm_norm_rpow (p:=p) f.toL2 (Lp.aestronglyMeasurable _) (by norm_num : (0:ℝ)<2)
  rw [ENNReal.ofReal_ofNat,mul_comm p,ENNReal.rpow_two] at hh
  have he' := (eLpNorm_congr_ae he).trans hh
  refine ⟨he'.trans_lt (ENNReal.pow_lt_top hf),?_⟩
  rw [← toReal_eLpNorm,he',ENNReal.toReal_pow]
  exact hb

private theorem physical_field_sq (v : Lp H 2 haarTorus3) :
    Integrable (fun x => ‖v x‖^2) lebesgueTorus3 ∧
      (∫ x, ‖v x‖^2 ∂lebesgueTorus3) = torusVol*‖v‖^2 := by
  refine ⟨(haar_sq_integrable v).smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [lebesgueTorus3,integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,
    smul_eq_mul,integral_sq_norm_complexLp2]

private theorem tangential_integrated_8A (T W : Lp H 2 haarTorus3) (b Q : Torus3 → ℝ)
    (hb : MemLp b 2 lebesgueTorus3) (hQ : MemLp Q 2 lebesgueTorus3)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hW : (∫ x, ‖W x‖^2 ∂lebesgueTorus3) ≤ K)
    (h : ∀ᵐ x ∂lebesgueTorus3, ‖T x‖^2 ≤ Q x^2 + b x*Q x + 3*(1+L)^2 + 12*‖W x‖^2) :
    torusVol * ‖T‖^2 ≤ (∫ x, Q x^2 ∂lebesgueTorus3) + (∫ x, b x*Q x ∂lebesgueTorus3) +
      (3*torusVol+12*K)*(1+L)^2 := by
  have hi : Integrable (fun x => Q x^2) lebesgueTorus3 :=
    (hQ.integrable_mul hQ).congr (.of_forall fun _ => (sq _).symm)
  have hj : Integrable (fun x => b x*Q x) lebesgueTorus3 := hb.integrable_mul hQ
  have hc : Integrable (fun _ : Torus3 => 3*(1+L)^2) lebesgueTorus3 := integrable_const _
  have hw := (physical_field_sq W).1.const_mul 12
  have ht := integral_mono_ae (physical_field_sq T).1 (((hi.fun_add hj).fun_add hc).fun_add hw) h
  have hvol : (∫ _ : Torus3, 3*(1+L)^2 ∂lebesgueTorus3) = torusVol*(3*(1+L)^2) := by
    rw [lebesgueTorus3,integral_smul_measure,ENNReal.toReal_ofReal torusVol_pos.le,smul_eq_mul]
    simp
  rw [(physical_field_sq T).2,integral_add ((hi.fun_add hj).fun_add hc) hw,
    integral_add (hi.fun_add hj) hc,integral_add hi hj,hvol,integral_const_mul] at ht
  have h1 : 1 ≤ (1+L)^2 := by nlinarith [sq_nonneg L]
  linarith only [ht,hW,mul_le_mul_of_nonneg_left h1 hK]

end IntegratedEstimates


set_option maxHeartbeats 1200000 in
/-- Joint scalar estimate after the conditional equations have been
integrated. All bounds are uniform in the logarithmic cutoff. -/
theorem uniform_radial_estimate_8A {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    {K : ℝ} (hK : 0 < K) (s : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (g D W Q b : Torus3 → ℝ) (f : PeriodicH1Real) (L E : ℝ),
      0 ≤ L → L ≤ K*(1+Real.log (2+‖v‖)) →
      MemLp g p lebesgueTorus3 → lpNorm g p lebesgueTorus3 ≤ K →
      MemLp b p lebesgueTorus3 → lpNorm b p lebesgueTorus3 ≤ K →
      MemLp D 2 lebesgueTorus3 → (∀ᵐ x ∂lebesgueTorus3, |D x| ≤ (1+L)/2) →
      MemLp W p lebesgueTorus3 → (∀ᵐ x ∂lebesgueTorus3, 0 ≤ W x) →
      lpNorm W p lebesgueTorus3 ≤ K*(1+E) →
      (∀ φ : PeriodicH1 ℂ, -s * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      (∀ᵐ x ∂lebesgueTorus3, v.val x = g x + D x - W x - Q x/2) →
      (∀ᵐ x ∂lebesgueTorus3, f.toL2 x^2 = Q x) →
      (∑ j, ‖f.d1 j‖^2) + (∫ x, Q x^2 ∂lebesgueTorus3)/4 ≤ E →
      E ≤ (∫ x, Q x^2 ∂lebesgueTorus3) + (∫ x, b x*Q x ∂lebesgueTorus3) + K*(1+L)^2 →
      ‖v‖ ≤ R := by
  let hp : 1 ≤ p := le_trans (by norm_num) hp2.le
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp⟩
  let T := integralTorus3CLM p ht
  let Z := lpNorm (fun _ : Torus3 => s) p lebesgueTorus3
  let A := K + 2*(K+Z) + 2*‖T‖*K + torusVol
  have hv := torusVol_pos
  have hz : 0 ≤ Z := lpNorm_nonneg
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hKA : K ≤ A := by dsimp only [A]; linarith [mul_nonneg (norm_nonneg T) hK.le]
  have hp₂ : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by norm_num) ht).mpr hp2
  have hp₃ : p.toReal < 3 := by simpa using (ENNReal.toReal_lt_toReal ht (by norm_num)).mpr hp3
  obtain ⟨C,hC,hc⟩ := theorem_8A_Q_H1_bound hp₂ hp₃ hA
  rw [ENNReal.ofReal_toReal ht] at hc
  obtain ⟨B,hB,hb⟩ := energy_square_lp hp hp3.le
  let J := lpNorm (fun _ : Torus3 => (1:ℝ)) p lebesgueTorus3
  have hJ : 0 ≤ J := lpNorm_nonneg
  let M := K+J+K*(1+C)+B*C
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨R,hR,h⟩ := potential_bound_of_radial_8A hp ht hM
  refine ⟨R,hR,?_⟩
  intro v g D W Q b f L E hL hLK hg hgK hB' hbK hD hd hW hw hwK hflo hr hQ hlo hhi
  obtain ⟨hmQ,hq⟩ := hb f Q hQ
  have hrad : ∀ᵐ x ∂lebesgueTorus3, v.val x ≤ g x+(1+L)/2-Q x/2 := by
    filter_upwards [hr,hw,hd] with x hx hw hd
    linarith only [hx,hw,(le_abs_self _).trans hd]
  have hi : (∫ x, g x ∂lebesgueTorus3) ≤ ‖T‖*K := by
    have ht' := T.le_opNorm (hg.toLp _)
    have hval : T (hg.toLp _) = (∫ x, g x ∂lebesgueTorus3) :=
      (integralTorus3CLM_apply p ht _).trans (integral_congr_ae hg.coeFn_toLp)
    rw [hval,Real.norm_eq_abs,Lp.norm_def,eLpNorm_congr_ae hg.coeFn_toLp,toReal_eLpNorm] at ht'
    exact ((le_abs_self _).trans ht').trans (mul_le_mul_of_nonneg_left hgK (norm_nonneg _))
  have hmass : (∫ x, Q x ∂lebesgueTorus3) ≤ A*(1+L) := by
    refine (conditional_mass_bound v g Q (hg.integrable hp) (hmQ.integrable hp) hrad).trans ?_
    have ht' : 2*‖T‖*K + torusVol ≤ A := by dsimp [A]; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht' (by positivity))
    linarith only [hi,mul_nonneg (mul_nonneg (norm_nonneg T) hK.le) hL]
  have hgs : MemLp (fun x => g x+s) p lebesgueTorus3 := hg.add (memLp_const _)
  have hgs' : 2*lpNorm (fun x => g x+s) p lebesgueTorus3 ≤ A := by
    have h' : lpNorm (fun x => g x+s) p lebesgueTorus3 ≤ lpNorm g p lebesgueTorus3 + Z :=
      lpNorm_add_le (g:=fun _ => s) hg hp
    dsimp only [A]
    linarith only [h',hgK,hK,hv,mul_nonneg (norm_nonneg T) hK.le]
  obtain ⟨hf,_,hE⟩ := hc v.val g b Q f s L E hL ((Lp.memLp _).mono_exponent hp2.le)
    (hg.mono_exponent hp2.le) hgs hgs' hB' (hbK.trans hKA) hflo hrad hQ hmass hlo
    (hhi.trans (by gcongr))
  have hdm : MemLp D p lebesgueTorus3 := (memLp_const ((1+L)/2)).mono'
    hD.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hd)
  have hD' : lpNorm D p lebesgueTorus3 ≤ J*(1+L) := by
    have hbound : ∀ᵐ x ∂lebesgueTorus3, ‖D x‖ ≤ (1+L) * ‖(fun _ : Torus3 => (1:ℝ)) x‖ := by
      filter_upwards [hd] with x hx
      rw [Real.norm_eq_abs,norm_one,mul_one]; linarith
    have h' := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g:=fun _ : Torus3 => (1:ℝ)) hdm.aestronglyMeasurable hbound p
    have hm : MemLp (fun _ : Torus3 => (1:ℝ)) p lebesgueTorus3 := memLp_const _
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top) h'
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_comm (1+L)] at hh
    exact hh
  have h1 : K ≤ M := by dsimp [M]; linarith only [hJ,mul_nonneg hK.le (by positivity : 0 ≤ 1+C),mul_nonneg hB hC.le]
  refine h v g D W Q L hL (hLK.trans (mul_le_mul_of_nonneg_right h1
    (by linarith [Real.log_nonneg (show 1 ≤ 2+‖v‖ by linarith [norm_nonneg v])]))) hr hg hdm hW
    (hgK.trans h1) ?_ ?_ ?_
  · have hj : J ≤ M := by
      dsimp [M]
      linarith only [hK,mul_nonneg hK.le (by positivity : 0 ≤ 1+C),mul_nonneg hB hC.le]
    exact hD'.trans (mul_le_mul_of_nonneg_right hj (by positivity))
  · have h1' : 1 ≤ 1+L := by linarith
    have h4 : 1+E ≤ (1+C)*(1+L)^4 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1' (by norm_num : 2 ≤ 4)) hC.le
      linarith only [hh,hE,one_le_pow₀ (n:=4) h1']
    refine (hwK.trans (mul_le_mul_of_nonneg_left h4 hK.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [mul_nonneg hB hC.le]) (by positivity)
  · refine (hq.trans (mul_le_mul_of_nonneg_left hf hB)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [mul_nonneg hK.le (by positivity : 0 ≤ 1+C)]) (by positivity)

set_option maxHeartbeats 1200000 in
/-- Uniform bound following from the full normalized field equation.
The Hilbert space, spectral multiplicity, and cutoff are quantified after R. -/
theorem uniform_fiber_estimate_8A {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    {K : ℝ} (hK : 0 < K) (s : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : NonnegSelfAdjointWithSqrt H) (u : PeriodicH2 H) (Au D W z : Lp H 2 haarTorus3)
      (f : PeriodicH1Real) (g : Torus3 → ℝ) (d : Fin 3 → Torus3 → ℝ) (L : ℝ),
      let Q := conditionalEnergy u z
      let b x := ∑ i, (d i x)^2
      let T := u.negLaplacian + (2:ℂ) • Au
      let Wbar x := (⟪u.toL2 x,W x⟫_ℂ).re
      0 ≤ L → L ≤ K*(1+Real.log (2+‖v‖)) →
      MemLp g p lebesgueTorus3 → lpNorm g p lebesgueTorus3 ≤ K →
      MemLp b p lebesgueTorus3 → lpNorm b p lebesgueTorus3 ≤ K →
      (∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) →
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x) →
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.sqrtOp.domain, A.sqrtOp ⟨_,d⟩ = z x) →
      (∀ᵐ x ∂haarTorus3, ‖D x‖ ≤ (1+L)/2) →
      (∫ x, ‖W x‖^2 ∂lebesgueTorus3) ≤ K →
      MemLp Wbar p lebesgueTorus3 → (∀ᵐ x ∂lebesgueTorus3, 0 ≤ Wbar x) →
      lpNorm Wbar p lebesgueTorus3 ≤ K*(∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) →
      (∀ φ : PeriodicH1 ℂ, -s * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      (∀ᵐ x ∂haarTorus3, T x = ((2*(g x-v.val x):ℝ):ℂ) • u.toL2 x +
        (∑ i, (d i x:ℂ) • u.d1 i x) + (2:ℂ) • D x - (2:ℂ) • W x) →
      (⇑f.toL2 =ᵐ[lebesgueTorus3] fun x => Real.sqrt (Q x)) →
      (∑ j, ‖f.d1 j‖^2) + (∫ x, Q x^2 ∂lebesgueTorus3)/4 ≤ torusVol*‖T‖^2 →
      ‖v‖ ≤ R := by
  let M := 3*torusVol+12*K
  have hv : 1 ≤ torusVol := by
    unfold torusVol
    exact one_le_pow₀ (by linarith [Real.two_le_pi])
  have hM : 0 < M := by dsimp [M]; linarith
  have hkm : K ≤ M := by dsimp [M]; linarith
  obtain ⟨R,hR,h⟩ := uniform_radial_estimate_8A hp2 hp3 hM s
  refine ⟨R,hR,?_⟩
  intro v H _ _ _ A u Au D W z f g d L Q b T Wbar hL hLK hg hgK hb hbK hu hAu hz hD hW hw hw0 hwK hfloor he hf hq
  let B x := ∑ i, (d i x:ℂ) • u.d1 i x
  let Dbar x := (⟪u.toL2 x,D x⟫_ℂ).re
  have hd := drift_control_8A u z hu d
  obtain ⟨hr,hs⟩ := theorem_8A_u_H2_bound A u Au z hu hAu hz v.val g B D W
    (hd.mono fun _ hx => hx.1) he
  have hQ : ∀ᵐ x ∂lebesgueTorus3, f.toL2 x^2 = Q x := by
    filter_upwards [hf] with x hx
    rw [hx,Real.sq_sqrt (conditionalEnergy_nonneg _ _ _)]
  have hdm : MemLp Dbar 2 lebesgueTorus3 := by
    have hm : MemLp Dbar 2 haarTorus3 := (Lp.memLp D).norm.mono'
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u.toL2).inner (Lp.aestronglyMeasurable D))) (by
      filter_upwards [hu] with x hx
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hx,one_mul])))
    exact hm.smul_measure ENNReal.ofReal_ne_top
  have hd' : ∀ᵐ x ∂lebesgueTorus3, |Dbar x| ≤ (1+L)/2 := by
    apply Measure.ae_smul_measure
    filter_upwards [hu,hD] with x hx hy
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rwa [hx,one_mul]))
  have hm : MemLp ((3:ℝ) • b) p lebesgueTorus3 := hb.const_smul _
  have hm' : lpNorm ((3:ℝ) • b) p lebesgueTorus3 ≤ M := by
    rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg (by norm_num)]
    dsimp only [M]
    linarith only [hv,hK,hbK]
  have hn : lpNorm Wbar p lebesgueTorus3 ≤ M*(1+torusVol*‖T‖^2) := by
    have ht : 1+‖T‖^2 ≤ 1+torusVol*‖T‖^2 := by
      gcongr; exact le_mul_of_one_le_left (sq_nonneg _) hv
    refine (hwK.trans (mul_le_mul_of_nonneg_left hs hK.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (by dsimp only [M]; linarith : K*2 ≤ M) ht (by positivity) hM.le
  refine h v g Dbar Wbar Q ((3:ℝ) • b) f L (torusVol*‖T‖^2) hL (hLK.trans
    (mul_le_mul_of_nonneg_right hkm (by linarith [Real.log_nonneg (show 1 ≤ 2+‖v‖ by linarith [norm_nonneg v])])))
    hg (hgK.trans hkm) hm hm' hdm hd' hw hw0 hn hfloor (hr.mono fun _ hx => hx.1) hQ hq ?_
  obtain ⟨_,_,h2⟩ := energy_square_lp (p:=2) one_le_two (by norm_num)
  apply tangential_integrated_8A T W _ Q (hm.mono_exponent hp2.le) (h2 f Q hQ).1 hK.le hL hW
  filter_upwards [hr,Measure.ae_smul_measure hd (ENNReal.ofReal torusVol),
    Measure.ae_smul_measure hD (ENNReal.ofReal torusVol)] with x hx hd hD
  have hu' : ‖B x‖^2 ≤ b x * Q x := hd.2
  change ‖T x‖^2 ≤ Q x^2 + (3*b x)*Q x + 3*(1+L)^2 + 12*‖W x‖^2
  have ht : ‖T x‖^2 ≤ Q x^2 + 3*‖B x‖^2 + 12*‖D x‖^2 + 12*‖W x‖^2 := hx.2.2
  linarith only [hu',ht,pow_le_pow_left₀ (norm_nonneg _) hD 2]


set_option maxHeartbeats 1500000 in
theorem physical_interaction_expectation_8A13 {n q : ℕ} {I : Type} [Countable I]
    (t : I → ℝ) (ψ : I → H2AsTorus (n+1) q) (r : C(Torus3,ℝ))
    (u : PeriodicH2 (ActiveFiberH I n q)) (W : Lp (ActiveFiberH I n q) 2 haarTorus3)
    (hu : ∀ᵐ x ∂haarTorus3, ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
      (u.toL2 x (a,σ)).val Z τ = ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / r x:ℝ):ℂ) *
        H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (hW : ∀ᵐ x ∂haarTorus3, ∀ i, ∃ z : L2Torus3N n q,
      W x i = (antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto z ∧
        ∀ᵐ Y ∂lebesgueTorus3N n, z Y =
          ((lam * ∑ j, w.shifted (x-Y j):ℝ):ℂ) • (u.toL2 x i).val Y) :
    let Wbar x := (⟪u.toL2 x,W x⟫_ℂ).re
    MemLp Wbar p lebesgueTorus3 ∧ (∀ᵐ x ∂lebesgueTorus3, 0 ≤ Wbar x) ∧
      lpNorm Wbar p lebesgueTorus3 ≤ (lam * n * sliceEmbeddingConstant^2 *
        lpNorm w.shifted p lebesgueTorus3) * (∑' k, (1+freqSq k)^2 * ‖fourierCoeff3 u.toL2 k‖^2) := by
  intro Wbar
  let Z a := H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a)
  let c (a : I) x := ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / r x:ℝ):ℂ)
  let F (i : I × Fin q) x Y := c i.1 x • fixedSpin i.2 (Z i.1 ((torusSplit 0).symm (x,Y)))
  have hF i : AEStronglyMeasurable (Function.uncurry (F i)) (lebesgueTorus3.prod (lebesgueTorus3N n)) := by
    have hc : Measurable (c i.1) := Complex.continuous_ofReal.measurable.comp
      (measurable_const.div r.continuous.measurable)
    have hz := (Lp.stronglyMeasurable (Z i.1)).comp_measurable (torusSplit 0).symm.measurable
    exact ((hc.comp measurable_fst).stronglyMeasurable.smul
      ((fixedSpin i.2).continuous.comp_stronglyMeasurable hz)).aestronglyMeasurable
  have hrep (i : I × Fin q) : ∀ᵐ x ∂haarTorus3, ∀ᵐ Y ∂lebesgueTorus3N n,
      F i x Y = (u.toL2 x i).val Y := by
    filter_upwards [hu] with x hx
    filter_upwards [hx i.1 i.2] with Y hY
    ext τ
    exact (hY τ).symm
  have he := active_pair_radial u W w lam hlam F hrep hW
  have he' := he.mono fun _ hx => hx.2
  obtain ⟨hm,hb⟩ := active_pair_expectation_8A13 u hp hp3 w lam hlam F hF hrep
  refine ⟨hm.ae_eq (EventuallyEq.symm he'),he.mono fun _ hx => hx.1,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (show Wbar =ᵐ[lebesgueTorus3] _ from he'),toReal_eLpNorm]
  exact hb.trans_eq (by ring)


set_option maxHeartbeats 3000000 in
/-- Assemble the scalar spin equations into the full Hilbert-valued equation.
The interaction is simultaneously identified in every component. -/
theorem active_expanded_equation_8A7 {n q : ℕ} {I : Type} [Countable I]
    (t e : I → ℝ) (ψ : I → H2AsTorus (n+1) q)
    (v w : Torus3 → ℝ) (lam s : ℝ) (Y : I → L2Torus3N (n+1) q)
    (f : PeriodicH2 ℂ) (r g : Torus3 → ℝ) (b : Fin 3 → Torus3 → ℝ)
    (hr : ∀ x, 0 < r x)
    (hf : ∀ᵐ x ∂haarTorus3, f.toL2 x = (r x:ℂ) ∧
      (∀ i, f.d1 i x = ((r x * b i x/2:ℝ):ℂ)) ∧ f.negLaplacian x = ((-2 * r x * g x:ℝ):ℂ))
    (u : PeriodicH2 (ActiveFiberH I n q)) (Au D W : Lp (ActiveFiberH I n q) 2 haarTorus3)
    (hu : ∀ᵐ x ∂haarTorus3, ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
      (u.toL2 x (a,σ)).val Z τ = ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / r x:ℝ):ℂ) *
        H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ))
    (hY : ∀ a, ∀ᵐ X ∂lebesgueTorus3N (n+1), Y a X =
      ((lam * ∑ j : Fin n, w (X 0-X j.succ):ℝ):ℂ) • H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) X)
    (he : ∀ a, ∃ d : H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a) ∈ (periodicHamiltonianWithPair (n+1) q v w lam).domain,
      periodicHamiltonianWithPair (n+1) q v w lam ⟨_,d⟩ = (e a:ℂ) • H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a))
    (ha : ∀ᵐ x ∂haarTorus3, ∀ i, ∃ d : u.toL2 x i ∈ (periodicHamiltonianWithPair n q v w lam).domain,
      Au x i = (s:ℂ) • u.toL2 x i + periodicHamiltonianWithPair n q v w lam ⟨_,d⟩)
    (hD : ∀ᵐ x ∂haarTorus3, ∀ i, D x i = ((e i.1+s:ℝ):ℂ) • u.toL2 x i)
    (hW : ∀ᵐ x ∂haarTorus3, ∀ i, (W x i).val =
      ((Real.sqrt (((n+1:ℕ):ℝ)*t i.1) / r x:ℝ):ℂ) •
        ((antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto
          (spinSliceComponent i.2 (outerWave n q (Y i.1) x))).val) :
    (∀ᵐ x ∂haarTorus3, (u.negLaplacian + (2:ℂ) • Au : Lp (ActiveFiberH I n q) 2 haarTorus3) x =
      ((2*(g x-v x):ℝ):ℂ) • u.toL2 x + (∑ j, (b j x:ℂ) • u.d1 j x) +
        (2:ℂ) • D x - (2:ℂ) • W x) ∧
    ∀ᵐ x ∂haarTorus3, ∀ i, ∃ z : L2Torus3N n q,
      W x i = (antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto z ∧
        ∀ᵐ Z ∂lebesgueTorus3N n, z Z =
          ((lam * ∑ j, w (x-Z j):ℝ):ℂ) • (u.toL2 x i).val Z := by
  let P := lp.evalCLM ℂ (fun _ : I × Fin q => L2AsTorus n q) 2
  let S := (antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto
  let c (a : I) := ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / Real.sqrt torusVol:ℝ):ℂ)
  let Z (i : I × Fin q) (x : Torus3) := ((Real.sqrt (((n+1:ℕ):ℝ)*t i.1) / r x:ℝ):ℂ) •
    spinSliceComponent i.2 (outerWave n q (Y i.1) x)
  have hs (i : I × Fin q) := conditional_spin_column i.2 (ψ i.1) (Y i.1) (fun x => u.toL2 x i)
    (t i.1) r hr w lam (hu.mono fun _ h => h i.1 i.2) (hY i.1)
  have hw : ∀ᵐ x ∂haarTorus3, ∀ i, W x i = S (Z i x) := by
    filter_upwards [hW] with x hx i
    unfold Z
    rw [map_smul]
    exact Subtype.ext (hx i)
  have hcol (i : I × Fin q) := expanded_conditional_column (P i) v w lam s (e i.1)
    (c i.1) u Au _ f r g b hr hf (spin_eigenstate_disintegration i.2 v w lam (e i.1)
      (ψ i.1) (he i.1)) (ha.mono fun _ h => h i) (hs i).1 (Z i) (hs i).2
  constructor
  · filter_upwards [ae_all_iff.mpr hcol,hD,hw,Lp.coeFn_add u.negLaplacian ((2:ℂ) • Au),
      Lp.coeFn_smul (2:ℂ) Au] with x hc hd hw h₁ h₂
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply]
    apply lp.ext
    funext i
    change P i (u.negLaplacian x + (2:ℂ) • Au x) = P i (((2*(g x-v x):ℝ):ℂ) • u.toL2 x +
      (∑ j, (b j x:ℂ) • u.d1 j x) + (2:ℂ) • D x - (2:ℂ) • W x)
    simp only [map_add,map_sub,map_smul]
    rw [show P i (D x) = _ from hd i,show P i (W x) = _ from hw i]
    exact hc i
  · filter_upwards [hw,ae_all_iff.mpr fun i => (hs i).2] with x hw hz i
    exact ⟨Z i x,hw i,hz i⟩

private theorem choose_conditional_cutoff {K A r : ℝ} (hK : 0 < K) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (s : ℝ) :
    let t := 1 + Real.log (2+r)
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ (4*K + 2*(1+A+s^2))*t ∧
      Real.sqrt (2*((K*t)^2 + A) + 2*s^2) ≤ (1+L)/2 := by
  intro t
  have ht : 1 ≤ t := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have ht' : 0 < t := by linarith
  let L := (4*K+2*(1+A+s^2))*t
  have hl : 0 < L := by dsimp [L]; positivity
  refine ⟨L,hl.le,le_rfl,?_⟩
  have h : 2*(K*t)+(1+A+s^2) ≤ (1+L)/2 := by
    dsimp only [L]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+A+s^2 by positivity)]
  refine le_trans ?_ h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_nonneg (A+s^2),sq_nonneg (K*t),mul_nonneg (mul_nonneg hK.le ht'.le)
    (show 0 ≤ 1+A+s^2 by positivity),sq_nonneg (s^2)]

private theorem uniform_slice_cutoff_ground {I : Type} (m : I → ℝ)
    {e K r : ℝ} (hK : 0 ≤ K) (he : |e| ≤ K) (hr : 0 ≤ r) (hm : ∀ a, 0 ≤ m a) :
    (∑' a, e^2 * m a) ≤ (K * (1+Real.log (2+r)))^2 * (∑' a, m a) + 1 := by
  have hl := Real.log_nonneg (by linarith : 1 ≤ 2+r)
  have h := he.trans (le_mul_of_one_le_right hK (le_add_of_nonneg_right hl))
  have hh := pow_le_pow_left₀ (abs_nonneg e) h 2
  rw [sq_abs] at hh
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_right hh (tsum_nonneg hm)).trans (le_add_of_nonneg_right one_pos.le)

private theorem enlarge_slice_cutoff {I : Type} (e m : I → ℝ)
    {G a b K r : ℝ} (hG : 0 ≤ G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : G+a+b ≤ K) (hr : 0 ≤ r) (hm : ∀ i, 0 ≤ m i)
    (h : ∑' i, e i^2 * m i ≤ (G+a+b*Real.log (2+r))^2 * (∑' i, m i) + 1) :
    ∑' i, e i^2 * m i ≤ (K * (1+Real.log (2+r)))^2 * (∑' i, m i) + 1 := by
  have hl := Real.log_nonneg (by linarith : 1 ≤ 2+r)
  have hh : G+a+b*Real.log (2+r) ≤ K*(1+Real.log (2+r)) := by
    nlinarith only [hK,hb,mul_le_mul_of_nonneg_right (show b ≤ K by linarith) hl]
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hh 2) (tsum_nonneg hm)) _)


set_option synthInstance.maxHeartbeats 300000 in
private theorem conditional_action {I : Type} [DecidableEq I] {n q : ℕ}
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (s : ℝ)
    (hf : ∀ x : (periodicHamiltonianWithPair n q v.val w.shifted lam).domain,
      -s * ‖(x : L2AsTorus n q)‖^2 ≤
        (⟪(x : L2AsTorus n q),periodicHamiltonianWithPair n q v.val w.shifted lam x⟫_ℂ).re) :
    let A := fiberOp_of_nonneg (shiftedPairSpectralDecomp n q hp2 hp3 v w lam hlam) s hf (I × Fin q)
    ∀ (u : PeriodicH2 (ActiveFiberH I n q)) (Au : Lp (ActiveFiberH I n q) 2 haarTorus3),
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x) →
      ∀ᵐ x ∂haarTorus3, ∀ i, ∃ d : u.toL2 x i ∈ (periodicHamiltonianWithPair n q v.val w.shifted lam).domain,
        Au x i = (s:ℂ) • u.toL2 x i + periodicHamiltonianWithPair n q v.val w.shifted lam ⟨_,d⟩ := by
  intro A u Au hAu
  have hself := (shifted_spectator_action n q hp2 hp3 v w lam hlam s).1
  filter_upwards [hAu] with x hx i
  obtain ⟨d,hd⟩ := hx
  have h := fiberOp_of_nonneg_shiftedHamiltonian
    (shiftedPairSpectralDecomp n q hp2 hp3 v w lam hlam) s hf (I × Fin q) hself (u.toL2 x)
  obtain ⟨hi,he⟩ := h.2 d i
  exact ⟨hi,(congrArg (fun y : ActiveFiberH I n q => y i) hd.symm).trans he⟩


set_option maxHeartbeats 12500000 in
private theorem potential_of_columns (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    {M c K : ℝ} (hM : 0 < M) (hc : 0 < c) (hK : 0 < K) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) → ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
      (∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      let r x := Real.sqrt (ρ.contRep hp2 x)
      let s := (n:ℝ)*C
      ∀ (I : Type) [Countable I] (t e : I → ℝ) (ψ : I → H2AsTorus (n+1) q) (Y : I → L2Torus3N (n+1) q)
        (A : NonnegSelfAdjointWithSqrt (ActiveFiberH I n q))
        (u : PeriodicH2 (ActiveFiberH I n q)) (D W : Lp (ActiveFiberH I n q) 2 haarTorus3),
        (∀ᵐ x ∂haarTorus3, ‖u.toL2 x‖ = 1) → HasConditionalEnergyEstimate A u →
        (∀ᵐ x ∂haarTorus3, ‖D x‖ ≤ K*(1+Real.log (2+‖v‖))) →
        (∫ x, ‖W x‖^2 ∂lebesgueTorus3) ≤ K →
        ∀
          (_hu : ∀ᵐ x ∂haarTorus3, ∀ a σ, ∀ᵐ Z ∂lebesgueTorus3N n, ∀ τ,
      (u.toL2 x (a,σ)).val Z τ = ((Real.sqrt (((n+1:ℕ):ℝ)*t a) / r x:ℝ):ℂ) *
        H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) ((torusSplit 0).symm (x,Z)) ((0:Fin (n+1)).insertNth σ τ))
          (_hY : ∀ a, ∀ᵐ X ∂lebesgueTorus3N (n+1), Y a X =
      ((lam * ∑ j : Fin n, w.shifted (X 0-X j.succ):ℝ):ℂ) • H2AsTorus.toL2 (N:=n+1) (q:=q) (ψ a) X)
          (_he : ∀ a, ∃ d : H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a) ∈ (periodicHamiltonianWithPair (n+1) q v.val w.shifted lam).domain,
      periodicHamiltonianWithPair (n+1) q v.val w.shifted lam ⟨_,d⟩ = (e a:ℂ) • H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a))
          (_ha : ∀ (Au : Lp (ActiveFiberH I n q) 2 haarTorus3),
      (∀ᵐ x ∂haarTorus3, ∃ d : u.toL2 x ∈ A.op.domain, A.op ⟨_,d⟩ = Au x) →
      ∀ᵐ x ∂haarTorus3, ∀ i, ∃ d : u.toL2 x i ∈ (periodicHamiltonianWithPair n q v.val w.shifted lam).domain,
      Au x i = (s:ℂ) • u.toL2 x i + periodicHamiltonianWithPair n q v.val w.shifted lam ⟨_,d⟩)
          (_hD : ∀ᵐ x ∂haarTorus3, ∀ i, D x i = ((e i.1+s:ℝ):ℂ) • u.toL2 x i)
          (_hW : ∀ᵐ x ∂haarTorus3, ∀ i, (W x i).val =
      ((Real.sqrt (((n+1:ℕ):ℝ)*t i.1) / r x:ℝ):ℂ) •
        ((antisymmetricL2TorusSubspace ℂ n q).toSubmodule.orthogonalProjectionOnto
          (spinSliceComponent i.2 (outerWave n q (Y i.1) x))).val), ‖v‖ ≤ R := by
  let hp : 1 ≤ p := le_trans (by norm_num) hp2.le
  have coeff := density_coefficients_8A hp2 hp3 hM hc
  let G := coeff.choose
  have hG : 0 < G := coeff.choose_spec.1
  have hcoeff := coeff.choose_spec.2 (N:=n+1)
  let J := lam * n * sliceEmbeddingConstant^2 * lpNorm w.shifted p lebesgueTorus3
  have hJ : 0 ≤ J := mul_nonneg (mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg _)) (sq_nonneg _)) lpNorm_nonneg
  let P := G+J+2*K
  have hP : 0 < P := add_pos (add_pos_of_pos_of_nonneg hG hJ) (by positivity)
  have hGP : G ≤ P := by dsimp only [P]; linarith
  have hJP : J ≤ P := by dsimp only [P]; linarith
  have hKP : 2*K ≤ P := by dsimp only [P]; linarith
  have est := uniform_fiber_estimate_8A hp2 hp3 hP C
  have h := est.choose_spec.2
  refine ⟨est.choose,est.choose_spec.1,?_⟩
  intro v ρ hρ hρM hρc hfloor r s I _ t e ψ Y A u D W hu hA hd hw hu' hY he ha hD hW
  unfold HasConditionalEnergyEstimate at hA
  let Au := hA.choose
  let z := hA.choose_spec.choose
  let F := hA.choose_spec.choose_spec.choose_spec.choose
  have hdata := hA.choose_spec.choose_spec.choose_spec.choose_spec
  have hAu := hdata.1
  have hz := hdata.2.1
  have hF := hdata.2.2.2.1
  have hgrad := hdata.2.2.2.2.2
  have amp := DensityConeWPlus.exists_sqrt_H2 hρ
  let f := amp.choose
  have hf := amp.choose_spec
  let d (i : Fin 3) (x : Torus3) := ρ.d1 i x / ρ.contRep hp2 x
  let b x := ρ.gradNormSq x / (ρ.contRep hp2 x)^2
  let g x := (∑ i, ρ.d2 i i x) / (4*ρ.contRep hp2 x) - b x/8
  have hr x : 0 < r x := Real.sqrt_pos.mpr (hc.trans_le (hρc.trans
    (csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩)))
  have hdb : (fun x => ∑ i, (d i x)^2) = b := by
    funext x
    simp only [d,b,div_pow,PeriodicW2p.gradNormSq,Finset.sum_div]
  have hco := hcoeff ρ hρ hρM hρc
  have hb := hco.1
  have hg := hco.2.1
  have hb' := hco.2.2.1
  have hg' := hco.2.2.2
  have heq := active_expanded_equation_8A7 t e ψ v.val w.shifted lam s Y f r g d
    hr hf u Au D W hu' hY he (ha Au hAu) hD hW
  have hex := heq.1
  have hw' := heq.2
  let r' : C(Torus3,ℝ) := ⟨r,Real.continuous_sqrt.comp (ρ.contRep hp2).continuous⟩
  have marginal := physical_interaction_expectation_8A13 t ψ r' u W hu' hp hp3 w lam hlam hw'
  have hm := marginal.1
  have hn := marginal.2.1
  have hbound := marginal.2.2
  let a := 1+Real.log (2+‖v‖)
  have ha' : 0 ≤ a := add_nonneg one_pos.le (Real.log_nonneg (by linarith [norm_nonneg v]))
  refine h v (ActiveFiberH I n q) A u Au D W z F g d (2*K*a) (by positivity) (mul_le_mul_of_nonneg_right hKP ha')
    hg (hg'.trans hGP) ?_ ?_ hu hAu hz ?_ (hw.trans (by linarith)) hm hn
    (hbound.trans (mul_le_mul_of_nonneg_right hJP (tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    hfloor hex hF hgrad
  · rw [hdb]; exact hb
  · rw [hdb]; exact hb'.trans hGP
  · filter_upwards [hd] with x hx
    change ‖D x‖ ≤ K*a at hx
    linarith only [hx]

set_option maxHeartbeats 10200000 in
set_option synthInstance.maxHeartbeats 300000 in
private theorem potential_of_ensemble (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    {M c K C : ℝ} (hM : 0 < M) (hc : 0 < c) (hK : 0 < K) (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) → ‖ρ‖ ≤ M → c ≤ sInf (Set.range (ρ.contRep hp2)) →
      (∀ φ : PeriodicH1 ℂ, -C * ‖φ.toL2‖^2 ≤ (1/2:ℝ) * (∑ i, ‖φ.d1 i‖^2) +
        ∫ x, v.val x * ‖φ.toL2 x‖^2 ∂lebesgueTorus3) →
      ∀ (Γ : PeriodicEnsemble n q) (ψ : Γ.index → H2AsTorus (n+1) q) (e : Γ.index → ℝ),
        ensembleKinetic Γ ≤ C →
        (∀ a, Γ.state a = H2AsTorus.toH1As (N:=n+1) (q:=q) (ψ a)) →
        (∀ a, ∃ d : H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a) ∈
          (periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam).domain,
          periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam ⟨_,d⟩ =
            (e a:ℂ) • H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)) →
        Summable (fun a => Γ.weight a * (1+e a^2) * ‖ψ a‖^2) →
        ((fun x => ∑' a, Γ.weight a * periodicDensity (H2AsTorus.toL2As (N:=n+1) (q:=q) (ψ a)) x)
          =ᵐ[lebesgueTorus3] ρ.toLp) →
        (∀ x, let m a := Γ.weight a * ‖sliceH2 (ψ a).val x‖^2
              ∑' a, e a^2 * m a ≤ (K*(1+Real.log (2+‖v‖)))^2 * (∑' a, m a) + 1) →
        ‖v‖ ≤ R := by
  classical
  let s := (n:ℝ)*C
  let S := -(lam * ((n+1).choose 2:ℝ) * w.lowerBound)
  let N := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have pair := normalized_first_pair_8A8 n q w lam hc
  let B := pair.choose
  have hB : 0 ≤ B := pair.choose_spec.1
  have hW := pair.choose_spec.2
  let P := B*(1+2*C) + 1 + (4*K + 2*(1+N/c+(S+s)^2))
  have hP : 0 < P := by dsimp only [P]; positivity
  have cols := potential_of_columns n q hp2 hp3 w hlam hM hc hP C
  have h := cols.choose_spec.2
  refine ⟨cols.choose,cols.choose_spec.1,?_⟩
  intro v ρ hρ hρM hρc hfloor Γ ψ e hkin hstate he hs hm hcut
  let I := {a // 0 < Γ.weight a}
  let spec := periodicSpectralDecomp n q hp2.le hp3 v w lam hlam
  let L := 1+Real.log (2+‖v‖)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith [norm_nonneg v]))
  have hlow x := hρc.trans (csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨x,rfl⟩)
  have hs' : Summable (fun a => Γ.weight a * ‖ψ a‖^2) := by
    refine hs.of_nonneg_of_le (fun a => mul_nonneg (Γ.weight_nonneg a) (sq_nonneg _)) ?_
    intro a
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Γ.weight_nonneg a)
      (le_add_of_nonneg_right (sq_nonneg _))) (sq_nonneg _)
  let hf := shifted_spectator_floor n q hp2.le hp3 v w lam hlam hfloor
  let A := fiberOp_of_nonneg (shiftedPairSpectralDecomp n q hp2.le hp3 v w lam hlam) s hf (I × Fin q)
  have energy := exists_conditional_energy_8A (n:=n) (q:=q) (ι:=Γ.index)
    Γ.weight Γ.weight_nonneg ψ hs' ρ hρ hm v w lam hlam hfloor
  let u := energy.choose
  have hu := energy.choose_spec.1
  have hA := energy.choose_spec.2
  have pairfield := hW Γ (ρ.contRep hp2) hlow
  let Y := pairfield.choose
  let Wu := pairfield.choose_spec.choose
  have hY := pairfield.choose_spec.choose_spec.1
  have hWu := pairfield.choose_spec.choose_spec.2.1
  have hWu' := pairfield.choose_spec.choose_spec.2.2
  have diag := conditional_diagonal_bound spec.basis Γ.weight e Γ.weight_nonneg ψ hs
    (ρ.contRep hp2) hc hlow (K*L) (S+s) hcut u hu
  let D := diag.choose_spec.choose
  have hD := diag.choose_spec.choose_spec.2.2.1
  have hD' := diag.choose_spec.choose_spec.2.2.2
  have hDlim : ∀ᵐ x ∂haarTorus3, ‖D x‖ ≤ P*L := by
    obtain ⟨a,_,ha,ha'⟩ := choose_conditional_cutoff hK (div_nonneg hN.le hc.le) (norm_nonneg v) (S+s)
    change a ≤ (4*K+2*(1+N/c+(S+s)^2))*L at ha
    change Real.sqrt (2*((K*L)^2+N/c)+2*(S+s)^2) ≤ _ at ha'
    have hpL : 1+(4*K+2*(1+N/c+(S+s)^2)) ≤ P := by
      dsimp only [P]
      linarith only [mul_nonneg hB (show 0 ≤ 1+2*C by positivity)]
    filter_upwards [hD'] with x hx
    exact hx.trans (ha'.trans (by
      linarith only [hL,ha,mul_le_mul_of_nonneg_right hpL (zero_le_one.trans hL),
        mul_nonneg hP.le (zero_le_one.trans hL)]))
  have hWlim : (∫ x, ‖Wu x‖^2 ∂lebesgueTorus3) ≤ P := by
    refine hWu'.trans ((mul_le_mul_of_nonneg_left (by gcongr : 1+2*ensembleKinetic Γ ≤ 1+2*C) hB).trans ?_)
    unfold P
    exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  refine h v ρ hρ hρM hρc hfloor I (fun a => Γ.weight a.val) (fun a => e a.val+S)
    (fun a => ψ a.val) (fun a => Y a.val) A u D Wu (hu.mono fun _ hx => hx.1) hA hDlim hWlim
    (hu.mono fun _ hx => hx.2) ?_ ?_ ?_ ?_ hWu
  · intro a
    have hya := hY a.val
    rw [hstate] at hya
    exact hya
  · intro a
    rw [periodicHamiltonian_shifted (n+1) q hp2.le hp3 v w lam hlam]
    exact eigenvector_add_constant _ _ _ S (he a.val)
  · exact conditional_action (I:=I) hp2.le hp3 v w lam hlam s hf u
  · filter_upwards [hD] with x hx i
    rw [hx,add_assoc]

private theorem majorant_index {a b : ℝ} (hb : 0 < b) :
    let m := ⌈max a b⁻¹⌉₊
    a ≤ (m:ℝ)+1 ∧ ((m:ℝ)+1)⁻¹ ≤ b := by
  intro m
  have h : max a b⁻¹ ≤ m := Nat.le_ceil _
  constructor
  · linarith [le_max_left a b⁻¹]
  · have h' : b⁻¹ ≤ (m:ℝ)+1 := by linarith [le_max_right a b⁻¹]
    exact (inv_anti₀ (inv_pos.mpr hb) h').trans_eq (inv_inv _)

set_option maxHeartbeats 2600000 in
/-- Theorem 8A(1): Zero-temperature pure-state and ensemble global `L^p_0` and `H^2((𝕋³)^N)` bound. -/
theorem theorem_8A_zero_temp
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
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
          Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹ := by
  classical
  have localBound (k : ℕ) : ∃ B : ℝ, ∀
      (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam)
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) → groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp →
      ‖ρ‖ ≤ (k:ℝ)+1 → ((k:ℝ)+1)⁻¹ ≤ sInf (Set.range (ρ.contRep hp2)) →
      ‖v‖ + Real.sqrt (∑' a, Γ.weight a * ‖Γ.stateH2 a‖^2) ≤ B := by
    have hk : 0 < (k:ℝ)+1 := by positivity
    have hc := inv_pos.mpr hk
    obtain ⟨C,hC,hform⟩ := ground_or_gibbs_uniform_form_bounds n q hq hp2 hp3 w hlam
      (show (0:ℝ)<1 by norm_num) hk hc
    obtain ⟨R,hR,hr⟩ := potential_of_ensemble n q hp2 hp3 w hlam hk hc
      (show 0 < C+1 by linarith) hC
    obtain ⟨D,hD,hd⟩ := groundEnsemble_H2_moment_bound n q hp2.le hp3 w lam hlam
    refine ⟨R+D*(1+R+C)^8,?_⟩
    intro v Γ ρ hρ hm hM hmin
    obtain ⟨Δ,_,hdens,htrace⟩ := Γ.exists_real_positive
    have hmatch := hdens.trans hm
    obtain ⟨hkin,_,_,hE,hfloor⟩ := hform v ρ Δ.toEnsemble hρ hM hmin hmatch (.inl ⟨Δ,rfl⟩)
    let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2.le) w.pot lam
    have hV : ‖v‖ ≤ R := by
      let := Δ.finite_index
      let : Fintype Δ.toEnsemble.index := Fintype.ofFinite Δ.index
      refine hr v ρ hρ hM hmin hfloor Δ.toEnsemble Δ.stateH2 (fun _ => E)
        hkin (fun _ => rfl) Δ.is_ground_eigen (hasSum_fintype _).summable hmatch ?_
      intro x
      exact uniform_slice_cutoff_ground (fun i => Δ.weight i * ‖sliceH2 (Δ.stateH2 i).val x‖^2)
        (by linarith : 0 ≤ C+1) (show |E| ≤ C+1 by exact hE.trans (by linarith))
        (norm_nonneg v) (fun i => mul_nonneg (Δ.weight_nonneg _) (sq_nonneg _))
    rw [← htrace]
    exact add_le_add hV ((hd v Δ).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add_right hV _) hE) 8) hD.le))
  choose B hB using localBound
  obtain ⟨Φ,hΦ,hm,hc,hb⟩ := exists_continuous_monotone_density_bound B
  refine ⟨Φ,fun M c _ _ => hΦ M c,fun _ _ _ _ _ ha _ hb => hm ha hb,hc.continuousOn,?_⟩
  intro v Γ ρ hρ hmatch
  have hmin : 0 < sInf (Set.range (ρ.contRep hp2)) := hρ.2
  obtain ⟨h₁,h₂⟩ := majorant_index (a:=‖ρ‖) hmin
  exact (hB _ v Γ ρ hρ hmatch h₁ h₂).trans (hb _ _ (norm_nonneg _) (inv_pos.mpr hmin).le)

set_option maxHeartbeats 2400000 in
/-- Theorem 8A(2): Uniform finite-temperature canonical Gibbs global `L^p_0` bound for `β ≥ β₀`. -/
theorem theorem_8A_finite_temp
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) :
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
        ‖v‖ ≤ Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹ := by
  have hq' : 0 < q := by omega
  have localBound (k : ℕ) : ∃ B : ℝ, ∀ (β : ℝ) (hβ : β₀ ≤ β)
      (v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ρ ∈ DensityConeWPlus p hp2 hp3 (n+1) →
      canonicalGibbsDensity n q hq' hp2.le hp3 w lam hlam β (hβ0.trans_le hβ) v =ᵐ[lebesgueTorus3] ρ.toLp →
      ‖ρ‖ ≤ (k:ℝ)+1 → ((k:ℝ)+1)⁻¹ ≤ sInf (Set.range (ρ.contRep hp2)) → ‖v‖ ≤ B := by
    have hk : 0 < (k:ℝ)+1 := by positivity
    have hc := inv_pos.mpr hk
    obtain ⟨C,hC,hform⟩ := ground_or_gibbs_uniform_form_bounds n q hq hp2 hp3 w hlam hβ0 hk hc
    obtain ⟨G,a,b,hG,ha,hb,hcut⟩ := canonicalGibbsState_slice_energy_bound n q hq' hp2 hp3 w hlam hβ0 hk hc
    obtain ⟨R,_,hr⟩ := potential_of_ensemble n q hp2 hp3 w hlam hk hc (show 0 < G+a+b by positivity) hC
    refine ⟨R,?_⟩
    intro β hβ v ρ hρ hm hM hmin
    let Γ := canonicalGibbsState n q hq' hp2.le hp3 w lam hlam β (hβ0.trans_le hβ) v
    obtain ⟨hkin,_,_,_,hfloor⟩ := hform v ρ Γ.toEnsemble hρ hM hmin hm (.inr ⟨β,hβ,rfl⟩)
    refine hr v ρ hρ hM hmin hfloor Γ.toEnsemble Γ.spec.eigvec Γ.spec.eigval hkin
      (fun _ => rfl) Γ.spec.eigen_eq (canonicalGibbs_energy_H2_summable Γ) hm ?_
    intro x
    exact enlarge_slice_cutoff Γ.spec.eigval (fun i => Γ.weight i * ‖sliceH2 (Γ.spec.eigvec i).val x‖^2)
      hG ha.le hb.le le_rfl (norm_nonneg v) (fun i => mul_nonneg (Γ.toEnsemble.weight_nonneg i) (sq_nonneg _))
      (hcut β hβ v ρ hρ hM hmin hm x)
  choose B hB using localBound
  obtain ⟨Φ,hΦ,hm,hc,hb⟩ := exists_continuous_monotone_density_bound B
  refine ⟨Φ,fun M c _ _ => hΦ M c,fun _ _ _ _ _ ha _ hb => hm ha hb,hc.continuousOn,?_⟩
  intro β hβ v ρ hρ hmatch
  have hmin : 0 < sInf (Set.range (ρ.contRep hp2)) := hρ.2
  obtain ⟨h₁,h₂⟩ := majorant_index (a:=‖ρ‖) hmin
  exact (hB _ β hβ v ρ hρ hmatch h₁ h₂).trans (hb _ _ (norm_nonneg _) (inv_pos.mpr hmin).le)

theorem theorem_8A_zero_temp_N
    (N : ℕ) (hN : 1 ≤ N) (q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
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
              Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹ := by
  cases N with
  | zero => omega
  | succ n => exact theorem_8A_zero_temp n q hq hp2 hp3 w hlam

theorem theorem_8A_finite_temp_N
    (N : ℕ) (hN : 1 ≤ N) (q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam β₀ : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 < β₀) :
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
            ‖v‖ ≤ Φ ‖ρ‖ (sInf (Set.range (ρ.contRep hp2)))⁻¹ := by
  cases N with
  | zero => omega
  | succ n => exact theorem_8A_finite_temp n q hq hp2 hp3 w hlam hβ0

end FormalChemPDE.Periodic
