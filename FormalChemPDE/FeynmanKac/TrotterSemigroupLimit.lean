module

public import FormalChemPDE.FeynmanKac.DiscreteTrotterBridge
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralCutoff
public import Mathlib.Analysis.Normed.Group.Tannery
import all FormalChemPDE.Periodic.PeriodicManyBody

@[expose] public section

noncomputable section

namespace FormalChemPDE.FeynmanKac

open FormalChemPDE.Periodic MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

set_option maxHeartbeats 1200000

local notation "Ω" => Torus3N 2
local notation "μ" => lebesgueTorus3N 2
local notation "𝓗" => L2ScalarTorus2
local notation "T" => scalarTwoBodyKinetic

def conjL2ScalarTorus2 (f : 𝓗) : 𝓗 := star f

/-! The common operator domain. -/

def scalarH2Inclusion : H2ScalarTorus2 →L[ℂ] 𝓗 :=
  scalarFourierTorus2.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (lp.diagonalCLM ⟨fun k => (↑(1 + torusFreqSq k : ℝ) : ℂ)⁻¹, memℓp_infty ⟨1, by
      rintro _ ⟨k,rfl⟩
      have hk := torusFreqSq_nonneg k
      dsimp only
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact inv_le_one_of_one_le₀ (by linarith)⟩⟩)

theorem scalarH2Inclusion_eq : ⇑scalarH2Inclusion = H2ScalarTorus2.toL2 := by
  funext u
  apply scalarFourierTorus2.injective
  ext k
  rw [H2ScalarTorus2.toL2_fourier]
  simp only [scalarH2Inclusion, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply]

private theorem scalarH2Inclusion_injective : Function.Injective scalarH2Inclusion := by
  intro u v h
  rw [scalarH2Inclusion_eq] at h
  ext k
  have he := congrArg (fun x => scalarFourierTorus2 x k) h
  simp only [H2ScalarTorus2.toL2_fourier] at he
  exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (by linarith [torusFreqSq_nonneg k]))) he

theorem isCompactOperator_scalarH2 : IsCompactOperator scalarH2Inclusion := by
  unfold scalarH2Inclusion
  refine IsCompactOperator.clm_comp (lp.isCompactOperator_diagonalCLM _ ?_)
    scalarFourierTorus2.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hs := H2As_to_L2As_singular_summable 2 1 (r := 4) (by norm_num)
  refine (hs.tendsto_cofinite_zero.rpow_const_nhds_zero (p := 1/4) (by norm_num)).congr ?_
  intro k
  have hk := torusFreqSq_nonneg k
  change ( (1 + torusFreqSq k) ^ (-(4:ℝ)) ) ^ ((1:ℝ)/4) = ‖(↑(1 + torusFreqSq k : ℝ) : ℂ)⁻¹‖
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    ← Real.rpow_mul (by linarith), show -(4:ℝ) * (1/4) = -1 by norm_num, Real.rpow_neg_one]

private theorem compact_of_domain {A : 𝓗 →ₗ.[ℂ] 𝓗} (hA : IsSelfAdjoint A)
    (hd : ∀ x, x ∈ A.domain ↔ x ∈ Set.range H2ScalarTorus2.toL2) : A.HasCompactResolvent := by
  let R := A.resolvent Complex.I
  let e := LinearEquiv.ofInjective scalarH2Inclusion.toLinearMap scalarH2Inclusion_injective
  have hr (x) : R x ∈ scalarH2Inclusion.toLinearMap.range := by
    change R x ∈ Set.range scalarH2Inclusion
    rw [scalarH2Inclusion_eq]
    exact (hd _).mp (LinearPMap.resolvent_mem_domain hA.I_mem_resolventSet x)
  let L := e.symm.toLinearMap.comp (R.toLinearMap.codRestrict _ hr)
  have he (x) : scalarH2Inclusion (L x) = R x := congrArg Subtype.val (e.apply_symm_apply ⟨_,hr x⟩)
  have hg : IsClosed (L.graph : Set (𝓗 × H2ScalarTorus2)) := by
    have eq : (L.graph : Set (𝓗 × H2ScalarTorus2)) = {u | R u.1 = scalarH2Inclusion u.2} := by
      ext u
      change u.2 = L u.1 ↔ R u.1 = scalarH2Inclusion u.2
      rw [← he, scalarH2Inclusion_injective.eq_iff, eq_comm]
    rw [eq]
    exact isClosed_eq (R.continuous.comp continuous_fst) (scalarH2Inclusion.continuous.comp continuous_snd)
  refine LinearPMap.hasCompactResolvent_def.mpr ⟨Complex.I, hA.I_mem_resolventSet, ?_⟩
  change IsCompactOperator R
  rw [← funext he]
  exact isCompactOperator_scalarH2.comp_clm (ContinuousLinearMap.ofIsClosedGraph hg)

def scalarPotentialOp (V : Ω → ℝ) : 𝓗 →ₗ.[ℂ] 𝓗 :=
  potentialMultiplication μ (fun x => (V x : ℂ))

private theorem mult_ae {V : Ω → ℝ} (x : (scalarPotentialOp V).domain) :
    ∀ᵐ y ∂μ, scalarPotentialOp V x y = (V y : ℂ) * (x : 𝓗) y :=
  potentialMultiplication_apply_ae _ _ x

private theorem relative_mono {V W : Ω → ℝ} (hW : Measurable W)
    (hle : ∀ x, |W x| ≤ |V x|) {a : ℝ} (h : (scalarPotentialOp V).IsRelativelyBounded T a (1/4)) :
    (scalarPotentialOp W).IsRelativelyBounded T a (1/4) := by
  have hb (x : 𝓗) (y : Ω) : ‖(W y : ℂ) * x y‖ ≤ ‖(V y : ℂ) * x y‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hle y) (norm_nonneg _)
  have hd : scalarTwoBodyKinetic.domain ≤ (scalarPotentialOp W).domain := by
    intro x hx
    apply (potentialMultiplication_mem_iff _ _ _).mpr
    refine ((potentialMultiplication_mem_iff _ _ _).mp (h.domain_le hx)).mono ?_
      (Eventually.of_forall (hb x))
    exact (hW.complex_ofReal.mul (Lp.stronglyMeasurable x).measurable).aestronglyMeasurable
  refine ⟨hd, fun x => le_trans (Lp.norm_le_norm_of_ae_le ?_) (h.norm_apply_le x)⟩
  filter_upwards [mult_ae (V := W) ⟨x,hd x.property⟩,
    mult_ae (V := V) ⟨x,h.domain_le x.property⟩] with y hy hz
  rw [hy,hz]
  exact hb x y

private theorem lower_of_relative {V : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : (scalarPotentialOp V).IsRelativelyBounded T a (1/4)) (x : (T + scalarPotentialOp V).domain) :
    -((4*a+1)/2) * ‖(x : 𝓗)‖^2 ≤ (⟪(x : 𝓗),(T + scalarPotentialOp V) x⟫_ℂ).re := by
  have ht : ∀ t : scalarTwoBodyKinetic.domain, 0 ≤ (⟪(t : 𝓗),T t⟫_ℂ).re :=
    NonnegSelfAdjointWithSqrt.unitaryConj_nonneg scalarFourierTorus2.symm _
      (Diagonal.diagOp_nonneg (fun k : TorusMode 2 => torusFreqSq k / 2)
        (fun k => div_nonneg (torusFreqSq_nonneg k) (by norm_num)))
  let y : scalarTwoBodyKinetic.domain := ⟨x,x.property.1⟩
  have hl := form_lower_from_relative_bound scalarTwoBodyKinetic_isSelfAdjoint ht
    (potentialMultiplication_isFormalAdjoint _ _) ha h y
  change _ ≤ (⟪(y : 𝓗), T y + scalarPotentialOp V ⟨y,h.domain_le y.property⟩⟫_ℂ).re
  rw [inner_add_right, Complex.add_re]
  change _ * ‖(y : 𝓗)‖^2 ≤ _
  unfold scalarPotentialOp
  linarith only [hl, ht y]

section Operators

variable {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
  (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
  (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

local notation "W" => truncatedPotential v w lam

def scalarLowerShift := (4 * configurationGraphConstant 2 lam (potentialSize hp2 hp3 v w) (1/4) + 1)/2

include hlam in
theorem scalarLowerShift_nonneg : 0 ≤ scalarLowerShift hp2 hp3 v w lam := by
  unfold scalarLowerShift
  linarith [configurationGraphConstant_nonneg 2 lam (potentialSize hp2 hp3 v w)
    (1/4) hlam (by norm_num)]

def truncatedTwoBodyHamiltonian (M : ℝ) : 𝓗 →ₗ.[ℂ] 𝓗 := T + scalarPotentialOp (W M)

include hlam in
private theorem trunc_relative {M : ℝ} (hM : 0 ≤ M) :
    (scalarPotentialOp (W M)).IsRelativelyBounded T
      (configurationGraphConstant 2 lam (potentialSize hp2 hp3 v w) (1/4)) (1/4) :=
  relative_mono (truncatedPotential_measurable v w lam M)
    (abs_truncatedPotential_le_abs v w lam M hM)
    (scalarPotential_relativeBound hp2 hp3 v w lam hlam (by norm_num))

include hlam in
theorem truncatedTwoBodyHamiltonian_isSelfAdjoint {M : ℝ} (hM : 0 ≤ M) :
    IsSelfAdjoint (truncatedTwoBodyHamiltonian hp2 hp3 v w lam M) :=
  scalarTwoBodyKinetic_isSelfAdjoint.add_of_isRelativelyBounded
    (potentialMultiplication_isFormalAdjoint _ _) (trunc_relative hp2 hp3 v w lam hlam hM)
    (by norm_num)

include hlam in
theorem truncatedTwoBodyHamiltonian_domain_eq_H2 {M : ℝ} (hM : 0 ≤ M) (x : 𝓗) :
    x ∈ (truncatedTwoBodyHamiltonian hp2 hp3 v w lam M).domain ↔
      x ∈ Set.range H2ScalarTorus2.toL2 := by
  rw [truncatedTwoBodyHamiltonian, (trunc_relative hp2 hp3 v w lam hlam hM).domain_add]
  exact scalarTwoBodyKinetic_mem_iff x

theorem scalar_form_lower (x : (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).domain) :
    -(scalarLowerShift hp2 hp3 v w lam) * ‖(x : 𝓗)‖^2 ≤
      (⟪(x : 𝓗), periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam x⟫_ℂ).re :=
  lower_of_relative (configurationGraphConstant_nonneg 2 lam _ _ hlam (by norm_num))
    (scalarPotential_relativeBound hp2 hp3 v w lam hlam (by norm_num)) x

include hlam in
theorem truncated_form_lower {M : ℝ} (hM : 0 ≤ M)
    (x : (truncatedTwoBodyHamiltonian hp2 hp3 v w lam M).domain) :
    -(scalarLowerShift hp2 hp3 v w lam) * ‖(x : 𝓗)‖^2 ≤
      (⟪(x : 𝓗), truncatedTwoBodyHamiltonian hp2 hp3 v w lam M x⟫_ℂ).re :=
  lower_of_relative (configurationGraphConstant_nonneg 2 lam _ _ hlam (by norm_num))
    (trunc_relative hp2 hp3 v w lam hlam hM) x

end Operators


/-! Spectral data include the lower estimate shared by all cutoffs. -/

structure ScalarSpectralDecomp (A : 𝓗 →ₗ.[ℂ] 𝓗) (C : ℝ) where
  index : Type
  basis : HilbertBasis index ℂ 𝓗
  eigval : index → ℝ
  selfAdjoint : IsSelfAdjoint A
  compact : A.HasCompactResolvent
  eigen_eq : ∀ i, ∃ h : basis i ∈ A.domain, A ⟨_,h⟩ = (eigval i : ℂ) • basis i
  lower : ∀ i, -C ≤ eigval i

namespace ScalarSpectralDecomp

variable {A : 𝓗 →ₗ.[ℂ] 𝓗} {C : ℝ}

theorem exists_of_domain (ha : IsSelfAdjoint A)
    (hd : ∀ x, x ∈ A.domain ↔ x ∈ Set.range H2ScalarTorus2.toL2)
    (hl : ∀ x : A.domain, -C * ‖(x : 𝓗)‖^2 ≤ (⟪(x : 𝓗), A x⟫_ℂ).re) :
    Nonempty (ScalarSpectralDecomp A C) := by
  have hc := compact_of_domain ha hd
  obtain ⟨ι,b,E,he⟩ := ha.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  refine ⟨⟨ι,b,E,ha,hc,he,fun i => ?_⟩⟩
  obtain ⟨hi,hi'⟩ := he i
  have h := hl ⟨_,hi⟩
  change -C * ‖b i‖^2 ≤ (⟪b i,A ⟨_,hi⟩⟫_ℂ).re at h
  rw [hi', inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at h
  simpa using h

variable (s : ScalarSpectralDecomp A C)

theorem finite_below (t : ℝ) : {i | s.eigval i ≤ t}.Finite := by
  have h := s.compact.northcott_norm_of_orthonormal s.basis.orthonormal s.eigen_eq
  refine (h.finite_le (max C t)).subset fun i hi => ?_
  change ‖(s.eigval i : ℂ)‖ ≤ max C t
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left C t)).trans (s.lower i), hi.trans (le_max_right C t)⟩

theorem exists_min : ∃ i, ∀ j, s.eigval i ≤ s.eigval j := by
  classical
  have hn : Nonempty s.index := by
    by_contra! he
    let a : Diagonal.Hd (TorusMode 2) := lp.single 2 0 (1 : ℂ)
    have h : scalarFourierTorus2.symm a = 0 := by
      apply s.basis.repr.injective
      exact lp.ext (funext fun i => isEmptyElim i)
    have hz : a = 0 := scalarFourierTorus2.symm.injective (h.trans (map_zero _).symm)
    have := congrArg (fun u : Diagonal.Hd (TorusMode 2) => u 0) hz
    simp [a] at this
  obtain ⟨k⟩ := hn
  obtain ⟨i,hi,hm⟩ := Set.exists_min_image _ s.eigval (s.finite_below (s.eigval k)) ⟨k,show s.eigval k ≤ s.eigval k from le_rfl⟩
  exact ⟨i,fun j => (le_total (s.eigval j) (s.eigval k)).elim (hm j) (hi.trans ·)⟩

theorem exists_eigval_eq_iInf : ∃ i, s.eigval i = ⨅ j, s.eigval j := by
  obtain ⟨i,hi⟩ := s.exists_min
  let _ : Nonempty s.index := ⟨i⟩
  have hb : BddBelow (Set.range s.eigval) := ⟨-C, by rintro _ ⟨j,rfl⟩; exact s.lower j⟩
  exact ⟨i,le_antisymm (le_ciInf hi) (ciInf_le hb i)⟩

theorem graph_iff (x y : 𝓗) :
    (x,y) ∈ A.graph ↔ ∀ i, s.basis.repr y i = (s.eigval i : ℂ) * s.basis.repr x i := by
  have he := s.selfAdjoint.eq_diagonalPMap s.eigen_eq
  conv_lhs => rw [he, HilbertBasis.mem_graph_diagonalPMap_iff]
  simp only [HilbertBasis.repr_apply_apply]

theorem coeff (x : A.domain) (i : s.index) :
    s.basis.repr (A x) i = (s.eigval i : ℂ) * s.basis.repr (x : 𝓗) i :=
  (s.graph_iff _ _).mp (A.mem_graph x) i

theorem form_lower {E : ℝ} (h : ∀ i, E ≤ s.eigval i) (x : A.domain) :
    E * ‖(x : 𝓗)‖ ^ 2 ≤ (⟪(x : 𝓗),A x⟫_ℂ).re := by
  have h₁ := (Complex.hasSum_re (s.basis.hasSum_inner_mul_inner (x : 𝓗) x)).mul_left E
  have h₂ := Complex.hasSum_re (s.basis.hasSum_inner_mul_inner (x : 𝓗) (A x))
  rw [show ‖(x : 𝓗)‖^2 = (⟪(x : 𝓗),(x : 𝓗)⟫_ℂ).re from norm_sq_eq_re_inner (𝕜 := ℂ) (x : 𝓗)]
  refine le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun F => Finset.sum_le_sum ?_)
  intro i _
  have hi := s.coeff x i
  simp only [HilbertBasis.repr_apply_apply] at hi
  rw [hi, ← inner_conj_symm (s.basis i) (x : 𝓗)]
  generalize ⟪(x : 𝓗),s.basis i⟫_ℂ = z
  rw [Complex.mul_conj, mul_left_comm z,
    Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (h i) (Complex.normSq_nonneg _)

include s in
theorem exists_ground : ∃ E : ℝ, ∃ x : A.domain, IsGroundEigenstateAt A E x := by
  obtain ⟨i,hi⟩ := s.exists_min
  obtain ⟨hx,he⟩ := s.eigen_eq i
  exact ⟨_,⟨_,hx⟩,s.basis.orthonormal.norm_eq_one i,s.form_lower hi,he⟩

private theorem exp_bound (t : ℝ) (i : s.index) :
    ‖(Real.exp (-(max t 0) * s.eigval i) : ℂ)‖ ≤ Real.exp (max t 0 * C) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul, ← mul_neg]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le.mp (s.lower i)) (le_max_right ..))

def multiplier (t : ℝ) : lp (fun _ : s.index => ℂ) ⊤ :=
  ⟨fun i => (Real.exp (-(max t 0) * s.eigval i) : ℂ),
    memℓp_infty ⟨Real.exp (max t 0 * C), by rintro _ ⟨i,rfl⟩; exact s.exp_bound t i⟩⟩

/-- Spectral heat flow, extended constantly to negative times. -/
def semigroup (t : ℝ) : 𝓗 →L[ℂ] 𝓗 :=
  s.basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (s.multiplier t)).comp s.basis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem semigroup_coeff (t : ℝ) (x : 𝓗) (i : s.index) :
    s.basis.repr (s.semigroup t x) i =
      (Real.exp (-(max t 0) * s.eigval i) : ℂ) * s.basis.repr x i := by
  change s.basis.repr (s.basis.repr.symm (lp.diagonalCLM (s.multiplier t) (s.basis.repr x))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply]
  rfl

theorem semigroup_selfAdjoint (t : ℝ) : IsSelfAdjoint (s.semigroup t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  rw [← s.basis.repr.inner_map_map, ← s.basis.repr.inner_map_map f, lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [ContinuousLinearMap.coe_coe, semigroup_coeff, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem semigroup_norm_of_lower {E : ℝ} (h : ∀ i, E ≤ s.eigval i) {t : ℝ} (ht : 0 ≤ t) :
    ‖s.semigroup t‖ ≤ Real.exp (-t * E) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  change ‖s.basis.repr.symm (lp.diagonalCLM (s.multiplier t) (s.basis.repr f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine ((lp.diagonalCLM (s.multiplier t)).le_opNorm _).trans ?_
  rw [lp.norm_diagonalCLM, LinearIsometryEquiv.norm_map]
  refine mul_le_mul_of_nonneg_right (lp.norm_le_of_forall_le (Real.exp_pos _).le ?_) (norm_nonneg _)
  intro i
  change ‖(Real.exp (-(max t 0) * s.eigval i) : ℂ)‖ ≤ _
  rw [max_eq_left ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h i) (neg_nonpos.mpr ht))

theorem semigroup_norm_le {t : ℝ} (ht : 0 ≤ t) : ‖s.semigroup t‖ ≤ Real.exp (t * C) := by
  simpa only [neg_mul_neg] using s.semigroup_norm_of_lower s.lower ht

theorem semigroup_zero : s.semigroup 0 = 1 := by
  ext1 f
  apply s.basis.repr.injective
  ext i
  simp [s.semigroup_coeff]

theorem semigroup_add {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    s.semigroup (t+u) = s.semigroup t ∘L s.semigroup u := by
  ext1 f
  apply s.basis.repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply, semigroup_coeff, max_eq_left ht, max_eq_left hu,
    max_eq_left (add_nonneg ht hu), neg_add, add_mul, Real.exp_add, Complex.ofReal_mul, mul_assoc]


theorem semigroup_eigen {x : 𝓗} {E : ℝ} (hx : (x,(E : ℂ) • x) ∈ A.graph)
    {t : ℝ} (ht : 0 ≤ t) :
    s.semigroup t x = (Real.exp (-t * E) : ℂ) • x := by
  apply s.basis.repr.injective
  ext i
  have hi := (s.graph_iff _ _).mp hx i
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hi
  rw [s.semigroup_coeff, max_eq_left ht, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hz : s.basis.repr x i = 0
  · rw [hz, mul_zero, mul_zero]
  · rw [Complex.ofReal_inj.mp (mul_right_cancel₀ hz hi)]

theorem semigroup_eigen_iff (x : 𝓗) (E : ℝ) :
    s.semigroup 1 x = (Real.exp (-E) : ℂ) • x ↔ (x,(E : ℂ) • x) ∈ A.graph := by
  refine ⟨fun he => (s.graph_iff _ _).mpr fun i => ?_,fun h => ?_⟩
  · have hi := s.semigroup_coeff 1 x i
    rw [he, max_eq_left zero_le_one, neg_one_mul] at hi
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hi ⊢
    by_cases hz : s.basis.repr x i = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [neg_inj.mp (Real.exp_injective (Complex.ofReal_inj.mp (mul_right_cancel₀ hz hi)))]
  · simpa using s.semigroup_eigen h zero_le_one

theorem rayleigh {E : ℝ} (h : ∀ i, E ≤ s.eigval i) (x : 𝓗) :
    (⟪x,s.semigroup 1 x⟫_ℂ).re ≤ Real.exp (-E) * ‖x‖^2 := by
  have hb : ‖s.semigroup 1‖ ≤ Real.exp (-E) := by
    simpa using s.semigroup_norm_of_lower h zero_le_one
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left ((s.semigroup 1).le_of_opNorm_le hb x)
    (norm_nonneg x)).trans_eq (by ring)

theorem rayleigh_eq_iff {E : ℝ} (h : ∀ i, E ≤ s.eigval i) (x : 𝓗) :
    (⟪x,s.semigroup 1 x⟫_ℂ).re = Real.exp (-E) * ‖x‖^2 ↔ (x,(E : ℂ) • x) ∈ A.graph := by
  rw [← s.semigroup_eigen_iff]
  constructor
  · intro he
    have hb : ‖s.semigroup 1‖ ≤ Real.exp (-E) := by
      simpa using s.semigroup_norm_of_lower h zero_le_one
    have hu := pow_le_pow_left₀ (norm_nonneg _) ((s.semigroup 1).le_of_opNorm_le hb x) 2
    apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), inner_smul_left, Complex.conj_ofReal]
    change _ - 2 * ((Real.exp (-E) : ℂ) * ⟪x,s.semigroup 1 x⟫_ℂ).re + _ ≤ 0
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, he]
    linarith only [hu]
  · intro he
    rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change ((Real.exp (-E) : ℂ) * (↑‖x‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

end ScalarSpectralDecomp


section Semigroups

variable {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
  (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
  (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

def scalarSpectralDecomp :
    ScalarSpectralDecomp (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam)
      (scalarLowerShift hp2 hp3 v w lam) :=
  Classical.choice (ScalarSpectralDecomp.exists_of_domain
    (periodicScalarTwoBodyHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam)
    (periodicScalarTwoBodyHamiltonian_domain_eq_H2 hp2 hp3 v w lam hlam)
    (scalar_form_lower hp2 hp3 v w lam hlam))

def truncatedSpectralDecomp {M : ℝ} (hM : 0 ≤ M) :
    ScalarSpectralDecomp (truncatedTwoBodyHamiltonian hp2 hp3 v w lam M)
      (scalarLowerShift hp2 hp3 v w lam) :=
  Classical.choice (ScalarSpectralDecomp.exists_of_domain
    (truncatedTwoBodyHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam hM)
    (truncatedTwoBodyHamiltonian_domain_eq_H2 hp2 hp3 v w lam hlam hM)
    (truncated_form_lower hp2 hp3 v w lam hlam hM))

def scalarTwoBodySemigroup (t : ℝ) : 𝓗 →L[ℂ] 𝓗 :=
  (scalarSpectralDecomp hp2 hp3 v w lam hlam).semigroup t

def truncatedTwoBodySemigroup {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : 𝓗 →L[ℂ] 𝓗 :=
  (truncatedSpectralDecomp hp2 hp3 v w lam hlam hM).semigroup t

theorem scalarTwoBodySemigroup_norm_le {t : ℝ} (ht : 0 ≤ t) :
    ‖scalarTwoBodySemigroup hp2 hp3 v w lam hlam t‖ ≤ Real.exp (t * scalarLowerShift hp2 hp3 v w lam) :=
  (scalarSpectralDecomp hp2 hp3 v w lam hlam).semigroup_norm_le ht

theorem truncatedTwoBodySemigroup_norm_le {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖truncatedTwoBodySemigroup hp2 hp3 v w lam hlam hM t‖ ≤ Real.exp (t * scalarLowerShift hp2 hp3 v w lam) :=
  (truncatedSpectralDecomp hp2 hp3 v w lam hlam hM).semigroup_norm_le ht

theorem scalarTwoBodySemigroup_eigen (x : 𝓗) (E : ℝ) :
    scalarTwoBodySemigroup hp2 hp3 v w lam hlam 1 x = (Real.exp (-E) : ℂ) • x ↔
      (x,(E : ℂ) • x) ∈ (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).graph :=
  (scalarSpectralDecomp hp2 hp3 v w lam hlam).semigroup_eigen_iff x E

theorem scalarTwoBodySemigroup_ground :
    let A := periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam
    let S := scalarTwoBodySemigroup hp2 hp3 v w lam hlam 1
    ∃ E : ℝ, ∃ x : A.domain, IsGroundEigenstateAt A E x ∧
      (∀ f : 𝓗, (⟪f,S f⟫_ℂ).re ≤ Real.exp (-E) * ‖f‖^2) ∧
      (∀ f : 𝓗, (⟪f,S f⟫_ℂ).re = Real.exp (-E) * ‖f‖^2 ↔ (f,(E : ℂ) • f) ∈ A.graph) := by
  let s := scalarSpectralDecomp hp2 hp3 v w lam hlam
  obtain ⟨i,hi⟩ := s.exists_min
  obtain ⟨hx,he⟩ := s.eigen_eq i
  exact ⟨_,⟨_,hx⟩,⟨s.basis.orthonormal.norm_eq_one i,s.form_lower hi,he⟩,
    s.rayleigh hi,s.rayleigh_eq_iff hi⟩

end Semigroups

/-! Uniform boundedness allows both limits to be checked on a Hilbert basis. -/
private theorem strong_of_basis {ι J : Type} {l : Filter J} (b : HilbertBasis ι ℂ 𝓗)
    (U : J → 𝓗 →L[ℂ] 𝓗) (S : 𝓗 →L[ℂ] 𝓗) {B : ℝ} (hb : ∀ j, ‖U j‖ ≤ B)
    (h : ∀ i, Tendsto (fun j => U j (b i)) l (𝓝 (S (b i)))) (x : 𝓗) :
    Tendsto (fun j => U j x) l (𝓝 (S x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let y := fun F : Finset ι => ∑ i ∈ F, b.repr x i • b i
  have hy : Tendsto y atTop (𝓝 x) := b.hasSum_repr x
  have hs : Tendsto (fun F => (B + ‖S‖) * ‖x - y F‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := x)).sub hy).norm.const_mul (B + ‖S‖)
  obtain ⟨F,hF⟩ := (hs.eventually (gt_mem_nhds (half_pos hε))).exists
  have ht : Tendsto (fun j => U j (y F)) l (𝓝 (S (y F))) := by
    simp only [y,map_sum,map_smul]
    exact tendsto_finsetSum F fun i _ => (h i).const_smul _
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually
    (gt_mem_nhds (half_pos hε))] with j hj
  rw [Real.dist_eq, sub_zero, abs_norm]
  have he : U j x - S x = (U j - S) (x - y F) + (U j (y F) - S (y F)) := by
    simp only [sub_apply,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  have hu := (U j - S).le_of_opNorm_le ((norm_sub_le _ _).trans (add_le_add_left (hb j) _)) (x-y F)
  exact (add_lt_add (lt_of_le_of_lt hu hF) hj).trans_eq (add_halves _)


/-! The scaled first-order remainders of the scalar, free and potential evolutions. -/

private def remainder (m : ℕ) (a : ℝ) : ℝ :=
  m * (Real.exp (-(1 / (m : ℝ)) * a) - 1) + a

private theorem remainder_small {m : ℕ} {a M : ℝ} (hm : 0 < (m : ℝ))
    (ha : |a| ≤ M) (hM : M ≤ (m : ℝ)) :
    |remainder m a| ≤ 1 / (m : ℝ) * M^2 := by
  have hu : |-(1 / (m : ℝ)) * a| ≤ 1 := by
    rw [abs_mul,abs_neg,abs_of_pos (by positivity),div_mul_eq_mul_div,one_mul]
    exact (div_le_one hm).mpr (ha.trans hM)
  have he : remainder m a =
      m * (Real.exp (-(1 / (m : ℝ))*a) - 1 - (-(1 / (m : ℝ))*a)) := by
    unfold remainder
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos hm]
  refine (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hu) hm.le).trans ?_
  rw [mul_pow,neg_sq,← mul_assoc,show (m : ℝ)*(1/(m : ℝ))^2 = 1/m by field_simp]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (ha.trans (le_abs_self _))) (by positivity)

private theorem remainder_tendsto (a : ℝ) :
    Tendsto (fun m => remainder m a) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun m : ℕ => 1/(m:ℝ) * |a|^2) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (|a|^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |a|)] with m hm hM
  rw [sub_zero, Real.norm_eq_abs]
  exact remainder_small (by positivity) le_rfl hM

private theorem remainder_pos_bound {m : ℕ} (hm : 0 < (m : ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    |remainder m a| ≤ a := by
  let u := -(1 / (m : ℝ))*a
  have hu : (m : ℝ)*u = -a := by dsimp [u]; field_simp
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hm.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
    (show u ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ha)) hm.le
  change |(m : ℝ)*(Real.exp u - 1) + a| ≤ a
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def errorVec (m : ℕ) (y x z : 𝓗) := (m : ℂ) • (y - x) + z

private theorem error_scalar (x : 𝓗) (a : ℝ) :
    Tendsto (fun m : ℕ => errorVec m ((Real.exp (-(1/(m:ℝ))*a) : ℂ) • x) x ((a : ℂ) • x))
      atTop (𝓝 0) := by
  have h := ((Complex.continuous_ofReal.tendsto _).comp (remainder_tendsto a)).smul
    (tendsto_const_nhds (x := x))
  rw [Complex.ofReal_zero,zero_smul] at h
  refine h.congr fun m => ?_
  simp only [Function.comp_apply,remainder,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one,add_smul,mul_smul,
    sub_smul,one_smul,errorVec]

private theorem kinetic_coeff (x : scalarTwoBodyKinetic.domain) (k : TorusMode 2) :
    scalarFourierTorus2 (T x) k = ((torusFreqSq k / 2 : ℝ) : ℂ) * scalarFourierTorus2 x k := by
  unfold scalarTwoBodyKinetic
  rw [LinearPMap.unitaryConj_apply scalarFourierTorus2.symm
    (Diagonal.diagOp fun k : TorusMode 2 => torusFreqSq k / 2) x,
    LinearIsometryEquiv.apply_symm_apply, Diagonal.diagOp_apply]
  rfl

private theorem error_free (x : scalarTwoBodyKinetic.domain) :
    Tendsto (fun m : ℕ => errorVec m (freeHeatSemigroup (1/(m:ℝ)) x) x (T x)) atTop (𝓝 0) := by
  let e (m : ℕ) := errorVec m (freeHeatSemigroup (1/(m:ℝ)) x) x (T x)
  let a (k : TorusMode 2) := torusFreqSq k / 2
  let c := scalarFourierTorus2 (x : 𝓗)
  have he (m : ℕ) (k : TorusMode 2) :
      scalarFourierTorus2 (e m) k = (remainder m (a k) : ℂ) * c k := by
    simp only [e,errorVec,map_add,map_sub,map_smul,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_sub,
      Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      freeHeatSemigroup_fourier (by positivity : 0 ≤ 1/(m:ℝ)),kinetic_coeff,remainder,a,c,
      show -(1/(m:ℝ)/2)*torusFreqSq k = -(1/(m:ℝ))*(torusFreqSq k/2) by ring,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one]
    ring
  have ht : Tendsto (fun m => ∑' k, ‖scalarFourierTorus2 (e m) k‖^2)
      atTop (𝓝 (∑' _k : TorusMode 2, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((mem_l2_iff_sq _).mp (scalarFourierTorus2 (T x)).property) ?_ ?_
    · intro k
      simp only [he]
      simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul,norm_zero,show (0:ℝ)^2 = 0 by norm_num] using
        (((Complex.continuous_ofReal.tendsto _).comp (remainder_tendsto (a k))).mul_const (c k)).norm.pow 2
    · filter_upwards [eventually_gt_atTop 0] with m hm k
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),he,kinetic_coeff]
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((remainder_pos_bound (by positivity)
        (show 0 ≤ a k from div_nonneg (torusFreqSq_nonneg k) (by norm_num))).trans
        (le_abs_self _)) (norm_nonneg _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sum_sq_l2,LinearIsometryEquiv.norm_map,Real.sqrt_sq (norm_nonneg _),tsum_zero,
    Real.sqrt_zero, sub_zero,e] using ht.sqrt

section Step

variable {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
  (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
  (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

local notation "W" => truncatedPotential v w lam
local notation "P" => expNegTruncatedPotentialOp v w lam

private theorem error_potential {M : ℝ} (hM : 0 ≤ M) (x : (scalarPotentialOp (W M)).domain) :
    Tendsto (fun m : ℕ => errorVec m (P (1/(m:ℝ)) M x) x (scalarPotentialOp (W M) x)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun m : ℕ => 1/(m:ℝ) * M^2 * ‖(x : 𝓗)‖) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (M^2)).mul_const ‖(x : 𝓗)‖
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop M)] with m hm hM'
  rw [sub_zero]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let y := P (1/(m:ℝ)) M x
  filter_upwards [Lp.coeFn_add ((m : ℂ) • (y - (x : 𝓗))) (scalarPotentialOp (W M) x),
    Lp.coeFn_smul (m : ℂ) (y - (x : 𝓗)),Lp.coeFn_sub y (x : 𝓗),
    expNegTruncatedPotentialOp_apply_ae v w lam (1/(m:ℝ)) M x, mult_ae x] with u h₁ h₂ h₃ h₄ h₅
  change y u = _ at h₄
  unfold errorVec
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply,h₃,Pi.sub_apply,h₄,h₅,smul_eq_mul]
  rw [show (m : ℂ) * ((Real.exp (-(1/(m:ℝ))* W M u) : ℂ) * (x : 𝓗) u - (x : 𝓗) u) +
    (W M u : ℂ) * (x : 𝓗) u = (remainder m (W M u) : ℂ) * (x : 𝓗) u by
      simp only [remainder,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
        Complex.ofReal_natCast,Complex.ofReal_one]; ring]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (remainder_small (by positivity)
    (abs_truncatedPotential_le v w lam M hM u) hM') (norm_nonneg _)


private theorem heat_varying {u : ℕ → 𝓗} {z : 𝓗} (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun m : ℕ => freeHeatSemigroup (1/(m:ℝ)) (u m)) atTop (𝓝 z) := by
  let F (m : ℕ) := freeHeatSemigroup (1/(m:ℝ))
  have ht : Tendsto (fun m => F m z) atTop (𝓝 z) := by
    simpa only [Function.comp_def,freeHeatSemigroup_zero,one_apply_eq_self,F] using
      ((freeHeatSemigroup_strongContinuous z).tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  have hd : Tendsto (fun m => F m (u m - z)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall
      fun m => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hu)
    simpa only [one_mul] using (F m).le_of_opNorm_le (freeHeatSemigroup_contraction _) (u m-z)
  simpa only [map_sub,sub_add_cancel,zero_add,F] using hd.add ht

private def stepOp (M : ℝ) (m : ℕ) :=
  freeHeatSemigroup (1/(m:ℝ)) ∘L P (1/(m:ℝ)) M

private theorem step_error {M : ℝ} (hM : 0 ≤ M)
    (x : (truncatedTwoBodyHamiltonian hp2 hp3 v w lam M).domain)
    {E : ℝ} (he : truncatedTwoBodyHamiltonian hp2 hp3 v w lam M x = (E : ℂ) • (x : 𝓗)) :
    Tendsto (fun m : ℕ => (m : ℂ) • (stepOp hp2 hp3 v w lam M m x -
      (Real.exp (-(1/(m:ℝ))*E) : ℂ) • (x : 𝓗))) atTop (𝓝 0) := by
  let y : scalarTwoBodyKinetic.domain := ⟨x,x.property.1⟩
  let z : (scalarPotentialOp (W M)).domain := ⟨x,x.property.2⟩
  have hz := (error_potential hp2 hp3 v w lam hM z).sub
    (tendsto_const_nhds (x := scalarPotentialOp (W M) z))
  simp only [errorVec,add_sub_cancel_right,zero_sub] at hz
  have ht := ((heat_varying hz).add (error_free y)).sub (error_scalar x E)
  change T y + scalarPotentialOp (W M) z = (E : ℂ) • (x : 𝓗) at he
  replace ht := ht.add (tendsto_const_nhds (x := scalarPotentialOp (W M) z))
  rw [add_zero,sub_zero,neg_add_cancel] at ht
  refine ht.congr fun m => ?_
  simp only [errorVec,stepOp,ContinuousLinearMap.comp_apply,map_smul,map_sub,smul_sub,← he]
  dsimp only [y,z]
  abel

/-- Induction on powers is the norm estimate for the telescoping sum. -/
private theorem telescope (U : 𝓗 →L[ℂ] 𝓗) (a : ℂ) (x : 𝓗)
    {r : ℝ} (hr : 1 ≤ r) (hU : ‖U‖ ≤ r) (ha : ‖a‖ ≤ r) (n : ℕ) :
    ‖(U^n) x - a^n • x‖ ≤ (n : ℝ) * r^n * ‖U x - a • x‖ := by
  have hr' : 0 ≤ r := zero_le_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (U^(n+1)) x - a^(n+1) • x =
        U ((U^n) x - a^n • x) + a^n • (U x - a • x) := by
      rw [pow_succ' U,mul_apply_eq_comp,pow_succ a,mul_smul,map_sub,map_smul,smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add
      ((U.le_of_opNorm_le hU _).trans (mul_le_mul_of_nonneg_left ih hr'))
      (show _ ≤ r^(n+1) * ‖U x - a • x‖ from ?_)).trans ?_)
    · rw [norm_smul,norm_pow]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) ha n).trans
        (pow_le_pow_right₀ hr (Nat.le_succ n))) (norm_nonneg _)
    · rw [Nat.cast_succ,pow_succ]
      exact le_of_eq (by ring)

private theorem trotter_on_eigen {M : ℝ} (hM : 0 ≤ M)
    (x : (truncatedTwoBodyHamiltonian hp2 hp3 v w lam M).domain)
    {E : ℝ} (he : truncatedTwoBodyHamiltonian hp2 hp3 v w lam M x = (E : ℂ) • (x : 𝓗)) :
    Tendsto (fun m => discreteTrotterOp v w lam m M x)
      atTop (𝓝 ((Real.exp (-E) : ℂ) • (x : 𝓗))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let B := max M (-E)
  have ht := (step_error hp2 hp3 v w lam hM x he).norm.const_mul (Real.exp B)
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : 0 < (m:ℝ) := by positivity
  let a : ℂ := Real.exp (-(1/(m:ℝ))*E)
  let r := Real.exp (B/m)
  have hr : 1 ≤ r := Real.one_le_exp (div_nonneg (hM.trans (le_max_left ..)) hm'.le)
  have hU : ‖stepOp hp2 hp3 v w lam M m‖ ≤ r :=
    (discreteTrotterOp_step_norm_le v w lam m M hM).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (le_max_left ..) hm'.le))
  have ha : ‖a‖ ≤ r := by
    unfold a r
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      show -(1/(m:ℝ))*E = -E/m by ring]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right ..) hm'.le)
  have hap : a^m = (Real.exp (-E) : ℂ) := by
    unfold a
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul,show (m:ℝ)*(-(1/(m:ℝ))*E) = -E by field_simp]
  have hrp : r^m = Real.exp B := by
    unfold r
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hm'.ne']
  have h := telescope _ _ x hr hU ha m
  rw [hap,hrp] at h
  rw [norm_smul,Complex.norm_natCast]
  exact h.trans_eq (by unfold a; ring)

theorem discreteTrotterOp_tendsto {M : ℝ} (hM : 0 ≤ M) (f : 𝓗) :
    Tendsto (fun m => discreteTrotterOp v w lam m M f) atTop
      (𝓝 (truncatedTwoBodySemigroup hp2 hp3 v w lam hlam hM 1 f)) := by
  let s := truncatedSpectralDecomp hp2 hp3 v w lam hlam hM
  refine strong_of_basis s.basis (fun m => discreteTrotterOp v w lam m M) (s.semigroup 1)
    (fun m => discreteTrotterOp_norm_le v w lam m M hM) ?_ f
  intro i
  obtain ⟨hi,he⟩ := s.eigen_eq i
  have hg : (s.basis i,(s.eigval i : ℂ) • s.basis i) ∈
      (truncatedTwoBodyHamiltonian hp2 hp3 v w lam M).graph := by
    rw [← he]
    exact LinearPMap.mem_graph _ ⟨_,hi⟩
  rw [(s.semigroup_eigen_iff _ _).mpr hg]
  exact trotter_on_eigen hp2 hp3 v w lam hM ⟨_,hi⟩ he

end Step


/-! Removing the cutoff.  A spectral residual controls the error at time one. -/

private theorem exp_diff_le {a b C : ℝ} (ha : -C ≤ a) :
    Real.exp (-a) - Real.exp (-b) ≤ Real.exp C * |a-b| := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, show -a+(a-b) = -b by ring] at h
  calc
    _ ≤ Real.exp (-a) * (-(a-b)) := by linarith only [h]
    _ ≤ Real.exp C * |a-b| := mul_le_mul_of_nonneg_left (neg_le_abs _)
      (Real.exp_pos _).le |>.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le.mp ha)) (abs_nonneg _))

private theorem exp_lipschitz {a b C : ℝ} (ha : -C ≤ a) (hb : -C ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp C * |a-b| := by
  apply abs_sub_le_iff.mpr
  exact ⟨exp_diff_le ha, by rw [abs_sub_comm]; exact exp_diff_le hb⟩

theorem ScalarSpectralDecomp.residual_bound {A : 𝓗 →ₗ.[ℂ] 𝓗} {C : ℝ}
    (s : ScalarSpectralDecomp A C) {E : ℝ} (hE : -C ≤ E) (x : A.domain) :
    ‖s.semigroup 1 x - (Real.exp (-E) : ℂ) • (x : 𝓗)‖ ≤
      Real.exp C * ‖A x - (E : ℂ) • (x : 𝓗)‖ := by
  have hnorm (y : 𝓗) : Real.exp C * ‖y‖ = ‖(Real.exp C : ℂ) • y‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [hnorm,← s.basis.repr.norm_map,← s.basis.repr.norm_map ((Real.exp C : ℂ) • _)]
  apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
  intro i
  simp only [map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul, s.semigroup_coeff,s.coeff,max_eq_left zero_le_one,neg_one_mul,
    ← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos C)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_lipschitz (s.lower i) hE) (norm_nonneg _)

private theorem l2_square (x : 𝓗) :
    ‖x‖ ^ 2 = ∫ u, ‖x u‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) x x)]
  exact integral_congr_ae (Eventually.of_forall fun u => (norm_sq_eq_re_inner (𝕜 := ℂ) (x u)).symm)

section Truncation

variable {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
  (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
  (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

local notation "H" => periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam
local notation "A" => truncatedTwoBodyHamiltonian hp2 hp3 v w lam
local notation "V" => configurationPotential (m := 2) v.val w.pot lam
local notation "W" => truncatedPotential v w lam
local notation "S" => truncatedTwoBodySemigroup hp2 hp3 v w lam hlam

private theorem truncation_residual (x : (H).domain)
    (hx : ∀ M : NNReal, (x : 𝓗) ∈ (A M).domain) :
    Tendsto (fun M : NNReal => ‖A M ⟨x,hx M⟩ - H x‖) atTop (𝓝 0) := by
  let y : (scalarPotentialOp V).domain := ⟨x,x.property.2⟩
  let z (M : NNReal) : (scalarPotentialOp (W M)).domain := ⟨x,(hx M).2⟩
  let F (M : NNReal) (u : Ω) := ‖((W M u : ℂ) - (V u : ℂ)) * (x : 𝓗) u‖^2
  have he (M : NNReal) :
      (fun u => ‖(scalarPotentialOp (W M) (z M) - scalarPotentialOp V y) u‖^2) =ᵐ[μ] F M := by
    filter_upwards [Lp.coeFn_sub (scalarPotentialOp (W M) (z M)) (scalarPotentialOp V y),mult_ae (z M),mult_ae y]
      with u hu hz hy
    rw [hu, Pi.sub_apply,hz,hy]
    unfold F
    rw [sub_mul]
  have hmeas (M : NNReal) : AEStronglyMeasurable (F M) μ := by
    exact (((Lp.aestronglyMeasurable (scalarPotentialOp (W M) (z M) - scalarPotentialOp V y)).norm.pow 2)).congr (he M)
  have hb (M : NNReal) : ∀ᵐ u ∂μ, ‖F M u‖ ≤ 4 * ‖scalarPotentialOp V y u‖ ^ 2 := by
    filter_upwards [mult_ae y] with u hu
    rw [hu]
    change ‖F M u‖ ≤ 4 * ‖(V u : ℂ) * (x : 𝓗) u‖^2
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,norm_mul,
      ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hle : |W M u - V u| ≤ 2 * |V u| := by
      linarith [abs_sub (W M u) (V u),abs_truncatedPotential_le_abs v w lam M M.2 u]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hle (norm_nonneg ((x : 𝓗) u))) 2).trans_eq (by ring)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (scalarPotentialOp V y))).mp
    (Lp.memLp (scalarPotentialOp V y))
  have hlim (u : Ω) : Tendsto (fun M => F M u) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (⟨|V u|,abs_nonneg _⟩ : NNReal)] with M hM
    have h : |V u| ≤ (M : ℝ) := hM
    have heq : W M u = V u := by
      unfold truncatedPotential
      rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
    simp [F,heq]
  have ht := tendsto_integral_filter_of_dominated_convergence («μ» := μ) (F := F)
    (f := fun _ => (0:ℝ)) _ (Eventually.of_forall hmeas) (Eventually.of_forall hb)
    (hi.const_mul 4) (Eventually.of_forall hlim)
  rw [integral_zero] at ht
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun M => ?_
  rw [← integral_congr_ae (he M),← l2_square,Real.sqrt_sq (norm_nonneg _)]
  change _ = ‖T ⟨x,x.property.1⟩ + scalarPotentialOp (W M) (z M) - (T ⟨x,x.property.1⟩ + scalarPotentialOp V y)‖
  rw [add_sub_add_left_eq_sub]

theorem truncatedTwoBodySemigroup_tendsto (f : 𝓗) :
    Tendsto (fun M : NNReal => S M.2 1 f) atTop
      (𝓝 (scalarTwoBodySemigroup hp2 hp3 v w lam hlam 1 f)) := by
  let s := scalarSpectralDecomp hp2 hp3 v w lam hlam
  let C := scalarLowerShift hp2 hp3 v w lam
  refine strong_of_basis s.basis (fun M : NNReal => S M.2 1) (s.semigroup 1)
    (fun M => truncatedTwoBodySemigroup_norm_le hp2 hp3 v w lam hlam M.2 zero_le_one) ?_ f
  intro i
  obtain ⟨hi,he⟩ := s.eigen_eq i
  have hg : (s.basis i,(s.eigval i : ℂ) • s.basis i) ∈ (H).graph := by
    rw [← he]
    exact LinearPMap.mem_graph _ ⟨_,hi⟩
  have hx (M : NNReal) : s.basis i ∈ (A M).domain :=
    (truncatedTwoBodyHamiltonian_domain_eq_H2 hp2 hp3 v w lam hlam M.2 _).mpr
      ((periodicScalarTwoBodyHamiltonian_domain_eq_H2 hp2 hp3 v w lam hlam _).mp hi)
  have ht := (truncation_residual hp2 hp3 v w lam hlam ⟨_,hi⟩ hx).const_mul (Real.exp C)
  rw [mul_zero] at ht
  rw [(s.semigroup_eigen_iff _ _).mpr hg,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  refine Eventually.of_forall fun M => ?_
  rw [he]
  exact (truncatedSpectralDecomp hp2 hp3 v w lam hlam M.2).residual_bound (s.lower i) ⟨_,hx M⟩

end Truncation


/-! Passing the same bridge constant and conjugation through the two strong limits. -/

private theorem limit_star {J : Type} {l : Filter J} [l.NeBot]
    {U : J → 𝓗 →L[ℂ] 𝓗} {S : 𝓗 →L[ℂ] 𝓗}
    (h : ∀ x, Tendsto (fun j => U j x) l (𝓝 (S x)))
    (hc : ∀ j x, U j (star x) = star (U j x)) (x : 𝓗) :
    S (star x) = star (S x) :=
  tendsto_nhds_unique (h (star x)) (by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun j => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp (h x))
    rw [hc]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (star (U j x)) (star (S x)),Lp.coeFn_sub (U j x) (S x),
      Lp.coeFn_star (U j x),Lp.coeFn_star (S x)] with u ha hb hd he
    rw [ha,hb,Pi.sub_apply,Pi.sub_apply,hd,he,Pi.star_apply,Pi.star_apply,← star_sub,norm_star])

private theorem limit_inner {J : Type} {l : Filter J} {x : J → 𝓗} {y : 𝓗} (g : 𝓗)
    (h : Tendsto x l (𝓝 y)) :
    Tendsto (fun j => (⟪g,x j⟫_ℂ).re) l (𝓝 (⟪g,y⟫_ℂ).re) :=
  (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner h)

section Conjugation

variable {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
  (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
  (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

theorem truncatedTwoBodySemigroup_conj {M : ℝ} (hM : 0 ≤ M) (x : 𝓗) :
    truncatedTwoBodySemigroup hp2 hp3 v w lam hlam hM 1 (star x) =
      star (truncatedTwoBodySemigroup hp2 hp3 v w lam hlam hM 1 x) :=
  limit_star (U := fun m => discreteTrotterOp v w lam m M)
    (discreteTrotterOp_tendsto hp2 hp3 v w lam hlam hM)
    (fun m => discreteTrotterOp_conj v w lam m M) x

theorem scalarTwoBodySemigroup_star (x : 𝓗) :
    scalarTwoBodySemigroup hp2 hp3 v w lam hlam 1 (star x) =
      star (scalarTwoBodySemigroup hp2 hp3 v w lam hlam 1 x) :=
  limit_star (U := fun M : NNReal => truncatedTwoBodySemigroup hp2 hp3 v w lam hlam M.2 1)
    (truncatedTwoBodySemigroup_tendsto hp2 hp3 v w lam hlam)
    (fun M => truncatedTwoBodySemigroup_conj hp2 hp3 v w lam hlam M.2) x

end Conjugation

theorem scalarTwoBodySemigroup_positivity_improving
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ (f g : L2ScalarTorus2),
        (∀ᵐ X ∂lebesgueTorus3N 2, (f X).im = 0 ∧ 0 ≤ (f X).re) →
        (∀ᵐ X ∂lebesgueTorus3N 2, (g X).im = 0 ∧ 0 ≤ (g X).re) →
        c_star * (∫ X, (g X).re ∂lebesgueTorus3N 2) * (∫ X, (f X).re ∂lebesgueTorus3N 2) ≤
          (⟪g, scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 f⟫_ℂ).re := by
  obtain ⟨c,hc,h⟩ := discreteTrotter_jensen_lower_bound hp2 hp3 v w hlam
  refine ⟨c,hc,fun f g hf hg => ?_⟩
  refine ge_of_tendsto (limit_inner g
    (truncatedTwoBodySemigroup_tendsto hp2.le hp3 v w lam hlam f)) ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have ht : Tendsto (fun m : ℕ => Real.exp (-(M / (m : ℝ)))) atTop (𝓝 1) := by
    have hu : Tendsto (fun m : ℕ => (M : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,neg_zero,Real.exp_zero] using
      (Real.continuous_exp.tendsto _).comp hu.neg
  have hl := ((ht.const_mul c).mul_const (∫ X, (g X).re ∂μ)).mul_const (∫ X, (f X).re ∂μ)
  rw [mul_one] at hl
  refine le_of_tendsto_of_tendsto hl (limit_inner g
    (discreteTrotterOp_tendsto hp2.le hp3 v w lam hlam M.2 f)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact h m hm M hM f g hf hg

theorem scalarTwoBodySemigroup_conj
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) (f : L2ScalarTorus2) :
    ∀ᵐ X ∂lebesgueTorus3N 2,
      (scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 (conjL2ScalarTorus2 f) : Torus3N 2 → ℂ) X =
        conj ((scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1 f : Torus3N 2 → ℂ) X) := by
  rw [conjL2ScalarTorus2,scalarTwoBodySemigroup_star]
  exact Lp.coeFn_star _

end FormalChemPDE.FeynmanKac

