module

public import FormalChemPDE.UCP.CoordAbsorption
public import FormalChemPDE.Coulomb.ManyBodyHamiltonian
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import all FormalChemPDE.UCP.CoordAbsorption
import all FormalChemPDE.UCP.EuclideanSobolev
import all FormalChemPDE.ManyBody.SobolevH1
import all FormalChemPDE.ManyBody.Antisymmetric
import all FormalChemPDE.Coulomb.ManyBodyHamiltonian
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

@[expose] public section

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff ENNReal Topology InnerProductSpace ComplexConjugate
open FormalChemPDE.Coulomb

namespace FormalChemPDE.UCP

variable {d n N q : ℕ}

def IsGarriguePotential (v : PotentialSpaceV) : Prop :=
  ∃ (p : ℝ≥0∞), (2 : ℝ≥0∞) < p ∧ ∃ b d : Pos3 → ℝ,
    MemLp b p volume ∧ MemLp d ⊤ volume ∧ (v : Pos3 → ℝ) =ᵐ[volume] b + d

def nuclearCoulombV {M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3) : PotentialSpaceV :=
  -(∑ a : Fin M, Z a • PotentialSpaceV.invNorm (R a))

private theorem coulomb_split (R : Pos3) :
    ∃ b d : Pos3 → ℝ, MemLp b (5/2) volume ∧ MemLp d ⊤ volume ∧
      (fun x => ‖x - R‖⁻¹) = b + d := by
  let f := fun x : Pos3 => ‖x‖⁻¹
  let s := Metric.closedBall (0 : Pos3) 1
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hnear : MemLp (s.indicator f) (5/2) volume := by
    rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet,
      ← integrable_norm_rpow_iff hm.aestronglyMeasurable.restrict (by norm_num) (by finiteness)]
    refine IntegrableOn.mono_set (t := Metric.ball (0 : Pos3) 2) ?_
      (Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5/2) (by simp) (by norm_num)
      _ (by fun_prop)
    apply Eventually.of_forall
    intro x
    simp [f, Real.norm_eq_abs, abs_of_nonneg, Real.rpow_nonneg,
      Real.inv_rpow (norm_nonneg x), Real.rpow_neg (norm_nonneg x), ENNReal.toReal_div]
  have hfar : MemLp (sᶜ.indicator f) ⊤ volume := by
    refine memLp_top_of_bound (hm.indicator measurableSet_closedBall.compl).aestronglyMeasurable 1 ?_
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_notMem, hx]
    · rw [Set.indicator_of_mem (Set.mem_compl hx)]
      have hx' : 1 < ‖x‖ := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hx
      simpa [f] using inv_le_one_of_one_le₀ hx'.le
  have ht := measurePreserving_add_right (volume : Measure Pos3) (-R)
  refine ⟨_, _, hnear.comp_measurePreserving ht, hfar.comp_measurePreserving ht, ?_⟩
  funext x
  simp [Function.comp_apply, sub_eq_add_neg, f]

private theorem five_halves_gt : (2 : ℝ≥0∞) < 5 / 2 := by
  rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (Or.inr (by norm_num))]
  norm_num

theorem nuclearCoulombV_ae {M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3) :
    ⇑(nuclearCoulombV Z R) =ᵐ[volume] FormBoundedPotential.nuclearPotential Z R := by
  change ⇑(nuclearCoulombV Z R).val =ᵐ[volume] _
  simp only [nuclearCoulombV, Submodule.coe_neg, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine (AEEqFun.coeFn_neg _).trans ?_
  filter_upwards [AEEqFun.coeFn_finsetSum Finset.univ
    (fun a => Z a • (PotentialSpaceV.invNorm (R a)).val),
    ae_all_iff.mpr (fun a => AEEqFun.coeFn_smul (Z a) (PotentialSpaceV.invNorm (R a)).val),
    ae_all_iff.mpr (fun a => PotentialSpaceV.invNorm_ae (R a))] with x h h' hx
  rw [Pi.neg_apply, h, Finset.sum_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ =>
    (h' a).trans (congrArg (Z a * ·) (hx a)))

theorem nuclearCoulombV_isGarriguePotential
    {M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3) :
    IsGarriguePotential (nuclearCoulombV Z R) := by
  choose b d hb hd he using fun a => coulomb_split (R a)
  refine ⟨5/2, five_halves_gt, _, _,
    (memLp_finsetSum Finset.univ fun i _ => (hb i).const_smul (Z i)).neg,
    (memLp_finsetSum Finset.univ fun i _ => (hd i).const_smul (Z i)).neg, ?_⟩
  filter_upwards [nuclearCoulombV_ae Z R] with x hx
  rw [hx]
  simp only [FormBoundedPotential.nuclearPotential, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, ← neg_add, ← Finset.sum_add_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by
    rw [← mul_add, show ‖x - R i‖⁻¹ = b i x + d i x from congrFun (he i) x])

theorem IsGarriguePotential.toLocallyMemLp {v : PotentialSpaceV} (hv : IsGarriguePotential v) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≤ 5/2 ∧ p ≠ ⊤ ∧ LocallyMemLp (v : Pos3 → ℝ) p volume ∧
      LocallyMemLp (fun y : Pos3 => ‖y‖⁻¹) p volume := by
  obtain ⟨p,hp,b,d,hb,hd,he⟩ := hv
  obtain ⟨a,c,ha,hc,hac⟩ := coulomb_split 0
  simp only [sub_zero] at hac
  refine ⟨min p (5/2), lt_min hp five_halves_gt, min_le_right _ _,
    ne_of_lt ((min_le_right _ _).trans_lt (by finiteness)), ?_, ?_⟩
  · intro x r _
    let := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := volume) (x := x) (r := r)).ne
    exact (((hb.restrict _).mono_exponent (min_le_left _ _)).add
      ((hd.restrict _).mono_exponent le_top)).ae_eq (ae_restrict_of_ae he.symm)
  · rw [hac]
    intro x r _
    let := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := volume) (x := x) (r := r)).ne
    exact ((ha.restrict _).mono_exponent (min_le_right _ _)).add
      ((hc.restrict _).mono_exponent le_top)

private theorem equal_ops {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q P : ClosedSemiboundedForm V H) (he : Q.emb = P.emb)
    (hf : ∀ u w, Q.form u w = P.form u w) : Q.associatedOp = P.associatedOp :=
  ClosedSemiboundedForm.associatedOp_eq_of_same_form he
    (ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext (hf u))

set_option maxHeartbeats 500000 in
private theorem ham_congr (v w : FormBoundedPotential N q) (h : v.pot =ᵐ[volume] w.pot)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    coulombHamiltonian v lam hlam = coulombHamiltonian w lam hlam := by
  have he : (manyBodyClosedForm v lam hlam).emb = (manyBodyClosedForm w lam hlam).emb :=
    (manyBodyClosedForm_emb v lam hlam).trans (manyBodyClosedForm_emb w lam hlam).symm
  have hf (u z : H1As N q) : oneBodyForm v u z = oneBodyForm w u z := by
    rw [oneBodyForm_apply, oneBodyForm_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [(UCP.particle_quasi i).ae h] with X hx
    rw [hx]
  have hb (u z : H1As N q) : (manyBodyClosedForm v lam hlam).form u z =
      (manyBodyClosedForm w lam hlam).form u z := by
    change manyBodyForm v lam u z = manyBodyForm w lam u z
    exact (manyBodyForm_apply v lam u z).trans ((congrArg
      (fun c : ℂ => kineticForm N q u z + c + (lam : ℂ) * repulsionForm N q u z)
      (hf u z)).trans (manyBodyForm_apply w lam u z).symm)
  exact equal_ops (manyBodyClosedForm v lam hlam) (manyBodyClosedForm w lam hlam) he hb

theorem coulombHamiltonian_ofPotentialSpaceV_nuclearCoulomb_eq
    {n qSpin M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3) {lam : ℝ} (hlam : 0 ≤ lam) :
    coulombHamiltonian (.ofPotentialSpaceV n qSpin (nuclearCoulombV Z R)) lam hlam =
      coulombHamiltonian (.nuclearCoulomb Z R) lam hlam := by
  refine ham_congr _ _ ?_ hlam
  filter_upwards [nuclearCoulombV_ae Z R] with x hx
  rw [FormBoundedPotential.ofPotentialSpaceV_pot, FormBoundedPotential.nuclearCoulomb_pot]
  exact hx

/-! The graph of the free Friedrichs operator carries the maximum graph norm. -/

def kineticClosedForm {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : V →L[ℂ] H) (hJ : Function.Injective J) (hd : Dense (Set.range J))
    (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (hs : ∀ u v, B v u = star (B u v))
    (he : ∀ u, 1/2 * ‖u‖ ^ 2 ≤ (B u u).re + 1/2 * ‖J u‖ ^ 2) :
    ClosedSemiboundedForm V H where
  emb := J
  emb_injective := hJ
  emb_dense := hd
  form := B
  form_symm := hs
  gamma := 1/2
  c_low := 1/2
  hc_low := by norm_num
  c_high := ‖B‖ + 1
  hc_high := by positivity
  coercive := he
  bounded u v := ((B u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) (norm_nonneg _))

def freeForm (N q : ℕ) : ClosedSemiboundedForm (H1As N q) (L2As N q) :=
  kineticClosedForm H1As.toL2As H1As.toL2As_injective dense_H1As_in_L2As
    (kineticForm N q) kineticForm_symm fun u => by
      rw [h1As_norm_sq, kineticForm_diag_re]; linarith

def T_kin (N q : ℕ) : L2As N q →ₗ.[ℂ] L2As N q := (freeForm N q).associatedOp

theorem T_kin_isSelfAdjoint (N q : ℕ) : IsSelfAdjoint (T_kin N q) :=
  (freeForm N q).associatedOp_isSelfAdjoint

abbrev H2As (N qSpin : ℕ) := ↥(T_kin N qSpin).graph

namespace H2As

def toL2 (u : H2As N q) : L2As N q := u.val.1

def toDomain (u : H2As N q) : (T_kin N q).domain :=
  ⟨u.toL2, LinearPMap.mem_domain_of_mem_graph u.property⟩

def ofDomain (u : (T_kin N q).domain) : H2As N q :=
  ⟨(u.val, T_kin N q u), (T_kin N q).mem_graph u⟩

def toH1As (u : H2As N q) : H1As N q := (freeForm N q).domainToV u.toDomain

@[simp] theorem toL2As_toH1As (u : H2As N q) :
    H1As.toL2As u.toH1As = u.toL2 := (freeForm N q).emb_domainToV u.toDomain

theorem toL2_injective : Function.Injective (toL2 (N := N) (q := q)) := by
  intro x y h
  exact Subtype.ext (Prod.ext h ((T_kin N q).mem_graph_snd_inj' x.property y.property h))

theorem norm_eq (u : H2As N q) : ‖u‖ = max ‖u.toL2‖ ‖T_kin N q u.toDomain‖ := by
  have h : u.val.2 = T_kin N q u.toDomain :=
    (LinearPMap.image_iff u.toDomain.property).mpr u.property
  rw [← h]
  rfl

instance : CompleteSpace (H2As N q) :=
  (freeForm N q).associatedOp_isClosed.completeSpace_coe

theorem kineticForm_eq (u : H2As N q) (w : H1As N q) :
    kineticForm N q w u.toH1As = ⟪H1As.toL2As w, T_kin N q u.toDomain⟫_ℂ :=
  ((freeForm N q).associatedOp_form_eq' u.toDomain w).symm

end H2As

theorem T_kin_domain_eq_H2As (N q : ℕ) :
    ((T_kin N q).domain : Set (L2As N q)) = Set.range (H2As.toL2 (N := N) (q := q)) := by
  ext x
  exact ⟨fun h => ⟨H2As.ofDomain ⟨x,h⟩, rfl⟩, by rintro ⟨u,rfl⟩; exact u.toDomain.property⟩

private theorem sobolev_inner (u w : SobolevH1 N q) :
    ⟪u,w⟫_ℂ = ⟪u.toL2,w.toL2⟫_ℂ +
      ∑ k, ⟪SobolevH1.weakDeriv k u, SobolevH1.weakDeriv k w⟫_ℂ := by
  change ⟪u.val,w.val⟫_ℂ = _
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  rfl

private theorem free_shift (u w : H1As N q) :
    (freeForm N q).shifted u w = (1/2 : ℂ) * ⟪u,w⟫_ℂ := by
  rw [ClosedSemiboundedForm.shifted_apply]
  change kineticForm N q u w + ((↑(1/2 : ℝ) : ℂ)) * ⟪u.val.toL2,w.val.toL2⟫_ℂ =
    (1/2 : ℂ) * ⟪u.val,w.val⟫_ℂ
  rw [kineticForm_apply, sobolev_inner]
  push_cast
  ring

private theorem dense_resolvent {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : ClosedSemiboundedForm V H) (hs : ∀ u w, Q.shifted u w = (1/2 : ℂ) * ⟪u,w⟫_ℂ) :
    Dense (Q.resolvent.range : Set V) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure]
  suffices Q.resolvent.rangeᗮ = ⊥ by rw [this, Submodule.bot_orthogonal_eq_top]
  apply eq_bot_iff.mpr
  intro u hu
  have hz : ⟪Q.emb u,Q.emb u⟫_ℂ = 0 := by
    have hh : ⟪Q.resolvent (Q.emb u),u⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hu _ ⟨Q.emb u,rfl⟩
    rw [← Q.resolvent_spec, hs, hh, mul_zero]
  exact Q.emb_injective ((inner_self_eq_zero.mp hz).trans (map_zero Q.emb).symm)

theorem H2As.dense_toH1As : Dense (Set.range (H2As.toH1As (N := N) (q := q))) := by
  apply (dense_resolvent (freeForm N q) free_shift).mono
  rintro _ ⟨f,rfl⟩
  exact ⟨H2As.ofDomain ((freeForm N q).domEquiv f), (freeForm N q).domainToV_domEquiv f⟩

section Regularity

private theorem pair_limit {f : ℕ → Ltwo d} {g : Euclid d → ℂ} (hg : MemLp g 2 volume)
    (h : Tendsto f atTop (𝓝 (hg.toLp g))) {φ : Euclid d → ℂ} (hφ : MemLp φ 2 volume) :
    Tendsto (fun n => ∫ x, f n x * φ x) atTop (𝓝 (∫ x, g x * φ x)) := by
  let B := (ContinuousLinearMap.mul ℂ ℂ).lpPairing (volume : Measure (Euclid d)) 2 2
  have eq (w : Ltwo d) : B w (hφ.toLp φ) = ∫ x, w x * φ x := by
    unfold B
    rw [lpPairing_eq_integral]
    exact integral_congr_ae (hφ.coeFn_toLp.mono fun x hx => congrArg (w x * ·) hx)
  have he : B (hg.toLp g) (hφ.toLp φ) = ∫ x, g x * φ x := by
    rw [eq]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx => congrArg (· * φ x) hx)
  rw [← he]
  exact (((B.flip (hφ.toLp φ)).continuous.tendsto _).comp h).congr fun n => eq _

private theorem weak_limit {T : (Euclid d → ℂ) → Euclid d → ℂ}
    (ht : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → Continuous (T φ) ∧ HasCompactSupport (T φ))
    {f g : ℕ → Ltwo d} {u v : Euclid d → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hf : Tendsto f atTop (𝓝 (hu.toLp u))) (hg : Tendsto g atTop (𝓝 (hv.toLp v)))
    (hw : ∀ n, WeakPair T (f n) (g n) univ) : WeakPair T u v univ := by
  refine ⟨(hu.locallyIntegrable one_le_two).locallyIntegrableOn _,
    (hv.locallyIntegrable one_le_two).locallyIntegrableOn _, fun φ hp hs h => ?_⟩
  obtain ⟨hc,hts⟩ := ht φ hp hs
  exact tendsto_nhds_unique ((pair_limit hv hg (hp.continuous.memLp_of_hasCompactSupport hs)).congr
    fun n => (hw n).test φ hp hs h) (pair_limit hu hf (hc.memLp_of_hasCompactSupport hts))

private structure Jet (u l : Ltwo d) where
  a : Fin d → Ltwo d
  b : Fin d → Fin d → Ltwo d
  first : ∀ i, HasWeakPartialDerivEuclid d u (a i) i
  second : ∀ i j, HasWeakPartialDerivEuclid d (a i) (b i j) j
  lap : HasWeakLaplacian d u l

private def jetOfGraph (z : Ltwo d × Ltwo d) (hz : z ∈ graph d) : Jet z.1 z.2 := by
  let f := hz.choose
  have h := hz.choose_spec
  have hf : ContDiff ℝ ∞ f := h.1
  have hs : HasCompactSupport f := h.2.1
  have ha i := (coordDeriv_contDiff hf i).continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (coordDeriv_compact hs i)
  have hb i j := (coordDeriv_contDiff (coordDeriv_contDiff hf i) j).continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (coordDeriv_compact (coordDeriv_compact hs i) j)
  exact ⟨fun i => (ha i).toLp _, fun i j => (hb i j).toLp _,
    fun i => (hasWeakPartialDerivEuclid_of_contDiff hf i).congr h.2.2.1.symm
      (ha i).coeFn_toLp.symm,
    fun i j => (hasWeakPartialDerivEuclid_of_contDiff (coordDeriv_contDiff hf i) j).congr
      (ha i).coeFn_toLp.symm (hb i j).coeFn_toLp.symm,
    (hasWeakLaplacian_of_contDiff hf).congr h.2.2.1.symm h.2.2.2.symm⟩

private theorem weak_sub {T : (Euclid d → ℂ) → Euclid d → ℂ}
    (ht : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → Continuous (T φ) ∧ HasCompactSupport (T φ))
    {u v g h : Ltwo d} (hu : WeakPair T u g univ) (hv : WeakPair T v h univ) :
    WeakPair T (u-v : Ltwo d) (g-h : Ltwo d) univ := by
  have he := hu.add (hv.smul (-1)) ht
  simp only [neg_one_smul, ← sub_eq_add_neg] at he
  exact he.congr (Lp.coeFn_sub _ _).symm (Lp.coeFn_sub _ _).symm

private theorem diff_test (i : Fin d) (φ : Euclid d → ℂ) (hp : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) :
    Continuous (-coordDeriv i φ) ∧ HasCompactSupport (-coordDeriv i φ) :=
  ⟨(coordDeriv_contDiff hp i).continuous.neg, (coordDeriv_compact hs i).neg⟩

private theorem lap_test (φ : Euclid d → ℂ) (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Continuous (classicalLaplacian φ) ∧ HasCompactSupport (classicalLaplacian φ) :=
  ⟨(classicalLaplacian_contDiff hp).continuous, classicalLaplacian_compact hs⟩

private def Jet.sub {u v g h : Ltwo d} (x : Jet u g) (y : Jet v h) : Jet (u-v) (g-h) :=
  ⟨fun i => x.a i - y.a i, fun i j => x.b i j - y.b i j,
    fun i => weak_sub (diff_test i) (x.first i) (y.first i),
    fun i j => weak_sub (diff_test j) (x.second i j) (y.second i j),
    weak_sub lap_test x.lap y.lap⟩

private theorem Jet.bounds {u l : Ltwo d} (x : Jet u l) :
    (∀ i, ‖x.a i‖ ^ 2 ≤ ‖u‖ * ‖l‖) ∧ (∀ i j, ‖x.b i j‖ ^ 2 ≤ ‖l‖ ^ 2) := by
  have hu := IsGlobalH2.of_derivatives (Lp.memLp u) x.first x.second
    (fun i => Lp.memLp (x.a i)) (fun i j => Lp.memLp (x.b i j))
  have he (v : Ltwo d) {f : Euclid d → ℂ} (h : f =ᵐ[volume] v) :
      (∫ y, ‖f y‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
    exact integral_congr_ae (h.mono fun y hy => by dsimp only; rw [hy, real_inner_self_eq_norm_sq])
  constructor
  · intro i
    rw [← he _ (x.first i).eq_rep]
    apply le_trans (Finset.single_le_sum (f := fun k => ∫ y, ‖weakGrad d u k y‖ ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ i))
    rw [← dirichlet, ← energy_inner hu (u,l) EventuallyEq.rfl x.lap.eq_rep.symm]
    exact (neg_le_abs _).trans (norm_inner_le_norm (𝕜 := ℝ) u l)
  · intro i j
    have h := ((x.second i j).congr (x.first i).eq_rep.symm EventuallyEq.rfl).eq_rep
    rw [← he _ h, ← he l x.lap.eq_weakLaplacian, ← hu.hessian_energy]
    exact (Finset.single_le_sum (f := fun k => ∫ y, ‖weakHessian d u i k y‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ m, ∫ y, ‖weakHessian d u k m y‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i))


private theorem graph_regular {u l : Euclid d → ℂ} (hu : MemLp u 2 volume)
    (hl : MemLp l 2 volume) (h : (hu.toLp u,hl.toLp l) ∈ closure (graph d)) :
    IsGlobalH2 d u ∧ weakLaplacian d u =ᵐ[volume] l := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h
  let J (k : ℕ) := jetOfGraph (z k) (hz k)
  have aux (y : ℕ → Ltwo d) (hy : ∀ m n, ‖y m - y n‖ ^ 2 ≤ dist (z m) (z n) ^ 2) :
      ∃ v : Ltwo d, Tendsto y atTop (𝓝 ((Lp.memLp v).toLp v)) := by
    have hc : CauchySeq y := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
      refine ⟨k, fun m hm n hn => lt_of_le_of_lt ?_ (hk m hm n hn)⟩
      rw [dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp (hy m n)
    simpa only [Lp.toLp_coeFn] using cauchySeq_tendsto_of_complete hc
  have ha i := aux (fun k => (J k).a i) fun m n => by
    apply ((Jet.sub (J m) (J n)).bounds.1 i).trans
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
  have hb i j := aux (fun k => (J k).b i j) fun m n => by
    apply ((Jet.sub (J m) (J n)).bounds.2 i j).trans
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    gcongr
    exact le_max_right _ _
  choose a h₁ using ha
  choose b h₂ using hb
  refine ⟨IsGlobalH2.of_derivatives (a := fun i => ⇑(a i)) (b := fun i j => ⇑(b i j))
    hu (fun i => weak_limit (diff_test i) hu (Lp.memLp _) ht.fst_nhds (h₁ i) (fun k => (J k).first i))
    (fun i j => weak_limit (diff_test j) (Lp.memLp _) (Lp.memLp _) (h₁ i) (h₂ i j)
      (fun k => (J k).second i j)) (fun _ => Lp.memLp _) (fun _ _ => Lp.memLp _), ?_⟩
  exact (weak_limit lap_test hu hl ht.fst_nhds ht.snd_nhds (fun k => (J k).lap)).eq_rep

private theorem regular_of_average {u l : Euclid d → ℂ} (hu : MemLp u 2 volume)
    (hl : MemLp l 2 volume) (ha : ∀ ρ : ContDiffBump (0 : Euclid d),
      classicalLaplacian (smoothAverage ρ u) = smoothAverage ρ l) :
    IsGlobalH2 d u ∧ weakLaplacian d u =ᵐ[volume] l := by
  apply graph_regular hu hl
  obtain ⟨b,_,ht⟩ := small_bumps d zero_lt_one
  have h := TauCeti.tendsto_normedBumpLp (p := 2) (mu := volume) (F := ℂ) ENNReal.ofNat_ne_top ht
  apply isClosed_closure.mem_of_tendsto ((h (hu.toLp u)).prodMk_nhds (h (hl.toLp l)))
  filter_upwards with n
  let ρ := b n
  let T := TauCeti.normedBumpLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top ρ volume
  have he : T (hl.toLp l) = lapConv ρ (hu.toLp u) := by
    apply Lp.ext
    refine (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top ρ hl).trans ?_
    change smoothAverage ρ l =ᵐ[volume] _
    rw [← ha]
    exact (lapConv_ae ρ hu).symm
  change (T _, T _) ∈ _
  rw [he]
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (compact_dense hu)
  apply mem_closure_of_tendsto (((T.continuous.tendsto _).comp hlim).prodMk_nhds
    (((lapConv ρ).continuous.tendsto _).comp hlim))
  filter_upwards with m
  obtain ⟨f,hf,hs,heq⟩ := hz m
  simp only [Function.comp_apply, heq]
  exact ⟨smoothAverage ρ f, smoothAverage_contDiff _ (hf.locallyIntegrable one_le_two),
    ρ.hasCompactSupport_normed.convolution _ hs,
    TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top ρ hf, lapConv_ae ρ hf⟩

end Regularity


section Spin

private theorem proj_inner (w : L2ManyBody N q) (u : L2As N q) :
    ⟪antisymProjL2 w,u.val⟫_ℂ = ⟪w,u.val⟫_ℂ := by
  obtain ⟨u,v,hv⟩ := u
  change antisymProjL2 v = u at hv
  subst u
  rw [antisymProjL2_selfAdjoint]
  exact congrArg (inner ℂ w) (DFunLike.congr_fun antisymProjL2_idempotent v)

set_option maxHeartbeats 500000 in
private theorem full_kinetic (u : H2As N q) (w : SobolevH1 N q) :
    (1/2 : ℂ) * ∑ k, ⟪SobolevH1.weakDeriv k w, SobolevH1.weakDeriv k u.toH1As.val⟫_ℂ =
      ⟪w.toL2,(T_kin N q u.toDomain).val⟫_ℂ := by
  have hp : antisymProjH1 u.toH1As.val = u.toH1As.val := by
    obtain ⟨v,hv⟩ := u.toH1As.property
    change antisymProjH1 v = u.toH1As.val at hv
    rw [← hv]
    exact DFunLike.congr_fun antisymProjH1_idempotent v
  have he := antisymProjH1_selfAdjoint w u.toH1As.val
  rw [hp, sobolev_inner (antisymProjH1 w) _, sobolev_inner w _, antisymProjH1_toL2 w,
    show u.toH1As.val.toL2 = u.toL2.val from congrArg Subtype.val u.toL2As_toH1As,
    proj_inner] at he
  rw [← add_left_cancel he]
  let v : H1As N q := ⟨antisymProjH1 w, ⟨w,rfl⟩⟩
  refine (kineticForm_apply v u.toH1As).symm.trans ((u.kineticForm_eq v).trans ?_)
  change ⟪(antisymProjH1 w).toL2,(T_kin N q u.toDomain).val⟫_ℂ = _
  rw [antisymProjH1_toL2, proj_inner]

private abbrev spin (u : L2ManyBody N q) (σ : Fin N → Fin q) (X : Config N) := u X σ

private theorem spin_mem (u : L2ManyBody N q) (σ : Fin N → Fin q) :
    MemLp (spin u σ) 2 volume :=
  (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin N → Fin q => ℂ) σ).comp_memLp u

private theorem spin_integral (u : L2ManyBody N q) (σ : Fin N → Fin q)
    {φ : Config N → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    (∫ X, φ X • spin u σ X) = (∫ X, φ X • u X) σ := by
  let P : SpinSpace N q →L[ℝ] ℂ := PiLp.proj 2 _ σ
  exact P.integral_comp_comm (integrable_test_smul u hc hs)

private theorem spin_inner (u w : L2ManyBody N q) (σ : Fin N → Fin q) (φ : Config N → ℝ)
    (hw : ⇑w =ᵐ[volume] fun X => φ X • EuclideanSpace.single σ (1 : ℂ)) :
    ⟪w,u⟫_ℂ = ∫ X, φ X • spin u σ X := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw] with X hx
  rw [hx, inner_smul_left_eq_smul, EuclideanSpace.inner_single_left, map_one, one_mul]

private def partialR (k : Fin N × Fin 3) (φ : Config N → ℝ) (X : Config N) :=
  fderiv ℝ φ X (EuclideanSpace.single k 1)

private theorem partialR_smooth {φ : Config N → ℝ} (hp : ContDiff ℝ ∞ φ) (k : Fin N × Fin 3) :
    ContDiff ℝ ∞ (partialR k φ) := partial_smooth hp _

private theorem spin_ibp (u : SobolevH1 N q) (σ : Fin N → Fin q) (k : Fin N × Fin 3)
    {φ : Config N → ℝ} (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ X, φ X • spin (SobolevH1.weakDeriv k u) σ X) =
      - ∫ X, partialR k φ X • spin u.toL2 σ X := by
  rw [spin_integral _ _ hp.continuous hs, spin_integral _ _ (partialR_smooth hp k).continuous
    (hs.fderiv_apply ℝ _)]
  have h := u.hasWeakPartialDeriv k φ hp hs
  unfold partialR
  rw [h, PiLp.neg_apply, neg_neg]

private theorem spin_test (u : H2As N q) (σ : Fin N → Fin q)
    {φ : Config N → ℝ} (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∑ k, ∫ X, partialR k (partialR k φ) X • spin u.toL2.val σ X) =
      ∫ X, φ X • ((-2 : ℂ) * spin (T_kin N q u.toDomain).val σ X) := by
  let e : SpinSpace N q := EuclideanSpace.single σ 1
  let f := fun X => φ X • e
  have hf : ContDiff ℝ ∞ f := hp.smul contDiff_const
  have hc : HasCompactSupport f := hs.comp_left (g := fun r : ℝ => r • e) (zero_smul ℝ e)
  let w := SobolevH1.ofSmoothCompact f hf hc
  have h (k) : ⟪SobolevH1.weakDeriv k w, SobolevH1.weakDeriv k u.toH1As.val⟫_ℂ =
      - ∫ X, partialR k (partialR k φ) X • spin u.toL2.val σ X := by
    have hd : ⇑(SobolevH1.weakDeriv k w) =ᵐ[volume] fun X => partialR k φ X • e := by
      refine (SobolevH1.ofSmoothCompact_weakDeriv_ae f hf hc k).trans (Eventually.of_forall ?_)
      intro X
      dsimp only [f]
      rw [((hp.differentiable (by simp) X).hasFDerivAt.smul_const e).fderiv]
      rfl
    rw [spin_inner _ _ σ (partialR k φ) hd,
      spin_ibp _ _ _ (partialR_smooth hp k) (hs.fderiv_apply ℝ _),
      show u.toH1As.val.toL2 = u.toL2.val from congrArg Subtype.val u.toL2As_toH1As]
  have hw := full_kinetic u w
  rw [spin_inner _ _ σ φ (SobolevH1.ofSmoothCompact_toL2_ae f hf hc)] at hw
  simp_rw [h, Finset.sum_neg_distrib] at hw
  simp_rw [← mul_smul_comm, integral_const_mul, ← hw]
  ring


private theorem kernel_deriv {K : Euclid (3*N) → ℝ} (hK : ContDiff ℝ ∞ K)
    (x : Euclid (3*N)) (k : Fin N × Fin 3) :
    partialR k (fun X => K (x - configEquivEuclidean N X)) =
      fun X => -diffK (configIndex N k) K (x - configEquivEuclidean N X) := by
  funext X
  have h := ((hK.differentiable (by simp) (x - configEquivEuclidean N X)).hasFDerivAt.comp X
    ((hasFDerivAt_const x X).sub (configEquivEuclidean N).hasFDerivAt))
  unfold partialR
  change fderiv ℝ (K ∘ ((fun _ => x) - ⇑(configEquivEuclidean N))) X _ = _
  rw [h.fderiv, comp_apply]
  simp [diffK]

private theorem kernel_second {K : Euclid (3*N) → ℝ} (hK : ContDiff ℝ ∞ K)
    (x : Euclid (3*N)) (k : Fin N × Fin 3) (X : Config N) :
    partialR k (partialR k (fun Y => K (x - configEquivEuclidean N Y))) X =
      diffK (configIndex N k) (diffK (configIndex N k) K) (x - configEquivEuclidean N X) := by
  rw [kernel_deriv hK]
  have h := congrFun (kernel_deriv (diffK_smooth hK (configIndex N k)) x k) X
  unfold partialR at *
  rw [fderiv_fun_neg, neg_apply, h, neg_neg]

private theorem conv_spin (K : Euclid (3*N) → ℝ) (x : Euclid (3*N)) (u : Config N → ℂ) :
    convolution K (u ∘ (configEquivEuclidean N).symm) (lsmul ℝ ℝ) volume x =
      ∫ X, K (x - configEquivEuclidean N X) • u X := by
  rw [convolution_lsmul_swap, integral_config]
  simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]

theorem H2As.spin_regular (u : H2As N q) (σ : Fin N → Fin q) :
    IsGlobalH2 (3*N) (fun x => u.toL2.val ((configEquivEuclidean N).symm x) σ) ∧
    weakLaplacian (3*N) (fun x => u.toL2.val ((configEquivEuclidean N).symm x) σ) =ᵐ[volume]
      fun x => (-2 : ℂ) * (T_kin N q u.toDomain).val ((configEquivEuclidean N).symm x) σ := by
  let a := spin u.toL2.val σ
  let b := fun X => (-2 : ℂ) * spin (T_kin N q u.toDomain).val σ X
  let e := configEquivEuclidean N
  have ha : MemLp (a ∘ e.symm) 2 volume :=
    (spin_mem _ _).comp_measurePreserving e.symm.measurePreserving
  have hb : MemLp (b ∘ e.symm) 2 volume :=
    ((spin_mem _ _).const_smul (-2 : ℂ)).comp_measurePreserving e.symm.measurePreserving
  apply regular_of_average ha hb
  intro ρ
  funext x
  let K := ρ.normed volume
  have hK : ContDiff ℝ ∞ K := ρ.contDiff_normed
  have hs : HasCompactSupport K := ρ.hasCompactSupport_normed
  have hp : ContDiff ℝ ∞ (fun X => K (x - e X)) :=
    hK.comp (contDiff_const.sub e.toContinuousLinearEquiv.contDiff)
  have hc : HasCompactSupport (fun X => K (x - e X)) :=
    hs.comp_homeomorph (e.toHomeomorph.trans (Homeomorph.subLeft x))
  have hi := ha.locallyIntegrable one_le_two
  unfold classicalLaplacian smoothAverage
  rw [← (configIndex N).sum_comp, conv_spin]
  refine Eq.trans ?_ (spin_test u σ hp hc)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diff_conv hK hs hi, diff_conv (diffK_smooth hK _) (hs.fderiv_apply ℝ _) hi, conv_spin]
  exact integral_congr_ae (Eventually.of_forall fun X =>
    congrArg (· • a X) (kernel_second hK x k X).symm)

theorem H2As.isGlobalH2 (u : H2As N q) (σ : Fin N → Fin q) :
    IsGlobalH2 (3*N) (fun x => u.toL2.val ((configEquivEuclidean N).symm x) σ) :=
  (u.spin_regular σ).1

theorem T_kin_apply_spin_ae (u : H2As N q) (σ : Fin N → Fin q) :
    (fun x => (T_kin N q u.toDomain).val ((configEquivEuclidean N).symm x) σ) =ᵐ[volume]
      fun x => -(1/2 : ℂ) * weakLaplacian (3*N)
        (fun y => u.toL2.val ((configEquivEuclidean N).symm y) σ) x := by
  filter_upwards [(u.spin_regular σ).2] with x hx
  rw [hx]
  ring

end Spin


section Multiplication

private def Small (V : Config N → ℝ) : Prop :=
  ∀ ⦃η : ℝ⦄, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Config N → ℂ},
    IsGlobalH2 (3*N) (f ∘ (configEquivEuclidean N).symm) →
    MemLp (V • f) 2 volume ∧ lpNorm (V • f) 2 volume ≤
      η * lpNorm (configWeakLaplacian f) 2 volume + K * lpNorm f 2 volume

private theorem Small.add {V W : Config N → ℝ} (hv : Small V) (hw : Small W) :
    Small (V + W) := by
  intro η hη
  obtain ⟨A,hA,ha⟩ := hv (half_pos hη)
  obtain ⟨B,hB,hb⟩ := hw (half_pos hη)
  refine ⟨A+B,add_nonneg hA hB,fun {f} hf => ?_⟩
  rw [add_smul]
  exact ⟨(ha hf).1.add (hb hf).1, (lpNorm_add_le (ha hf).1 one_le_two).trans (by
    linarith [(ha hf).2,(hb hf).2])⟩

private theorem Small.sum {ι : Type} (s : Finset ι) (V : ι → Config N → ℝ)
    (h : ∀ i ∈ s, Small (V i)) : Small (fun X => ∑ i ∈ s, V i X) := by
  classical
  rw [show (fun X => ∑ i ∈ s, V i X) = ∑ i ∈ s, V i from funext fun _ =>
    (Finset.sum_apply ..).symm]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro η hη
    refine ⟨0, le_rfl, fun hf => ?_⟩
    rw [zero_smul, lpNorm_zero]
    exact ⟨MemLp.zero, by rw [zero_mul, add_zero]; exact mul_nonneg hη.le lpNorm_nonneg⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem Small.congr {V W : Config N → ℝ} (hv : Small V) (he : V =ᵐ[volume] W) :
    Small W := by
  intro η hη
  obtain ⟨A,hA,ha⟩ := hv hη
  refine ⟨A,hA,fun {f} hf => ?_⟩
  have h : V • f =ᵐ[volume] W • f := he.smul EventuallyEq.rfl
  refine ⟨(ha hf).1.ae_eq h, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae h]
  exact (ha hf).2

private theorem coord_small {v : PotentialSpaceV} (hv : IsGarriguePotential v) (i : Fin N) :
    Small (fun X => v (particlePos i X)) := by
  obtain ⟨p,hp,b,c,hb,hc,he⟩ := hv
  have h₁ : Small (b ∘ particlePos i) := fun ⦃_⦄ hη => coord_Lp_infinitesimal_relBound i hp hb hη
  have h₂ : Small (c ∘ particlePos i) := fun ⦃_⦄ hη =>
    coord_Lp_infinitesimal_relBound i (by finiteness) hc hη
  exact (h₁.add h₂).congr ((UCP.particle_quasi i).ae he.symm)

def pairV (i j : Fin N) (X : Config N) : ℝ :=
  ‖particlePos i X - particlePos j X‖⁻¹

private theorem pair_small {i j : Fin N} (hij : i ≠ j) (lam : ℝ) :
    Small (fun X => lam * pairV i j X) := by
  obtain ⟨a,b,ha,hb,he⟩ := coulomb_split 0
  simp only [sub_zero] at he
  let P := fun X => particlePos i X - particlePos j X
  have h₁ : Small ((lam • a) ∘ P) := fun ⦃_⦄ hη =>
    pair_Lp_infinitesimal_relBound hij five_halves_gt (ha.const_smul lam) hη
  have h₂ : Small ((lam • b) ∘ P) := fun ⦃_⦄ hη =>
    pair_Lp_infinitesimal_relBound hij (by finiteness) (hb.const_smul lam) hη
  apply (h₁.add h₂).congr
  filter_upwards with X
  change lam * a (P X) + lam * b (P X) = lam * ‖P X‖⁻¹
  rw [← mul_add, show ‖P X‖⁻¹ = a (P X) + b (P X) from congrFun he (P X)]

def totalPotential (N : ℕ) (v : PotentialSpaceV) (lam : ℝ) (X : Config N) : ℝ :=
  (∑ i, v (particlePos i X)) + lam * ∑ i, ∑ j ∈ Finset.Ioi i, pairV i j X

private theorem total_small_op {v : PotentialSpaceV} (hv : IsGarriguePotential v) (lam : ℝ) :
    Small (totalPotential N v lam) := by
  have ha := Small.sum Finset.univ (fun i : Fin N => fun X => v (particlePos i X))
    (fun i _ => coord_small hv i)
  have hb := Small.sum Finset.univ (fun i : Fin N => fun X =>
    ∑ j ∈ Finset.Ioi i, lam * pairV i j X) fun i _ =>
      Small.sum (Finset.Ioi i) (fun j X => lam * pairV i j X)
        fun j hj => pair_small (Finset.mem_Ioi.mp hj).ne lam
  apply (ha.add hb).congr
  filter_upwards with X
  simp only [Pi.add_apply, totalPotential, Finset.mul_sum]


private theorem spin_norm_sq {f : Config N → SpinSpace N q} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∑ σ, lpNorm (fun X => f X σ) 2 volume ^ 2 := by
  have h σ := hf.eval_piLp σ
  rw [lp_two_sq hf.aestronglyMeasurable]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [integral_finsetSum _ (fun σ _ =>
    (memLp_two_iff_integrable_sq_norm (h σ).aestronglyMeasurable).mp (h σ))]
  exact Finset.sum_congr rfl fun σ _ => (lp_two_sq (h σ).aestronglyMeasurable).symm

private theorem lap_spin_norm (u : H2As N q) (σ : Fin N → Fin q) :
    lpNorm (configWeakLaplacian (spin u.toL2.val σ)) 2 volume =
      2 * lpNorm (spin (T_kin N q u.toDomain).val σ) 2 volume := by
  have he : configWeakLaplacian (spin u.toL2.val σ) =ᵐ[volume]
      (-2 : ℂ) • spin (T_kin N q u.toDomain).val σ := by
    filter_upwards [(measurePreserving_configEquivEuclidean N).quasiMeasurePreserving.ae
      (u.spin_regular σ).2] with X hx
    rw [LinearIsometryEquiv.symm_apply_apply] at hx
    exact hx
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm, lpNorm_const_smul]
  simp

private theorem Small.vector {V : Config N → ℝ} (hV : Small V) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : H2As N q, MemLp (V • ⇑u.toL2.val) 2 volume ∧
      lpNorm (V • ⇑u.toL2.val) 2 volume ≤ K * ‖u.toL2‖ + η * ‖T_kin N q u.toDomain‖ := by
  obtain ⟨K,hK,h⟩ := hV (show 0 < η/4 by positivity)
  refine ⟨2*K,by positivity,fun u => ?_⟩
  have hb σ := h (f := spin u.toL2.val σ) (u.isGlobalH2 σ)
  have hm : MemLp (V • ⇑u.toL2.val) 2 volume := memLp_piLp_iff.mpr fun σ => (hb σ).1
  refine ⟨hm, (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp ?_⟩
  have bound (σ) : lpNorm (V • spin u.toL2.val σ) 2 volume ^ 2 ≤
      (2*K)^2 * lpNorm (spin u.toL2.val σ) 2 volume ^ 2 +
      η^2 * lpNorm (spin (T_kin N q u.toDomain).val σ) 2 volume ^ 2 := by
    have h' := (hb σ).2
    rw [lap_spin_norm] at h'
    refine (pow_le_pow_left₀ lpNorm_nonneg h' 2).trans ?_
    generalize lpNorm (spin u.toL2.val σ) 2 volume = a
    generalize lpNorm (spin (T_kin N q u.toDomain).val σ) 2 volume = b
    nlinarith [sq_nonneg (K*a - η*b/2), sq_nonneg (K*a), sq_nonneg (η*b)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun σ _ => bound σ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [spin_norm_sq hm]
  apply hsum.trans
  unfold spin
  rw [← spin_norm_sq (Lp.memLp u.toL2.val),
    ← spin_norm_sq (Lp.memLp (T_kin N q u.toDomain).val)]
  have hn (y : L2As N q) : lpNorm ⇑y.val 2 volume = ‖y‖ := (Lp.norm_def y.val).symm
  rw [hn, hn, add_sq, mul_pow, mul_pow]
  linarith [show 0 ≤ 2 * (2*K * ‖u.toL2‖) * (η * ‖T_kin N q u.toDomain‖) by positivity]

private theorem Small.mem {V : Config N → ℝ} (hV : Small V) (u : H2As N q) :
    MemLp (V • ⇑u.toL2.val) 2 volume :=
  ((hV.vector (q := q) zero_lt_one).choose_spec.2 u).1


private theorem twice_pair (X : Config N) :
    2 * (∑ i, ∑ j ∈ Finset.Ioi i, pairV i j X) = ∑ i, ∑ j, pairV i j X := by
  have h : (∑ i, ∑ j ∈ Finset.Ioi i, pairV i j X) =
      ∑ i, ∑ j ∈ Finset.Iio i, pairV j i X := Finset.sum_comm' fun i j => by simp
  rw [two_mul]
  conv_lhs => rhs; rw [h]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have lo : Finset.Iio i = Finset.univ.filter (· < i) := by ext; simp
  have hi : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
  rw [lo,hi, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt, hlt.not_gt]
  · simp [pairV]
  · simp [hgt, hgt.not_gt, pairV, norm_sub_rev (particlePos j X)]

theorem totalPotential_perm (v : PotentialSpaceV) (lam : ℝ)
    (π : Equiv.Perm (Fin N)) (X : Config N) :
    totalPotential N v lam (permConfig π X) = totalPotential N v lam X := by
  have he i : particlePos i (permConfig π X) = particlePos (π⁻¹ i) X := by ext; simp
  unfold totalPotential
  simp_rw [he]
  rw [show (∑ i, v (particlePos (π⁻¹ i) X)) = ∑ i, v (particlePos i X) from
    Fintype.sum_equiv π⁻¹ _ _ fun _ => rfl]
  apply congrArg (_ + ·)
  apply congrArg (lam * ·)
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [twice_pair, twice_pair]
  exact Fintype.sum_equiv π⁻¹ _ _ fun i => Fintype.sum_equiv π⁻¹ _ _ fun j => by
    simp only [pairV, he]

theorem image_mem_as (V : Config N → ℝ)
    (hV : ∀ π X, V (permConfig π X) = V X) (u : L2As N q)
    (hu : MemLp (V • ⇑u.val) 2 volume) :
    hu.toLp _ ∈ L2AsSubmodule N q := by
  apply (mem_L2AsSubmodule_iff _).mpr
  intro π
  let c : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)
  have hx : permFn π u.val =ᵐ[volume] c • ⇑u.val := by
    refine (permL2_ae π u.val).symm.trans ?_
    rw [(mem_L2AsSubmodule_iff _).mp u.property π]
    exact Lp.coeFn_smul _ _
  apply Lp.ext
  refine (permL2_ae π _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
  filter_upwards [hx,hu.coeFn_toLp,
    (volume_preserving_permConfig π⁻¹).quasiMeasurePreserving.ae hu.coeFn_toLp] with X h h₁ h₂
  change permSpin π (hu.toLp _ (permConfig π⁻¹ X)) = c • hu.toLp _ X
  rw [h₂,h₁,Pi.smul_apply',Pi.smul_apply',hV]
  refine (((permSpin π).toContinuousLinearEquiv.restrictScalars ℝ).map_smul (V X)
    (u.val (permConfig π⁻¹ X))).trans ?_
  change V X • permFn π u.val X = _
  rw [h,Pi.smul_apply,smul_comm]

variable {v : PotentialSpaceV}

theorem totalPotential_memLp (hv : IsGarriguePotential v) (lam : ℝ)
    (x : (T_kin N q).domain) :
    MemLp (totalPotential N v lam • ⇑x.val.val) 2 volume :=
  Small.mem (total_small_op hv lam) (H2As.ofDomain x)

def potentialImage (hv : IsGarriguePotential v) (lam : ℝ)
    (x : (T_kin N q).domain) : L2As N q :=
  ⟨(totalPotential_memLp hv lam x).toLp _,
    image_mem_as _ (totalPotential_perm v lam) x.val (totalPotential_memLp hv lam x)⟩

theorem potentialImage_ae (hv : IsGarriguePotential v) (lam : ℝ)
    (x : (T_kin N q).domain) :
    ⇑(potentialImage hv lam x).val =ᵐ[volume] totalPotential N v lam • ⇑x.val.val :=
  (totalPotential_memLp hv lam x).coeFn_toLp

def V_tot (N q : ℕ) (hv : IsGarriguePotential v) (lam : ℝ) : L2As N q →ₗ.[ℂ] L2As N q where
  domain := (T_kin N q).domain
  toFun := {
    toFun := potentialImage hv lam
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Lp.ext
      refine (potentialImage_ae hv lam (x+y)).trans (EventuallyEq.trans ?_
        (Lp.coeFn_add (potentialImage hv lam x).val (potentialImage hv lam y).val).symm)
      filter_upwards [potentialImage_ae hv lam x, potentialImage_ae hv lam y,
        Lp.coeFn_add x.val.val y.val.val] with X hx hy he
      change totalPotential N v lam X • (x.val.val+y.val.val) X = _
      rw [he,Pi.add_apply,Pi.add_apply,hx,hy,smul_add]
      rfl
    map_smul' := by
      intro c x
      apply Subtype.ext
      apply Lp.ext
      refine (potentialImage_ae hv lam (c • x)).trans (EventuallyEq.trans ?_
        (Lp.coeFn_smul c (potentialImage hv lam x).val).symm)
      filter_upwards [potentialImage_ae hv lam x, Lp.coeFn_smul c x.val.val] with X hx he
      change totalPotential N v lam X • (c • x.val.val) X = _
      rw [he,Pi.smul_apply,Pi.smul_apply,hx,Pi.smul_apply',smul_comm] }

theorem V_tot_symmetric (hv : IsGarriguePotential v) (lam : ℝ) :
    (V_tot N q hv lam).IsFormalAdjoint (V_tot N q hv lam) := by
  intro x y
  change ⟪(potentialImage hv lam x).val,y.val.val⟫_ℂ =
    ⟪x.val.val,(potentialImage hv lam y).val⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialImage_ae hv lam x, potentialImage_ae hv lam y] with X hx hy
  rw [hx,hy,Pi.smul_apply',Pi.smul_apply',inner_smul_left_eq_smul,inner_smul_right_eq_smul]

theorem V_tot_infinitesimal (hv : IsGarriguePotential v) (lam : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ (V_tot N q hv lam).IsRelativelyBounded (T_kin N q) K η := by
  obtain ⟨K,hK,h⟩ := Small.vector (q := q) (total_small_op (N := N) hv lam) hη
  refine ⟨K,hK,le_refl _,fun x => ?_⟩
  change ‖(totalPotential_memLp hv lam x).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact (h (H2As.ofDomain x)).2

theorem kinetic_add_potential_isSelfAdjoint (hv : IsGarriguePotential v) (lam : ℝ) :
    IsSelfAdjoint (T_kin N q + V_tot N q hv lam) := by
  obtain ⟨_,_,h⟩ := V_tot_infinitesimal (N := N) (q := q) hv lam
    (show (0:ℝ) < 1/2 by norm_num)
  exact (T_kin_isSelfAdjoint N q).add_of_isRelativelyBounded
    (V_tot_symmetric hv lam) h (by norm_num)


private theorem scalar_pairing (v : PotentialSpaceV) (lam : ℝ) (I : Config N → ℂ)
    (ha : ∀ i, Integrable (fun X => (v (particlePos i X) : ℂ) * I X) volume)
    (hb : ∀ i j : Fin N, j ∈ Finset.Ioi i →
      Integrable (fun X => (pairV i j X : ℂ) * I X) volume) :
    (∑ i, ∫ X, (v (particlePos i X) : ℂ) * I X) +
      (lam : ℂ) * (∑ i, ∑ j ∈ Finset.Ioi i, ∫ X, (pairV i j X : ℂ) * I X) =
      ∫ X, (totalPotential N v lam X : ℂ) * I X := by
  have hc i := integrable_finsetSum (Finset.Ioi i) (hb i)
  simp_rw [← integral_finsetSum _ (hb _)]
  rw [← integral_finsetSum _ (fun i _ => ha i), ← integral_finsetSum _ (fun i _ => hc i),
    ← integral_const_mul, ← integral_add (integrable_finsetSum _ (fun i _ => ha i))
      ((integrable_finsetSum _ (fun i _ => hc i)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with X
  simp only [totalPotential,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
    add_mul,mul_assoc,Finset.sum_mul]

private theorem potential_pairing (v : PotentialSpaceV) (lam : ℝ) (w u : H1As (n+1) q) :
    oneBodyForm (.ofPotentialSpaceV n q v) w u + (lam : ℂ) * repulsionForm (n+1) q w u =
    ∫ X, (totalPotential (n+1) v lam X : ℂ) * ⟪w.val.toL2 X,u.val.toL2 X⟫_ℂ := by
  have h := scalar_pairing v lam (fun X => ⟪w.val.toL2 X,u.val.toL2 X⟫_ℂ)
    (integrable_potential_inner v w.val u.val) (fun i j hj => by
      simpa only [pairV,Complex.real_smul] using
        coulomb_pair_inner_integrable w.val u.val (Finset.mem_Ioi.mp hj).ne)
  exact (congrArg₂ (fun a b : ℂ => a + (lam : ℂ) * b)
    (oneBodyForm_apply (.ofPotentialSpaceV n q v) w u) (repulsionForm_apply w u)).trans h

private theorem image_pairing (hv : IsGarriguePotential v) (lam : ℝ) (u : H2As N q)
    (w : H1As N q) :
    (∫ X, (totalPotential N v lam X : ℂ) * ⟪w.val.toL2 X,u.toH1As.val.toL2 X⟫_ℂ) =
      ⟪H1As.toL2As w,potentialImage hv lam u.toDomain⟫_ℂ := by
  change _ = ⟪w.val.toL2,(potentialImage hv lam u.toDomain).val⟫_ℂ
  rw [L2.inner_def,
    show u.toH1As.val.toL2 = u.toL2.val from congrArg Subtype.val u.toL2As_toH1As]
  apply integral_congr_ae
  filter_upwards [potentialImage_ae hv lam u.toDomain] with X hx
  rw [hx,Pi.smul_apply',inner_smul_right_eq_smul,Complex.real_smul]
  rfl

theorem manyBodyForm_H2As (hv : IsGarriguePotential v) (lam : ℝ)
    (u : H2As (n+1) q) (w : H1As (n+1) q) :
    manyBodyForm (.ofPotentialSpaceV n q v) lam w u.toH1As =
    ⟪H1As.toL2As w,T_kin (n+1) q u.toDomain + potentialImage hv lam u.toDomain⟫_ℂ := by
  exact (manyBodyForm_apply (.ofPotentialSpaceV n q v) lam w u.toH1As).trans
    ((add_assoc _ _ _).trans ((congrArg₂ (· + ·) (u.kineticForm_eq w)
      ((potential_pairing v lam w u.toH1As).trans (image_pairing hv lam u w))).trans
        (inner_add_right ..).symm))

private theorem sum_graph (hv : IsGarriguePotential v) (lam : ℝ)
    (u : H2As N q) : (u.toL2,T_kin N q u.toDomain + potentialImage hv lam u.toDomain) ∈
      (T_kin N q + V_tot N q hv lam).graph :=
  (T_kin N q + V_tot N q hv lam).mem_graph ⟨u.toL2, u.toDomain.property, u.toDomain.property⟩

theorem kinetic_add_potential_le (hv : IsGarriguePotential v) {lam : ℝ} (hlam : 0 ≤ lam) :
    T_kin (n+1) q + V_tot (n+1) q hv lam ≤
      coulombHamiltonian (.ofPotentialSpaceV n q v) lam hlam := by
  let Q := manyBodyClosedForm (.ofPotentialSpaceV n q v) lam hlam
  apply LinearPMap.le_of_le_graph
  intro z hz
  obtain ⟨x,hx,hy⟩ := (LinearPMap.mem_graph_iff _).mp hz
  let u := H2As.ofDomain (N := n+1) (q := q) ⟨x.val,x.property.1⟩
  have he : Q.emb u.toH1As = z.1 := u.toL2As_toH1As.trans hx
  have hf (w) : Q.form w u.toH1As = ⟪Q.emb w,z.2⟫_ℂ :=
    (manyBodyForm_H2As hv lam u w).trans (congrArg (inner ℂ (Q.emb w)) hy)
  obtain ⟨hm,hval⟩ := (Q.associatedOp_mem_domain_iff_left z.1 z.2).mpr ⟨_,he,hf⟩
  exact (Q.associatedOp.mem_graph_iff).mpr ⟨⟨z.1,hm⟩,rfl,hval⟩

theorem kinetic_add_potential_eq (hv : IsGarriguePotential v) {lam : ℝ} (hlam : 0 ≤ lam) :
    T_kin (n+1) q + V_tot (n+1) q hv lam =
      coulombHamiltonian (.ofPotentialSpaceV n q v) lam hlam :=
  LinearPMap.eq_of_le_of_isSelfAdjoint (kinetic_add_potential_isSelfAdjoint hv lam)
    (coulombHamiltonian_isSelfAdjoint _ _ _) (kinetic_add_potential_le hv hlam)

theorem coulombHamiltonian_domain_eq_H2As
    {n qSpin : ℕ} (v : PotentialSpaceV) (hv : IsGarriguePotential v)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam).domain : Set (L2As (n + 1) qSpin)) =
      Set.range (H2As.toL2 (N := n + 1) (q := qSpin)) := by
  rw [← kinetic_add_potential_eq hv hlam, ← T_kin_domain_eq_H2As]
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h,h⟩⟩

theorem coulombHamiltonian_apply_spin_ae
    {n qSpin : ℕ} (v : PotentialSpaceV) (hv : IsGarriguePotential v)
    {lam E : ℝ} (hlam : 0 ≤ lam) (Ψ : L2As (n+1) qSpin)
    (heig : ∃ h : Ψ ∈ (coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam).domain,
      coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam ⟨Ψ,h⟩ = (E : ℂ) • Ψ)
    (σ : Fin (n+1) → Fin qSpin) :
    IsLocalH2 (n+1) (fun X => Ψ.val X σ) ∧
      schrodingerResidual (n+1) v (fun y => ‖y‖⁻¹) lam E (fun X => Ψ.val X σ) =ᵐ[volume] 0 := by
  have hm : Ψ ∈ Set.range (H2As.toL2 (N := n+1) (q := qSpin)) := by
    rw [← coulombHamiltonian_domain_eq_H2As v hv hlam]
    exact heig.choose
  obtain ⟨u,rfl⟩ := hm
  refine ⟨IsGlobalH2.toIsLocalH2 (u.isGlobalH2 σ), ?_⟩
  have hg := sum_graph hv lam u
  rw [kinetic_add_potential_eq hv hlam] at hg
  have he := ((LinearPMap.image_iff heig.choose).mpr hg).trans heig.choose_spec
  let t := (T_kin (n+1) qSpin u.toDomain).val
  let w := (potentialImage hv lam u.toDomain).val
  have he' : t + w = (E : ℂ) • u.toL2.val := congrArg Subtype.val he
  have ha := Lp.coeFn_add t w
  rw [he'] at ha
  filter_upwards [ha, Lp.coeFn_smul (E : ℂ) u.toL2.val, potentialImage_ae hv lam u.toDomain,
    (measurePreserving_configEquivEuclidean (n+1)).quasiMeasurePreserving.ae
      (T_kin_apply_spin_ae u σ)] with X hx hy hw ht
  rw [LinearIsometryEquiv.symm_apply_apply] at ht
  have hs := congrArg (fun z : SpinSpace (n+1) qSpin => z σ) (hx.symm.trans hy)
  change t X σ + w X σ = (E : ℂ) * u.toL2.val X σ at hs
  change t X σ = _ at ht
  change w X = totalPotential (n+1) v lam X • u.toL2.val X at hw
  rw [hw, PiLp.smul_apply, Complex.real_smul, ht] at hs
  change -(1/2 : ℂ) * weakLaplacian (3*(n+1))
    (fun x => u.toL2.val ((configEquivEuclidean (n+1)).symm x) σ)
      (configEquivEuclidean (n+1) X) +
      ((totalPotential (n+1) v lam X - E : ℝ) : ℂ) * u.toL2.val X σ = 0
  rw [Complex.ofReal_sub,sub_mul,← add_sub_assoc,sub_eq_zero]
  exact hs

end Multiplication

end FormalChemPDE.UCP

