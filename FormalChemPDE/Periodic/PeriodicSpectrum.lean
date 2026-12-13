/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.PeriodicManyBody
public import FormalChemPDE.Periodic.SobolevTorus3
public import FormalChemPDE.Periodic.CalderonZygmundTorus3
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralCutoff
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
public import TauCeti.Topology.Algebra.Module.WeakSpace
import all FormalChemPDE.Periodic.PeriodicManyBody

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 22000

open MeasureTheory
open scoped ENNReal InnerProductSpace

private theorem h2_norm_le_free_graph {m q : ℕ} (u : H2AsTorus m q)
    (h : H2AsTorus.toL2As (N := m) (q := q) u ∈ (freeKineticOp m q).domain) :
    let x := H2AsTorus.toL2As (N := m) (q := q) u
    ‖u‖ ≤ 2 * (‖x‖ + ‖freeKineticOp m q ⟨x, h⟩‖) := by
  intro x
  obtain ⟨hx,he⟩ := freeKineticOp_action (⟨x,h⟩ : (freeKineticOp m q).domain)
  have hs := spinKinetic_H2_le_shift u.val
  change ‖u‖ ≤ 2 * ‖(x : L2Torus3N m q) + spinKinetic m q ⟨x,hx⟩‖ at hs
  rw [← he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))

/-- Uniform order-eight Sobolev bound for normalized Hamiltonian eigenvectors. -/
private theorem normalized_eigenvector_h2_bound (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
      (u : H2AsTorus m q) (E : ℝ),
      let x := H2AsTorus.toL2As (N := m) (q := q) u
      ∀ (h : x ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).domain),
        ‖x‖ = 1 → periodicHamiltonian m q hp2 hp3 v w lam hlam ⟨x,h⟩ = (E : ℂ) • x →
        ‖u‖ ≤ C * (1 + ‖v‖ + |E|)^8 := by
  let K := configurationGraphConstant m lam (‖externalL2Inclusion hp2‖ + ‖complexPairL2 w‖) (1/2)
  refine ⟨6 + 4 * |K|, by positivity, ?_⟩
  intro v u E x h hn he
  obtain ⟨hf, hl, _⟩ := periodicHamiltonian_graph_norm_equiv hp2 hp3 v w lam hlam m q ⟨x,h⟩
  change (1/2 : ℝ) * ‖freeKineticOp m q ⟨x,hf⟩‖ -
    periodicGraphConstant hp2 hp3 v w lam m * ‖x‖ ≤
    ‖periodicHamiltonian m q hp2 hp3 v w lam hlam ⟨x,h⟩‖ at hl
  rw [he, norm_smul, hn, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hl
  have hu := h2_norm_le_free_graph u hf
  change ‖u‖ ≤ 2 * (‖x‖ + ‖freeKineticOp m q ⟨x,hf⟩‖) at hu
  rw [hn] at hu
  let R := 1 + ‖v‖ + |E|
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg v, abs_nonneg E]
  have h1 : 1 ≤ R^8 := one_le_pow₀ hR
  have hE : |E| ≤ R^8 := calc
    |E| ≤ R := by dsimp [R]; linarith [norm_nonneg v]
    _ = R^1 := (pow_one R).symm
    _ ≤ R^8 := pow_le_pow_right₀ hR (by decide)
  have hK := periodicGraphConstant_le_polynomial m hp2 hp3 w lam hlam v
  have hC : periodicGraphConstant hp2 hp3 v w lam m ≤ |K| * R^8 := hK.trans
    (mul_le_mul (le_abs_self K)
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (abs_nonneg E)) 8)
      (by positivity) (abs_nonneg K))
  change ‖u‖ ≤ (6 + 4 * |K|) * R^8
  linarith only [hu, hl, hC, h1, hE]


private theorem injective_of_graph_estimate {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup X] [NormedSpace ℂ X]
    (J : E →L[ℂ] X) (T : X →ₗ.[ℂ] X)
    (hb : ∀ (u : E) (h : J u ∈ T.domain), ‖u‖ ≤ 2*(‖J u‖+‖T ⟨J u,h⟩‖)) :
    Function.Injective J := by
  intro u v he
  have hz : J (u-v) = 0 := (map_sub J u v).trans (sub_eq_zero.mpr he)
  have h : J (u-v) ∈ T.domain := by rw [hz]; exact T.domain.zero_mem
  have hx : (⟨_,h⟩ : T.domain) = 0 := Subtype.ext hz
  have hn := hb (u-v) h
  rw [hx,T.map_zero,hz,norm_zero,add_zero,mul_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

theorem H2AsTorus.toL2As_injective (m q : ℕ) :
    Function.Injective (H2AsTorus.toL2As (N := m) (q := q)) :=
  injective_of_graph_estimate _ (freeKineticOp m q) (h2_norm_le_free_graph (m := m) (q := q))

/-- The resolvent at any regular point maps continuously into the physical operator domain. -/
def periodicResolventH2 (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (z : ℂ)
    (hz : z ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).resolventSet) :
    L2AsTorus m q →L[ℂ] H2AsTorus m q := by
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let J := H2AsTorus.toL2As (N := m) (q := q)
  let e := LinearEquiv.ofInjective J.toLinearMap (H2AsTorus.toL2As_injective m q)
  have hr (x) : H.resolvent z x ∈ J.toLinearMap.range := by
    rw [← periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam]
    exact LinearPMap.resolvent_mem_domain hz x
  let T := e.symm.toLinearMap.comp ((H.resolvent z).toLinearMap.codRestrict _ hr)
  have he (x) : J (T x) = H.resolvent z x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_,hr x⟩)
  apply ContinuousLinearMap.ofIsClosedGraph (g := T)
  have hg : (T.graph : Set (L2AsTorus m q × H2AsTorus m q)) =
      {u | H.resolvent z u.1 = J u.2} := by
    ext u
    change u.2 = T u.1 ↔ H.resolvent z u.1 = J u.2
    rw [eq_comm (a := u.2) (b := T u.1)]
    rw [← he]
    exact (H2AsTorus.toL2As_injective m q).eq_iff.symm
  rw [hg]
  exact isClosed_eq ((H.resolvent z).continuous.comp continuous_fst) (J.continuous.comp continuous_snd)

theorem periodicResolventH2_toL2 (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (z : ℂ)
    (hz : z ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).resolventSet)
    (x : L2AsTorus m q) :
    H2AsTorus.toL2As (N := m) (q := q) (periodicResolventH2 m q hp2 hp3 v w lam hlam z hz x) =
      (periodicHamiltonian m q hp2 hp3 v w lam hlam).resolvent z x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _ (H2AsTorus.toL2As_injective m q)).apply_symm_apply _)

theorem isCompactOperator_periodicResolvent (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (z : ℂ)
    (hz : z ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).resolventSet) :
    IsCompactOperator ((periodicHamiltonian m q hp2 hp3 v w lam hlam).resolvent z) := by
  have he := funext (periodicResolventH2_toL2 m q hp2 hp3 v w lam hlam z hz)
  rw [← he]
  exact (isCompactOperator_H2As_to_L2As m q).comp_clm (periodicResolventH2 m q hp2 hp3 v w lam hlam z hz)


/-- All polynomial moments of a Boltzmann factor are summable under a polynomial
bound on the eigenvalue counting function. -/
theorem PeriodicSpectralDecomp.summable_boltzmann_moment {m q : ℕ}
    {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q} (s : PeriodicSpectralDecomp m q H)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (d : ℕ)
    (hc : ∀ t, (Nat.card {a : s.index // s.eigval a ≤ t} : ℝ) ≤ C * (1 + R + max t 0)^d)
    (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    Summable (fun a => (1 + R + |s.eigval a|)^k * Real.exp (-β * s.eigval a)) := by
  classical
  let f (a : s.index) := (1 + R + max (s.eigval a) 0)^k * Real.exp (-β * max (s.eigval a) 0)
  let bin (a : s.index) := ⌊max (s.eigval a) 0⌋₊
  let S (j : ℕ) := bin ⁻¹' {j}
  have hf (a) : 0 ≤ f a := by dsimp [f]; positivity
  have bounds {j} (a : S j) : (j : ℝ) ≤ max (s.eigval a.val) 0 ∧
      max (s.eigval a.val) 0 < (j : ℝ) + 1 := by
    have ha : bin a.val = j := a.property
    simpa only [← ha, bin] using And.intro (Nat.floor_le (le_max_right (s.eigval a.val) 0))
      (Nat.lt_floor_add_one (max (s.eigval a.val) 0))
  have sub (j : ℕ) : S j ⊆ {a | s.eigval a ≤ (j : ℝ) + 1} :=
    fun a ha => (le_max_left ..).trans (bounds (⟨a,ha⟩ : S j)).2.le
  have fin (j : ℕ) := (s.finite_below _).subset (sub j)
  let g (j : ℕ) := (C * (1+R)^(d+k)) * (((j : ℝ)+2)^(d+k) * Real.exp (-β * j))
  have hg : Summable g := by
    have ht := ((summable_nat_add_iff 2).mpr (Real.summable_pow_mul_exp_neg_nat_mul (d+k) hβ)).mul_left
      (Real.exp (2*β))
    apply (ht.mul_left (C * (1+R)^(d+k))).congr
    intro j
    dsimp only [g]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [mul_left_comm (Real.exp _), ← Real.exp_add]
    congr 3
    ring
  have hsum : Summable f := by
    apply (summable_partition (s := S) hf (fun a => ⟨bin a, rfl, fun _ h => h.symm⟩)).mpr
    refine ⟨fun j => by let := (fin j).fintype; exact (hasSum_fintype _).summable, ?_⟩
    apply hg.of_nonneg_of_le (fun j => tsum_nonneg fun a : S j => hf a.val)
    intro j
    let := (fin j).fintype
    let := (s.finite_below ((j:ℝ)+1)).fintype
    let A := (1+R)*((j:ℝ)+2)
    have ha : 1 + R + ((j:ℝ) + 1) ≤ A := by
      dsimp [A]
      nlinarith [mul_nonneg hR (Nat.cast_nonneg (α := ℝ) j)]
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hcard : (Nat.card (S j) : ℝ) ≤ C * A^d := calc
      _ ≤ (Nat.card {a : s.index // s.eigval a ≤ (j:ℝ)+1} : ℝ) := by
        exact_mod_cast Nat.card_le_card_of_injective (Set.inclusion (sub j)) (Set.inclusion_injective _)
      _ ≤ _ := (hc _).trans (by rw [max_eq_left (by positivity)]; gcongr)
    let M := A^k * Real.exp (-β * j)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    rw [tsum_fintype]
    calc ∑ a : S j, f a.val ≤ ∑ _a : S j, M := by
           apply Finset.sum_le_sum
           intro a _
           apply mul_le_mul _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
             (bounds a).1 (neg_nonpos.mpr hβ.le))) (Real.exp_pos _).le (pow_nonneg hA _)
           exact pow_le_pow_left₀ (by positivity) (by linarith [(bounds a).2]) _
         _ = (Nat.card (S j) : ℝ) * M := by simp [Nat.card_eq_fintype_card]
         _ ≤ (C * A^d) * M := mul_le_mul_of_nonneg_right hcard hM
         _ = g j := by dsimp only [g, M, A]; rw [pow_add, pow_add, mul_pow, mul_pow]; ring
  apply hsum.congr_cofinite
  filter_upwards [(s.finite_below 0).eventually_cofinite_notMem] with a ha
  have h : 0 ≤ s.eigval a := (lt_of_not_ge ha).le
  simp only [f, max_eq_left h, abs_of_nonneg h]

theorem CanonicalGibbsState.density_integral {n q : ℕ} {hq : 0 < q} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3} {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {β : ℝ} {hβ : 0 < β} {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) :
    ∫ x, Γ.density x ∂lebesgueTorus3 = (n + 1 : ℝ) := by
  let ψ := fun a => H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec a)
  let F := fun a x => Γ.weight a * periodicDensity (ψ a) x
  have hi (a) : Integrable (F a) lebesgueTorus3 := by
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (ψ a).toL2)).mp (Lp.memLp (ψ a).toL2)
    have h' := (measurePreserving_torusSplit (n := n) 0).symm.integrable_comp_of_integrable h
    exact (h'.integral_prod_left.const_mul _).const_mul _
  have hmass (a) : (∫ x, F a x ∂lebesgueTorus3) = Γ.weight a * (n+1 : ℕ) := by
    rw [show F a = fun x => Γ.weight a * periodicDensity (ψ a) x from rfl, integral_const_mul,
      periodicDensity_integral, show ‖ψ a‖ = 1 from Γ.spec.orthonormal.norm_eq_one a, one_pow, mul_one]
  have hpos (a x) : 0 ≤ F a x := by
    apply mul_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  have hw : Summable Γ.weight := by
    by_contra h
    exact zero_ne_one ((tsum_eq_zero_of_not_summable h).symm.trans Γ.weight_tsum)
  have hs : Summable (fun a => ∫ x, ‖F a x‖ ∂lebesgueTorus3) := by
    simpa only [Real.norm_of_nonneg (hpos _ _), hmass] using hw.mul_right ((n+1 : ℕ) : ℝ)
  change (∫ x, ∑' a, F a x ∂lebesgueTorus3) = _
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp only [hmass, tsum_mul_right, Γ.weight_tsum, one_mul, Nat.cast_add, Nat.cast_one]


theorem periodicHamiltonian_hasCompactResolvent (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    (periodicHamiltonian m q hp2 hp3 v w lam hlam).HasCompactResolvent := by
  have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
  exact LinearPMap.hasCompactResolvent_def.mpr ⟨Complex.I, hH.I_mem_resolventSet,
    isCompactOperator_periodicResolvent m q hp2 hp3 v w lam hlam _ hH.I_mem_resolventSet⟩


def slaterPlaneWave (m q : ℕ) (X : Torus3N m) : SpinSpace m q :=
  WithLp.toLp 2 fun _ => (Matrix.vandermonde (fun j => fourier 1 (X j 0))).det

private theorem slaterPlaneWave_continuous (m q : ℕ) : Continuous (slaterPlaneWave m q) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro σ
  simp only [Matrix.det_vandermonde]
  fun_prop

/-- An antisymmetric plane-wave determinant in a single spatial coordinate. -/
theorem exists_ne_zero_planeWaveSlater (m q : ℕ) (hq : 0 < q) :
    ∃ u : L2AsTorus m q, (⇑u.val =ᵐ[lebesgueTorus3N m] slaterPlaneWave m q) ∧ u ≠ 0 := by
  classical
  let F := slaterPlaneWave m q
  have hF := slaterPlaneWave_continuous m q
  have hm := hF.memLp_of_hasCompactSupport (μ := lebesgueTorus3N m) (p := 2) (.of_compactSpace _)
  let u := hm.toLp F
  have hu : ⇑u =ᵐ[lebesgueTorus3N m] F := hm.coeFn_toLp
  have has : u ∈ antisymmetricL2TorusSubspace ℂ m q := by
    simp only [antisymmetricL2TorusSubspace, ClosedSubmodule.mem_iInf]
    intro π
    apply sub_eq_zero.mpr
    let S := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (π.arrowCongr (Equiv.refl (Fin q)))
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Torus3) π.symm
    let he := measurePreserving_piCongrLeft (fun _ : Fin m => lebesgueTorus3) π.symm
    let v := Lp.compMeasurePreserving e he u
    let c : ℂ := (Equiv.Perm.sign π : ℤ)
    change S.toContinuousLinearMap.compLpL 2 _ v = c • u
    apply Lp.ext
    filter_upwards [S.toContinuousLinearMap.coeFn_compLpL v, Lp.coeFn_compMeasurePreserving u he,
      he.quasiMeasurePreserving.ae hu, Lp.coeFn_smul c u, hu] with X hs hv hπX hs' hX
    refine hs.trans (Eq.trans ?_ hs'.symm)
    change S (v X) = c • u X
    change v X = u (e X) at hv
    change u (e X) = F (e X) at hπX
    rw [hv,hπX,hX]
    have hπ : e X = X ∘ π := by
      funext j
      obtain ⟨a,rfl⟩ := π.symm.surjective j
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [hπ]
    ext σ
    exact Matrix.det_permute π (Matrix.vandermonde (fun j => fourier 1 (X j 0)))
  refine ⟨⟨u,has⟩,hu,?_⟩
  intro hzero
  have h0 : u = 0 := congrArg Subtype.val hzero
  have hae : F =ᵐ[lebesgueTorus3N m] 0 := hu.symm.trans (h0 ▸ Lp.coeFn_zero _ 2 _)
  have : (lebesgueTorus3N m).IsOpenPosMeasure := by
    have he : lebesgueTorus3 = volume := volume_eq_lebesgueTorus3CZ.symm
    rw [lebesgueTorus3N, he, ← volume_pi]; infer_instance
  have hfun := Measure.eq_of_ae_eq hae hF continuous_zero
  let e := Infinite.natEmbedding (AddCircle (2 * Real.pi))
  let X : Torus3N m := fun j _ => e j.val
  let σ : Fin m → Fin q := fun _ => ⟨0,hq⟩
  have hdet := congrArg (fun f : Torus3N m → SpinSpace m q => f X σ) hfun
  refine (Matrix.det_vandermonde_ne_zero_iff (v := fun j : Fin m => fourier 1 (X j 0))).mpr ?_ hdet
  intro i j hij
  simp only [fourier_one] at hij
  exact Fin.ext (e.injective (AddCircle.injective_toCircle (by positivity) (Subtype.ext hij)))

theorem PeriodicSpectralDecomp.index_nonempty {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
    (s : PeriodicSpectralDecomp m q H) (hq : 0 < q) : Nonempty s.index := by
  by_contra h
  obtain ⟨u,_,hu⟩ := exists_ne_zero_planeWaveSlater m q hq
  apply hu
  apply s.basis.repr.injective
  ext a
  exact (h ⟨a⟩).elim


private abbrev frequencyIndices (m q : ℕ) := TorusMode m × (Fin m → Fin q)

private def modeCoefficients (m q : ℕ) :
    L2AsTorus m q →ₗᵢ[ℂ] lp (fun _ : frequencyIndices m q => ℂ) 2 :=
  ((physicalFourierEquiv m q).trans (spinModeBasis m q).repr).toLinearIsometry.comp
    (antisymmetricL2TorusSubspace ℂ m q).toSubmodule.subtypeₗᵢ

private theorem kinetic_frequency_sum {m q : ℕ} (x : (freeKineticOp m q).domain) :
    HasSum (fun j : frequencyIndices m q =>
      torusFreqSq j.1 / 2 * ‖modeCoefficients m q x.val j‖^2)
      (⟪(x : L2AsTorus m q), freeKineticOp m q x⟫_ℂ).re := by
  let U := (physicalFourierEquiv m q).trans (spinModeBasis m q).repr
  obtain ⟨hx, he⟩ := freeKineticOp_action x
  let y : (spinKinetic m q).domain := ⟨x.val.val,hx⟩
  let w (j : frequencyIndices m q) : ℝ := torusFreqSq j.1 / 2
  have ha := LinearPMap.unitaryConj_apply U.symm (Diagonal.diagOp w) y
  have hd (j) : U (spinKinetic m q y) j = (w j : ℂ) * U y.val j := by
    change U (LinearPMap.unitaryConj U.symm (Diagonal.diagOp w) y) j = _
    rw [ha, U.apply_symm_apply]
    rfl
  change HasSum _ (⟪(x.val.val), (freeKineticOp m q x).val⟫_ℂ).re
  rw [he, ← U.inner_map_map]
  apply (Complex.hasSum_re (lp.hasSum_inner (U y.val) (U (spinKinetic m q y)))).congr_fun
  intro j
  change w j * ‖U y.val j‖^2 = (⟪U y.val j, U (spinKinetic m q y) j⟫_ℂ).re
  rw [hd]
  change _ = (⟪U y.val j, (w j : ℂ) • U y.val j⟫_ℂ).re
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  change _ = ((w j : ℂ) * (↑‖U y.val j‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private def cutoffModes (m q B : ℕ) : Finset (frequencyIndices m q) :=
  (Fintype.piFinset fun _ : Fin m => Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(B:ℤ)) B) ×ˢ Finset.univ

private theorem cutoffModes_card (m q B : ℕ) :
    (cutoffModes m q B).card = (2*B+1)^(3*m) * q^m := by
  simp only [cutoffModes, Finset.card_product, Fintype.card_piFinset_const, Fintype.card_fin,
    Int.card_Icc, sub_neg_eq_add, Finset.card_univ, Fintype.card_fun, ← pow_mul]
  congr 3
  omega

private theorem highFrequency {m q B : ℕ} (j : frequencyIndices m q) (hj : j ∉ cutoffModes m q B) :
    (B : ℝ)^2 ≤ torusFreqSq j.1 := by
  classical
  simp only [cutoffModes, Finset.mem_product, Finset.mem_univ, and_true, Fintype.mem_piFinset,
    Finset.mem_Icc, not_forall] at hj
  obtain ⟨i,l,hl⟩ := hj
  have hcoord : (B:ℝ)^2 ≤ (j.1 i l : ℝ)^2 := by
    by_cases hlo : -(B:ℤ) ≤ j.1 i l
    · have hgt : (B:ℤ) < j.1 i l := lt_of_not_ge (fun hh => hl ⟨hlo,hh⟩)
      have h : (B:ℝ) ≤ (j.1 i l : ℝ) := by exact_mod_cast hgt.le
      exact pow_le_pow_left₀ (Nat.cast_nonneg B) h 2
    · have h : (B:ℝ) ≤ -(j.1 i l : ℝ) := by exact_mod_cast (show (B:ℤ) ≤ -(j.1 i l) by omega)
      simpa using pow_le_pow_left₀ (Nat.cast_nonneg B) h 2
  exact hcoord.trans ((Finset.single_le_sum (fun b _ => sq_nonneg (j.1 i b : ℝ)) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (fun a _ => freqSq_nonneg (j.1 a)) (Finset.mem_univ i)))

private theorem half_mass_cutoff {m q B : ℕ} (x : (freeKineticOp m q).domain)
    (hn : ‖(x : L2AsTorus m q)‖ = 1) (D : ℝ) (hD : 0 < D) (hB : 4 * D ≤ (B:ℝ)^2)
    (ht : (⟪x.val,freeKineticOp m q x⟫_ℂ).re ≤ D) :
    1 ≤ 2 * ∑ j ∈ cutoffModes m q B, ‖modeCoefficients m q x.val j‖^2 := by
  classical
  let S := cutoffModes m q B
  let c (j : frequencyIndices m q) := ‖modeCoefficients m q x.val j‖^2
  let T := (⟪x.val,freeKineticOp m q x⟫_ℂ).re
  have hs : HasSum (fun j => if j ∈ S then c j else 0) (∑ j ∈ S, c j) := by
    convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (s := S) (f := fun j => if j ∈ S then c j else 0)
      (fun j hj => ite_eq_right hj) using 1
    exact Finset.sum_congr rfl fun j hj => (ite_eq_left hj).symm
  have hnorm : HasSum c 1 := by
    have h := ((mem_l2_iff_sq _).mp (modeCoefficients m q x.val).property).hasSum
    simpa only [c, sum_sq_l2, LinearIsometry.norm_map, hn, one_pow] using h
  have hh := hasSum_le (f := fun j => 2*D*c j) (g := fun j =>
      (2*D) * (if j ∈ S then c j else 0) + torusFreqSq j.1/2 * c j)
    (fun j => by
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (torusFreqSq_nonneg _) (by norm_num)) (sq_nonneg _))
      · rw [ite_eq_right hj, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (by linarith [highFrequency j hj]) (sq_nonneg _))
    (hnorm.mul_left (2*D)) ((hs.mul_left (2*D)).add (kinetic_frequency_sum x))
  change 2*D*1 ≤ 2*D * (∑ j ∈ S,c j) + T at hh
  change 1 ≤ 2 * ∑ j ∈ S, c j
  apply (mul_le_mul_iff_right₀ hD).mp
  change T ≤ D at ht
  linarith


/-- Counting a finite orthonormal family by the number of Fourier coefficients
capturing at least half the squared norm of each member. -/
private theorem card_le_twice_modes {m q : ℕ} {ι : Type} [Fintype ι]
    (b : ι → L2AsTorus m q) (hb : Orthonormal ℂ b) (B : ℕ)
    (hm : ∀ i, 1 ≤ 2 * ∑ j ∈ cutoffModes m q B, ‖modeCoefficients m q (b i) j‖^2) :
    (Fintype.card ι : ℝ) ≤ 2 * (cutoffModes m q B).card := by
  classical
  let U := modeCoefficients m q
  let S := cutoffModes m q B
  have hcol (j : frequencyIndices m q) : ∑ i, ‖U (b i) j‖^2 ≤ 1 := by
    have h := (hb.comp_linearIsometry U).sum_inner_products_le (s := Finset.univ)
      (lp.single 2 j (1 : ℂ))
    simpa only [Function.comp_apply, lp.inner_single_right, RCLike.inner_apply', mul_one,
      starRingEnd_apply, norm_star, lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2), norm_one, one_pow] using h
  calc (Fintype.card ι : ℝ) = ∑ _i : ι, (1:ℝ) := by simp
       _ ≤ ∑ i, 2 * ∑ j ∈ S, ‖U (b i) j‖^2 := Finset.sum_le_sum fun i _ => hm i
       _ = 2 * ∑ j ∈ S, ∑ i, ‖U (b i) j‖^2 := by rw [← Finset.mul_sum, Finset.sum_comm]
       _ ≤ 2 * ∑ _j ∈ S, (1:ℝ) := by gcongr with j; exact hcol j
       _ = _ := by simp [S]

private theorem count_eigenvalues_le_polynomial (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
      (s : PeriodicSpectralDecomp m q (periodicHamiltonian m q hp2 hp3 v w lam hlam)) (t : ℝ),
      (Nat.card {a : s.index // s.eigval a ≤ t} : ℝ) ≤
        C * (1 + ‖v‖ + max t 0)^(12*m) := by
  classical
  let k := ‖externalL2Inclusion hp2‖ + ‖complexPairL2 w‖
  let K := max (configurationGraphConstant m lam k (1/2)) ((4*configurationGraphConstant m lam k (1/4)+1)/2)
  let L := 4*(1+|K|)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨(2*(q:ℝ)^m+1)*(2*L+3)^(3*m), by positivity, ?_⟩
  intro v s t
  let R := 1+‖v‖+max t 0
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg v, le_max_right t 0]
  have hR0 := zero_le_one.trans hR
  have htR : max t 0 ≤ R^8 := calc
    _ ≤ R := by dsimp [R]; linarith [norm_nonneg v]
    _ = R^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hR (by decide)
  have hpoly := periodicHamiltonianBound_le_polynomial m hp2 hp3 w lam hlam v
  let G := periodicHamiltonianBound hp2 hp3 v w lam m
  have hG : G ≤ |K| * R^8 := hpoly.trans (mul_le_mul (le_abs_self K)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (le_max_right t 0)) 8)
    (by positivity) (abs_nonneg K))
  let D := 2*(1+|K|)*R^8
  have hD : 0 < D := by dsimp [D]; positivity
  let B := ⌈L*R^4⌉₊
  have hB : 4*D ≤ (B:ℝ)^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ L*R^4) (Nat.le_ceil (L*R^4)) 2
    apply le_trans _ h
    rw [mul_pow, ← pow_mul]
    change 4 * (2*(1+|K|)*R^8) ≤ (4*(1+|K|))^2 * R^8
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR0 8)
    nlinarith [abs_nonneg K, sq_nonneg (|K|)]
  let I := {a : s.index // s.eigval a ≤ t}
  let := (s.finite_below t).fintype
  let b (a : I) := s.basis a.val
  have hb : Orthonormal ℂ b := s.basis.orthonormal.comp _ Subtype.val_injective
  have hm (a : I) : 1 ≤ 2 * ∑ j ∈ cutoffModes m q B, ‖modeCoefficients m q (b a) j‖^2 := by
    obtain ⟨ha,he⟩ := s.hasEigenvector a.val
    obtain ⟨hf,_,_,hl⟩ := periodicHamiltonian_graph_form_bounds m q hp2 hp3 v w lam hlam ⟨s.basis a.val,ha⟩
    have hn := s.basis.orthonormal.norm_eq_one a.val
    apply half_mass_cutoff (⟨b a,hf⟩ : (freeKineticOp m q).domain) hn D hD hB
    change 1/2 * (⟪b a,freeKineticOp m q ⟨b a,hf⟩⟫_ℂ).re - G*‖s.basis a.val‖^2 ≤
      (⟪s.basis a.val,periodicHamiltonian m q hp2 hp3 v w lam hlam ⟨s.basis a.val,ha⟩⟫_ℂ).re at hl
    rw [he,inner_smul_right, inner_self_eq_norm_sq_to_K,hn] at hl
    simp only [one_pow, mul_one, RCLike.ofReal_one, Complex.ofReal_re] at hl
    change (⟪b a, freeKineticOp m q ⟨b a,hf⟩⟫_ℂ).re ≤ 2*(1+|K|)*R^8
    linarith only [hl,hG,htR,a.property,le_max_left t 0]
  have hcard := card_le_twice_modes b hb B hm
  rw [cutoffModes_card] at hcard
  push_cast at hcard
  have hceil : (B:ℝ) ≤ L*R^4+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L*R^4)).le
  have hside : 2*(B:ℝ)+1 ≤ (2*L+3)*R^4 := by linarith [one_le_pow₀ (n := 4) hR]
  rw [Nat.card_eq_fintype_card]
  refine hcard.trans ?_
  calc 2 * ((2 * (B:ℝ) + 1)^(3*m) * (q:ℝ)^m) ≤
      2*(((2*L+3)*R^4)^(3*m)*(q:ℝ)^m) := by gcongr
    _ = (2*(q:ℝ)^m) * ((2*L+3)^(3*m)*R^(12*m)) := by
      rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]; ring
    _ ≤ _ := by
      change _ ≤ ((2*(q:ℝ)^m+1)*(2*L+3)^(3*m))*R^(12*m)
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (by positivity) (pow_nonneg hR0 _))).trans_eq (mul_assoc _ _ _).symm


theorem PeriodicSpectralDecomp.summable_exp_neg_mul_eigval {m q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3} {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (s : PeriodicSpectralDecomp m q (periodicHamiltonian m q hp2 hp3 v w lam hlam))
    {β : ℝ} (hβ : 0 < β) : Summable (fun a => Real.exp (-β*s.eigval a)) := by
  obtain ⟨C,hC,h⟩ := count_eigenvalues_le_polynomial m q hp2 hp3 w lam hlam
  simpa only [pow_zero,one_mul] using s.summable_boltzmann_moment hC.le (norm_nonneg v)
    (12*m) (h v s) 0 hβ

private theorem summable_weighted_sq_of_polynomial {ι : Type*} (W X e f : ι → ℝ)
    (K Z : ℝ) (hW : ∀ a, 0 ≤ W a) (hf : ∀ a, 0 ≤ f a) (hw : ∀ a, W a = e a / Z)
    (hk : ∀ a, f a ≤ K * (X a)^8) (hs : Summable (fun a => X a ^ 16 * e a)) :
    Summable (fun a => W a * f a ^ 2) := by
  apply (hs.mul_left (K^2/Z)).of_nonneg_of_le (fun a => mul_nonneg (hW a) (sq_nonneg _))
  intro a
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf a) (hk a) 2) (hW a)).trans_eq ?_
  rw [hw]; ring

theorem canonicalGibbs_H2_summable {n q : ℕ} {hq : 0 < q} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3} {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {β : ℝ} {hβ : 0 < β} {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) :
    Summable (fun a => Γ.weight a * ‖Γ.spec.eigvec a‖^2) := by
  obtain ⟨C,hC,h⟩ := count_eigenvalues_le_polynomial (n+1) q hp2 hp3 w lam hlam
  obtain ⟨K,hK,hk⟩ := normalized_eigenvector_h2_bound (n+1) q hp2 hp3 w lam hlam
  apply summable_weighted_sq_of_polynomial Γ.weight (fun a => 1+‖v‖+|Γ.spec.eigval a|)
    (fun a => Real.exp (-β*Γ.spec.eigval a)) (fun a => ‖Γ.spec.eigvec a‖) K Γ.partition
  · intro a; rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  · exact fun _ => norm_nonneg _
  · exact Γ.weight_eq
  · intro a
    obtain ⟨ha,he⟩ := Γ.spec.eigen_eq a
    exact hk v _ _ ha (Γ.spec.orthonormal.norm_eq_one a) he
  · exact Γ.spec.summable_boltzmann_moment hC.le (norm_nonneg v) (12*(n+1)) (h v Γ.spec) 16 hβ

theorem PeriodicSpectralDecomp.exists_eigval_eq_iInf {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
    (s : PeriodicSpectralDecomp m q H) (hn : Nonempty s.index) : ∃ a, s.eigval a = ⨅ b, s.eigval b := by
  have : Nonempty s.index := hn
  obtain ⟨a₀⟩ := hn
  let S := {a | s.eigval a ≤ s.eigval a₀}
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image S s.eigval (s.finite_below _) ⟨a₀,show s.eigval a₀ ≤ s.eigval a₀ from le_rfl⟩
  refine ⟨a,le_antisymm (le_ciInf fun b => ?_) (ciInf_le s.bddBelow a)⟩
  by_cases hb : b ∈ S
  · exact hmin _ hb
  · exact (show s.eigval a ≤ s.eigval a₀ from ha).trans (le_of_not_ge hb)


private def spinConjugation (m q : ℕ) : SpinSpace m q ≃ₗᵢ[ℝ] SpinSpace m q :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => Complex.conjLIE)

private def waveConjugation (m q : ℕ) : L2Torus3N m q →L[ℝ] L2Torus3N m q :=
  (spinConjugation m q).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 _

private theorem waveConjugation_ae {m q : ℕ} (x : L2Torus3N m q) :
    ⇑(waveConjugation m q x) =ᵐ[lebesgueTorus3N m] fun X => spinConjugation m q (x X) :=
  (spinConjugation m q).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL x

private theorem waveConjugation_smul {m q : ℕ} (c : ℂ) (x : L2Torus3N m q) :
    waveConjugation m q (c • x) = star c • waveConjugation m q x := by
  apply Lp.ext
  filter_upwards [waveConjugation_ae (c • x), Lp.coeFn_smul c x, waveConjugation_ae x,
    Lp.coeFn_smul (star c) (waveConjugation m q x)] with X hc hs hx ht
  rw [hc,hs,ht]
  change spinConjugation m q (c • x X) = star c • waveConjugation m q x X
  rw [hx]
  ext σ
  exact map_mul (starRingEnd ℂ) c (x X σ)

private theorem permConjugation {m q : ℕ} (π : Equiv.Perm (Fin m)) (x : L2Torus3N m q) :
    torusPermL2 ℂ π (waveConjugation m q x) = waveConjugation m q (torusPermL2 ℂ π x) := by
  let S := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (π.arrowCongr (Equiv.refl (Fin q)))
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Torus3) π.symm
  let he := measurePreserving_piCongrLeft (fun _ : Fin m => lebesgueTorus3) π.symm
  have hp (y : L2Torus3N m q) : ⇑(torusPermL2 ℂ π y) =ᵐ[lebesgueTorus3N m] fun X => S (y (e X)) := by
    filter_upwards [S.toContinuousLinearMap.coeFn_compLpL (Lp.compMeasurePreserving e he y),
      Lp.coeFn_compMeasurePreserving y he] with X hS hX
    exact hS.trans (congrArg S hX)
  apply Lp.ext
  filter_upwards [hp (waveConjugation m q x), he.quasiMeasurePreserving.ae (waveConjugation_ae x),
    waveConjugation_ae (torusPermL2 ℂ π x), hp x] with X h1 h2 h3 h4
  change waveConjugation m q x (e X) = _ at h2
  rw [h1,h2,h3,h4]
  rfl

private def asConjugation (m q : ℕ) : L2AsTorus m q →L[ℝ] L2AsTorus m q := by
  let S := antisymmetricL2TorusSubspace ℂ m q
  let F := (waveConjugation m q).comp (S.toSubmodule.subtypeL.restrictScalars ℝ)
  refine F.codRestrict (S.toSubmodule.restrictScalars ℝ) fun u => ?_
  change waveConjugation m q u.val ∈ antisymmetricL2TorusSubspace ℂ m q
  have hu := u.property
  change u.val ∈ antisymmetricL2TorusSubspace ℂ m q at hu
  simp only [antisymmetricL2TorusSubspace, ClosedSubmodule.mem_iInf] at hu ⊢
  intro π
  apply sub_eq_zero.mpr
  let c : ℂ := (Equiv.Perm.sign π : ℤ)
  have he : torusPermL2 ℂ π u.val = c • u.val := sub_eq_zero.mp (hu π)
  change torusPermL2 ℂ π (waveConjugation m q u.val) = c • waveConjugation m q u.val
  rw [permConjugation,he,waveConjugation_smul]
  simp [c]

private theorem asConjugation_smul {m q : ℕ} (c : ℂ) (x : L2AsTorus m q) :
    asConjugation m q (c • x) = star c • asConjugation m q x :=
  Subtype.ext (waveConjugation_smul c x.val)

private theorem asConjugation_involutive {m q : ℕ} (x : L2AsTorus m q) :
    asConjugation m q (asConjugation m q x) = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [waveConjugation_ae (waveConjugation m q x.val),waveConjugation_ae x.val] with X h1 h2
  change waveConjugation m q (waveConjugation m q x.val) X = x.val X
  rw [h1,h2]
  ext σ
  exact star_star _

private theorem fixed_real {m q : ℕ} {x : L2AsTorus m q} (h : asConjugation m q x = x) :
    ∀ᵐ X ∂lebesgueTorus3N m, ∀ σ, (x.val X σ).im = 0 := by
  have he : waveConjugation m q x.val = x.val := congrArg Subtype.val h
  filter_upwards [waveConjugation_ae x.val] with X hX σ
  rw [he] at hX
  have := congrArg (fun v : SpinSpace m q => (v σ).im) hX
  change (x.val X σ).im = -(x.val X σ).im at this
  linarith

private theorem fixed_inner_im {m q : ℕ} {x y : L2AsTorus m q}
    (hx : asConjugation m q x = x) (hy : asConjugation m q y = y) : (⟪x,y⟫_ℂ).im = 0 := by
  change (⟪x.val,y.val⟫_ℂ).im = 0
  rw [L2.inner_def, ← RCLike.im_eq_complex_im, ← integral_im (L2.integrable_inner (𝕜 := ℂ) x.val y.val)]
  apply integral_eq_zero_of_ae
  filter_upwards [fixed_real hx,fixed_real hy] with X hX hY
  simp only [RCLike.im_eq_complex_im, PiLp.inner_apply, Complex.im_sum, RCLike.inner_apply', Complex.mul_im, Complex.conj_im,
    hX, hY, neg_zero, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, Pi.zero_apply]


private abbrev pureMode {m q : ℕ} (k : TorusMode m) (s : SpinSpace m q) := spinFourierMode k s

private theorem conjugation_mode {m q : ℕ} (k : TorusMode m) (s : SpinSpace m q) :
    waveConjugation m q (pureMode k s) = pureMode (-k) (spinConjugation m q s) := by
  apply Lp.ext
  filter_upwards [waveConjugation_ae (pureMode k s),spinFourierMode_ae k s,spinFourierMode_ae (-k) (spinConjugation m q s)]
    with X h1 h2 h3
  rw [h1,h2,h3,map_smul]
  congr 1
  have hchar : characterN (-k) X = starRingEnd ℂ (characterN k X) := by
    simp only [characterN,char3,map_prod,Pi.neg_apply,fourier_neg]
  rw [hchar]
  ext σ
  exact map_mul (starRingEnd ℂ) _ _


private theorem coefficient_conjugation {m q : ℕ} (x : L2Torus3N m q) (k : TorusMode m) :
    physicalFourierCoeff (-k) (waveConjugation m q x) = spinConjugation m q (physicalFourierCoeff k x) := by
  classical
  let U := physicalFourierEquiv m q
  have h := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (U x))
  change HasSum (fun l => pureMode l (physicalFourierCoeff l x)) (U.symm (U x)) at h
  rw [U.symm_apply_apply] at h
  apply ((physicalFourierCoeff (-k)).hasSum ((waveConjugation m q).hasSum h)).unique
  apply (hasSum_ite_eq k (spinConjugation m q (physicalFourierCoeff k x))).congr_fun
  intro l
  simp only [conjugation_mode,coeff_spinFourierMode,neg_inj]
  by_cases hl : l = k
  · subst l; simp
  · simp [hl, Ne.symm hl]

private theorem kinetic_conjugation_graph {m q : ℕ} (x y : L2Torus3N m q)
    (h : (x,y) ∈ (spinKinetic m q).graph) :
    (waveConjugation m q x, waveConjugation m q y) ∈ (spinKinetic m q).graph := by
  obtain ⟨u,rfl,rfl⟩ := (spinKinetic m q).mem_graph_iff.mp h
  let C := waveConjugation m q
  let T := spinKinetic m q
  have hw (k : TorusMode m) : torusFreqSq (-k) = torusFreqSq k := by
    simp [torusFreqSq, freqSq]
  have hf (l : TorusMode m) : physicalFourierCoeff l (C (T u)) =
      ((torusFreqSq l / 2 : ℝ) : ℂ) • physicalFourierCoeff l (C u.val) := by
    obtain ⟨k,rfl⟩ := (Equiv.neg (TorusMode m)).surjective l
    change physicalFourierCoeff (-k) (C (T u)) = ((torusFreqSq (-k) / 2 : ℝ) : ℂ) • physicalFourierCoeff (-k) (C u.val)
    rw [coefficient_conjugation,coefficient_conjugation,spinKinetic_fourierCoeff,hw,Complex.coe_smul,map_smul,Complex.coe_smul]
  have hx := (spinKinetic_mem_iff_fourier (C u.val)).mpr ⟨_,hf⟩
  apply (T.image_iff hx).mp
  apply (physicalFourierEquiv m q).injective
  apply Subtype.ext
  funext k
  exact (hf k).trans (spinKinetic_fourierCoeff ⟨_,hx⟩ k).symm

private theorem potential_conjugation_graph {m q : ℕ} (V : Torus3N m → ℝ) (x y : L2Torus3N m q)
    (h : (x,y) ∈ (potentialMultiplication (lebesgueTorus3N m) (fun X => (V X : ℂ))).graph) :
    (waveConjugation m q x, waveConjugation m q y) ∈
      (potentialMultiplication (lebesgueTorus3N m) (fun X => (V X : ℂ))).graph := by
  rw [potentialMultiplication_graph] at h ⊢
  change ∀ᵐ X ∂lebesgueTorus3N m, y X = (V X : ℂ) • x X at h
  change ∀ᵐ X ∂lebesgueTorus3N m, waveConjugation m q y X = (V X : ℂ) • waveConjugation m q x X
  filter_upwards [h,waveConjugation_ae x,waveConjugation_ae y] with X hX hx hy
  rw [hy,hx,hX,Complex.coe_smul,map_smul,Complex.coe_smul]

private theorem hamiltonian_conjugation_graph {m q : ℕ} (v w : Torus3 → ℝ) (lam : ℝ)
    {x y : L2AsTorus m q} (h : (x,y) ∈ (periodicHamiltonianWithPair m q v w lam).graph) :
    (asConjugation m q x,asConjugation m q y) ∈ (periodicHamiltonianWithPair m q v w lam).graph := by
  let T := spinKinetic m q
  let V := potentialMultiplication (E := SpinSpace m q) (lebesgueTorus3N m)
    (fun X => (configurationPotential v w lam X : ℂ))
  let C := waveConjugation m q
  rw [periodicHamiltonianWithPair,operatorPart_graph] at h ⊢
  change (x.val,y.val) ∈ (T+V).graph at h
  change (C x.val,C y.val) ∈ (T+V).graph
  obtain ⟨u,hu,hy⟩ := (T+V).mem_graph_iff.mp h
  let a : T.domain := ⟨u.val,u.property.1⟩
  let b : V.domain := ⟨u.val,u.property.2⟩
  have ht := kinetic_conjugation_graph _ _ (T.mem_graph a)
  have hv := potential_conjugation_graph (configurationPotential v w lam) _ _ (V.mem_graph b)
  obtain ⟨a',ha',hTa⟩ := T.mem_graph_iff.mp ht
  obtain ⟨b',hb',hVb⟩ := V.mem_graph_iff.mp hv
  have hax : a'.val = C x.val := ha'.trans (congrArg C hu)
  have hbx : b'.val = C x.val := hb'.trans (congrArg C hu)
  have hcx : C x.val ∈ (T+V).domain := ⟨hax ▸ a'.property,hbx ▸ b'.property⟩
  refine (T+V).mem_graph_iff.mpr ⟨⟨_,hcx⟩,rfl,?_⟩
  change T ⟨_,hcx.1⟩ + V ⟨_,hcx.2⟩ = C y.val
  rw [show (⟨_,hcx.1⟩ : T.domain) = a' from Subtype.ext hax.symm,
    show (⟨_,hcx.2⟩ : V.domain) = b' from Subtype.ext hbx.symm,hTa,hVb,← map_add]
  exact congrArg C hy


private theorem exists_fixed_eigenbasis {m q : ℕ} (H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q)
    (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent)
    (hconj : ∀ x y : L2AsTorus m q, (x,y) ∈ H.graph → (asConjugation m q x,asConjugation m q y) ∈ H.graph) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (L2AsTorus m q)) (E : ι → ℝ),
      (∀ a, asConjugation m q (b a) = b a) ∧
      (∀ a, ∃ h : b a ∈ H.domain, H ⟨b a,h⟩ = (E a : ℂ) • b a) := by
  classical
  let X := L2AsTorus m q
  let C := asConjugation m q
  let : IsScalarTower ℝ ℂ X := Submodule.isScalarTower (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
  let : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  let J (μ : ℝ) := (ContinuousLinearMap.id ℂ X).prod ((μ:ℂ) • ContinuousLinearMap.id ℂ X)
  let V (μ : ℝ) : Submodule ℂ X := H.graph.comap (J μ).toLinearMap
  let F (μ : ℝ) : ClosedSubmodule ℝ X :=
    ⟨(V μ).restrictScalars ℝ ⊓ (C - ContinuousLinearMap.id ℝ X).ker,
      (hH.isClosed.preimage (J μ).continuous).inter (C - ContinuousLinearMap.id ℝ X).isClosed_ker⟩
  have fixed (μ : ℝ) (x : F μ) : C x.val = x.val := sub_eq_zero.mp x.property.2
  have eig {μ : ℝ} {x : X} (hx : x ∈ V μ) : ∃ h : x ∈ H.domain, H ⟨x,h⟩ = (μ:ℂ) • x := by
    obtain ⟨u,hu,hy⟩ := H.mem_graph_iff.mp (show (x,(μ:ℂ) • x) ∈ H.graph from hx)
    change u.val = x at hu
    subst x
    exact ⟨u.property,hy⟩
  have c_invariant {μ : ℝ} {x : X} (hx : x ∈ V μ) : C x ∈ V μ := by
    have h := hconj x ((μ:ℂ) • x) hx
    rw [asConjugation_smul, show star (μ:ℂ) = (μ:ℂ) from Complex.conj_ofReal μ] at h
    exact h
  let (μ : ℝ) : InnerProductSpace ℝ (F μ) := (F μ).innerProductSpace
  choose A B hB using fun μ : ℝ => exists_hilbertBasis ℝ (F μ)
  let I := (μ : ℝ) × A μ
  let f (a : I) : X := (B a.1 a.2).val
  have fe (a : I) : f a ∈ V a.1 := (B a.1 a.2).property.1
  have ff (a : I) : C (f a) = f a := fixed _ _
  have hf : Orthonormal ℂ f := by
    refine ⟨fun a => (B a.1).orthonormal.norm_eq_one a.2, ?_⟩
    rintro ⟨μ,i⟩ ⟨ν,j⟩ hne
    by_cases he : μ = ν
    · subst ν
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      apply Complex.ext
      · exact (B μ).orthonormal.inner_eq_zero hij
      · exact fixed_inner_im (ff ⟨μ,i⟩) (ff ⟨μ,j⟩)
    · obtain ⟨hx,hx'⟩ := eig (fe ⟨μ,i⟩)
      obtain ⟨hy,hy'⟩ := eig (fe ⟨ν,j⟩)
      have h := hH.isFormalAdjoint ⟨_,hx⟩ ⟨_,hy⟩
      rw [hx',hy',inner_smul_left,inner_smul_right] at h
      have he' : (μ:ℂ) ≠ (ν:ℂ) := fun hh => he (Complex.ofReal_injective hh)
      exact (mul_eq_zero.mp (show ((μ:ℂ)-(ν:ℂ)) * ⟪f ⟨μ,i⟩, f ⟨ν,j⟩⟫_ℂ = 0 by
        rw [sub_mul]; exact sub_eq_zero.mpr (by simpa using h))).resolve_left (sub_ne_zero.mpr he')
  let S := (Submodule.span ℂ (Set.range f)).topologicalClosure
  have hfixed_mem (μ : ℝ) (x : F μ) : x.val ∈ S := by
    have hs := (F μ).toSubmodule.subtypeL.hasSum ((B μ).hasSum_repr x)
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
    exact Filter.Eventually.of_forall fun t => S.sum_mem fun i _ => by
      change (B μ).repr x i • (B μ i).val ∈ S
      exact (S.restrictScalars ℝ).smul_mem ((B μ).repr x i) (Submodule.le_topologicalClosure _
        (Submodule.subset_span (show f ⟨μ,i⟩ ∈ Set.range f from ⟨_,rfl⟩)))
  have span_eigen {μ : ℝ} {x : X} (hx : x ∈ V μ) : x ∈ S := by
    have hCx := c_invariant hx
    have hp : x + C x ∈ F μ := ⟨(V μ).add_mem hx hCx, sub_eq_zero.mpr (by
      change C (x+C x) = x+C x
      rw [map_add,asConjugation_involutive,add_comm])⟩
    have hm : Complex.I • (x - C x) ∈ F μ := ⟨(V μ).smul_mem _ ((V μ).sub_mem hx hCx),
      sub_eq_zero.mpr (by
        change C (Complex.I • (x-C x)) = Complex.I • (x-C x)
        have hsub : C (x-C x) = C x - x := (map_sub C.toLinearMap.toAddMonoidHom x (C x)).trans
          (congrArg (C x - ·) (asConjugation_involutive x))
        rw [asConjugation_smul,hsub,show star Complex.I = -Complex.I from Complex.conj_I,
          neg_smul,← smul_neg,neg_sub])⟩
    have hsub := S.smul_mem Complex.I⁻¹ (hfixed_mem μ ⟨_,hm⟩)
    change Complex.I⁻¹ • (Complex.I • (x-C x)) ∈ S at hsub
    rw [inv_smul_smul₀ Complex.I_ne_zero] at hsub
    have hh := S.add_mem (hfixed_mem μ ⟨_,hp⟩) hsub
    change (x+C x) + (x-C x) ∈ S at hh
    rw [show (x+C x)+(x-C x) = (2:ℂ) • x by rw [two_smul]; abel] at hh
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using S.smul_mem (2:ℂ)⁻¹ hh
  obtain ⟨κ,b,e,he⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hs : ⊤ ≤ S := by
    rw [← b.dense_span]
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨hi,hi'⟩ := he i
    apply span_eigen (μ := e i)
    change (b i,(e i : ℂ) • b i) ∈ H.graph
    rw [← hi']; exact H.mem_graph ⟨b i,hi⟩
  refine ⟨I,HilbertBasis.mk hf hs,Sigma.fst,?_,?_⟩
  · simpa only [HilbertBasis.coe_mk] using ff
  · simpa only [HilbertBasis.coe_mk] using fun a => eig (fe a)


theorem nonempty_periodicSpectralDecomp (m q : ℕ) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    Nonempty (PeriodicSpectralDecomp m q (periodicHamiltonian m q hp2 hp3 v w lam hlam)) := by
  classical
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
  have hc := periodicHamiltonian_hasCompactResolvent m q hp2 hp3 v w lam hlam
  obtain ⟨ι,b,E,hf,he⟩ := exists_fixed_eigenbasis H hH hc
    (fun x y h => hamiltonian_conjugation_graph v.val w.pot lam h)
  let G := periodicHamiltonianBound hp2 hp3 v w lam m
  have hlow (a : ι) : -G ≤ E a := by
    obtain ⟨ha,he'⟩ := he a
    obtain ⟨hT,_,_,hl⟩ := periodicHamiltonian_graph_form_bounds m q hp2 hp3 v w lam hlam ⟨b a,ha⟩
    change 1/2 * (⟪b a,freeKineticOp m q ⟨b a,hT⟩⟫_ℂ).re - G*‖b a‖^2 ≤ (⟪b a,H ⟨b a,ha⟩⟫_ℂ).re at hl
    rw [he', inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one] at hl
    simp only [one_pow, mul_one, RCLike.ofReal_one, Complex.ofReal_re] at hl
    linarith only [hl,freeKineticOp_nonneg m q ⟨b a,hT⟩]
  have hdiscrete := hc.northcott_norm_of_orthonormal b.orthonormal he
  have hfin (t : ℝ) : {a : ι | E a ≤ t}.Finite := by
    refine (hdiscrete.finite_le (max G t)).subset fun a ha => ?_
    change ‖(E a : ℂ)‖ ≤ max G t
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left G t)).trans (hlow a), ha.trans (le_max_right G t)⟩
  have : Countable ι := Set.countable_univ_iff.mp <|
    (Set.countable_iUnion fun n : ℕ => (hfin n).countable).mono fun a _ =>
      Set.mem_iUnion.mpr ⟨⌈E a⌉₊, Nat.le_ceil (E a)⟩
  have hu (a : ι) : b a ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range := by
    rw [← periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam]; exact (he a).choose
  let u (a : ι) := (hu a).choose
  have hb (a : ι) : H2AsTorus.toL2As (N := m) (q := q) (u a) = b a := (hu a).choose_spec
  refine ⟨{ index := ι, eigval := E, eigvec := u, basis := b, basis_eq := fun a => (hb a).symm,
            eigen_eq := ?_, eigvec_real := ?_, bddBelow := ⟨-G,Set.forall_mem_range.mpr hlow⟩,
            finite_below := hfin }⟩
  · intro a
    have h := fixed_real (hf a)
    rw [← hb a] at h
    exact h
  · intro a
    rw [hb]
    exact he a




open Filter Topology in
/-- Norm convergence of the resolvents at one point propagates to every regular point of the limit. -/
theorem resolvent_tendsto_at_regular_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : ℕ → X →ₗ.[ℂ] X) (T : X →ₗ.[ℂ] X) {z w : ℂ}
    (hz : ∀ n, z ∈ (A n).resolventSet) (hz' : z ∈ T.resolventSet)
    (hR : Tendsto (fun n => (A n).resolvent z) atTop (𝓝 (T.resolvent z))) (hw : w ∈ T.resolventSet) :
    (∀ᶠ n in atTop, w ∈ (A n).resolventSet) ∧
    Tendsto (fun n => (A n).resolvent w) atTop (𝓝 (T.resolvent w)) := by
  let P (r : X →L[ℂ] X) := 1 - (z-w) • r
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hU : IsUnit (P (T.resolvent z)) :=
    (TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent hz').mp hw
  have ht := (hP.tendsto _).comp hR
  have he : ∀ᶠ n in atTop, IsUnit (P ((A n).resolvent z)) := ht (Units.isOpen.mem_nhds hU)
  refine ⟨he.mono fun n h => (TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent (hz n)).mpr h, ?_⟩
  rw [TauCeti.LinearPMap.resolvent_eq_mul_inverse_one_sub_smul_resolvent hz' hU]
  have hinv := (NormedRing.inverse_continuousAt hU.unit).tendsto
  rw [hU.unit_spec] at hinv
  apply (hR.mul (hinv.comp ht)).congr'
  filter_upwards [he] with n hn
  exact (TauCeti.LinearPMap.resolvent_eq_mul_inverse_one_sub_smul_resolvent (hz n) hn).symm

open Filter Topology in
private theorem uniform_on_compact_embedding {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (J : V →L[ℂ] X) (hc : IsCompactOperator J) (T : ℕ → V →L[ℂ] Y)
    (hpt : ∀ u, Tendsto (fun n => T n u) atTop (𝓝 0))
    (hb : ∀ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ n u, ‖T n u‖ ≤ ε * ‖u‖ + C * ‖J u‖) :
    Tendsto T atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC,hb'⟩ := hb (ε/8) (by positivity)
  let δ := ε/(4*C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hK := hc.isCompact_closure_image_closedBall 1
  obtain ⟨s,hs,hfin,hcover⟩ := exists_finite_cover_balls_of_isCompact_closure hK hδ
  choose u hu hu' using fun x : s => hs x.property
  have hsmall : ∀ᶠ n in atTop, ∀ x : s, ‖T n (u x)‖ < ε/4 := by
    let := hfin.fintype
    apply Filter.eventually_all.mpr
    intro x
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (hpt (u x)) (ε/4) (by positivity))
  filter_upwards [hsmall] with n hn
  rw [dist_zero_right]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (show 0 ≤ 3*ε/4 by positivity) ?_)
    (by linarith)
  intro v hv
  have hball : v ∈ Metric.closedBall 0 1 := by simp only [Metric.mem_closedBall,dist_zero_right,hv,le_refl]
  obtain ⟨x,hx,hvx⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_image_of_mem J hball))
  let j : s := ⟨x,hx⟩
  have hu1 : ‖u j‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu j
  have hdiff : ‖J (v-u j)‖ < δ := by
    rw [map_sub,show J (u j) = x from hu' j,← dist_eq_norm]
    exact hvx
  have hd := hb' n (v-u j)
  have hnorm : ‖v-u j‖ ≤ 2 := by linarith [norm_sub_le v (u j)]
  have hprod : C*δ = ε/4 := by dsimp [δ]; field_simp
  have htri := norm_add_le (T n (v-u j)) (T n (u j))
  rw [← map_add,sub_add_cancel] at htri
  nlinarith only [hn j, htri, hd, mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ ε/8),
    mul_le_mul_of_nonneg_left hdiff.le hC.le, hprod]


private def operatorOnDomain {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (A : X →ₗ.[ℂ] X) (hA : A.IsClosed)
    (J : V →L[ℂ] X) (hJ : ∀ v, J v ∈ A.domain) : V →L[ℂ] X := by
  let T := A.toFun.comp (J.toLinearMap.codRestrict A.domain hJ)
  refine ContinuousLinearMap.ofIsClosedGraph (g := T) ?_
  have hg : (T.graph : Set (V × X)) = (fun t => (J t.1,t.2)) ⁻¹' (A.graph : Set (X × X)) := by
    ext t
    exact A.image_iff (hJ t.1)
  rw [hg]
  exact hA.preimage ((J.continuous.comp continuous_fst).prodMk continuous_snd)

private def kineticH2 (m q : ℕ) : H2AsTorus m q →L[ℂ] L2AsTorus m q :=
  operatorOnDomain (freeKineticOp m q) (freeKineticOp_isSelfAdjoint m q).isClosed
    H2AsTorus.toL2As (fun u => (freeKineticOp_domain_eq_H2As m q).symm ▸
      (show H2AsTorus.toL2As (N := m) (q := q) u ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range from ⟨u,rfl⟩))

private def hamiltonianH2 (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) : H2AsTorus m q →L[ℂ] L2AsTorus m q :=
  operatorOnDomain (periodicHamiltonian m q hp2 hp3 v w lam hlam)
    (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q).isClosed H2AsTorus.toL2As
    (fun u => (periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam m q).symm ▸
      (show H2AsTorus.toL2As (N := m) (q := q) u ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range from ⟨u,rfl⟩))

private theorem multiplicationH2_ae (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (u : H2AsTorus m q) :
    ⇑((hamiltonianH2 m q hp2 hp3 v w lam hlam u - kineticH2 m q u).val)
      =ᵐ[lebesgueTorus3N m] fun X => (configurationPotential v.val w.pot lam X : ℂ) • H2AsTorus.toL2 (N := m) (q := q) u X := by
  let x := H2AsTorus.toL2As (N := m) (q := q) u
  let K := freeKineticOp m q
  let V := periodicPotentialOp hp2 hp3 v w lam m q
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  have hK : x ∈ K.domain := (freeKineticOp_domain_eq_H2As m q).symm ▸
    (show x ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range from ⟨u,rfl⟩)
  have hv := (periodicPotentialOp_relativeBound hp2 hp3 v w lam hlam m q zero_lt_one).domain_le hK
  have he : H = K+V := periodicHamiltonian_eq_add hp2 hp3 v w lam hlam m q
  have hH : x ∈ H.domain := by rw [he]; exact ⟨hK,hv⟩
  have he' : H ⟨x,hH⟩ = K ⟨x,hK⟩ + V ⟨x,hv⟩ := by
    have hg := (congrArg LinearPMap.graph he) ▸ H.mem_graph ⟨x,hH⟩
    exact (K+V).mem_graph_snd_inj hg ((K+V).mem_graph ⟨x,⟨hK,hv⟩⟩) rfl
  change ⇑((H ⟨x,hH⟩ - K ⟨x,hK⟩).val) =ᵐ[_] _
  rw [he',add_sub_cancel_left]
  have hg := V.mem_graph ⟨x,hv⟩
  unfold V periodicPotentialOp at hg
  rw [operatorPart_graph] at hg
  have hgraph := Submodule.mem_comap.mp hg
  rw [potentialMultiplication_graph] at hgraph
  exact hgraph

private def externalH2 (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :
    H2AsTorus m q →L[ℂ] L2AsTorus m q :=
  hamiltonianH2 m q hp2 hp3 v .coulomb 0 le_rfl - kineticH2 m q

private theorem externalH2_ae (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (u : H2AsTorus m q) :
    ⇑(externalH2 m q hp2 hp3 v u).val =ᵐ[lebesgueTorus3N m]
      fun X => ((∑ j, v.val (X j) : ℝ) : ℂ) • H2AsTorus.toL2 (N := m) (q := q) u X := by
  simpa only [externalH2, sub_apply, configurationPotential,zero_mul,add_zero] using
    multiplicationH2_ae m q hp2 hp3 v .coulomb 0 le_rfl u


set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 50000

private theorem sum_action {X : Type*} [AddCommGroup X] [Module ℂ X]
    {A T V : X →ₗ.[ℂ] X} (he : A = T+V) {x : X} (ha : x ∈ A.domain)
    (ht : x ∈ T.domain) (hv : x ∈ V.domain) : A ⟨x,ha⟩ = T ⟨x,ht⟩ + V ⟨x,hv⟩ := by
  subst A
  rfl

private theorem externalH2_relative (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (M : ℝ) (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)), ‖v‖ ≤ M →
      ∀ u : H2AsTorus m q, ‖externalH2 m q hp2 hp3 v u‖ ≤
        η * ‖u‖ + C * ‖H2AsTorus.toL2As (N := m) (q := q) u‖ := by
  obtain ⟨D,hD,hTbound⟩ := (kineticH2 m q).bound
  let δ := η/D
  have hδ : 0 < δ := div_pos hη hD
  let w := AdmissiblePairInteraction.coulomb
  let K := configurationGraphConstant m 0 (‖externalL2Inclusion hp2‖+‖complexPairL2 w‖) δ
  refine ⟨1+|K| * (1+M)^8, by positivity, ?_⟩
  intro v hv u
  let J := H2AsTorus.toL2As (N := m) (q := q)
  let T := freeKineticOp m q
  let V := periodicPotentialOp hp2 hp3 v w 0 m q
  let H := periodicHamiltonian m q hp2 hp3 v w 0 le_rfl
  have hT : J u ∈ T.domain := (freeKineticOp_domain_eq_H2As m q).symm ▸
    (show J u ∈ J.toLinearMap.range from ⟨u,rfl⟩)
  have hrel := periodicPotentialOp_relativeBound hp2 hp3 v w 0 le_rfl m q hδ
  have hV := hrel.domain_le hT
  have he : H = T+V := periodicHamiltonian_eq_add hp2 hp3 v w 0 le_rfl m q
  have hH : J u ∈ H.domain := by rw [he]; exact ⟨hT,hV⟩
  have he' := sum_action he hH hT hV
  change ‖H ⟨J u,hH⟩ - T ⟨J u,hT⟩‖ ≤ _
  rw [he', add_sub_cancel_left]
  have h := hrel.norm_apply_le ⟨_,hT⟩
  change ‖V ⟨J u,hV⟩‖ ≤ configurationGraphConstant m 0 (potentialSize hp2 hp3 v w) δ * ‖J u‖ +
    δ * ‖kineticH2 m q u‖ at h
  have hbound := configurationGraphConstant_le_polynomial m hp2 hp3 w 0 le_rfl v hδ.le
  have hcoef : configurationGraphConstant m 0 (potentialSize hp2 hp3 v w) δ ≤ |K| * (1+M)^8 := hbound.trans
    (mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (abs_nonneg K))
  have hd : δ * D = η := div_mul_cancel₀ _ hD.ne'
  have hu := mul_le_mul_of_nonneg_left (hTbound u) hδ.le
  rw [← mul_assoc,hd] at hu
  linarith only [h, hu,
    mul_le_mul_of_nonneg_right hcoef (norm_nonneg (J u)), norm_nonneg (J u)]

private theorem bound_of_unit_ball {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : V →ₗ[ℝ] X) {C : ℝ}
    (h : ∀ v, ‖v‖ ≤ 1 → ‖T v‖ ≤ C) : ∀ v, ‖T v‖ ≤ C*‖v‖ := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · have hp := norm_pos_iff.mpr hv
    have hn : ‖‖v‖⁻¹ • v‖ ≤ 1 := by simp [norm_smul,hp.ne']
    have ht := h _ hn
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul] at ht
    exact (div_le_iff₀ hp).mp ht

private def externalAt (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3) (u : H2AsTorus m q) :
    Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3) →L[ℝ] L2AsTorus m q := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let P := Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)
  let F (v : P) := externalH2 m q hp2 hp3 v u
  let T : P →ₗ[ℝ] L2AsTorus m q :=
    { toFun := F
      map_add' := by
        intro v z
        apply Subtype.ext
        apply Lp.ext
        have ha : ∀ᵐ X ∂lebesgueTorus3N m, ∀ j, (v.val+z.val) (X j) = v.val (X j) + z.val (X j) :=
          ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => lebesgueTorus3) j).ae (Lp.coeFn_add v.val z.val)
        filter_upwards [externalH2_ae m q hp2 hp3 (v+z) u, externalH2_ae m q hp2 hp3 v u,
          externalH2_ae m q hp2 hp3 z u, Lp.coeFn_add (F v).val (F z).val,ha] with X hs hv hz ht ha
        change (F (v+z)).val X = ((F v).val+(F z).val) X
        rw [ht]
        change (F (v+z)).val X = (F v).val X + (F z).val X
        rw [hs,hv,hz]
        change ((∑ j, (v.val+z.val) (X j) : ℝ) : ℂ) • _ = _
        simp only [ha,Finset.sum_add_distrib,Complex.ofReal_add,add_smul]
      map_smul' := by
        intro c v
        apply Subtype.ext
        apply Lp.ext
        have ha : ∀ᵐ X ∂lebesgueTorus3N m, ∀ j, (c • v.val) (X j) = c * v.val (X j) :=
          ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => lebesgueTorus3) j).ae (Lp.coeFn_smul c v.val)
        filter_upwards [externalH2_ae m q hp2 hp3 (c • v) u, externalH2_ae m q hp2 hp3 v u,
          Lp.coeFn_smul c (F v).val, ha] with X hs hv ht ha
        change (F (c • v)).val X = (c • (F v).val) X
        rw [ht]
        change (F (c • v)).val X = c • (F v).val X
        rw [hs,hv]
        change ((∑ j, (c • v.val) (X j) : ℝ) : ℂ) • _ = _
        simp only [ha,← Finset.mul_sum,Complex.ofReal_mul,mul_smul,Complex.coe_smul] }
  apply T.mkContinuousOfExistsBound
  obtain ⟨C,hC,hb⟩ := externalH2_relative m q hp2 hp3 1 zero_le_one zero_lt_one
  let M := ‖u‖ + C*‖H2AsTorus.toL2As (N := m) (q := q) u‖
  refine ⟨M,bound_of_unit_ball T ?_⟩
  intro v hv
  exact (hb v hv u).trans_eq (by rw [one_mul])


private theorem externalAt_apply (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (u : H2AsTorus m q) (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :
    externalAt m q hp2 hp3 u v = externalH2 m q hp2 hp3 v u := rfl

private theorem hamiltonianH2_sub (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v z : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (u : H2AsTorus m q) :
    hamiltonianH2 m q hp2 hp3 v w lam hlam u - hamiltonianH2 m q hp2 hp3 z w lam hlam u =
      externalAt m q hp2 hp3 u (v-z) := by
  have hlin : externalAt m q hp2 hp3 u (v-z) = externalAt m q hp2 hp3 u v - externalAt m q hp2 hp3 u z :=
    map_sub (externalAt m q hp2 hp3 u).toLinearMap.toAddMonoidHom v z
  rw [hlin,externalAt_apply,externalAt_apply]
  let T := kineticH2 m q u
  let V := hamiltonianH2 m q hp2 hp3 v w lam hlam u
  let W := hamiltonianH2 m q hp2 hp3 z w lam hlam u
  let f := externalH2 m q hp2 hp3 v u
  let g := externalH2 m q hp2 hp3 z u
  change V-W = f-g
  rw [show V-W = (V-T)-(W-T) by abel]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [multiplicationH2_ae m q hp2 hp3 v w lam hlam u,
    multiplicationH2_ae m q hp2 hp3 z w lam hlam u,externalH2_ae m q hp2 hp3 v u,
    externalH2_ae m q hp2 hp3 z u, Lp.coeFn_sub (V-T).val (W-T).val,
    Lp.coeFn_sub f.val g.val] with X hV hW hf hg hl hr
  change ((V-T).val-(W-T).val) X = (f.val-g.val) X
  rw [hl,hr]
  change (V-T).val X - (W-T).val X = f.val X - g.val X
  rw [hV,hW,hf,hg]
  simp only [configurationPotential,Complex.ofReal_add,add_smul,add_sub_add_right_eq_sub]

private theorem resolventH2_I_uniform (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0:ℝ), ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)), ‖v‖ ≤ M →
      ‖periodicResolventH2 m q hp2 hp3 v w lam hlam Complex.I
        (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q).I_mem_resolventSet‖ ≤ C := by
  let K := configurationGraphConstant m lam (‖externalL2Inclusion hp2‖+‖complexPairL2 w‖) (1/2)
  let G := |K| * (1+M)^8
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨10 + 4*G, by positivity, ?_⟩
  intro v hv
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
  have hz := hH.I_mem_resolventSet
  have hr : ‖H.resolvent Complex.I‖ ≤ 1 := by simpa using (hH.norm_resolvent_le (z := Complex.I) (by simp))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  let u := periodicResolventH2 m q hp2 hp3 v w lam hlam Complex.I hz y
  let x := H.resolvent Complex.I y
  have hj : H2AsTorus.toL2As (N := m) (q := q) u = x :=
    periodicResolventH2_toL2 m q hp2 hp3 v w lam hlam _ hz y
  have hn : ‖x‖ ≤ 1 := by
    refine ((H.resolvent Complex.I).le_opNorm y).trans ?_
    simpa only [hy,mul_one] using hr
  have hx := LinearPMap.resolvent_mem_domain hz y
  have hh : ‖H ⟨x,hx⟩‖ ≤ 2 := by
    rw [LinearPMap.apply_resolvent hz y]
    exact (norm_sub_le _ _).trans (by rw [norm_smul,Complex.norm_I,one_mul,hy]; linarith)
  obtain ⟨ht,hl,_⟩ := periodicHamiltonian_graph_norm_equiv hp2 hp3 v w lam hlam m q ⟨x,hx⟩
  have hg : periodicGraphConstant hp2 hp3 v w lam m ≤ G :=
    (periodicGraphConstant_le_polynomial m hp2 hp3 w lam hlam v).trans
      (mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (abs_nonneg K))
  have hJu : H2AsTorus.toL2As (N := m) (q := q) u ∈ (freeKineticOp m q).domain := by rw [hj]; exact ht
  have hvu := h2_norm_le_free_graph u hJu
  dsimp only at hvu
  have harg : (⟨_,hJu⟩ : (freeKineticOp m q).domain) = ⟨x,ht⟩ := Subtype.ext hj
  rw [harg,hj] at hvu
  change 1/2 * ‖freeKineticOp m q ⟨x,ht⟩‖ - periodicGraphConstant hp2 hp3 v w lam m * ‖x‖ ≤ ‖H ⟨x,hx⟩‖ at hl
  change ‖u‖ ≤ 10+4*G
  linarith only [hvu,hn,hh,hl,mul_le_mul hg hn (norm_nonneg x) hG]


private theorem h1_norm_sq_le_h2_l2 {m q : ℕ} (u : H2AsTorus m q) :
    ‖H2AsTorus.toH1As (N := m) (q := q) u‖^2 ≤ ‖H2AsTorus.toL2As (N := m) (q := q) u‖ * ‖u‖ := by
  let F := physicalFourierEquiv m q
  let x := H2Torus3N.toL2 (N := m) (q := q) u.val
  let y := H2Torus3N.weightedCoeffs (N := m) (q := q) u.val
  let u₁ := H2Torus3N.toH1 (N := m) (q := q) u.val
  have h := (H1Torus3N.hasSum_norm u₁).unique <|
    (Complex.hasSum_re (lp.hasSum_inner (F x) y)).congr_fun (fun k => by
      change (1 + torusFreqSq k) * ‖physicalFourierCoeff k x‖^2 =
        (⟪physicalFourierCoeff k x, ((1+torusFreqSq k : ℝ) : ℂ) • physicalFourierCoeff k x⟫_ℂ).re
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      change _ = (((1+torusFreqSq k : ℝ):ℂ) * (↑‖physicalFourierCoeff k x‖ : ℂ)^2).re
      rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re])
  change ‖u₁‖^2 ≤ ‖x‖ * ‖u.val‖
  rw [h]
  exact (re_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by
    rw [F.norm_map, show ‖y‖ = ‖u.val‖ from (H2Torus3N.weightedCoeffs (N := m) (q := q)).norm_map _])


open Filter Topology in
private theorem tendsto_of_factored_sub {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (r : ℕ → X →L[ℂ] X) (r₀ : X →L[ℂ] X)
    (T : ℕ → V →L[ℂ] X) (R : ℕ → X →L[ℂ] V) (hT : Tendsto T atTop (𝓝 0))
    (C : ℝ) (hb : ∀ k, ‖R k‖ ≤ C) (he : ∀ k, r k - r₀ = (T k).comp (R k)) :
    Tendsto r atTop (𝓝 r₀) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (by simpa using hT.norm.mul_const C)
  rw [he]
  exact ((T k).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _))

open Filter Topology in
private theorem tendsto_intermediate {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (J : V →L[ℂ] X) (L : V →L[ℂ] Y) (hL : ∀ u, ‖L u‖^2 ≤ ‖J u‖*‖u‖)
    (r : ℕ → X →L[ℂ] X) (r₀ : X →L[ℂ] X) (R : ℕ → X →L[ℂ] V) (R₀ : X →L[ℂ] V)
    (he : ∀ k x, J (R k x) = r k x) (he₀ : ∀ x, J (R₀ x) = r₀ x)
    (C : ℝ) (hC : ∀ k, ‖R k‖ ≤ C) (hC₀ : ‖R₀‖ ≤ C) (ht : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun k => L.comp (R k)) atTop (𝓝 (L.comp R₀)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq k : ‖L.comp (R k)-L.comp R₀‖ ≤ Real.sqrt (‖r k-r₀‖*(2*C)) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro x hx
    change ‖L (R k x) - L (R₀ x)‖ ≤ _
    rw [← map_sub]
    apply Real.le_sqrt_of_sq_le
    refine (hL _).trans ?_
    rw [map_sub,he,he₀]
    have hN : ‖R k x - R₀ x‖ ≤ 2*C := calc
      _ ≤ ‖R k x‖ + ‖R₀ x‖ := norm_sub_le _ _
      _ ≤ C+C := add_le_add (by simpa [hx] using (R k).le_of_opNorm_le_of_le (hC k) hx.le)
        (by simpa [hx] using R₀.le_of_opNorm_le_of_le hC₀ hx.le)
      _ = _ := by ring
    exact mul_le_mul (by simpa [hx] using (r k-r₀).le_opNorm x) hN (norm_nonneg _) (norm_nonneg _)
  apply squeeze_zero (fun _ => norm_nonneg _) hsq
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp ht).mul_const (2*C)).sqrt

open Filter Topology in
private theorem tendsto_clm_comp_pair {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : ℕ → X →L[ℂ] Y} {f₀ : X →L[ℂ] Y}
    {g : ℕ → X →L[ℂ] X} {g₀ : X →L[ℂ] X} (hf : Tendsto f atTop (𝓝 f₀)) (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun k => (f k).comp (g k)) atTop (𝓝 (f₀.comp g₀)) :=
  ((ContinuousLinearMap.compL ℂ X X Y).continuous₂.tendsto (f₀,g₀)).comp (hf.prodMk_nhds hg)

private theorem resolvent_sub_algebra {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (r : X →L[ℂ] X) (s a b x f : X) (hr : r (s-b) = x) (hf : s-a = f) :
    x-r f = r (a-b) := by
  calc x-r f = r (s-b)-r f := congrArg (·-r f) hr.symm
       _ = r (s-b-f) := (map_sub r _ _).symm
       _ = r (a-b) := by rw [← hf]; congr 1; abel

open Filter Topology in
private theorem norm_resolvent_tendsto_I (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (v₀ : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hw : ∀ φ : StrongDual ℝ (Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      Tendsto (fun k => φ (v k)) atTop (𝓝 (φ v₀))) :
    let H := fun V => periodicHamiltonian m q hp2 hp3 V w lam hlam
    let R := fun V => periodicResolventH2 m q hp2 hp3 V w lam hlam Complex.I
      (periodicHamiltonian_isSelfAdjoint hp2 hp3 V w lam hlam m q).I_mem_resolventSet
    Tendsto (fun k => (H (v k)).resolvent Complex.I) atTop (𝓝 ((H v₀).resolvent Complex.I)) ∧
    Tendsto (fun k => H2AsTorus.toH1As.comp (R (v k))) atTop (𝓝 (H2AsTorus.toH1As.comp (R v₀))) := by
  intro H R
  let P := Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)
  let : IsScalarTower ℝ ℂ (L2AsTorus m q) := Submodule.isScalarTower (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
  let J := H2AsTorus.toL2As (N := m) (q := q)
  let J₁ := H2AsTorus.toH1As (N := m) (q := q)
  let r (V : P) := (H V).resolvent Complex.I
  let d (k : ℕ) := v k - v₀
  have hd : Tendsto (fun k => toWeakSpace ℝ P (d k)) atTop (𝓝 (toWeakSpace ℝ P 0)) := by
    apply TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr
    intro φ
    simp only [d, map_sub, map_zero]
    simpa only [sub_self] using (hw φ).sub_const (φ v₀)
  obtain ⟨M,hM,hMd⟩ := hd.isBounded_range_of_toWeakSpace.exists_pos_norm_le
  let T (k : ℕ) := (r v₀).comp (externalH2 m q hp2 hp3 (d k))
  have hz (V : P) : Complex.I ∈ (H V).resolventSet := (periodicHamiltonian_isSelfAdjoint hp2 hp3 V w lam hlam m q).I_mem_resolventSet
  have hr : ‖r v₀‖ ≤ 1 := by simpa [r,H] using
    (periodicHamiltonian_isSelfAdjoint hp2 hp3 v₀ w lam hlam m q).norm_resolvent_le (z := Complex.I) (by simp)
  let : NormedAddCommGroup (H2AsTorus m q →L[ℂ] L2AsTorus m q) := ContinuousLinearMap.toNormedAddCommGroup
  have hT : Tendsto T atTop (𝓝 0) := by
    apply uniform_on_compact_embedding J (isCompactOperator_H2As_to_L2As m q)
    · intro u
      let F := (r v₀).restrictScalars ℝ
      let A := F.comp (externalAt m q hp2 hp3 u)
      have hc : IsCompactOperator F := isCompactOperator_periodicResolvent m q hp2 hp3 v₀ w lam hlam _ (hz v₀)
      have hA : IsCompactOperator A := hc.comp_clm (externalAt m q hp2 hp3 u)
      have hlim := (ContinuousLinearMap.isDunfordPettis_def.mp (hA.isDunfordPettis (T := A))) (x := d) (a := 0) hd
      change Tendsto (fun k => A (d k)) atTop (𝓝 (A 0)) at hlim
      rw [A.map_zero] at hlim
      exact hlim.congr fun k => congrArg (r v₀) (externalAt_apply m q hp2 hp3 u (d k))
    · intro ε hε
      obtain ⟨C,hC,hb⟩ := externalH2_relative m q hp2 hp3 M hM.le hε
      refine ⟨C,hC,fun k u => ?_⟩
      exact ((r v₀).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans
        (hb _ (hMd _ (Set.mem_range_self k)) u))
  obtain ⟨C,hC,hbound⟩ := resolventH2_I_uniform m q hp2 hp3 w lam hlam (M+‖v₀‖) (by positivity)
  have hv (k) : ‖v k‖ ≤ M + ‖v₀‖ := by
    have h := norm_add_le (d k) v₀
    rw [show d k + v₀ = v k from sub_add_cancel ..] at h
    linarith [hMd _ (Set.mem_range_self k)]
  have hid (k) : r (v k)-r v₀ = (T k).comp (R (v k)) := by
    apply ContinuousLinearMap.ext
    intro f
    let u := R (v k) f
    have hu : J u = r (v k) f := periodicResolventH2_toL2 m q hp2 hp3 _ w lam hlam _ _ _
    have hvdom (v' : P) : J u ∈ (H v').domain := by
      rw [periodicHamiltonian_domain_eq_H2As hp2 hp3 v' w lam hlam]; exact ⟨u,rfl⟩
    have h1 := LinearPMap.resolvent_smul_sub_apply (hz v₀) (⟨J u,hvdom v₀⟩ : (H v₀).domain)
    have h2 := LinearPMap.smul_sub_apply_resolvent (hz (v k)) f
    have hsub := hamiltonianH2_sub m q hp2 hp3 (v k) v₀ w lam hlam u
    change (H (v k)) ⟨J u,hvdom _⟩ - (H v₀) ⟨J u,hvdom _⟩ = externalAt m q hp2 hp3 u (d k) at hsub
    change r v₀ (Complex.I • J u - (H v₀) ⟨J u,hvdom _⟩) = J u at h1
    change r (v k) f - r v₀ f = r v₀ (externalH2 m q hp2 hp3 (d k) u)
    rw [← externalAt_apply]
    have ha' : (⟨J u,hvdom (v k)⟩ : (H (v k)).domain) =
        ⟨r (v k) f,LinearPMap.resolvent_mem_domain (hz (v k)) f⟩ := Subtype.ext hu
    have h2' : Complex.I • J u - H (v k) ⟨J u,hvdom _⟩ = f :=
      (congrArg₂ (·-·) (congrArg (Complex.I • ·) hu) (congrArg (H (v k)) ha')).trans h2
    exact (congrArg (·-r v₀ f) hu.symm).trans
      ((resolvent_sub_algebra (r v₀) _ _ _ _ _ h1 h2').trans (congrArg (r v₀) hsub))
  have hl2 := tendsto_of_factored_sub (fun k => r (v k)) (r v₀) T (fun k => R (v k)) hT C
    (fun k => hbound _ (hv k)) hid
  refine ⟨hl2,tendsto_intermediate J J₁ h1_norm_sq_le_h2_l2 (fun k => r (v k)) (r v₀)
    (fun k => R (v k)) (R v₀) (fun k => periodicResolventH2_toL2 m q hp2 hp3 (v k) w lam hlam _ (hz _) )
    (periodicResolventH2_toL2 m q hp2 hp3 v₀ w lam hlam _ (hz _)) C (fun k => hbound _ (hv k))
    (hbound v₀ (by linarith)) hl2⟩

/-- Physical first-order representative of the resolvent, totalized by zero off its regular set. -/
def periodicResolventH1 (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (z : ℂ) :
    L2AsTorus m q →L[ℂ] H1AsTorus m q := by
  classical
  exact if h : z ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).resolventSet then
    H2AsTorus.toH1As.comp (periodicResolventH2 m q hp2 hp3 v w lam hlam z h) else 0

open Filter Topology in
theorem norm_resolvent_tendsto_of_weak_Lp0 (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (v₀ : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hw : ∀ φ : StrongDual ℝ (Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      Tendsto (fun k => φ (v k)) atTop (𝓝 (φ v₀)))
    (z : ℂ) (hz : z ∈ (periodicHamiltonian m q hp2 hp3 v₀ w lam hlam).resolventSet) :
    let H := fun V => periodicHamiltonian m q hp2 hp3 V w lam hlam
    (∀ᶠ k in atTop, z ∈ (H (v k)).resolventSet) ∧
    Tendsto (fun k => (H (v k)).resolvent z) atTop (𝓝 ((H v₀).resolvent z)) ∧
    Tendsto (fun k => periodicResolventH1 m q hp2 hp3 (v k) w lam hlam z) atTop
      (𝓝 (periodicResolventH1 m q hp2 hp3 v₀ w lam hlam z)) := by
  intro H
  let P := Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)
  let r (V : P) := (H V).resolvent Complex.I
  have hI (V : P) := (periodicHamiltonian_isSelfAdjoint hp2 hp3 V w lam hlam m q).I_mem_resolventSet
  let R (V : P) := periodicResolventH2 m q hp2 hp3 V w lam hlam Complex.I (hI V)
  let J := H2AsTorus.toL2As (N := m) (q := q)
  let J₁ := H2AsTorus.toH1As (N := m) (q := q)
  obtain ⟨h0,h1⟩ := norm_resolvent_tendsto_I m q hp2 hp3 w lam hlam v v₀ hw
  obtain ⟨he,ht⟩ := resolvent_tendsto_at_regular_point (fun k => H (v k)) (H v₀)
    (fun k => hI (v k)) (hI v₀) h0 hz
  refine ⟨he,ht,?_⟩
  let U (V : P) := 1 - (Complex.I-z) • r V
  let A (V : P) := Ring.inverse (U V)
  have hu (V : P) (hz' : z ∈ (H V).resolventSet) : IsUnit (U V) :=
    (TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent (hI V)).mp hz'
  have hlim : Tendsto (fun k => A (v k)) atTop (𝓝 (A v₀)) := by
    have hinv := (NormedRing.inverse_continuousAt (hu v₀ hz).unit).tendsto
    rw [(hu v₀ hz).unit_spec] at hinv
    exact hinv.comp (tendsto_const_nhds.sub (h0.const_smul (Complex.I-z)))
  have hfactor (V : P) (hz' : z ∈ (H V).resolventSet) :
      periodicResolventH1 m q hp2 hp3 V w lam hlam z = (J₁.comp (R V)).comp (A V) := by
    classical
    rw [periodicResolventH1,dite_eq_left hz']
    apply ContinuousLinearMap.ext
    intro x
    change J₁ (periodicResolventH2 m q hp2 hp3 V w lam hlam z hz' x) = J₁ (R V (A V x))
    apply congrArg J₁
    apply H2AsTorus.toL2As_injective m q
    calc _ = (H V).resolvent z x := periodicResolventH2_toL2 m q hp2 hp3 V w lam hlam z hz' x
         _ = r V (A V x) := congrArg (fun g : L2AsTorus m q →L[ℂ] L2AsTorus m q => g x)
           (TauCeti.LinearPMap.resolvent_eq_mul_inverse_one_sub_smul_resolvent (hI V) (hu V hz'))
         _ = _ := (periodicResolventH2_toL2 m q hp2 hp3 V w lam hlam _ (hI V) (A V x)).symm
  rw [hfactor v₀ hz]
  apply (tendsto_clm_comp_pair h1 hlim).congr'
  filter_upwards [he] with k hk
  exact (hfactor (v k) hk).symm


private theorem h1_graph_inner {m q : ℕ} (v : H1AsTorus m q) (u : H2AsTorus m q) :
    ⟪v,H2AsTorus.toH1As (N := m) (q := q) u⟫_ℂ =
      ⟪H1AsTorus.toL2As (N := m) (q := q) v,
        H2AsTorus.toL2As (N := m) (q := q) u + (2:ℂ) • kineticH2 m q u⟫_ℂ := by
  let y := H2AsTorus.toL2As (N := m) (q := q) u
  have hy : y ∈ (freeKineticOp m q).domain := (freeKineticOp_domain_eq_H2As m q).symm ▸
    (show y ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range from ⟨u,rfl⟩)
  obtain ⟨h,hk⟩ := freeKineticOp_action (⟨y,hy⟩ : (freeKineticOp m q).domain)
  let v₁ := H2Torus3N.toH1 (N := m) (q := q) u.val
  let a := H1Torus3N.toL2 (N := m) (q := q) v.val
  have hf := spinKinetic_form m q v.val u.val
  change ⟪a,spinKinetic m q ⟨y.val,h⟩⟫_ℂ = (1/2:ℂ) * _ at hf
  change ⟪v.val.val,v₁.val⟫_ℂ = ⟪a,y.val + (2:ℂ) • (freeKineticOp m q ⟨y,hy⟩).val⟫_ℂ
  rw [hk, inner_add_right,inner_smul_right,hf,WithLp.prod_inner_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  change _ + _ = _ + 2 * ((1/2:ℂ) * _)
  rw [← mul_assoc,show (2:ℂ)*(1/2)=1 by norm_num,one_mul]
  rfl


private theorem lower_shift_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x y : X) (c E : ℝ) (h : E * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) :
    (E-c)*‖x‖ ≤ ‖(c:ℂ) • x-y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hp := norm_pos_iff.mpr hx
    have hh := re_inner_le_norm (𝕜 := ℂ) x (y - (c:ℂ) • x)
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at hh
    change (⟪x,y⟫_ℂ - (c : ℂ) * (↑‖x‖ : ℂ)^2).re ≤ ‖x‖*‖y-(c:ℂ) • x‖ at hh
    rw [Complex.sub_re,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,norm_sub_rev] at hh
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hh,h]

private theorem kinetic_shift_surj (m q : ℕ) :
    Function.Surjective (fun u : H2AsTorus m q =>
      H2AsTorus.toL2As (N := m) (q := q) u + (2:ℂ) • kineticH2 m q u) := by
  let T := freeKineticOp m q
  have hb (u : T.domain) : (1/2 : ℝ)*‖u.val‖ ≤ ‖(-1/2:ℂ) • u.val - T u‖ := by
    have h := lower_shift_norm u.val (T u) (-(1/2):ℝ) 0 (by simpa using freeKineticOp_nonneg m q u)
    simpa only [zero_sub,neg_neg, Complex.ofReal_neg,Complex.ofReal_div, Complex.ofReal_one,Complex.ofReal_ofNat,neg_div] using h
  intro x
  obtain ⟨u,hu⟩ := (freeKineticOp_isSelfAdjoint m q).smul_sub_surjective_of_norm_le
    (by norm_num : (0:ℝ)<1/2) hb ((-1/2:ℂ) • x)
  obtain ⟨z,hz⟩ := (show u.val ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range by
    rw [← freeKineticOp_domain_eq_H2As]; exact u.property)
  refine ⟨z,?_⟩
  have hT : kineticH2 m q z = T u := congrArg T (Subtype.ext hz)
  change H2AsTorus.toL2As (N := m) (q := q) z + (2:ℂ) • kineticH2 m q z = x
  have hz' : H2AsTorus.toL2As (N := m) (q := q) z = u.val := hz
  rw [hz',hT]
  apply (smul_right_injective (L2AsTorus m q) (by norm_num : (-1/2:ℂ) ≠ 0))
  simpa only [smul_add,smul_smul,show (-1/2:ℂ)*2 = -1 by norm_num, neg_one_smul,sub_eq_add_neg] using hu

private theorem h1_inj (m q : ℕ) : Function.Injective (H1AsTorus.toL2As (N := m) (q := q)) := by
  let J := H1AsTorus.toL2As (N := m) (q := q)
  apply (LinearMap.ker_eq_bot (f := J.toLinearMap)).mp
  apply le_antisymm _ bot_le
  intro u hu
  have hx : H1Torus3N.toL2 (N := m) (q := q) u.val = 0 := congrArg Subtype.val (show J u = 0 from hu)
  have h := (H1Torus3N.hasSum_norm u.val).tsum_eq
  rw [hx] at h
  simp only [map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,tsum_zero] at h
  exact (Submodule.mem_bot ℂ).mpr (norm_eq_zero.mp (by change ‖u.val‖=0; nlinarith [norm_nonneg u.val]))

theorem denseRange_H2As_to_H1As (m q : ℕ) : DenseRange (H2AsTorus.toH1As (N := m) (q := q)) := by
  let J := H2AsTorus.toH1As (N := m) (q := q)
  let V := J.toLinearMap.range
  change Dense (V : Set (H1AsTorus m q))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  let S := V.topologicalClosure
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure V).completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  apply (Submodule.mem_bot ℂ).mpr
  apply h1_inj m q
  rw [show H1AsTorus.toL2As (N := m) (q := q) 0 = 0 from (H1AsTorus.toL2As (N := m) (q := q)).map_zero]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  obtain ⟨u,hu⟩ := kinetic_shift_surj m q (H1AsTorus.toL2As (N := m) (q := q) x)
  conv_lhs => rhs; rw [← hu]
  exact (h1_graph_inner x u).symm.trans (Submodule.inner_left_of_mem_orthogonal
    (V.le_topologicalClosure (show J u ∈ V from ⟨u,rfl⟩)) hx)



private def complexH1 (m q : ℕ) : H1AsTorusReal m q →L[ℝ] H1AsTorus m q :=
  let S := (antisymmetricL2TorusSubspace ℂ m q).comap (H1Torus3N.toL2 (N := m) (q := q))
  let U := (complexifyH1Torus (N := m) (q := q)).comp
    ((realAntisymmetricSubspace m q).comap H1Torus3NReal.toL2).toSubmodule.subtypeL
  U.codRestrict (S.toSubmodule.restrictScalars ℝ) fun u => u.property

private theorem norm_complexify_spin {m q : ℕ} (v : RealSpinSpace m q) : ‖complexifySpin m q v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => congrArg (·^2) (Complex.norm_real (v i))

private theorem norm_complexify_wave {m q : ℕ} (v : Lp (RealSpinSpace m q) 2 (lebesgueTorus3N m)) :
    ‖complexifyL2Torus m q v‖ = ‖v‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [(complexifySpin m q).coeFn_compLpL v] with x hx
  rw [show complexifyL2Torus m q v x = _ from hx]
  exact norm_complexify_spin _

private theorem norm_complexH1 {m q : ℕ} (u : H1AsTorusReal m q) : ‖complexH1 m q u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(complexH1 m q u).val.val‖^2 = ‖u.val.val‖^2
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  congr 1
  · exact congrArg (·^2) (norm_complexify_wave (H1Torus3NReal.toL2 (N := m) (q := q) u.val))
  · exact Finset.sum_congr rfl fun a _ => congrArg (·^2) (norm_complexify_wave (H1Torus3NReal.d1 (q := q) a.1 a.2 u.val))

private theorem complexify_real_fixed {m q : ℕ} {x : L2Torus3N m q} (h : waveConjugation m q x = x) :
    complexifyL2Torus m q (realPartL2Torus m q x) = x := by
  apply Lp.ext
  filter_upwards [(complexifySpin m q).coeFn_compLpL (realPartL2Torus m q x),
    (realPartSpin m q).coeFn_compLpL x,waveConjugation_ae x] with X h1 h2 h3
  change complexifyL2Torus m q (realPartL2Torus m q x) X = _ at h1
  change realPartL2Torus m q x X = _ at h2
  rw [h1,h2]
  rw [h] at h3
  ext σ
  change ((x X σ).re:ℂ) = x X σ
  exact RCLike.conj_eq_iff_re.mp (congrArg (fun t : SpinSpace m q => t σ) h3.symm)

private theorem lift_fixed_h1 {m q : ℕ} (u : H1AsTorus m q)
    (h : asConjugation m q (H1AsTorus.toL2As (N := m) (q := q) u) = H1AsTorus.toL2As (N := m) (q := q) u) :
    ∃ v : H1AsTorusReal m q, complexH1 m q v = u := by
  let x := H1AsTorus.toL2 (N := m) (q := q) u
  let d (a : Fin m × Fin 3) := H1AsTorus.d1 (q := q) a.1 a.2 u
  let C := waveConjugation m q
  let R := realPartL2Torus m q
  let J := complexifyL2Torus m q
  have hx : C x = x := congrArg Subtype.val h
  have hd (a : Fin m × Fin 3) : C (d a) = d a := by
    apply (physicalFourierEquiv m q).injective
    apply Subtype.ext
    funext k
    obtain ⟨l,rfl⟩ := (Equiv.neg (TorusMode m)).surjective k
    change physicalFourierCoeff (-l) (C (d a)) = physicalFourierCoeff (-l) (d a)
    rw [coefficient_conjugation,show physicalFourierCoeff l (d a) = _ from u.val.fourierCoeff_d1 a l,
      show physicalFourierCoeff (-l) (d a) = _ from u.val.fourierCoeff_d1 a (-l)]
    have hc := coefficient_conjugation x l
    rw [show waveConjugation m q x = x from hx] at hc
    change physicalFourierCoeff (-l) x = _ at hc
    change spinConjugation m q ((Complex.I * (l a.1 a.2 : ℂ)) • physicalFourierCoeff l x) =
      (Complex.I * ((-l) a.1 a.2 : ℂ)) • physicalFourierCoeff (-l) x
    rw [hc]
    ext σ
    change starRingEnd ℂ ((_ * _) * _) = _ * _
    change starRingEnd ℂ (_ * _) = _ * starRingEnd ℂ _
    simp [Pi.neg_apply]
  have hx' : J (R x) = x := complexify_real_fixed hx
  have hd' a : J (R (d a)) = d a := complexify_real_fixed (hd a)
  let v : H1Torus3NReal m q := ⟨WithLp.toLp 2 (R x,WithLp.toLp 2 fun a => R (d a)), by
    simp only [firstDerivativeGraph,ClosedSubmodule.mem_iInf]
    intro k a
    change physicalFourierCoeff k (J (R (d a))) - (Complex.I*(k a.1 a.2:ℂ)) • physicalFourierCoeff k (J (R x)) = 0
    rw [hx',hd']; exact sub_eq_zero.mpr (u.val.fourierCoeff_d1 a k)⟩
  have hv : H1Torus3NReal.toL2 (N := m) (q := q) v ∈ realAntisymmetricSubspace m q := by
    change J (R x) ∈ antisymmetricL2TorusSubspace ℂ m q
    rw [hx']; exact u.property
  refine ⟨⟨v,hv⟩,h1_inj m q (Subtype.ext hx')⟩

private def complexL2LI (m q : ℕ) : L2AsTorusReal m q →ₗᵢ[ℝ] L2AsTorus m q where
  toLinearMap := L2AsTorusReal.complexify.toLinearMap
  norm_map' u := norm_complexify_wave u.val

private theorem complexified_fixed {m q : ℕ} (x : L2AsTorusReal m q) :
    asConjugation m q (complexL2LI m q x) = complexL2LI m q x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [waveConjugation_ae (complexifyL2Torus m q x.val),(complexifySpin m q).coeFn_compLpL x.val] with X ha hb
  change waveConjugation m q (complexifyL2Torus m q x.val) X = complexifyL2Torus m q x.val X
  rw [ha,show complexifyL2Torus m q x.val X = _ from hb]
  ext σ
  exact Complex.conj_ofReal _

private theorem complex_inner_real {m q : ℕ} (u v : L2AsTorusReal m q) :
    ⟪complexL2LI m q u,complexL2LI m q v⟫_ℂ = (⟪u,v⟫_ℝ : ℂ) := by
  let : InnerProductSpace ℝ (L2AsTorus m q) := InnerProductSpace.rclikeToReal ℂ _
  apply Complex.ext
  · exact (complexL2LI m q).inner_map_map u v
  · exact fixed_inner_im (complexified_fixed u) (complexified_fixed v)


private theorem asConjugation_of_real {m q : ℕ} {u : H2AsTorus m q} (hu : IsRealValued u) :
    asConjugation m q (H2AsTorus.toL2As (N := m) (q := q) u) = H2AsTorus.toL2As (N := m) (q := q) u := by
  let x := H2AsTorus.toL2 (N := m) (q := q) u
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hu,waveConjugation_ae x] with X hX hC
  change waveConjugation m q x X = x X
  rw [hC]
  ext σ
  exact RCLike.conj_eq_iff_im.mpr (hX σ)

private theorem real_eigvec_lifts {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
    (s : PeriodicSpectralDecomp m q H) (a : s.index) :
    ∃ d : H1AsTorusReal m q, complexH1 m q d = H2AsTorus.toH1As (N := m) (q := q) (s.eigvec a) :=
  lift_fixed_h1 _ (asConjugation_of_real (s.isReal a))

private theorem dense_real_inclusion {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
    (s : PeriodicSpectralDecomp m q H) : DenseRange (H1AsTorusReal.toL2As (N := m) (q := q)) := by
  let J := H1AsTorusReal.toL2As (N := m) (q := q)
  let K := complexL2LI m q
  let V := J.toLinearMap.range
  change Dense (V : Set (L2AsTorusReal m q))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  let S := V.topologicalClosure
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure V).completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  apply (Submodule.mem_bot ℝ).mpr
  apply K.injective
  rw [K.map_zero]
  apply s.basis.repr.injective
  apply Subtype.ext
  funext a
  obtain ⟨d,hd⟩ := real_eigvec_lifts s a
  have he : K (J d) = s.basis a := (congrArg (H1AsTorus.toL2As (N := m) (q := q)) hd).trans (s.basis_eq a).symm
  have horth := Submodule.inner_right_of_mem_orthogonal
    (V.le_topologicalClosure (show J d ∈ V from ⟨d,rfl⟩)) hx
  rw [HilbertBasis.repr_apply_apply,← he,complex_inner_real,horth,Complex.ofReal_zero,s.basis.repr.map_zero]
  rfl

private def potentialEnvelope {m : ℕ} (v w : Torus3 → ℝ) (X : Torus3N m) : ℝ :=
  configurationPotential (fun s => |v s|) (fun s => |w s|) 1 X

set_option maxHeartbeats 4000000

private theorem envelope_bound {m q : ℕ} (v w : Torus3 → ℝ)
    (hv : MemLp v 2 lebesgueTorus3) (hw : MemLp w 2 lebesgueTorus3) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : H2AsTorus m q,
      let x := H2AsTorus.toL2 (N := m) (q := q) u
      let f := fun X => potentialEnvelope v w X * ‖x X‖^2
      Integrable f (lebesgueTorus3N m) ∧ (∫ X, f X ∂lebesgueTorus3N m) ≤ K*‖H2AsTorus.toH1As (N := m) (q := q) u‖^2 := by
  let μ := lebesgueTorus3N m
  let v' := fun t => -|v t|
  let w' := fun t => -|w t|
  have hv' : MemLp (fun t => (v' t : ℂ)) 2 lebesgueTorus3 := (hv.norm.neg).ofReal
  have hw' : MemLp (fun t => (w' t : ℂ)) 2 lebesgueTorus3 := (hw.norm.neg).ofReal
  let Z := ‖hv'.toLp _‖ + ‖hw'.toLp _‖
  let a := configurationGraphConstant m 1 Z (1/4)
  let T := spinKinetic m q
  let V := potentialMultiplication (E := SpinSpace m q) μ (fun X => (configurationPotential v' w' 1 X : ℂ))
  have hrel : V.IsRelativelyBounded T a (1/4) := configurationPotential_relativeBound v' w'
    (hv'.toLp _) (hw'.toLp _) hv'.coeFn_toLp hw'.coeFn_toLp 1 zero_le_one
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)
  have ha : 0 ≤ a := configurationGraphConstant_nonneg _ _ _ _ zero_le_one (by norm_num)
  have hn (z : T.domain) : 0 ≤ (⟪z.val,T z⟫_ℂ).re := by
    let U := (physicalFourierEquiv m q).trans (spinModeBasis m q).repr
    exact NonnegSelfAdjointWithSqrt.unitaryConj_nonneg U.symm _
      (Diagonal.diagOp_nonneg (fun k : frequencyIndices m q => torusFreqSq k.1/2)
        (fun k => div_nonneg (torusFreqSq_nonneg _) (by norm_num))) z
  refine ⟨4*a+2,by positivity,?_⟩
  intro u x f
  let y := H2AsTorus.toL2As (N := m) (q := q) u
  have hy : y ∈ (freeKineticOp m q).domain := (freeKineticOp_domain_eq_H2As m q).symm ▸
    (show y ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range from ⟨u,rfl⟩)
  obtain ⟨ht,ht'⟩ := freeKineticOp_action (⟨y,hy⟩ : (freeKineticOp m q).domain)
  let z : T.domain := ⟨x,ht⟩
  let p : V.domain := ⟨x,hrel.domain_le ht⟩
  have hh := form_lower_from_relative_bound (spinKinetic_isSelfAdjoint m q) hn
    (potentialMultiplication_isFormalAdjoint μ (configurationPotential v' w' 1)) ha hrel z
  have he (X : Torus3N m) : configurationPotential v' w' 1 X = -potentialEnvelope v w X := by
    simp [potentialEnvelope,configurationPotential,v',w',Finset.sum_neg_distrib,add_comm]
  have hpt : (fun X => -(⟪x X,V p X⟫_ℂ).re) =ᵐ[μ] f := by
    filter_upwards [potentialMultiplication_apply_ae μ _ p] with X hX
    change - (⟪x X,V p X⟫_ℂ).re = potentialEnvelope v w X * ‖x X‖^2
    change V p X = (configurationPotential v' w' 1 X : ℂ) • x X at hX
    rw [hX,inner_smul_right,inner_self_eq_norm_sq_to_K,he]
    change -(((-potentialEnvelope v w X : ℝ) : ℂ) * (↑‖x X‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,neg_mul,neg_neg]
  have hi := L2.integrable_inner (𝕜 := ℂ) x (V p)
  refine ⟨hi.re.neg.congr hpt,?_⟩
  have heq : (∫ X, f X ∂μ) = -(⟪x,V p⟫_ℂ).re := by
    rw [← integral_congr_ae hpt,integral_neg,L2.inner_def]
    exact congrArg Neg.neg (integral_re hi)
  let U := H2AsTorus.toH1As (N := m) (q := q) u
  have hg := h1_graph_inner U u
  change ⟪U,U⟫_ℂ = ⟪y,y+(2:ℂ) • freeKineticOp m q ⟨y,hy⟩⟫_ℂ at hg
  rw [inner_add_right,inner_smul_right] at hg
  have hg' := congrArg Complex.re hg
  change (⟪U,U⟫_ℂ).re = (⟪y,y⟫_ℂ + 2 * ⟪y,freeKineticOp m q ⟨y,hy⟩⟫_ℂ).re at hg'
  rw [Complex.add_re,show (⟪U,U⟫_ℂ).re = ‖U‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) U).symm,
    show (⟪y,y⟫_ℂ).re = ‖y‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm,
    show (2*⟪y,freeKineticOp m q ⟨y,hy⟩⟫_ℂ).re = 2*(⟪y,freeKineticOp m q ⟨y,hy⟩⟫_ℂ).re from Complex.re_ofReal_mul (2:ℝ) _] at hg'
  change ‖U‖^2 = ‖x‖^2 + 2*(⟪x,(freeKineticOp m q ⟨y,hy⟩).val⟫_ℂ).re at hg'
  rw [ht'] at hg'
  change ‖U‖^2 = ‖x‖^2 + 2*(⟪x,T z⟫_ℂ).re at hg'
  have hpos : 0 ≤ (⟪x,T z⟫_ℂ).re := hn z
  change -(1/2 : ℝ)*(⟪x,T z⟫_ℂ).re - ((4*a+1)/2)*‖x‖^2 ≤ (⟪x,V p⟫_ℂ).re at hh
  rw [heq]
  have hx : ‖x‖^2 ≤ ‖U‖^2 := by linarith only [hg',hpos]
  change _ ≤ (4*a+2)*‖U‖^2
  nlinarith only [hh,hg',hx,mul_le_mul_of_nonneg_left hx ha,mul_nonneg ha (sq_nonneg ‖U‖),hpos,sq_nonneg ‖U‖]

open Filter Topology in
private theorem multiplication_closed {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure α) (W : α → ℂ) : (potentialMultiplication (E := E) μ W).IsClosed := by
  rw [LinearPMap.IsClosed,potentialMultiplication_graph]
  apply IsSeqClosed.isClosed
  intro f y hf ht
  have ht₁ := tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto y).comp ht)
  obtain ⟨n,hn,hn'⟩ := ht₁.exists_seq_tendsto_ae
  have ht₂ := tendstoInMeasure_of_tendsto_Lp (((continuous_snd.tendsto y).comp ht).comp hn.tendsto_atTop)
  obtain ⟨k,hk,hk'⟩ := ht₂.exists_seq_tendsto_ae
  have hmem : ∀ᵐ X ∂μ, ∀ j : ℕ, (f j).2 X = W X • (f j).1 X := ae_all_iff.mpr hf
  filter_upwards [hn',hk',hmem] with X hx hy he
  apply tendsto_nhds_unique hy
  exact (((hx.comp hk.tendsto_atTop).const_smul (W X))).congr (fun j => (he _).symm)

private theorem weighted_h1_map {α E U V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {μ : Measure α} (L : V →L[ℂ] Lp E 2 μ) (J : U →L[ℂ] V) (hd : DenseRange J) {S W : α → ℝ}
    (hm : Measurable W) (hw : ∀ X, W X ^ 2 ≤ S X)
    (K : ℝ) (hK : 0 < K)
    (hb : ∀ u : U,
      let x := L (J u)
      let f := fun X => S X * ‖x X‖^2
      Integrable f μ ∧ (∫ X, f X ∂μ) ≤ K*‖J u‖^2) :
    ∃ B : V →L[ℂ] Lp E 2 μ, ∀ u,
      ⇑(B u) =ᵐ[μ] fun X => (W X : ℂ) • L u X := by
  let A := potentialMultiplication (E := E) μ (fun X => (W X : ℂ))
  have h (u : U) :
      let x := L (J u)
      let f := fun X => (W X : ℂ) • x X
      ∃ h : x ∈ A.domain, ‖A ⟨x,h⟩‖ ≤ Real.sqrt K*‖J u‖ := by
    intro x f
    have hf : AEStronglyMeasurable f μ := (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul (Lp.aestronglyMeasurable x)
    have hn (X) : ‖f X‖^2 = W X^2 * ‖x X‖^2 := by simp [f,norm_smul,mul_pow,Real.norm_eq_abs]
    have hle (X) : ‖f X‖^2 ≤ S X * ‖x X‖^2 := (hn X).le.trans (mul_le_mul_of_nonneg_right (hw X) (sq_nonneg _))
    have hi := (hb u).1.mono' (hf.norm.pow 2) (.of_forall fun X => (Real.norm_of_nonneg (sq_nonneg ‖f X‖)).le.trans (hle X))
    have hp : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf).mpr hi
    have hA := (potentialMultiplication_mem_iff μ (fun X => (W X : ℂ)) x).mpr hp
    refine ⟨hA,?_⟩
    have ha := potentialMultiplication_apply_ae μ (fun X => (W X : ℂ)) (⟨x,hA⟩ : A.domain)
    have he : ‖A ⟨x,hA⟩‖^2 = ∫ X, ‖f X‖^2 ∂μ := (integral_sq_norm_complexLp2 _).symm.trans
      (integral_congr_ae (ha.mono fun X hX => congrArg (fun t => ‖t‖^2) hX))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [he,mul_pow,Real.sq_sqrt hK.le]
    exact (integral_mono hi (hb u).1 hle).trans (hb u).2
  let T := A.toFun.comp ((L.comp J).toLinearMap.codRestrict A.domain fun u => (h u).choose)
  let B := T.extendOfNorm J.toLinearMap
  have hbound : ∃ c, ∀ u, ‖T u‖ ≤ c * ‖J u‖ := ⟨_,fun u => (h u).choose_spec⟩
  refine ⟨B,fun u => ?_⟩
  have hgraph : ∀ u, (L u,B u) ∈ A.graph := by
    apply isClosed_property (p := fun u => (L u,B u) ∈ A.graph) hd
    · exact (multiplication_closed μ _).preimage (L.continuous.prodMk B.continuous)
    · intro t
      change (L (J t),T.extendOfNorm J.toLinearMap (J.toLinearMap t)) ∈ A.graph
      rw [LinearMap.extendOfNorm_eq hd hbound]
      exact A.mem_graph ⟨L (J t),(h t).choose⟩
  have hg := hgraph u
  rw [show A.graph = _ from potentialMultiplication_graph (E := E) μ (fun X => (W X : ℂ))] at hg
  exact hg


private theorem exists_weighted_form {α E U V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {μ : Measure α} (L : V →L[ℂ] Lp E 2 μ) (J : U →L[ℂ] V) (hd : DenseRange J) {S W : α → ℝ}
    (hm : Measurable W) (hw : ∀ X, |W X| ≤ S X) (K : ℝ) (hK : 0 < K)
    (hb : ∀ u : U,
      let x := L (J u)
      let f := fun X => S X * ‖x X‖^2
      Integrable f μ ∧ (∫ X, f X ∂μ) ≤ K*‖J u‖^2) :
    ∃ B : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ u z,
      B u z = ∫ X, (W X : ℂ) *
        ⟪L u X,L z X⟫_ℂ ∂μ := by
  let p X := Real.sqrt (max (W X) 0)
  let n X := Real.sqrt (max (-W X) 0)
  have hp (X) : p X^2 = max (W X) 0 := Real.sq_sqrt (le_max_right ..)
  have hn (X) : n X^2 = max (-W X) 0 := Real.sq_sqrt (le_max_right ..)
  obtain ⟨P,hP⟩ := weighted_h1_map L J hd (W := p) (hm.max measurable_const).sqrt
    (fun X => (hp X).le.trans ((max_le (le_abs_self _) (abs_nonneg _)).trans (hw X))) K hK hb
  obtain ⟨N,hN⟩ := weighted_h1_map L J hd (W := n) (hm.neg.max measurable_const).sqrt
    (fun X => (hn X).le.trans ((max_le (neg_le_abs _) (abs_nonneg _)).trans (hw X))) K hK hb
  refine ⟨(innerSL ℂ).bilinearComp P P - (innerSL ℂ).bilinearComp N N,?_⟩
  intro u z
  change ⟪P u,P z⟫_ℂ - ⟪N u,N z⟫_ℂ = _
  rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner (𝕜 := ℂ) _ _) (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [hP u,hP z,hN u,hN z] with X h1 h2 h3 h4
  rw [h1,h2,h3,h4, inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.conj_ofReal]
  rw [← mul_assoc,← mul_assoc,← sub_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub]
  congr 2
  rw [← sq,← sq,hp,hn]
  exact max_zero_sub_max_neg_zero_eq_self _


private theorem exists_periodicForm (m q : ℕ) (v : Lp ℝ 2 lebesgueTorus3)
    (w : AdmissiblePairInteraction) (lam : ℝ) :
    ∃ B : H1AsTorus m q →L⋆[ℂ] H1AsTorus m q →L[ℂ] ℂ, ∀ u z, B u z = periodicForm v w.pot lam u z := by
  classical
  obtain ⟨K,hK,hb⟩ := envelope_bound (m := m) (q := q) v w.pot (Lp.memLp v)
    (w.pot_memLp (r := 2) one_le_two (by norm_num))
  let A (X : Torus3N m) := ∑ i, |v (X i)|
  let B (X : Torus3N m) := ∑ i, ∑ j ∈ Finset.Ioi i, |w.pot (X i-X j)|
  have ha X : 0 ≤ A X := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb' X : 0 ≤ B X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he X : potentialEnvelope v w.pot X = A X + B X := by simp only [potentialEnvelope,configurationPotential,one_mul,A,B]
  let W (i j : Fin m) (X : Torus3N m) := if i < j then w.pot (X i-X j) else 0
  have hv (i : Fin m) (X : Torus3N m) : |v (X i)| ≤ potentialEnvelope v w.pot X := by
    rw [he]
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (v (X j))) (Finset.mem_univ i)).trans (le_add_of_nonneg_right (hb' X))
  have hw (i j : Fin m) (X : Torus3N m) : |W i j X| ≤ potentialEnvelope v w.pot X := by
    rw [he]; dsimp only [W]
    split_ifs with h
    · exact ((Finset.single_le_sum (fun k _ => abs_nonneg (w.pot (X i-X k))) (Finset.mem_Ioi.mpr h)).trans
        (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k (_ : k ∈ Finset.Ioi l) => abs_nonneg (w.pot (X l-X k))) (Finset.mem_univ i))).trans
        (le_add_of_nonneg_left (ha X))
    · simpa only [abs_zero] using add_nonneg (ha X) (hb' X)
  have hm (i j) : Measurable (W i j) := by
    by_cases h : i < j
    · simpa only [W,ite_eq_left h,Function.comp_def,Pi.sub_apply] using
        (w.measurable.comp ((measurable_pi_apply (X := fun _ : Fin m => Torus3) i).sub (measurable_pi_apply j)))
    · simp only [W,ite_eq_right h]; exact measurable_const
  choose V hV using fun i => exists_weighted_form (H1AsTorus.toL2 (N := m) (q := q)) H2AsTorus.toH1As (denseRange_H2As_to_H1As m q) ((Lp.stronglyMeasurable v).measurable.comp (measurable_pi_apply i)) (hv i) K hK hb
  choose P hP using fun i j => exists_weighted_form (H1AsTorus.toL2 (N := m) (q := q)) H2AsTorus.toH1As (denseRange_H2As_to_H1As m q) (hm i j) (hw i j) K hK hb
  let D (i : Fin m) (j : Fin 3) := H1AsTorus.d1 (q := q) i j
  refine ⟨(1/2 : ℂ) • (∑ i, ∑ j, (innerSL ℂ).bilinearComp (D i j) (D i j)) +
    (∑ i, V i) + (lam:ℂ) • ∑ i, ∑ j ∈ Finset.Ioi i, P i j,?_⟩
  intro u z
  simp only [add_apply,smul_apply,sum_apply,ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply,smul_eq_mul,hV,periodicForm,D]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
    simpa only [W,ite_eq_left (Finset.mem_Ioi.mp hj)] using hP i j u z

private theorem continuous_periodicForm_diag (m q : ℕ) (v : Lp ℝ 2 lebesgueTorus3)
    (w : AdmissiblePairInteraction) (lam : ℝ) :
    Continuous (fun u : H1AsTorus m q => periodicForm v w.pot lam u u) := by
  obtain ⟨B,hB⟩ := exists_periodicForm m q v w lam
  have hc : Continuous (fun u => B u u) := B.continuous.clm_apply continuous_id
  exact hc.congr fun u => hB u u

section Variational

set_option maxHeartbeats 8500000

local instance (m q : ℕ) : NormedAddCommGroup (H1Torus3NReal m q) := by unfold H1Torus3NReal; infer_instance
local instance (m q : ℕ) : Module ℝ (H1Torus3NReal m q) := by unfold H1Torus3NReal; infer_instance
local instance (m q : ℕ) : NormedSpace ℝ (H1Torus3NReal m q) := by unfold H1Torus3NReal; infer_instance
local instance (m q : ℕ) : CompleteSpace (H1Torus3NReal m q) := by unfold H1Torus3NReal; infer_instance
local instance (m q : ℕ) : NormedAddCommGroup (H1AsTorusReal m q) := by unfold H1AsTorusReal; infer_instance
local instance (m q : ℕ) : Module ℝ (H1AsTorusReal m q) := by unfold H1AsTorusReal; infer_instance
local instance (m q : ℕ) : NormedSpace ℝ (H1AsTorusReal m q) := by unfold H1AsTorusReal; infer_instance
local instance (m q : ℕ) : CompleteSpace (H1AsTorusReal m q) := by unfold H1AsTorusReal; infer_instance

local instance realH1DualTopology (m q : ℕ) : TopologicalSpace (H1AsTorusReal m q →L[ℝ] ℝ) :=
  ContinuousLinearMap.topologicalSpace

local instance realH1DualGroup (m q : ℕ) : NormedAddCommGroup (H1AsTorusReal m q →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private theorem h1_kinetic_identity {m q : ℕ} (u : H2AsTorus m q) :
    let U := H2AsTorus.toH1As (N := m) (q := q) u
    let y := H2AsTorus.toL2As (N := m) (q := q) u
    ‖U‖^2 = ‖y‖^2 + 2 * (⟪y,kineticH2 m q u⟫_ℂ).re := by
  intro U y
  have hg := h1_graph_inner U u
  change ⟪U,U⟫_ℂ = ⟪y,y+(2:ℂ) • kineticH2 m q u⟫_ℂ at hg
  rw [inner_add_right,inner_smul_right] at hg
  have h := congrArg Complex.re hg
  change (⟪U,U⟫_ℂ).re = (⟪y,y⟫_ℂ + 2 * ⟪y,kineticH2 m q u⟫_ℂ).re at h
  rw [Complex.add_re, show (⟪U,U⟫_ℂ).re = ‖U‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) U).symm,
    show (⟪y,y⟫_ℂ).re = ‖y‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm,
    show (2*⟪y,kineticH2 m q u⟫_ℂ).re = 2*(⟪y,kineticH2 m q u⟫_ℂ).re from Complex.re_ofReal_mul (2:ℝ) _] at h
  exact h

private theorem complex_form_symmetric (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (Q : H1AsTorus m q →L⋆[ℂ] H1AsTorus m q →L[ℂ] ℂ)
    (hQ : ∀ u z, Q u z = periodicForm (toL2Lp v.val hp2) w.pot lam u z) :
    ∀ u z, (Q u z).re = (Q z u).re := by
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let J := H1AsTorus.toL2As (N := m) (q := q)
  let L := H2AsTorus.toH1As (N := m) (q := q)
  let J₂ := H2AsTorus.toL2As (N := m) (q := q)
  have form (u : H1AsTorus m q) (z : H2AsTorus m q) :
      Q u (L z) = ⟪J u,hamiltonianH2 m q hp2 hp3 v w lam hlam z⟫_ℂ :=
    (hQ _ _).trans (periodicHamiltonian_form_eq m q hp2 hp3 v w lam hlam u z).symm
  have hqc : Continuous (fun t : H1AsTorus m q × H1AsTorus m q => Q t.1 t.2) :=
    (Q.continuous.comp continuous_fst).clm_apply continuous_snd
  intro u z
  refine isClosed_property2 (denseRange_H2As_to_H1As m q) (p := fun a b => (Q a b).re = (Q b a).re) ?_ ?_ u z
  · exact isClosed_eq (Complex.continuous_re.comp hqc)
      (Complex.continuous_re.comp (hqc.comp (continuous_snd.prodMk continuous_fst)))
  · intro a b
    rw [form (L a) b,form (L b) a]
    have h := (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q).isFormalAdjoint
      (⟨J₂ a,(periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam m q).symm ▸
        (show J₂ a ∈ J₂.toLinearMap.range from ⟨_,rfl⟩)⟩ : H.domain)
      ⟨J₂ b,(periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam m q).symm ▸
        (show J₂ b ∈ J₂.toLinearMap.range from ⟨_,rfl⟩)⟩
    let A := hamiltonianH2 m q hp2 hp3 v w lam hlam
    have hh := congrArg Complex.re h.symm
    change (⟪J₂ a,A b⟫_ℂ).re = (⟪A a,J₂ b⟫_ℂ).re at hh
    change (⟪J₂ a,A b⟫_ℂ).re = (⟪J₂ b,A a⟫_ℂ).re
    exact hh.trans (inner_re_symm (𝕜 := ℂ) (A a) (J₂ b))

private theorem complex_form_lower (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (Q : H1AsTorus m q →L⋆[ℂ] H1AsTorus m q →L[ℂ] ℂ)
    (hQ : ∀ u z, Q u z = periodicForm (toL2Lp v.val hp2) w.pot lam u z) :
    ∀ u, 1/4 * ‖u‖^2 ≤ (Q u u).re + (periodicHamiltonianBound hp2 hp3 v w lam m + 1) *
      ‖H1AsTorus.toL2As (N := m) (q := q) u‖^2 := by
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let J := H1AsTorus.toL2As (N := m) (q := q)
  let L := H2AsTorus.toH1As (N := m) (q := q)
  let J₂ := H2AsTorus.toL2As (N := m) (q := q)
  let G := periodicHamiltonianBound hp2 hp3 v w lam m
  let γ := G+1
  have form (u : H1AsTorus m q) (z : H2AsTorus m q) :
      Q u (L z) = ⟪J u,hamiltonianH2 m q hp2 hp3 v w lam hlam z⟫_ℂ :=
    (hQ _ _).trans (periodicHamiltonian_form_eq m q hp2 hp3 v w lam hlam u z).symm
  have hqc : Continuous (fun t : H1AsTorus m q × H1AsTorus m q => Q t.1 t.2) :=
    (Q.continuous.comp continuous_fst).clm_apply continuous_snd
  intro u
  apply isClosed_property (denseRange_H2As_to_H1As m q) (p := fun u => 1/4 * ‖u‖^2 ≤ (Q u u).re + γ * ‖J u‖^2) ?_ ?_ u
  · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      ((Complex.continuous_re.comp (hqc.comp (continuous_id.prodMk continuous_id))).add
        (continuous_const.mul (J.continuous.norm.pow 2)))
  · intro a
    have ha : J₂ a ∈ H.domain := by rw [periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam]; exact ⟨_,rfl⟩
    obtain ⟨ht,_,_,hl⟩ := periodicHamiltonian_graph_form_bounds m q hp2 hp3 v w lam hlam ⟨J₂ a,ha⟩
    change 1/2*(⟪J₂ a,kineticH2 m q a⟫_ℂ).re-G*‖J₂ a‖^2 ≤ (⟪J₂ a,hamiltonianH2 m q hp2 hp3 v w lam hlam a⟫_ℂ).re at hl
    have he := h1_kinetic_identity a
    change ‖L a‖^2 = ‖J₂ a‖^2 + 2*(⟪J₂ a,kineticH2 m q a⟫_ℂ).re at he
    rw [form (L a) a]
    change 1/4*‖L a‖^2 ≤ (⟪J₂ a,hamiltonianH2 m q hp2 hp3 v w lam hlam a⟫_ℂ).re + (G+1)*‖J₂ a‖^2
    linarith only [hl,he,sq_nonneg ‖J₂ a‖]


private def pullbackRealPart {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : V →L[ℝ] X) (B : X →L⋆[ℂ] X →L[ℂ] ℂ) : V →L[ℝ] V →L[ℝ] ℝ := by
  let F := LinearMap.mk₂ ℝ (fun u z : V => (B (C u) (C z)).re)
    (fun u w z => by simp) (fun c u z => by
      rw [C.map_smul,← IsScalarTower.algebraMap_smul ℂ c (C u),B.map_smulₛₗ]
      change ((starRingEnd ℂ (c : ℂ)) * (B (C u) (C z))).re = c * (B (C u) (C z)).re
      rw [Complex.conj_ofReal,Complex.re_ofReal_mul])
    (fun u z w => by simp) (fun c u z => by
      rw [C.map_smul,← IsScalarTower.algebraMap_smul ℂ c (C z),(B (C u)).map_smul]
      exact Complex.re_ofReal_mul _ _)
  apply F.mkContinuous₂ (‖B‖*‖C‖*‖C‖)
  intro u z
  change |(B (C u) (C z)).re| ≤ _
  calc _ ≤ ‖B (C u) (C z)‖ := Complex.abs_re_le_norm _
       _ ≤ ‖B (C u)‖*‖C z‖ := (B (C u)).le_opNorm _
       _ ≤ (‖B‖ * (‖C‖*‖u‖)) * (‖C‖*‖z‖) :=
         mul_le_mul ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (C.le_opNorm _) B.opNorm_nonneg))
           (C.le_opNorm _) (norm_nonneg _) (by positivity)
       _ = _ := by ring

private theorem shifted_real_pullback {U V X Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (C : U →L[ℝ] V) (J : V →L[ℂ] X) (R : U →L[ℝ] Y) (Q : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (γ : ℝ) (hc : ∀ u, ‖C u‖ = ‖u‖) (hj : ∀ u, ‖J (C u)‖ = ‖R u‖)
    (hs : ∀ u z, (Q u z).re = (Q z u).re)
    (hl : ∀ u, 1 / 4 * ‖u‖^2 ≤ (Q u u).re + γ * ‖J u‖^2) :
    ∃ B : U →L[ℝ] U →L[ℝ] ℝ, IsCoercive B ∧ (∀ u z, B u z = B z u) ∧
      ∀ u z, B u z = (Q (C u) (C z)).re + γ * ⟪R u,R z⟫_ℝ := by
  let B : U →L[ℝ] U →L[ℝ] ℝ := pullbackRealPart C Q + γ • (innerSL ℝ).bilinearComp (σ₁₃ := RingHom.id ℝ) R R
  have eval (u z) : B u z = (Q (C u) (C z)).re + γ * ⟪R u,R z⟫_ℝ := rfl
  refine ⟨B,⟨1/4,by norm_num,fun u => ?_⟩,fun u z => ?_,eval⟩
  · have h := hl (C u)
    rw [hc,hj] at h
    rw [eval,real_inner_self_eq_norm_sq]
    nlinarith only [h]
  · rw [eval,eval,hs (C u) (C z),real_inner_comm]

private theorem exists_real_shifted_form (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (γ : ℝ) (B : H1AsTorusReal m q →L[ℝ] H1AsTorusReal m q →L[ℝ] ℝ),
      IsCoercive B ∧ (∀ u z, B u z = B z u) ∧
      ∀ u z, B u z = (periodicForm (toL2Lp v.val hp2) w.pot lam (complexH1 m q u) (complexH1 m q z)).re +
        γ * ⟪H1AsTorusReal.toL2As (N := m) (q := q) u,H1AsTorusReal.toL2As (N := m) (q := q) z⟫_ℝ := by
  let C := complexH1 m q
  let R := H1AsTorusReal.toL2As (N := m) (q := q)
  let J := H1AsTorus.toL2As (N := m) (q := q)
  let G := periodicHamiltonianBound hp2 hp3 v w lam m
  obtain ⟨Q,hQ⟩ := exists_periodicForm m q (toL2Lp v.val hp2) w lam
  let S := ((antisymmetricL2TorusSubspace ℂ m q).comap (H1Torus3N.toL2 (N := m) (q := q))).toSubmodule
  let : NormedSpace ℝ (H1AsTorus m q) := (S.restrictScalars ℝ).normedSpace
  let : IsScalarTower ℝ ℂ (H1AsTorus m q) := Submodule.isScalarTower S
  let γ := G+1
  have hs := complex_form_symmetric m q hp2 hp3 v w lam hlam Q hQ
  have hl := complex_form_lower m q hp2 hp3 v w lam hlam Q hQ
  have hc (u : H1AsTorusReal m q) : ‖C u‖ = ‖u‖ := norm_complexH1 (m := m) (q := q) u
  have hj (u : H1AsTorusReal m q) : ‖J (C u)‖ = ‖R u‖ := norm_complexify_wave (m := m) (q := q) (R u).val
  obtain ⟨B,hcB,hsB,hB⟩ := shifted_real_pullback C J R Q γ hc hj hs hl
  refine ⟨γ,B,hcB,hsB,fun u z => ?_⟩
  exact (hB u z).trans (congrArg (fun a : ℂ => a.re + γ * ⟪R u,R z⟫_ℝ) (hQ _ _))

private theorem complex_span_of_real_basis {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    {ι κ : Type*} (K : V →L[ℝ] X) (b : HilbertBasis ι ℝ V) (e : HilbertBasis κ ℂ X)
    (h : ∀ a, ∃ u, K u = e a) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun i => K (b i))).topologicalClosure := by
  let S := (Submodule.span ℂ (Set.range fun i => K (b i))).topologicalClosure
  rw [← e.dense_span]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨u,hu⟩ := h a
  rw [← hu]
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (K.hasSum (b.hasSum_repr u))
  refine Filter.Eventually.of_forall fun t => S.sum_mem fun i _ => ?_
  change K (b.repr u i • b i) ∈ S
  rw [K.map_smul]
  exact (S.restrictScalars ℝ).smul_mem _ (Submodule.le_topologicalClosure _
    (Submodule.subset_span (show K (b i) ∈ Set.range (fun j => K (b j)) from ⟨i,rfl⟩)))

private theorem graph_of_supported_eigencoefficients {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] {T : X →ₗ.[ℂ] X} (hT : T.IsClosed)
    {ι : Type*} (b : HilbertBasis ι ℂ X) (e : ι → ℝ)
    (he : ∀ i, ∃ h : b i ∈ T.domain, T ⟨b i,h⟩ = (e i : ℂ) • b i)
    (x : X) (E : ℝ) (hcoef : ∀ i, b.repr x i ≠ 0 → e i = E) :
    (x,(E:ℂ) • x) ∈ T.graph := by
  have hs := b.hasSum_repr x
  apply hT.mem_of_tendsto (hs.prodMk (hs.const_smul (E:ℂ)))
  refine Filter.Eventually.of_forall fun t => T.graph.sum_mem fun i _ => ?_
  let c := b.repr x i
  change (c • b i,(E:ℂ) • c • b i) ∈ T.graph
  by_cases hz : c = 0
  · rw [hz,zero_smul,smul_zero]
    exact T.graph.zero_mem
  · obtain ⟨h,hh⟩ := he i
    have hm := T.graph.smul_mem c (T.mem_graph ⟨_,h⟩)
    change (c • b i,c • T ⟨_,h⟩) ∈ T.graph at hm
    rw [hh,hcoef i hz] at hm
    simpa only [smul_comm (E:ℂ) c] using hm

private theorem shifted_variational_basis {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (J : V →L[ℝ] X) (hc : IsCompactOperator J) (hd : DenseRange J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hco : IsCoercive B) (hs : ∀ u v, B u v = B v u) (γ : ℝ) :
    ∃ (I : Set X) (b : HilbertBasis I ℝ X) (e : I → ℝ) (u : I → V),
      (∀ i, J (u i) = b i) ∧ (∀ i z, B (u i) z = (e i+γ)*⟪J (u i),J z⟫_ℝ) ∧
      BddBelow (Set.range e) ∧ (∀ t, {i | e i ≤ t}.Finite) := by
  obtain ⟨I,b,κ,u,hb,hκ,_,hu,he,_⟩ := hco.exists_hilbertBasis_forall_apply_eq_smul_inner hc hd hs
  have hj (i : I) : J (u i) = b i := (hu i).trans (congrFun hb i).symm
  refine ⟨I,b,fun i => κ i-γ,u,hj,fun i z => ?_,⟨-γ,Set.forall_mem_range.mpr fun i => ?_⟩,fun t => ?_⟩
  · simpa only [sub_add_cancel] using he i z
  · linarith only [hκ i]
  · refine (hco.finite_setOf_le_of_orthonormal hc b.orthonormal hκ hj he (t+γ)).subset ?_
    exact fun i hi => sub_le_iff_le_add.mp hi

private theorem weak_real_eigenvector_graph (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (s : PeriodicSpectralDecomp m q (periodicHamiltonian m q hp2 hp3 v w lam hlam))
    (u : H1AsTorusReal m q) (E : ℝ) (he : ∀ z : H1AsTorusReal m q,
      (periodicForm (toL2Lp v.val hp2) w.pot lam (complexH1 m q u) (complexH1 m q z)).re =
        E * ⟪H1AsTorusReal.toL2As (N := m) (q := q) u,H1AsTorusReal.toL2As (N := m) (q := q) z⟫_ℝ) :
    let x := complexL2LI m q (H1AsTorusReal.toL2As (N := m) (q := q) u)
    (x,(E:ℂ) • x) ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).graph := by
  intro x
  let K := complexL2LI m q
  let R := H1AsTorusReal.toL2As (N := m) (q := q)
  let J := H1AsTorus.toL2As (N := m) (q := q)
  let J₂ := H2AsTorus.toL2As (N := m) (q := q)
  apply graph_of_supported_eigencoefficients (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q).isClosed
    s.basis s.eigval s.hasEigenvector x E
  intro a hn
  obtain ⟨d,hd⟩ := real_eigvec_lifts s a
  have hb : K (R d) = s.basis a := (congrArg J hd).trans (s.basis_eq a).symm
  let c := ⟪R u,R d⟫_ℝ
  have hc : c ≠ 0 := by
    intro hz
    apply hn
    rw [HilbertBasis.repr_apply_apply,← hb]
    change ⟪K (R d),K (R u)⟫_ℂ = 0
    rw [complex_inner_real,real_inner_comm]
    exact congrArg Complex.ofReal hz
  have ht := he d
  rw [hd,← periodicHamiltonian_form_eq m q hp2 hp3 v w lam hlam] at ht
  obtain ⟨ha,ha'⟩ := s.eigen_eq a
  rw [ha',inner_smul_right,Complex.re_ofReal_mul] at ht
  have hvec : J₂ (s.eigvec a) = K (R d) := (s.basis_eq a).symm.trans hb.symm
  have heq : ⟪J (complexH1 m q u),J₂ (s.eigvec a)⟫_ℂ = (c:ℂ) :=
    (congrArg (fun y : L2AsTorus m q => ⟪x,y⟫_ℂ) hvec).trans (complex_inner_real (R u) (R d))
  change s.eigval a * (⟪J (complexH1 m q u),J₂ (s.eigvec a)⟫_ℂ).re = E*c at ht
  rw [heq,Complex.ofReal_re] at ht
  exact mul_right_cancel₀ hc ht


theorem nonempty_variational_decomposition (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Nonempty (PeriodicSpectralDecomp m q (periodicHamiltonian m q hp2 hp3 v w lam hlam)) := by
  classical
  let : IsScalarTower ℝ ℂ (L2AsTorus m q) := Submodule.isScalarTower (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let J := H1AsTorusReal.toL2As (N := m) (q := q)
  let K := complexL2LI m q
  let s : PeriodicSpectralDecomp m q H := (nonempty_periodicSpectralDecomp m q hp2 hp3 v w lam hlam).some
  obtain ⟨γ,B,hco,hsymm,hB⟩ := exists_real_shifted_form m q hp2 hp3 v w lam hlam
  obtain ⟨I,b,E,u,hJu,he,hbelow,hfin⟩ := shifted_variational_basis J (isCompactOperator_H1As_to_L2As_real m q)
    (dense_real_inclusion s) B hco hsymm γ
  have : Countable I := Set.countable_univ_iff.mp <|
    (Set.countable_iUnion fun n : ℕ => (hfin n).countable).mono fun i _ =>
      Set.mem_iUnion.mpr ⟨⌈E i⌉₊,Nat.le_ceil (E i)⟩
  let f (i : I) := K (b i)
  have hf : Orthonormal ℂ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change ⟪K (b i),K (b j)⟫_ℂ = _
    rw [complex_inner_real,orthonormal_iff_ite.mp b.orthonormal]
    split_ifs <;> norm_num
  choose d hd using real_eigvec_lifts s
  have hdb (a : s.index) : K (J (d a)) = s.basis a :=
    (congrArg (H1AsTorus.toL2As (N := m) (q := q)) (hd a)).trans (s.basis_eq a).symm
  let S := (Submodule.span ℂ (Set.range f)).topologicalClosure
  have hspan : ⊤ ≤ S := complex_span_of_real_basis K.toContinuousLinearMap b s.basis
    (fun a => ⟨J (d a),hdb a⟩)
  have eig (i : I) : (f i,(E i : ℂ) • f i) ∈ H.graph := by
    change (K (b i),(E i : ℂ) • K (b i)) ∈ H.graph
    rw [← hJu i]
    apply weak_real_eigenvector_graph m q hp2 hp3 v w lam hlam s (u i) (E i)
    intro z
    have ht := he i z
    rw [hB] at ht
    linarith only [ht]
  have hdom i := LinearPMap.mem_domain_of_mem_graph (eig i)
  have hu₂ (i : I) : f i ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range := by
    rw [← periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam]; exact hdom i
  let y (i : I) := (hu₂ i).choose
  have hy i : H2AsTorus.toL2As (N := m) (q := q) (y i) = f i := (hu₂ i).choose_spec
  refine ⟨{ index := I, eigval := E, eigvec := y, basis := HilbertBasis.mk hf hspan,
            finite_below := hfin, bddBelow := hbelow,
            eigvec_real := ?_, basis_eq := ?_, eigen_eq := ?_ }⟩
  · intro i
    apply fixed_real (x := H2AsTorus.toL2As (N := m) (q := q) (y i))
    rw [hy]
    exact complexified_fixed (b i)
  · intro i
    simpa only [HilbertBasis.coe_mk] using (hy i).symm
  · intro i
    rw [hy]
    exact ⟨hdom i,((LinearPMap.image_iff (hdom i)).mpr (eig i)).symm⟩

end Variational

/-- A complete real-valued eigenbasis of the physical periodic Hamiltonian. -/
def periodicSpectralDecomp (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    PeriodicSpectralDecomp m q (periodicHamiltonian m q hp2 hp3 v w lam hlam) :=
  (nonempty_variational_decomposition m q hp2 hp3 v w lam hlam).some


theorem weyl_counting_8A5 (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (t : ℝ),
        let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
        {a : s.index | s.eigval a ≤ t}.Finite ∧
          (Nat.card {a : s.index // s.eigval a ≤ t} : ℝ) ≤ C * (1+‖v‖+max t 0)^d := by
  obtain ⟨C,hC,h⟩ := count_eigenvalues_le_polynomial m q hp2 hp3 w lam hlam
  exact ⟨C,12*m,hC,fun v t => ⟨(periodicSpectralDecomp m q hp2 hp3 v w lam hlam).finite_below t,h v _ t⟩⟩

theorem eigvec_H2_bound_8A5 (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
        let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
        ∀ a : s.index, ‖s.eigvec a‖ ≤ C * (1+‖v‖+|s.eigval a|)^d := by
  obtain ⟨C,hC,h⟩ := normalized_eigenvector_h2_bound m q hp2 hp3 w lam hlam
  refine ⟨C,8,hC,?_⟩
  intro v s a
  obtain ⟨hu,he⟩ := s.eigen_eq a
  exact h v _ _ hu (s.orthonormal.norm_eq_one a) he

theorem periodicSpectralDecomp_nonempty (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    Nonempty (periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam).index :=
  (periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam).index_nonempty hq

theorem summable_exp_neg_mul_eigval (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) {β : ℝ} (hβ : 0 < β) :
    Summable (fun a => Real.exp (-β * (periodicSpectralDecomp m q hp2 hp3 v w lam hlam).eigval a)) :=
  (periodicSpectralDecomp m q hp2 hp3 v w lam hlam).summable_exp_neg_mul_eigval hβ

section Canonical

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
  (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
  (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))

def canonicalGibbsState : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v :=
  CanonicalGibbsState.ofDecomposition (periodicSpectralDecomp (n+1) q hp2 hp3 v w lam hlam)
    (periodicSpectralDecomp_nonempty n q hq hp2 hp3 v w lam hlam)
    (summable_exp_neg_mul_eigval (n+1) q hp2 hp3 v w lam hlam hβ)

def canonicalGibbsPartition : ℝ := (canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v).partition

theorem canonicalGibbsPartition_pos : 0 < canonicalGibbsPartition n q hq hp2 hp3 w lam hlam β hβ v :=
  (canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v).partition_pos

def canonicalGibbsDensity : Torus3 → ℝ := (canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v).density

theorem canonicalGibbsDensity_integral :
    ∫ x, canonicalGibbsDensity n q hq hp2 hp3 w lam hlam β hβ v x ∂lebesgueTorus3 = (n+1 : ℝ) :=
  (canonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v).density_integral

end Canonical

theorem periodicGroundEnergy_eq_iInf_eigval (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    periodicGroundEnergy m q (toL2Lp v.val hp2) w.pot lam =
      ⨅ a, (periodicSpectralDecomp m q hp2 hp3 v w lam hlam).eigval a := by
  classical
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
  let E := ⨅ a, s.eigval a
  let J := H1AsTorus.toL2As (N := m) (q := q)
  let J₂ := H2AsTorus.toL2As (N := m) (q := q)
  let L := H2AsTorus.toH1As (N := m) (q := q)
  let Q (u : H1AsTorus m q) := (periodicForm (toL2Lp v.val hp2) w.pot lam u u).re
  let S := {t | ∃ u, ‖J u‖ = 1 ∧ t = Q u}
  change sInf S = E
  cases isEmpty_or_nonempty s.index with
  | inl h =>
    have : IsEmpty s.index := h
    have hzero (x : L2AsTorus m q) : x = 0 := by
      apply s.basis.repr.injective
      ext a
      exact isEmptyElim a
    have hS : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨u,hu,_⟩
      exact zero_ne_one ((show ‖J u‖ = 0 from (congrArg norm (hzero (J u))).trans (norm_zero)).symm.trans hu)
    rw [hS]
    exact (show sInf (∅ : Set ℝ) = E from congrArg sInf (Set.range_eq_empty s.eigval).symm)
  | inr h =>
    have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
    have hform (u : H2AsTorus m q) (hu : J₂ u ∈ H.domain) :
        Q (L u) = (⟪J₂ u,H ⟨_,hu⟩⟫_ℂ).re := congrArg Complex.re
      (periodicHamiltonian_form_eq m q hp2 hp3 v w lam hlam (L u) u).symm
    have hQ : ∀ u : H1AsTorus m q, E * ‖J u‖^2 ≤ Q u := by
      apply isClosed_property (p := fun u => E * ‖J u‖^2 ≤ Q u) (denseRange_H2As_to_H1As m q)
      · exact isClosed_le (continuous_const.mul (J.continuous.norm.pow 2))
          (Complex.continuous_re.comp (continuous_periodicForm_diag m q _ w lam))
      · intro u
        have hu : J₂ u ∈ H.domain := by rw [periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam]; exact ⟨u,rfl⟩
        rw [hform u hu]
        have hl := hH.isFormalAdjoint.mul_norm_sq_le_re_inner_of_hilbertBasis s.basis s.hasEigenvector
          (c := E) ⟨_,hu⟩ (fun i hi => ((ciInf_le s.bddBelow i).not_gt hi).elim)
        exact hl.trans_eq (inner_re_symm ..)
    obtain ⟨a,ha⟩ := s.exists_eigval_eq_iInf h
    have hmin : E ∈ S := by
      let u := s.eigvec a
      have hn : ‖J₂ u‖ = 1 := s.orthonormal.norm_eq_one a
      refine ⟨L u,hn,?_⟩
      obtain ⟨hu,he⟩ := s.eigen_eq a
      rw [hform u hu,he,inner_smul_right,inner_self_eq_norm_sq_to_K]
      change E = ((s.eigval a : ℂ)*(↑‖J₂ u‖:ℂ)^2).re
      simp only [hn,Complex.ofReal_one,one_pow,mul_one,Complex.ofReal_re]
      exact ha.symm
    have hlow : E ∈ lowerBounds S := by
      rintro _ ⟨u,hu,rfl⟩
      simpa only [hu,one_pow,mul_one] using hQ u
    exact le_antisymm (csInf_le ⟨E,hlow⟩ hmin) (le_csInf ⟨_,hmin⟩ hlow)


theorem periodicGroundEnergy_attained (m q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
    let E := periodicGroundEnergy m q (toL2Lp v.val hp2) w.pot lam
    ∃ u : H2AsTorus m q, ∃ h : H2AsTorus.toL2As (N := m) (q := q) u ∈ H.domain,
      IsGroundEigenstateAt H E ⟨_,h⟩ := by
  intro H E
  let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
  have hE : E = ⨅ a, s.eigval a := periodicGroundEnergy_eq_iInf_eigval m q hp2 hp3 v w lam hlam
  obtain ⟨i,hi⟩ := s.exists_eigval_eq_iInf (s.index_nonempty hq)
  obtain ⟨hu,he⟩ := s.eigen_eq i
  refine ⟨s.eigvec i,hu,s.orthonormal.norm_eq_one i,?_,?_⟩
  · intro u
    have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
    exact (hH.isFormalAdjoint.mul_norm_sq_le_re_inner_of_hilbertBasis s.basis s.hasEigenvector u
      (fun a ha => ((hE.trans_le (ciInf_le s.bddBelow a)).not_gt ha).elim)).trans_eq (inner_re_symm ..)
  · rw [← hi.trans hE.symm]
    exact he

private theorem resolvent_norm_below_ground {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {A : X →ₗ.[ℂ] X} (hA : IsSelfAdjoint A) {E c : ℝ}
    (u : A.domain) (hu : IsGroundEigenstateAt A E u) (hc : c < E) :
    (c : ℂ) ∈ A.resolventSet ∧ ‖A.resolvent (c:ℂ)‖ = (E-c)⁻¹ := by
  have hd := sub_pos.mpr hc
  have hnorm (v : A.domain) : (E-c)*‖v.val‖ ≤ ‖(c:ℂ) • v.val - A v‖ := by
    exact lower_shift_norm v.val (A v) c E (hu.2.1 v)
  have hz := hA.mem_resolventSet_of_norm_le hd hnorm
  refine ⟨hz,le_antisymm (hA.norm_resolvent_le_of_norm_le hd hnorm) ?_⟩
  have he := LinearPMap.resolvent_apply_of_apply_eq_smul hz u hu.2.2
  have h := (A.resolvent (c:ℂ)).le_opNorm u.val
  rw [he,norm_smul,hu.1,mul_one,mul_one,norm_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hc),neg_sub] at h
  exact h

open Filter Topology in
theorem groundEnergy_tendsto_of_weak_Lp0 (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (v₀ : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hw : ∀ φ : StrongDual ℝ (Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      Tendsto (fun k => φ (v k)) atTop (𝓝 (φ v₀))) :
    Tendsto (fun k => periodicGroundEnergy (n+1) q (toL2Lp (v k).val hp2) w.pot lam) atTop
      (𝓝 (periodicGroundEnergy (n+1) q (toL2Lp v₀.val hp2) w.pot lam)) := by
  classical
  let m := n+1
  let P := Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)
  let H (V : P) := periodicHamiltonian m q hp2 hp3 V w lam hlam
  let E (V : P) := periodicGroundEnergy m q (toL2Lp V.val hp2) w.pot lam
  by_cases hq : 0 < q
  · have ht := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto (𝕜 := ℝ)).mpr hw
    obtain ⟨M,hM,hm⟩ := ht.isBounded_range_of_toWeakSpace.exists_pos_norm_le
    let R := max M ‖v₀‖
    have hR : 0 ≤ R := le_trans hM.le (le_max_left ..)
    let k := ‖externalL2Inclusion hp2‖ + ‖complexPairL2 w‖
    let K := max (configurationGraphConstant m lam k (1/2)) ((4*configurationGraphConstant m lam k (1/4)+1)/2)
    let c := -(|K| * (1+R)^8)-1
    have hb (V : P) (hV : ‖V‖ ≤ R) :
        (c:ℂ) ∈ (H V).resolventSet ∧ ‖(H V).resolvent (c:ℂ)‖ = (E V-c)⁻¹ ∧ c < E V := by
      obtain ⟨u,hu,he⟩ := periodicGroundEnergy_attained m q hq hp2 hp3 V w lam hlam
      let x := H2AsTorus.toL2As (N := m) (q := q) u
      obtain ⟨hT,_,_,hl⟩ := periodicHamiltonian_graph_form_bounds m q hp2 hp3 V w lam hlam ⟨x,hu⟩
      change 1/2*(⟪x,freeKineticOp m q ⟨x,hT⟩⟫_ℂ).re - periodicHamiltonianBound hp2 hp3 V w lam m * ‖x‖^2 ≤
        (⟪x,(H V) ⟨x,hu⟩⟫_ℂ).re at hl
      have hn : ‖x‖ = 1 := he.1
      rw [he.2.2, inner_smul_right,inner_self_eq_norm_sq_to_K,hn] at hl
      simp only [one_pow,mul_one,RCLike.ofReal_one,Complex.ofReal_re] at hl
      have hG := (periodicHamiltonianBound_le_polynomial m hp2 hp3 w lam hlam V).trans
        (mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (by positivity) (show 1+‖V‖ ≤ 1+R by linarith only [hV]) 8)
          (by positivity) (abs_nonneg K))
      have hlt : c < E V := by dsimp only [c]; linarith [freeKineticOp_nonneg m q ⟨x,hT⟩]
      have h := resolvent_norm_below_ground (periodicHamiltonian_isSelfAdjoint hp2 hp3 V w lam hlam m q) ⟨x,hu⟩ he hlt
      exact ⟨h.1,h.2,hlt⟩
    have h₀ := hb v₀ (le_max_right ..)
    have hₖ k := hb (v k) ((hm _ (Set.mem_range_self k)).trans (le_max_left ..))
    let : NormedAddCommGroup (L2AsTorus m q →L[ℂ] L2AsTorus m q) := ContinuousLinearMap.toNormedAddCommGroup
    have hlim := (norm_resolvent_tendsto_of_weak_Lp0 m q hp2 hp3 w lam hlam v v₀ hw _ h₀.1).2.1.norm
    have hne : ‖(H v₀).resolvent (c:ℂ)‖ ≠ 0 := h₀.2.1.trans_ne (inv_ne_zero (sub_pos.mpr h₀.2.2).ne')
    have hh := (hlim.inv₀ hne).add_const c
    change Tendsto (fun k => ‖(H (v k)).resolvent (c:ℂ)‖⁻¹+c) atTop (𝓝 (‖(H v₀).resolvent (c:ℂ)‖⁻¹+c)) at hh
    change Tendsto (fun k => E (v k)) atTop (𝓝 (E v₀))
    simpa only [h₀.2.1,fun k => (hₖ k).2.1, inv_inv,sub_add_cancel] using hh
  · obtain rfl : q=0 := Nat.eq_zero_of_not_pos hq
    have he (V : P) : E V = 0 := by
      unfold E periodicGroundEnergy
      rw [show {t | ∃ u : H1AsTorus m 0, ‖H1AsTorus.toL2As (N := m) (q := 0) u‖ = 1 ∧
        t = (periodicForm (toL2Lp V.val hp2) w.pot lam u u).re} = ∅ by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro t ⟨u,h,_⟩
          have hzero : H1AsTorus.toL2As (N := m) (q := 0) u = 0 := by
            apply Subtype.ext
            apply Lp.ext
            filter_upwards with X
            ext σ
            exact Fin.elim0 (σ (0 : Fin (n+1)))
          exact zero_ne_one ((show ‖H1AsTorus.toL2As (N := m) (q := 0) u‖ = 0 from (congrArg norm hzero).trans (norm_zero)).symm.trans h)]
      exact Real.sInf_empty
    change Tendsto (fun k => E (v k)) atTop (𝓝 (E v₀))
    simp only [he]
    exact tendsto_const_nhds

end FormalChemPDE.Periodic
