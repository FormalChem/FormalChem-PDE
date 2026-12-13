/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.FiberOperatorSquare8A9
public import FormalChemPDE.Periodic.Vendor.VectorTorusTransference
public import FormalChemPDE.Coulomb.Hardy3D
import all FormalChemPDE.Coulomb.Hardy3D
public import TauCeti.MeasureTheory.Function.Lp.Exponent
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import TauCeti.Analysis.Fourier.HessianMultiplier
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import TauCeti.Analysis.Fourier.Torus.Smooth

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

open MeasureTheory
open scoped NNReal ENNReal ContDiff ComplexConjugate Topology

abbrev lebesgueTorus3CZ : Measure Torus3 :=
  ENNReal.ofReal ((2 * Real.pi) ^ 3) • haarTorus3

instance : IsFiniteMeasure lebesgueTorus3CZ :=
  ⟨by simp [lebesgueTorus3CZ]⟩

theorem two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by positivity

def unitToTorus3 : UnitAddTorus (Fin 3) ≃ₜ+ Torus3 where
  toAddEquiv := AddEquiv.piCongrRight fun _ =>
    AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero two_pi_ne_zero
  continuous_toFun := continuous_pi fun j =>
    (AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero two_pi_ne_zero).continuous.comp
      (continuous_apply j)
  continuous_invFun := continuous_pi fun j =>
    (AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero two_pi_ne_zero).symm.continuous.comp
      (continuous_apply j)

theorem measurePreserving_unitToTorus3 : MeasurePreserving unitToTorus3 volume haarTorus3 := by
  refine ⟨unitToTorus3.continuous.measurable, ?_⟩
  have : haarTorus3.IsAddHaarMeasure := by unfold haarTorus3; infer_instance
  have : IsProbabilityMeasure (volume.map unitToTorus3) :=
    (Measure.isProbabilityMeasure_map_iff unitToTorus3.continuous.measurable.aemeasurable).2
      inferInstance
  have : (volume : Measure (UnitAddTorus (Fin 3))).IsAddHaarMeasure := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have := unitToTorus3.isAddHaarMeasure_map volume
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem char3_comp_unitToTorus3 (k : Fin 3 → ℤ) (y : UnitAddTorus (Fin 3)) :
    char3 k (unitToTorus3 y) = UnitAddTorus.mFourier k y := by
  simp only [char3, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro j _
  change fourier (k j) (AddCircle.equivAddCircle 1 (2 * Real.pi) _ _ (y j)) = fourier (k j) (y j)
  obtain ⟨t, ht⟩ := Quotient.exists_rep (y j)
  rw [← ht]
  change fourier (k j) (AddCircle.equivAddCircle 1 (2 * Real.pi) _ _ (t : AddCircle (1 : ℝ))) =
    fourier (k j) (t : AddCircle (1 : ℝ))
  rw [AddCircle.equivAddCircle_apply_mk, fourier_coe_apply, fourier_coe_apply]
  push_cast
  congr 1
  field_simp [Real.pi_ne_zero]

def fourierCoeff3L1 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (f : Lp H 1 haarTorus3) (k : Fin 3 → ℤ) : H :=
  ∫ x, conj (char3 k x) • f x ∂haarTorus3

theorem fourierCoeff3L1_eq_fourierCoeff3 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : Lp H 2 haarTorus3) (k : Fin 3 → ℤ) :
    fourierCoeff3L1 (Lp.ofExponentLEL ℂ H one_le_two f) k = fourierCoeff3 f k := by
  simp only [fourierCoeff3L1, fourierCoeff3, Lp.coeFn_ofExponentLEL]

theorem fourierCoeff3L1_eq_mFourierCoeff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (f : Lp H 1 haarTorus3) (k : Fin 3 → ℤ) :
    fourierCoeff3L1 f k = UnitAddTorus.mFourierCoeff (f ∘ unitToTorus3) k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, fourierCoeff3L1,
    ← measurePreserving_unitToTorus3.integral_comp
        unitToTorus3.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simp only [char3_comp_unitToTorus3, UnitAddTorus.mFourier_neg, Function.comp_apply]

def integralTorus3CLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    Lp ℝ p lebesgueTorus3CZ →L[ℝ] ℝ :=
  let _ := hptop
  L1.integralCLM.comp (Lp.ofExponentLEL ℝ ℝ Fact.out)

theorem integralTorus3CLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ p lebesgueTorus3CZ) :
    integralTorus3CLM p hptop u = ∫ x, u x ∂lebesgueTorus3CZ := by
  simp only [integralTorus3CLM, ContinuousLinearMap.comp_apply, ← L1.integral_eq,
    L1.integral_eq_integral, Lp.coeFn_ofExponentLEL]

def Lp0Submodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    Submodule ℝ (Lp ℝ p lebesgueTorus3CZ) :=
  (integralTorus3CLM p hptop).ker

abbrev Lp0Torus3 (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) : Type :=
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  Lp0Submodule p hptop

variable {p : ℝ≥0∞}

instance instNormedAddCommGroupLp0Torus3 {hp1 : 1 ≤ p} {hptop : p ≠ ⊤} :
    NormedAddCommGroup (Lp0Torus3 p hp1 hptop) := by
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  exact inferInstanceAs (NormedAddCommGroup (Lp0Submodule p hptop))

instance instNormedSpaceLp0Torus3 {hp1 : 1 ≤ p} {hptop : p ≠ ⊤} :
    NormedSpace ℝ (Lp0Torus3 p hp1 hptop) := by
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  exact inferInstanceAs (NormedSpace ℝ (Lp0Submodule p hptop))

instance instCompleteSpaceLp0Torus3 {hp1 : 1 ≤ p} {hptop : p ≠ ⊤} :
    CompleteSpace (Lp0Torus3 p hp1 hptop) := by
  let : Fact (1 ≤ p) := ⟨hp1⟩
  exact (integralTorus3CLM p hptop).isClosed_ker.completeSpace_coe

def periodicPartialReal (j : Fin 3) (φ : Torus3 → ℝ) (x : Torus3) : ℝ :=
  fderiv ℝ (φ ∘ torusLift) (fun i => (x i).out) (Pi.single j 1)

def HasWeakPeriodicDerivLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (u g : Lp E p lebesgueTorus3CZ) (j : Fin 3) : Prop :=
  let _ := hp1
  ∀ φ : Torus3 → ℝ, ContDiff ℝ ∞ (φ ∘ torusLift) →
    ∫ x, periodicPartialReal j φ x • u x ∂lebesgueTorus3CZ =
      - ∫ x, φ x • g x ∂lebesgueTorus3CZ

abbrev W2pAmbient (p : ℝ≥0∞) : Type :=
  WithLp 2 (Lp ℝ p lebesgueTorus3CZ ×
    WithLp 2 (Fin 3 → Lp ℝ p lebesgueTorus3CZ) ×
    WithLp 2 (Fin 3 → Fin 3 → Lp ℝ p lebesgueTorus3CZ))

theorem periodicPartialReal_torusLift (j : Fin 3) (φ : Torus3 → ℝ) (t : Fin 3 → ℝ) :
    periodicPartialReal j φ (torusLift t) = fderiv ℝ (φ ∘ torusLift) t (Pi.single j 1) := by
  let a : Fin 3 → ℝ := (fun i => ((torusLift t) i).out) - t
  have ha : torusLift a = 0 := by
    funext i
    change (QuotientAddGroup.mk (((torusLift t) i).out) - (torusLift t) i) = 0
    exact sub_eq_zero.mpr (Quotient.out_eq _)
  have hf : (fun s => (φ ∘ torusLift) (s + a)) = φ ∘ torusLift := by
    funext s
    change φ (torusLift s + torusLift a) = _
    rw [ha, add_zero]
    rfl
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := φ ∘ torusLift) (x := t) a
  rw [hf, show t + a = fun i => ((torusLift t) i).out by dsimp [a]; abel] at h
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) h.symm

theorem continuous_of_contDiff_torusLift {φ : Torus3 → ℝ} (h : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    Continuous φ :=
  (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk) :
    IsOpenQuotientMap torusLift).continuous_comp_iff.mp h.continuous

theorem continuous_periodicPartialReal {φ : Torus3 → ℝ} (h : ContDiff ℝ ∞ (φ ∘ torusLift))
    (j : Fin 3) : Continuous (periodicPartialReal j φ) := by
  apply (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk) :
    IsOpenQuotientMap torusLift).continuous_comp_iff.mp
  change Continuous fun t => periodicPartialReal j φ (torusLift t)
  simp_rw [periodicPartialReal_torusLift]
  exact (h.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

section WeakGraph

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def periodicTestCLM (φ : C(Torus3, ℝ)) : Lp ℝ p lebesgueTorus3CZ →L[ℝ] ℝ :=
  (((ContinuousLinearMap.mul ℝ ℝ).lpPairing lebesgueTorus3CZ ⊤ 1)
      (ContinuousMap.toLp ⊤ lebesgueTorus3CZ ℝ φ)).comp (Lp.ofExponentLEL ℝ ℝ Fact.out)

theorem periodicTestCLM_apply (φ : C(Torus3, ℝ)) (u : Lp ℝ p lebesgueTorus3CZ) :
    periodicTestCLM p φ u = ∫ x, φ x * u x ∂lebesgueTorus3CZ := by
  simp only [periodicTestCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.mul_apply', Lp.coeFn_ofExponentLEL]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (μ := lebesgueTorus3CZ) (𝕜 := ℝ) φ]
    with x hx using congrArg (· * u x) hx

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def periodicWeakGraph (U D : X →L[ℝ] Lp ℝ p lebesgueTorus3CZ) (j : Fin 3) :
    ClosedSubmodule ℝ X :=
  ⨅ (φ : Torus3 → ℝ) (h : ContDiff ℝ ∞ (φ ∘ torusLift)),
    let L := (periodicTestCLM p ⟨_, continuous_periodicPartialReal h j⟩).comp U +
             (periodicTestCLM p ⟨_, continuous_of_contDiff_torusLift h⟩).comp D
    (⟨L.ker, L.isClosed_ker⟩ : ClosedSubmodule ℝ X)

theorem mem_periodicWeakGraph (U D : X →L[ℝ] Lp ℝ p lebesgueTorus3CZ) (j : Fin 3) (u : X) :
    u ∈ periodicWeakGraph p U D j ↔ HasWeakPeriodicDerivLp Fact.out (U u) (D u) j := by
  simp only [periodicWeakGraph, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_mk, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.comp_apply,
    periodicTestCLM_apply, ContinuousMap.coe_mk, add_eq_zero_iff_eq_neg, HasWeakPeriodicDerivLp,
    smul_eq_mul]

namespace W2pAmbient

def valueL : W2pAmbient p →L[ℝ] Lp ℝ p lebesgueTorus3CZ := WithLp.fstL 2 ℝ _ _

def firstL (i : Fin 3) : W2pAmbient p →L[ℝ] Lp ℝ p lebesgueTorus3CZ :=
  PiLp.proj 2 (fun _ : Fin 3 => Lp ℝ p lebesgueTorus3CZ) i ∘L
    ContinuousLinearMap.fst ℝ _ _ ∘L WithLp.sndL 2 ℝ _ _

def secondL (i j : Fin 3) : W2pAmbient p →L[ℝ] Lp ℝ p lebesgueTorus3CZ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Lp ℝ p lebesgueTorus3CZ) j ∘L
    PiLp.proj 2 (fun _ : Fin 3 => Fin 3 → Lp ℝ p lebesgueTorus3CZ) i ∘L
    ContinuousLinearMap.snd ℝ _ _ ∘L WithLp.sndL 2 ℝ _ _

end W2pAmbient

def periodicW2pClosed : ClosedSubmodule ℝ (W2pAmbient p) :=
  (⨅ i, periodicWeakGraph p (W2pAmbient.valueL p) (W2pAmbient.firstL p i) i) ⊓
    (⨅ (i : Fin 3) (j : Fin 3), periodicWeakGraph p (W2pAmbient.firstL p i) (W2pAmbient.secondL p i j) j)

end WeakGraph

def PeriodicW2pSubmodule (p : ℝ≥0∞) (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    Submodule ℝ (W2pAmbient p) :=
  let _ := hptop
  letI : Fact (1 ≤ p) := ⟨hp1.le⟩
  (periodicW2pClosed p).toSubmodule

abbrev PeriodicW2p (p : ℝ≥0∞) (hp1 : 1 < p) (hptop : p ≠ ⊤) : Type :=
  PeriodicW2pSubmodule p hp1 hptop

variable {hp1 : 1 < p} {hptop : p ≠ ⊤}

instance instNormedAddCommGroupPeriodicW2p : NormedAddCommGroup (PeriodicW2p p hp1 hptop) := by
  letI : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact inferInstanceAs (NormedAddCommGroup (PeriodicW2pSubmodule p hp1 hptop))

instance instNormedSpacePeriodicW2p : NormedSpace ℝ (PeriodicW2p p hp1 hptop) := by
  letI : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact inferInstanceAs (NormedSpace ℝ (PeriodicW2pSubmodule p hp1 hptop))

instance instCompleteSpacePeriodicW2p : CompleteSpace (PeriodicW2p p hp1 hptop) := by
  let : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact (periodicW2pClosed p).isClosed.completeSpace_coe

namespace PeriodicW2p

def toLp (u : PeriodicW2p p hp1 hptop) := u.val.ofLp.1
def d1 (u : PeriodicW2p p hp1 hptop) (i : Fin 3) := u.val.ofLp.2.1.ofLp i
def d2 (u : PeriodicW2p p hp1 hptop) (i j : Fin 3) := u.val.ofLp.2.2.ofLp i j

theorem hasDeriv1 (u : PeriodicW2p p hp1 hptop) (i : Fin 3) :
    HasWeakPeriodicDerivLp hp1.le u.toLp (u.d1 i) i := by
  let : Fact (1 ≤ p) := ⟨hp1.le⟩
  have h : u.val ∈ periodicW2pClosed p := u.property
  simp only [periodicW2pClosed, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf,
    mem_periodicWeakGraph] at h
  exact h.1 i

theorem hasDeriv2 (u : PeriodicW2p p hp1 hptop) (i j : Fin 3) :
    HasWeakPeriodicDerivLp hp1.le (u.d1 i) (u.d2 i j) j := by
  let : Fact (1 ≤ p) := ⟨hp1.le⟩
  have h : u.val ∈ periodicW2pClosed p := u.property
  simp only [periodicW2pClosed, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf,
    mem_periodicWeakGraph] at h
  exact h.2 i j

end PeriodicW2p

def PeriodicW2p0Submodule (p : ℝ≥0∞) (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    Submodule ℝ (PeriodicW2p p hp1 hptop) :=
  letI : Fact (1 ≤ p) := ⟨hp1.le⟩
  ((integralTorus3CLM p hptop).comp ((W2pAmbient.valueL p).comp
    (PeriodicW2pSubmodule p hp1 hptop).subtypeL)).ker

abbrev PeriodicW2p0 (p : ℝ≥0∞) (hp1 : 1 < p) (hptop : p ≠ ⊤) : Type :=
  PeriodicW2p0Submodule p hp1 hptop

namespace PeriodicW2p0

abbrev toLp {hp : 1 < p} {ht : p ≠ ⊤} (u : PeriodicW2p0 p hp ht) := u.val.toLp
abbrev d1 {hp : 1 < p} {ht : p ≠ ⊤} (u : PeriodicW2p0 p hp ht) (i : Fin 3) := u.val.d1 i
abbrev d2 {hp : 1 < p} {ht : p ≠ ⊤} (u : PeriodicW2p0 p hp ht) (i j : Fin 3) := u.val.d2 i j

end PeriodicW2p0

instance instNormedAddCommGroupPeriodicW2p0 : NormedAddCommGroup (PeriodicW2p0 p hp1 hptop) :=
  inferInstanceAs (NormedAddCommGroup (PeriodicW2p0Submodule p hp1 hptop))

instance instNormedSpacePeriodicW2p0 : NormedSpace ℝ (PeriodicW2p0 p hp1 hptop) :=
  inferInstanceAs (NormedSpace ℝ (PeriodicW2p0Submodule p hp1 hptop))

instance instCompleteSpacePeriodicW2p0 : CompleteSpace (PeriodicW2p0 p hp1 hptop) := by
  let : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact ((integralTorus3CLM p hptop).comp ((W2pAmbient.valueL p).comp
    (PeriodicW2pSubmodule p hp1 hptop).subtypeL)).isClosed_ker.completeSpace_coe

theorem integral_periodicPartialReal_eq_zero {φ : Torus3 → ℝ}
    (h : ContDiff ℝ ∞ (φ ∘ torusLift)) (j : Fin 3) :
    ∫ x, periodicPartialReal j φ x ∂lebesgueTorus3CZ = 0 := by
  let τ (r : ℝ) := torusLift (r • Pi.single j 1)
  let d : C(Torus3, ℝ) := ⟨_, continuous_periodicPartialReal h j⟩
  have hτ (r : ℝ) : Continuous (fun x => x + τ r) := continuous_id.add continuous_const
  have hd (x : Torus3) (s : ℝ) :
      HasDerivAt (fun r => φ (x + τ r)) (d (x + τ s)) s := by
    let t : Fin 3 → ℝ := fun i => (x i).out
    have ht : torusLift t = x := funext fun i => Quotient.out_eq (x i)
    have ht' (r : ℝ) : x + τ r = torusLift (t + r • Pi.single j 1) := by rw [← ht]; rfl
    simp only [d, ContinuousMap.coe_mk, ht', periodicPartialReal_torusLift]
    simpa only [Function.comp_def, one_smul] using
      ((h.differentiable (by simp)).differentiableAt (x := t + s • Pi.single j 1)).hasFDerivAt.comp_hasDerivAt
        s (((hasDerivAt_id' s).smul_const (Pi.single j 1)).const_add t)
  have hφ (r : ℝ) := (continuous_of_contDiff_torusLift h).comp (hτ r)
  have hτd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := lebesgueTorus3CZ) (F := fun r x => φ (x + τ r)) (F' := fun r x => d (x + τ r))
    (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => ‖d‖) Filter.univ_mem
    (.of_forall fun r => (hφ r).aestronglyMeasurable)
    ((hφ 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((d.continuous.comp (hτ 0)).aestronglyMeasurable)
    (.of_forall fun x r _ => d.norm_coe_le_norm (x + τ r)) (integrable_const _)
    (.of_forall fun x r _ => hd x r)
  have : haarTorus3.IsAddRightInvariant := by unfold haarTorus3; infer_instance
  have : lebesgueTorus3CZ.IsAddRightInvariant := inferInstance
  simp only [integral_add_right_eq_self] at hτd
  simpa [d, τ, torusLift] using
    hτd.2.unique (hasDerivAt_const (0 : ℝ) (∫ x, φ x ∂lebesgueTorus3CZ))

theorem hasWeakPeriodicDerivLp_const {q : ℝ≥0∞} (hq : 1 ≤ q) (c : ℝ) (i : Fin 3) :
    HasWeakPeriodicDerivLp hq (Lp.const q lebesgueTorus3CZ c) 0 i := by
  intro φ h
  have hz : (∫ x, φ x • (0 : Lp ℝ q lebesgueTorus3CZ) x ∂lebesgueTorus3CZ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ q lebesgueTorus3CZ] with x hx
    change φ x • ((0 : Lp ℝ q lebesgueTorus3CZ) x) = 0
    rw [show (0 : Lp ℝ q lebesgueTorus3CZ) x = 0 from hx, smul_zero]
  rw [hz, neg_zero]
  calc
    _ = ∫ x, periodicPartialReal i φ x * c ∂lebesgueTorus3CZ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const q lebesgueTorus3CZ c] with x hx using congrArg (_ * ·) hx
    _ = 0 := by rw [integral_mul_const, integral_periodicPartialReal_eq_zero h i, zero_mul]

def constW2p (c : ℝ) : PeriodicW2p p hp1 hptop := by
  letI : Fact (1 ≤ p) := ⟨hp1.le⟩
  refine ⟨WithLp.toLp 2 (Lp.const p lebesgueTorus3CZ c, 0, 0), ?_⟩
  change _ ∈ periodicW2pClosed p
  simp only [periodicW2pClosed, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf, mem_periodicWeakGraph]
  refine ⟨fun i => hasWeakPeriodicDerivLp_const hp1.le c i, fun i j => ?_⟩
  change HasWeakPeriodicDerivLp hp1.le 0 0 j
  simpa only [map_zero] using hasWeakPeriodicDerivLp_const hp1.le 0 j

section Multiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vectorTrigPoly3 (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) (x : Torus3) : H :=
  ∑ k ∈ s, char3 k x • c k

omit [CompleteSpace H] in
theorem eLpNorm_vectorTrigPoly3_eq (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H)
    (p : ℝ≥0∞) (hptop : p ≠ ⊤) :
    eLpNorm (vectorTrigPoly3 s c) p lebesgueTorus3CZ =
      ENNReal.ofReal ((2 * Real.pi)^3) ^ (1/p).toReal *
        eLpNorm (UnitAddTorus.vectorTrigPoly s c) p volume := by
  have hc : Continuous (vectorTrigPoly3 s c) := continuous_finsetSum _ fun k _ =>
    (continuous_char3 k).smul continuous_const
  have hcomp : vectorTrigPoly3 s c ∘ unitToTorus3 = UnitAddTorus.vectorTrigPoly s c := by
    funext y
    simp [vectorTrigPoly3, char3_comp_unitToTorus3]
  rw [lebesgueTorus3CZ, eLpNorm_smul_measure_of_ne_top hptop _ _ hc.aestronglyMeasurable,
    ← eLpNorm_comp_measurePreserving hc.aestronglyMeasurable measurePreserving_unitToTorus3,
    hcomp, smul_eq_mul]

theorem eLpNorm_vectorTrigPoly3_mihlin_le (hp : 1 < p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {m : EuclideanSpace ℝ (Fin 3) → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ →
      ∀ {A : ℝ≥0}, (∀ k ≤ 2, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H),
        eLpNorm (vectorTrigPoly3 s (fun k =>
          (if k = 0 then 0 else m (WithLp.toLp 2 fun i => (k i : ℝ))) • c k)) p lebesgueTorus3CZ ≤
          (C : ℝ≥0∞) * A * eLpNorm (vectorTrigPoly3 s c) p lebesgueTorus3CZ := by
  obtain ⟨C, hC⟩ := UnitAddTorus.eLpNorm_vectorTrigPoly_mihlin_le (H := H) (d := 3)
    (N := 2) (by decide) (by decide) hp hptop
  refine ⟨C, ?_⟩
  intro m hm A hA s c
  rw [eLpNorm_vectorTrigPoly3_eq _ _ p hptop, eLpNorm_vectorTrigPoly3_eq _ _ p hptop,
    mul_left_comm ((C : ℝ≥0∞) * _)]
  gcongr
  exact hC hm hA s c

end Multiplier

theorem HasWeakPeriodicDerivLp.integral_eq_zero {u g : Lp ℝ p lebesgueTorus3CZ}
    {hq : 1 ≤ p} {j : Fin 3} (h : HasWeakPeriodicDerivLp hq u g j) :
    ∫ x, g x ∂lebesgueTorus3CZ = 0 := by
  have ht := h (fun _ => 1) contDiff_const
  simpa [periodicPartialReal, Function.comp_def] using ht.symm

/-- The physical differential operator including its mean-zero codomain. -/
def negHalfLaplacianCLM (hp : 1 < p) (ht : p ≠ ⊤) :
    PeriodicW2p0 p hp ht →L[ℝ] Lp0Torus3 p hp.le ht := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  let ι := (PeriodicW2pSubmodule p hp ht).subtypeL.comp (PeriodicW2p0Submodule p hp ht).subtypeL
  let L := -(1 / 2 : ℝ) • ∑ i : Fin 3, (W2pAmbient.secondL p i i).comp ι
  refine L.codRestrict (Lp0Submodule p ht) fun u => ?_
  change integralTorus3CLM p ht (L u) = 0
  simp only [L, smul_apply, sum_apply, map_smul, map_sum,
    ContinuousLinearMap.comp_apply]
  have hz (i : Fin 3) : integralTorus3CLM p ht ((W2pAmbient.secondL p i i) (ι u)) = 0 := by
    rw [integralTorus3CLM_apply]
    exact (u.val.hasDeriv2 i i).integral_eq_zero
  simp [hz]

theorem negHalfLaplacianCLM_apply (hp : 1 < p) (ht : p ≠ ⊤) (u : PeriodicW2p0 p hp ht) :
    (negHalfLaplacianCLM hp ht u).val = -(1/2 : ℝ) • ∑ i : Fin 3, u.val.d2 i i := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  rfl

/-- Square summability of the inverse-Laplacian coefficients in dimension three. -/
theorem summable_inv_freqSq_sq : Summable fun k : Fin 3 → ℤ => (freqSq k)⁻¹ ^ 2 := by
  have hsum := TauCeti.summable_pi_int_norm_rpow (d := Fin 3) (-4) (by norm_num)
  refine hsum.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
  by_cases hk : k = 0
  · simp [hk, freqSq]
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hle : ‖k‖ ≤ Real.sqrt (freqSq k) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    apply (Real.le_sqrt (norm_nonneg _) (freqSq_nonneg _)).2
    rw [← Int.norm_cast_real, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j => (k j : ℝ)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hs := Real.sq_sqrt (freqSq_nonneg k)
  have hsq : ‖k‖ ^ 2 ≤ freqSq k := by nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (freqSq k)]) hle]
  have h4 : ‖k‖ ^ 4 ≤ (freqSq k)^2 := by nlinarith [sq_le_sq' (by nlinarith [freqSq_nonneg k]) hsq, sq_nonneg ‖k‖]
  rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg hn.le, Real.rpow_natCast, inv_pow]
  exact inv_anti₀ (pow_pos hn 4) h4

def periodicCoulombGreenModes (k : Fin 3 → ℤ) : ℂ :=
  ((4 * Real.pi / (2 * Real.pi)^3 : ℝ) / freqSq k : ℝ)

theorem memℓp_periodicCoulombGreenModes : Memℓp periodicCoulombGreenModes 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h := summable_inv_freqSq_sq.mul_left ((4 * Real.pi / (2 * Real.pi)^3)^2)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, periodicCoulombGreenModes, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_eq_mul_inv, mul_pow] using h

def periodicCoulombGreenL2 : Lp ℂ 2 haarTorus3 :=
  (parsevalEquivTorus3 ℂ).symm ⟨periodicCoulombGreenModes, memℓp_periodicCoulombGreenModes⟩

theorem fourierCoeff3_periodicCoulombGreenL2 (k : Fin 3 → ℤ) :
    fourierCoeff3 periodicCoulombGreenL2 k = if k = 0 then 0 else
      (((4 * Real.pi / (2 * Real.pi)^3 : ℝ) / freqSq k : ℝ) : ℂ) := by
  rw [periodicCoulombGreenL2, ← parsevalEquivTorus3_apply, LinearIsometryEquiv.apply_symm_apply]
  change periodicCoulombGreenModes k = _
  by_cases hk : k = 0 <;> simp [hk, periodicCoulombGreenModes, freqSq]

/-- A summable coefficient series represents its inverse Fourier transform uniformly. -/
theorem exists_continuous_rep_of_summable_coeff (v : Lp ℂ 2 haarTorus3)
    (hv : Summable fun k => ‖fourierCoeff3 v k‖) :
    ∃ f : C(Torus3, ℂ), (f : Torus3 → ℂ) =ᵐ[haarTorus3] v := by
  let a (k : Fin 3 → ℤ) := fourierCoeff3 v k • char3C k
  have ha : Summable a := .of_norm_bounded hv fun k => by simp [a, norm_smul, char3C_norm]
  refine ⟨∑' k, a k, ?_⟩
  let T := ContinuousMap.toLp (E := ℂ) 2 haarTorus3 ℂ
  have hT (k) : T (a k) = smulCharLp k (fourierCoeff3 v k) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℂ) (a k),
      coeFn_smulCharLp k (fourierCoeff3 v k)] with x hx hy
    rw [hx, hy]
    exact mul_comm _ _
  have hv' := isHilbertSum_modeIsometry.hasSum_linearIsometryEquiv_symm (parsevalEquivTorus3 ℂ v)
  change HasSum (fun k => modeIsometry k (parsevalEquivTorus3 ℂ v k))
      ((parsevalEquivTorus3 ℂ).symm (parsevalEquivTorus3 ℂ v)) at hv'
  simp only [LinearIsometryEquiv.symm_apply_apply, parsevalEquivTorus3_apply, modeIsometry_apply] at hv'
  have hTv := ((ha.hasSum.mapL T).congr_fun fun k => (hT k).symm).unique hv'
  exact (ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℂ) (∑' k, a k)).symm.trans
    (Filter.EventuallyEq.of_eq (congrArg (fun w : Lp ℂ 2 haarTorus3 => (w : Torus3 → ℂ)) hTv))

theorem PeriodicH2.summable_norm_coeff (u : PeriodicH2 ℂ) :
    Summable fun k => ‖fourierCoeff3 u.toL2 k‖ := by
  have h0 (k : Fin 3 → ℤ) (hk : k ≠ 0) : 0 < freqSq k := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    have hi' : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
    exact (sq_pos_of_ne_zero hi').trans_le
      (Finset.single_le_sum (f := fun j => (k j : ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hs := summable_inv_freqSq_sq.add u.summable_freqSq_sq
  apply Summable.of_norm_bounded_eventually hs
  filter_upwards [(Set.finite_singleton (0 : Fin 3 → ℤ)).compl_mem_cofinite] with k hk
  have hp := h0 k hk
  have he : (freqSq k)⁻¹ * (freqSq k * ‖fourierCoeff3 u.toL2 k‖) = ‖fourierCoeff3 u.toL2 k‖ := by
    rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  simp only [norm_norm]
  nlinarith [sq_nonneg ((freqSq k)⁻¹ - freqSq k * ‖fourierCoeff3 u.toL2 k‖), norm_nonneg (fourierCoeff3 u.toL2 k)]

theorem haarTorus3_le_lebesgueTorus3CZ : haarTorus3 ≤ lebesgueTorus3CZ := by
  have hc : 1 ≤ ENNReal.ofReal ((2 * Real.pi)^3) := by
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    exact one_le_pow₀ (by linarith [Real.two_le_pi])
  calc
    haarTorus3 = (1 : ℝ≥0∞) • haarTorus3 := (one_smul _ _).symm
    _ ≤ _ := by
      intro s
      change 1 * haarTorus3 s ≤ ENNReal.ofReal ((2 * Real.pi)^3) * haarTorus3 s
      gcongr

def complexHaarL2OfLp (hp2 : 2 ≤ p) (u : Lp ℝ p lebesgueTorus3CZ) : Lp ℂ 2 haarTorus3 := by
  letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  exact Complex.ofRealCLM.compLp (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using haarTorus3_le_lebesgueTorus3CZ) (Lp.ofExponentLEL ℝ ℝ hp2 u))

theorem coeFn_complexHaarL2OfLp (hp2 : 2 ≤ p) (u : Lp ℝ p lebesgueTorus3CZ) :
    complexHaarL2OfLp hp2 u =ᵐ[haarTorus3] fun x => (u x : ℂ) := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let h : haarTorus3 ≤ (1 : ℝ≥0∞) • lebesgueTorus3CZ := by simpa using haarTorus3_le_lebesgueTorus3CZ
  let v := Lp.ofExponentLEL ℝ ℝ hp2 u
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Lp.LpToLpOfMeasureLeSMul (by simp) h v),
    Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) h v] with x hx hy
  change (Complex.ofRealCLM.compLp _) x = _
  rw [hx, hy]
  simp [v]

theorem HasWeakPeriodicDerivLp.toHaarL2 {u g : Lp ℝ p lebesgueTorus3CZ} {hq : 1 ≤ p}
    {j : Fin 3} (h : HasWeakPeriodicDerivLp hq u g j) (hp2 : 2 ≤ p) :
    HasWeakPeriodicDeriv (complexHaarL2OfLp hp2 u) (complexHaarL2OfLp hp2 g) j := by
  intro φ hφ
  have hφ' : ContDiff ℝ ∞ (φ ∘ torusLift) := hφ
  have hd (L : ℂ →L[ℝ] ℝ) : periodicPartialReal j (L ∘ φ) = L ∘ periodicPartial j φ := by
    funext x
    let t : Fin 3 → ℝ := fun i => (x i).out
    change fderiv ℝ (L ∘ (φ ∘ torusLift)) t (Pi.single j 1) = _
    rw [fderiv_comp t L.differentiableAt (hφ'.differentiable (by simp)).differentiableAt,
      L.fderiv]
    rfl
  have hscalar (L : ℂ →L[ℝ] ℝ) :
      (∫ x, L (periodicPartial j φ x) * u x ∂haarTorus3) =
      -(∫ x, L (φ x) * g x ∂haarTorus3) := by
    have he := h (L ∘ φ) (L.contDiff.comp hφ')
    simp only [hd, Function.comp_apply, smul_eq_mul, lebesgueTorus3CZ, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi)^3), ← mul_neg] at he
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi)^3 ≠ 0) he
  have hc : Continuous φ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk) :
    IsOpenQuotientMap torusLift).continuous_comp_iff.mp hφ'.continuous
  have hdc (L : ℂ →L[ℝ] ℝ) : Continuous (L ∘ periodicPartial j φ) := by
    rw [← hd]
    exact continuous_periodicPartialReal (L.contDiff.comp hφ') j
  have hc' : Continuous (periodicPartial j φ) := by
    have hre := Complex.continuous_ofReal.comp (hdc Complex.reCLM)
    have him := Complex.continuous_ofReal.comp (hdc Complex.imCLM)
    convert hre.add (him.mul continuous_const) using 1
    exact funext fun x => (Complex.re_add_im _).symm
  have hi (ψ : C(Torus3, ℂ)) (v : Lp ℝ p lebesgueTorus3CZ) :
      Integrable (fun x => ψ x * complexHaarL2OfLp hp2 v x) haarTorus3 :=
    ((Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul
      ψ.continuous.aestronglyMeasurable (.of_forall ψ.norm_coe_le_norm)
  have key (L : ℂ →L[ℝ] ℝ) (ψ : C(Torus3, ℂ)) (v : Lp ℝ p lebesgueTorus3CZ) :
      L (∫ x, ψ x * complexHaarL2OfLp hp2 v x ∂haarTorus3) =
      ∫ x, L (ψ x) * v x ∂haarTorus3 := by
    rw [← L.integral_comp_comm (hi ψ v)]
    apply integral_congr_ae
    filter_upwards [coeFn_complexHaarL2OfLp hp2 v] with x hx
    rw [hx, mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  have eqL (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, periodicPartial j φ x * complexHaarL2OfLp hp2 u x ∂haarTorus3) =
      L (-(∫ x, φ x * complexHaarL2OfLp hp2 g x ∂haarTorus3)) := by
    rw [map_neg]
    exact (key L ⟨_, hc'⟩ u).trans ((hscalar L).trans (congrArg Neg.neg (key L ⟨_, hc⟩ g).symm))
  exact Complex.ext (eqL Complex.reCLM) (eqL Complex.imCLM)

def PeriodicW2p.toComplexH2 (u : PeriodicW2p p hp1 hptop) (hp2 : 2 ≤ p) : PeriodicH2 ℂ where
  toL2 := complexHaarL2OfLp hp2 u.toLp
  d1 i := complexHaarL2OfLp hp2 (u.d1 i)
  d2 i j := complexHaarL2OfLp hp2 (u.d2 i j)
  hasDeriv1 i := (u.hasDeriv1 i).toHaarL2 hp2
  hasDeriv2 i j := (u.hasDeriv2 i j).toHaarL2 hp2

namespace PeriodicW2p

theorem exists_contRep (u : PeriodicW2p p hp1 hptop) (hp2 : 2 < p) :
    ∃ f : C(Torus3, ℝ), (f : Torus3 → ℝ) =ᵐ[lebesgueTorus3CZ] u.toLp := by
  let v := u.toComplexH2 hp2.le
  obtain ⟨f, hf⟩ := exists_continuous_rep_of_summable_coeff v.toL2 v.summable_norm_coeff
  refine ⟨⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩, Measure.ae_smul_measure ?_ _⟩
  filter_upwards [hf, coeFn_complexHaarL2OfLp hp2.le u.toLp] with x hx hy
  exact congrArg Complex.re (hx.trans hy)

def contRep (u : PeriodicW2p p hp1 hptop) (hp2 : 2 < p) : C(Torus3, ℝ) :=
  (u.exists_contRep hp2).choose

theorem contRep_ae_eq (u : PeriodicW2p p hp1 hptop) (hp2 : 2 < p) :
    (u.contRep hp2 : Torus3 → ℝ) =ᵐ[lebesgueTorus3CZ] u.toLp :=
  (u.exists_contRep hp2).choose_spec

theorem toLp_contRep (u : PeriodicW2p p hp1 hptop) (hp2 : 2 < p) :
    letI : Fact (1 ≤ p) := ⟨hp1.le⟩
    ContinuousMap.toLp p lebesgueTorus3CZ ℝ (u.contRep hp2) = u.toLp := by
  let : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact Lp.ext ((ContinuousMap.coeFn_toLp (p := p) lebesgueTorus3CZ (𝕜 := ℝ) _).trans (u.contRep_ae_eq hp2))

def contRepCLM (hp2 : 2 < p) : PeriodicW2p p hp1 hptop →L[ℝ] C(Torus3, ℝ) := by
  letI : Fact (1 ≤ p) := ⟨hp1.le⟩
  have : haarTorus3.IsOpenPosMeasure := by unfold haarTorus3; infer_instance
  have : lebesgueTorus3CZ.IsOpenPosMeasure := Measure.isOpenPosMeasure_smul _ (by positivity)
  let T := ContinuousMap.toLp (E := ℝ) p lebesgueTorus3CZ ℝ
  have hT : Function.Injective T := ContinuousMap.toLp_injective lebesgueTorus3CZ
  let U := (W2pAmbient.valueL p).comp (PeriodicW2pSubmodule p hp1 hptop).subtypeL
  have hU (u : PeriodicW2p p hp1 hptop) : T (u.contRep hp2) = U u := u.toLp_contRep hp2
  let L : PeriodicW2p p hp1 hptop →ₗ[ℝ] C(Torus3, ℝ) :=
    { toFun := fun u => u.contRep hp2
      map_add' := fun x y => hT (by rw [map_add T, hU, hU, hU, map_add])
      map_smul' := fun c x => hT (by rw [map_smul T, hU, hU, map_smul]; rfl) }
  apply ContinuousLinearMap.ofSeqClosedGraph (g := L)
  intro seq x y hx hy
  apply hT
  have he : (T ∘ L) = U := funext hU
  change T y = T (x.contRep hp2)
  rw [hU]
  apply tendsto_nhds_unique ((T.continuous.tendsto y).comp hy)
  change Filter.Tendsto ((T ∘ L) ∘ seq) _ _
  rw [he]
  exact (U.continuous.tendsto x).comp hx

@[simp] theorem contRepCLM_apply (u : PeriodicW2p p hp1 hptop) (hp2 : 2 < p) :
    contRepCLM hp2 u = u.contRep hp2 := by
  simp only [contRepCLM, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  rfl

end PeriodicW2p

def DensityConeWPlus (p : ℝ≥0∞) (hp2 : 2 < p) (hp3 : p < 3) (N : ℕ) :
    Set (PeriodicW2p p (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)) :=
  {ρ | (∫ x, ρ.toLp x ∂lebesgueTorus3CZ) = (N : ℝ) ∧ 0 < sInf (Set.range (ρ.contRep hp2))}

def centeredDensityConeWPlus (p : ℝ≥0∞) (hp2 : 2 < p) (hp3 : p < 3) (N : ℕ) :
    Set (PeriodicW2p0 p (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)) :=
  {w | 0 < sInf (Set.range ((w.val + constW2p ((N : ℝ)/(2 * Real.pi)^3)).contRep hp2))}

theorem isOpen_centeredDensityConeWPlus (p : ℝ≥0∞) (hp2 : 2 < p) (hp3 : p < 3) (N : ℕ) :
    IsOpen (centeredDensityConeWPlus p hp2 hp3 N) := by
  let F := fun w : PeriodicW2p0 p (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3) =>
    (w.val + constW2p ((N : ℝ)/(2*Real.pi)^3)).contRep hp2
  have hF : Continuous F := by
    let c : PeriodicW2p p (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3) :=
      constW2p ((N : ℝ)/(2*Real.pi)^3)
    have hval := (PeriodicW2p0Submodule p (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)).subtypeL.continuous
    exact (PeriodicW2p.contRepCLM hp2).continuous.comp (hval.add (continuous_const (y := c)))
  apply isOpen_lt continuous_const
  have h := isCompact_univ.continuous_sInf (f := fun w x => F w x)
    (continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd))
  simpa only [Set.image_univ] using h

theorem convex_centeredDensityConeWPlus (p : ℝ≥0∞) (hp2 : 2 < p) (hp3 : p < 3) (N : ℕ) :
    Convex ℝ (centeredDensityConeWPlus p hp2 hp3 N) := by
  let E := PeriodicW2p0 p (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)
  let F (w : E) := (w.val + constW2p ((N : ℝ)/(2*Real.pi)^3)).contRep hp2
  have hmem (w : E) : w ∈ centeredDensityConeWPlus p hp2 hp3 N ↔ ∀ x, 0 < F w x := by
    change 0 < sInf (Set.range (F w)) ↔ _
    have hK := isCompact_range (F w).continuous
    constructor
    · exact fun h x => h.trans_le (csInf_le hK.bddBelow ⟨x, rfl⟩)
    · obtain ⟨x, hx⟩ := hK.sInf_mem (Set.range_nonempty (F w))
      exact fun h => hx ▸ h x
  intro u hu v hv a b ha hb hab
  apply (hmem _).2
  intro x
  have hcomb : F (a • u + b • v) = a • F u + b • F v := by
    let c : PeriodicW2p p (lt_trans (by norm_num : (1 : ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3) := constW2p ((N : ℝ)/(2*Real.pi)^3)
    simp only [F, ← PeriodicW2p.contRepCLM_apply]
    change PeriodicW2p.contRepCLM hp2 (a • u.val + b • v.val + c) =
      a • PeriodicW2p.contRepCLM hp2 (u.val + c) + b • PeriodicW2p.contRepCLM hp2 (v.val + c)
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [smul_add]
    rw [show a • u.val + a • c + (b • v.val + b • c) =
      a • u.val + b • v.val + (a • c + b • c) by abel, ← add_smul, hab, one_smul]
  rw [hcomb]
  change 0 < a * F u x + b * F v x
  have hu' := (hmem u).1 hu x
  have hv' := (hmem v).1 hv x
  rcases ha.eq_or_lt with rfl | ha'
  · simp_all
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu') (mul_nonneg hb hv'.le)

section PolynomialMultipliers

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def weightedCharPoly (m : (Fin 3 → ℤ) → ℂ) :
    ((Fin 3 → ℤ) →₀ ℂ) →ₗ[ℂ] C(Torus3, ℂ) :=
  Finsupp.linearCombination ℂ (fun k => m k • char3C k)

def weightedCharPolyLp (m : (Fin 3 → ℤ) → ℂ) :
    ((Fin 3 → ℤ) →₀ ℂ) →ₗ[ℂ] Lp ℂ p lebesgueTorus3CZ :=
  (ContinuousMap.toLp p lebesgueTorus3CZ ℂ).toLinearMap.comp (weightedCharPoly m)

theorem weightedCharPoly_apply (m : (Fin 3 → ℤ) → ℂ) (c : (Fin 3 → ℤ) →₀ ℂ) (x : Torus3) :
    weightedCharPoly m c x = vectorTrigPoly3 c.support (fun k => m k * c k) x := by
  simp [weightedCharPoly, Finsupp.linearCombination_apply, Finsupp.sum, vectorTrigPoly3,
    ContinuousMap.sum_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

theorem denseRange_weightedCharPolyLp_one (ht : p ≠ ⊤) : DenseRange (weightedCharPolyLp p 1) := by
  let e := unitToTorus3.toHomeomorph.toMeasurableEquiv
  have hm : MeasurePreserving e.symm haarTorus3 volume :=
    MeasurePreserving.symm e measurePreserving_unitToTorus3
  let V := ENNReal.ofReal ((2*Real.pi)^3)
  have hV : V ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : lebesgueTorus3CZ ≤ V • haarTorus3 := le_rfl
  let S := (Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := p) hV hle) ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ e.symm hm).toContinuousLinearMap
  let C := fun (g : C(UnitAddTorus (Fin 3),ℂ)) => g.comp (⟨unitToTorus3.symm,unitToTorus3.symm.continuous⟩ : C(Torus3,_))
  have hS (g : C(UnitAddTorus (Fin 3),ℂ)) : S (ContinuousMap.toLp p volume ℂ g) =
      ContinuousMap.toLp p lebesgueTorus3CZ ℂ (C g) := by
    let v := ContinuousMap.toLp p volume ℂ g
    apply Lp.ext
    refine (Lp.coeFn_LpToLpOfMeasureLeSMul hV hle _).trans ?_
    apply Filter.EventuallyEq.trans _ (ContinuousMap.coeFn_toLp (p := p) lebesgueTorus3CZ (𝕜 := ℂ) (C g)).symm
    apply Measure.ae_smul_measure
    exact (Lp.coeFn_compMeasurePreserving v hm).trans (hm.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := p) volume (𝕜 := ℂ) g))
  have hdS : DenseRange S := by
    refine Dense.mono ?_ (ContinuousMap.toLp_denseRange ℂ lebesgueTorus3CZ ℂ ht)
    rintro _ ⟨g,rfl⟩
    let g' := g.comp (⟨unitToTorus3, unitToTorus3.continuous⟩ : C(_,Torus3))
    refine ⟨ContinuousMap.toLp p volume ℂ g', (hS g').trans ?_⟩
    congr 1
    ext x
    exact congrArg g (unitToTorus3.apply_symm_apply x)
  refine Dense.mono ?_ (hdS.dense_image S.continuous (UnitAddTorus.dense_torusTrigPoly_lp (d := 3) ht))
  rintro _ ⟨_,⟨s,c,rfl⟩,rfl⟩
  refine ⟨∑ k ∈ s, Finsupp.single k (c k), ?_⟩
  rw [hS]
  apply congrArg (ContinuousMap.toLp p lebesgueTorus3CZ ℂ)
  ext x
  change weightedCharPoly 1 (∑ k ∈ s, Finsupp.single k (c k)) x =
    UnitAddTorus.torusTrigPoly s c (unitToTorus3.symm x)
  simp only [map_sum, ContinuousMap.sum_apply, weightedCharPoly, Finsupp.linearCombination_single,
    Pi.one_apply, one_smul, ContinuousMap.smul_apply, char3C_apply, smul_eq_mul, UnitAddTorus.torusTrigPoly_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [← char3_comp_unitToTorus3, unitToTorus3.apply_symm_apply]

theorem eNorm_weightedCharPolyLp (m : (Fin 3 → ℤ) → ℂ) (c : (Fin 3 → ℤ) →₀ ℂ) :
    ‖weightedCharPolyLp p m c‖ₑ =
      eLpNorm (vectorTrigPoly3 c.support (fun k => m k * c k)) p lebesgueTorus3CZ := by
  rw [Lp.eNorm_def]
  apply eLpNorm_congr_ae
  exact (ContinuousMap.coeFn_toLp (p := p) lebesgueTorus3CZ (𝕜 := ℂ) (weightedCharPoly m c)).trans
    (.of_forall (weightedCharPoly_apply m c))

def torusMihlinMultiplierCLM (m : EuclideanSpace ℝ (Fin 3) → ℂ) :
    Lp ℂ p lebesgueTorus3CZ →L[ℂ] Lp ℂ p lebesgueTorus3CZ :=
  (weightedCharPolyLp p (fun k => if k = 0 then 0 else m (WithLp.toLp 2 fun i => (k i : ℝ)))).extendOfNorm
    (weightedCharPolyLp p 1)

theorem torusMihlinMultiplierCLM_poly (m : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) {A : ℝ≥0}
    (hA : ∀ k ≤ 2, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    (hp : 1 < p) (ht : p ≠ ⊤) (c : (Fin 3 → ℤ) →₀ ℂ) :
    torusMihlinMultiplierCLM p m (weightedCharPolyLp p 1 c) =
      weightedCharPolyLp p (fun k => if k = 0 then 0 else m (WithLp.toLp 2 fun i => (k i : ℝ))) c := by
  apply LinearMap.extendOfNorm_eq (denseRange_weightedCharPolyLp_one p ht)
  obtain ⟨C, hC⟩ := eLpNorm_vectorTrigPoly3_mihlin_le (H := ℂ) hp ht
  refine ⟨((C*A : ℝ≥0) : ℝ), fun v => ?_⟩
  specialize hC hm hA v.support v
  let M := fun k : Fin 3 → ℤ => if k = 0 then 0 else m (WithLp.toLp 2 fun i => (k i : ℝ))
  have he : ‖weightedCharPolyLp p M v‖ₑ ≤ ↑(C*A) * ‖weightedCharPolyLp p 1 v‖ₑ := by
    simp only [eNorm_weightedCharPolyLp, Pi.one_apply, one_mul, ENNReal.coe_mul]
    exact hC
  simpa only [ENNReal.toReal_mul, toReal_eNorm, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness) he

end PolynomialMultipliers

theorem contDiffOn_hessianSymbol3 (v w : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (TauCeti.hessianSymbol v w) {0}ᶜ := by
  have hnorm : ContDiffOn ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖ξ‖ ^ 2) {0}ᶜ :=
    (contDiff_norm_sq ℝ).contDiffOn
  have hn (ξ : EuclideanSpace ℝ (Fin 3)) (hξ : ξ ∈ ({0}ᶜ : Set _)) : ‖ξ‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  rw [show TauCeti.hessianSymbol v w = _ from funext (TauCeti.hessianSymbol_apply v w)]
  have h (a : EuclideanSpace ℝ (Fin 3)) : ContDiff ℝ ∞ (fun ξ => inner ℝ ξ a) :=
    contDiff_id.inner ℝ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (((h v).mul (h w)).contDiffOn.div hnorm hn)

theorem mihlin_hessianSymbol3 (v w : EuclideanSpace ℝ (Fin 3)) :
    ∃ A : ℝ≥0, ∀ k ≤ 2, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ k (TauCeti.hessianSymbol v w) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  apply TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq
    ((contDiffOn_hessianSymbol3 v w).of_le (by simp))
  intro t ht ξ
  simp only [TauCeti.hessianSymbol_apply, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg ht.le, mul_pow]
  congr 1
  field_simp [ht.ne']

def periodicHessianMultiplier (hp : 1 < p) (v w : EuclideanSpace ℝ (Fin 3)) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    Lp ℂ p lebesgueTorus3CZ →L[ℂ] Lp ℂ p lebesgueTorus3CZ :=
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  torusMihlinMultiplierCLM p (TauCeti.hessianSymbol v w)

theorem periodicHessianMultiplier_poly (hp : 1 < p) (ht : p ≠ ⊤)
    (v w : EuclideanSpace ℝ (Fin 3)) (c : (Fin 3 → ℤ) →₀ ℂ) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    periodicHessianMultiplier hp v w (weightedCharPolyLp p 1 c) =
      weightedCharPolyLp p (fun k => if k = 0 then 0 else
        TauCeti.hessianSymbol v w (WithLp.toLp 2 fun i => (k i : ℝ))) c := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨A, hA⟩ := mihlin_hessianSymbol3 v w
  exact torusMihlinMultiplierCLM_poly p _ (contDiffOn_hessianSymbol3 v w) hA hp ht c

def inverseSymbolBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

def regularizedFreqSq (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖ξ‖^2 + inverseSymbolBump ξ

theorem regularizedFreqSq_pos (ξ : EuclideanSpace ℝ (Fin 3)) : 0 < regularizedFreqSq ξ := by
  by_cases h : ξ = 0
  · rw [h, regularizedFreqSq, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, inverseSymbolBump.one_of_mem_closedBall (Metric.mem_closedBall_self inverseSymbolBump.rIn_pos.le)]
    exact zero_lt_one
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) inverseSymbolBump.nonneg

theorem regularizedFreqSq_smooth : ContDiff ℝ ∞ regularizedFreqSq :=
  (contDiff_norm_sq ℝ).add inverseSymbolBump.contDiff

theorem regularizedFreqSq_eq {ξ : EuclideanSpace ℝ (Fin 3)} (h : 1/2 ≤ ‖ξ‖) :
    regularizedFreqSq ξ = ‖ξ‖^2 := by
  have hzero : inverseSymbolBump ξ = 0 := inverseSymbolBump.zero_of_le_dist (by simpa [inverseSymbolBump] using h)
  simp [regularizedFreqSq, hzero]

theorem mihlin_of_homogeneous_at_infty {m f : EuclideanSpace ℝ (Fin 3) → ℂ} {d : ℤ}
    (hd : d ≤ 0) (hf : ContDiff ℝ ∞ f) (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ ξ ≠ 0, m (t • ξ) = t^d • m ξ)
    (hfm : ∀ ξ, 1 < ‖ξ‖ → f ξ = m ξ) :
    ∃ A : ℝ≥0, ∀ k ≤ 2, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k f ξ‖ ≤ A / ‖ξ‖ ^ k := by
  have hm2 := hm.of_le (by simp : ((2 : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hf2 := hf.of_le (by simp : ((2 : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞))
  obtain ⟨B, hB⟩ := TauCeti.exists_norm_iteratedFDeriv_le_mul_zpow_of_smul_eq hm2 hhom
  have hC := TauCeti.exists_norm_iteratedFDeriv_le_of_eq_of_smul_eq hd hf2 hm2 hhom hfm
  choose! C hC using hC
  let A : ℝ≥0 := B + ∑ k ∈ Finset.range 3, (C k).toNNReal
  have hAB : (B : ℝ) ≤ A := by exact_mod_cast (le_self_add : B ≤ A)
  refine ⟨A, fun k hk ξ hξ => ?_⟩
  have hn := norm_pos_iff.mpr hξ
  by_cases h : 1 < ‖ξ‖
  · have he : f =ᶠ[𝓝 ξ] m :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1:ℝ))) continuous_norm).mem_nhds h) fun y hy => hfm y hy
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he k).eq_of_nhds]
    refine (hB k hk ξ hξ).trans ?_
    rw [zpow_sub₀ hn.ne', zpow_natCast, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_right B.2 (zpow_le_one_of_nonpos₀ h.le hd)).trans hAB
  · have hCA : C k ≤ A := by
      rw [show (A : ℝ) = B + ∑ j ∈ Finset.range 3, ((C j).toNNReal : ℝ) by simp [A]]
      have hs := Finset.single_le_sum (f := fun j => ((C j).toNNReal : ℝ))
        (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_range.mpr (by omega : k < 3))
      linarith [Real.le_coe_toNNReal (C k), B.coe_nonneg]
    exact (hC k hk ξ).trans (hCA.trans (le_div_self A.2 (by positivity)
      (pow_le_one₀ hn.le (le_of_not_gt h))))

def inverseLaplacianSymbol3 (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((2 / regularizedFreqSq ξ : ℝ) : ℂ)

def inverseGradientSymbol3 (j : Fin 3) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.I * ((2 * ξ j / regularizedFreqSq ξ : ℝ) : ℂ)

theorem mihlin_inverseLaplacianSymbol3 :
    ContDiff ℝ ∞ inverseLaplacianSymbol3 ∧ ∃ A : ℝ≥0, ∀ k ≤ 2, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ k inverseLaplacianSymbol3 ξ‖ ≤ A / ‖ξ‖^k := by
  have hf : ContDiff ℝ ∞ inverseLaplacianSymbol3 := Complex.ofRealCLM.contDiff.comp
    (contDiff_const.div regularizedFreqSq_smooth fun ξ => (regularizedFreqSq_pos ξ).ne')
  refine ⟨hf, mihlin_of_homogeneous_at_infty (m := fun ξ => ((2/‖ξ‖^2 : ℝ) : ℂ))
    (d := -2) (by decide) hf ?_ ?_ ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.div (contDiff_norm_sq ℝ).contDiffOn fun _ hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  · intro t ht ξ hξ
    simp only [norm_smul, Real.norm_of_nonneg ht.le, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    field_simp [ht.ne', (norm_ne_zero_iff.mpr hξ)]
  · intro ξ hx
    simp [inverseLaplacianSymbol3, regularizedFreqSq_eq (by linarith : 1/2 ≤ ‖ξ‖)]

theorem mihlin_inverseGradientSymbol3 (j : Fin 3) :
    ContDiff ℝ ∞ (inverseGradientSymbol3 j) ∧ ∃ A : ℝ≥0, ∀ k ≤ 2, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ k (inverseGradientSymbol3 j) ξ‖ ≤ A / ‖ξ‖^k := by
  have hnum : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 3) => 2 * ξ j) :=
    contDiff_const.mul (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j (𝕜 := ℝ)).contDiff
  have hf : ContDiff ℝ ∞ (inverseGradientSymbol3 j) := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (hnum.div regularizedFreqSq_smooth fun ξ => (regularizedFreqSq_pos ξ).ne'))
  refine ⟨hf, mihlin_of_homogeneous_at_infty (m := fun ξ => Complex.I * ((2*ξ j/‖ξ‖^2 : ℝ) : ℂ))
    (d := -1) (by decide) hf ?_ ?_ ?_⟩
  · exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hnum.contDiffOn.div (contDiff_norm_sq ℝ).contDiffOn fun _ hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
  · intro t ht ξ hξ
    simp only [norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    field_simp [ht.ne', (norm_ne_zero_iff.mpr hξ)]
  · intro ξ hx
    simp [inverseGradientSymbol3, regularizedFreqSq_eq (by linarith : 1/2 ≤ ‖ξ‖)]

/-- Complex testing of a real physical Lᵖ class. -/
def periodicComplexTest (p : ℝ≥0∞) [Fact (1 ≤ p)] (ψ : C(Torus3, ℂ)) :
    Lp ℝ p lebesgueTorus3CZ →L[ℝ] ℂ :=
  ((((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip).lpPairing lebesgueTorus3CZ ⊤ 1)
    (ContinuousMap.toLp ⊤ lebesgueTorus3CZ ℂ ψ)).comp (Lp.ofExponentLEL ℝ ℝ Fact.out)

theorem periodicComplexTest_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (ψ : C(Torus3, ℂ))
    (u : Lp ℝ p lebesgueTorus3CZ) :
    periodicComplexTest p ψ u = ∫ x, ψ x * (u x : ℂ) ∂lebesgueTorus3CZ := by
  rw [periodicComplexTest, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) lebesgueTorus3CZ (𝕜 := ℂ) ψ] with x hx
  change (Lp.ofExponentLEL ℝ ℝ Fact.out u x) • (ContinuousMap.toLp ⊤ lebesgueTorus3CZ ℂ ψ x) = _
  rw [hx, Lp.coeFn_ofExponentLEL, Complex.real_smul, mul_comm (ψ x)]

def physicalFourierMoment (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin 3 → ℤ) :
    Lp ℝ p lebesgueTorus3CZ →L[ℝ] ℂ :=
  periodicComplexTest p (star (char3C k))

theorem HasWeakPeriodicDerivLp.fourierMoment [Fact (1 ≤ p)] {u g : Lp ℝ p lebesgueTorus3CZ}
    {j : Fin 3} (h : HasWeakPeriodicDerivLp Fact.out u g j) (k : Fin 3 → ℤ) :
    physicalFourierMoment p k g = Complex.I * k j * physicalFourierMoment p k u := by
  let φ := star (char3C k)
  have hs : ContDiff ℝ ∞ (φ ∘ torusLift) := isSmoothPeriodic_star_char3 k
  let A : ℂ := -(Complex.I * k j)
  have hd (L : ℂ →L[ℝ] ℝ) :
      periodicPartialReal j (L ∘ φ) = fun x => L (A * φ x) := by
    funext x
    let t : Fin 3 → ℝ := fun i => (x i).out
    change fderiv ℝ (L ∘ (φ ∘ torusLift)) t (Pi.single j 1) = L _
    rw [fderiv_comp t L.differentiableAt (hs.differentiable (by simp)).differentiableAt, L.fderiv]
    exact congrArg L (periodicPartial_star_char3 j k x)
  have key (L : ℂ →L[ℝ] ℝ) (ψ : C(Torus3, ℂ)) (v : Lp ℝ p lebesgueTorus3CZ) :
      L (∫ x, ψ x * (v x : ℂ) ∂lebesgueTorus3CZ) = ∫ x, L (ψ x) * v x ∂lebesgueTorus3CZ := by
    have hi : Integrable (fun x => (v x : ℂ)) lebesgueTorus3CZ :=
      Complex.ofRealCLM.integrable_comp ((Lp.memLp v).integrable Fact.out)
    rw [← L.integral_comp_comm (hi.bdd_mul ψ.continuous.aestronglyMeasurable (.of_forall ψ.norm_coe_le_norm))]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change L (ψ x * (v x : ℂ)) = L (ψ x) * v x
    rw [mul_comm (ψ x), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  have he (L : ℂ →L[ℝ] ℝ) : L (A * physicalFourierMoment p k u) = L (-physicalFourierMoment p k g) := by
    rw [physicalFourierMoment, periodicComplexTest_apply, periodicComplexTest_apply, map_neg, ← integral_const_mul]
    simp only [← mul_assoc]
    exact (key L (A • φ) u).trans (by
      have ht := h (L ∘ φ) (L.contDiff.comp hs)
      rw [hd] at ht
      exact ht.trans (congrArg Neg.neg (key L φ g).symm))
  have hh : A * physicalFourierMoment p k u = -physicalFourierMoment p k g := Complex.ext (he Complex.reCLM) (he Complex.imCLM)
  change -(Complex.I * k j) * _ = -_ at hh
  simpa only [neg_mul, neg_inj] using hh.symm

theorem eq_zero_of_physicalFourierMoment [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ⊤)
    {u : Lp ℝ p lebesgueTorus3CZ} (hu : ∀ k, physicalFourierMoment p k u = 0) : u = 0 := by
  let f := fun x : Torus3 => (u x : ℂ)
  have hmem : MemLp f p haarTorus3 :=
    ((Lp.memLp u).mono_measure haarTorus3_le_lebesgueTorus3CZ).ofReal
  have hunit := hmem.comp_measurePreserving measurePreserving_unitToTorus3
  have hz (k) : UnitAddTorus.mFourierCoeff (f ∘ unitToTorus3) k = 0 := by
    have h0 := hu k
    simp only [physicalFourierMoment, periodicComplexTest_apply, ContinuousMap.star_apply, char3C_apply,
      lebesgueTorus3CZ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)^3)] at h0
    have hzero := (smul_eq_zero.mp h0).resolve_left (by positivity)
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp only [UnitAddTorus.mFourier_neg, ← char3_comp_unitToTorus3, smul_eq_mul, Function.comp_apply]
    exact (measurePreserving_unitToTorus3.integral_comp
      unitToTorus3.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x => conj (char3 k x) * f x)).trans hzero
  have hlim := UnitAddTorus.tendsto_eLpNorm_rectBoxSum hp ht hunit
  simp only [UnitAddTorus.rectBoxSum_apply, hz, zero_mul, Finset.sum_const_zero, zero_sub] at hlim
  have he : eLpNorm (f ∘ unitToTorus3) p volume = 0 := by
    simpa only [← Pi.neg_def, eLpNorm_neg] using (tendsto_nhds_unique tendsto_const_nhds hlim)
  rw [eLpNorm_comp_measurePreserving hmem.aestronglyMeasurable measurePreserving_unitToTorus3] at he
  have hae := (eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne').mp he
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ℝ p lebesgueTorus3CZ).symm
  apply Measure.ae_smul_measure
  filter_upwards [hae] with x hx
  exact_mod_cast (show (u x : ℂ) = 0 from hx)

theorem negHalfLaplacianCLM_injective (hp : 1 < p) (ht : p ≠ ⊤) :
    Function.Injective (negHalfLaplacianCLM hp ht) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  apply (injective_iff_map_eq_zero _).2
  intro u hu
  have hu' : -(1/2 : ℝ) • ∑ i : Fin 3, u.val.d2 i i = 0 := by
    rw [← negHalfLaplacianCLM_apply, hu]; rfl
  have hsum : ∑ i : Fin 3, u.val.d2 i i = 0 := (smul_eq_zero.mp hu').resolve_left (by norm_num)
  have hmean : integralTorus3CLM p ht u.val.toLp = 0 := u.property
  have hcoeff (k) : physicalFourierMoment p k u.val.toLp = 0 := by
    by_cases hk : k = 0
    · subst k
      rw [physicalFourierMoment, periodicComplexTest_apply]
      simp only [ContinuousMap.star_apply, char3C_apply, char3, Pi.zero_apply, fourier_zero,
        Finset.prod_const_one, star_one, one_mul, integral_complex_ofReal]
      rw [← integralTorus3CLM_apply p ht, hmean, Complex.ofReal_zero]
    · have he := congrArg (physicalFourierMoment p k) hsum
      simp only [map_sum, map_zero] at he
      simp_rw [(u.val.hasDeriv2 _ _).fourierMoment, (u.val.hasDeriv1 _).fourierMoment] at he
      have hterm (i : Fin 3) : Complex.I * (k i : ℂ) *
          (Complex.I * (k i : ℂ) * physicalFourierMoment p k u.val.toLp) =
          -(k i : ℂ)^2 * physicalFourierMoment p k u.val.toLp := by
        linear_combination ((k i : ℂ)^2 * physicalFourierMoment p k u.val.toLp) * Complex.I_sq
      simp_rw [hterm] at he
      rw [← Finset.sum_mul, Finset.sum_neg_distrib] at he
      have hfreq : (∑ i, (k i : ℂ)^2) ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
        have hpos : 0 < ∑ i, (k i : ℝ)^2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩
        exact_mod_cast hpos.ne'
      exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hfreq)
  have h0 := eq_zero_of_physicalFourierMoment hp ht hcoeff
  have h1 (i : Fin 3) : u.val.d1 i = 0 := eq_zero_of_physicalFourierMoment hp ht fun k => by
    rw [(u.val.hasDeriv1 i).fourierMoment, hcoeff, mul_zero]
  have h2 (i j : Fin 3) : u.val.d2 i j = 0 := eq_zero_of_physicalFourierMoment hp ht fun k => by
    rw [(u.val.hasDeriv2 i j).fourierMoment, h1, map_zero, mul_zero]
  apply Subtype.ext
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext h0 (Prod.ext (WithLp.ofLp_injective 2 (funext h1))
    (WithLp.ofLp_injective 2 (funext fun i => funext (h2 i))))

def physicalMode (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin 3 → ℤ) : Lp ℂ p lebesgueTorus3CZ :=
  ContinuousMap.toLp p lebesgueTorus3CZ ℂ (char3C k)

def physicalRealMode (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin 3 → ℤ) (a : ℂ) :
    Lp ℝ p lebesgueTorus3CZ := Complex.reCLM.compLp (a • physicalMode p k)

theorem coeFn_physicalRealMode (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin 3 → ℤ) (a : ℂ) :
    physicalRealMode p k a =ᵐ[lebesgueTorus3CZ] fun x => (char3 k x * a).re := by
  filter_upwards [Complex.reCLM.coeFn_compLp (a • physicalMode p k), Lp.coeFn_smul a (physicalMode p k),
    ContinuousMap.coeFn_toLp (p := p) lebesgueTorus3CZ (𝕜 := ℂ) (char3C k)] with x hx hy hz
  change (Complex.reCLM.compLp _) x = _
  rw [hx, hy]
  change (a * physicalMode p k x).re = _
  change (a * ContinuousMap.toLp p lebesgueTorus3CZ ℂ (char3C k) x).re = _
  rw [hz, char3C_apply, mul_comm a]

theorem hasWeakPeriodicDerivLp_physicalRealMode (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Fin 3 → ℤ) (a : ℂ) (j : Fin 3) :
    HasWeakPeriodicDerivLp Fact.out (physicalRealMode p k a)
      (physicalRealMode p k (Complex.I * k j * a)) j := by
  let b := Complex.I * k j * a
  have hH : HasWeakPeriodicDeriv (smulCharLp k a) (smulCharLp k b) j :=
    fourierCoeff3_hasWeakPeriodicDeriv.mpr fun n => by
      simp only [fourierCoeff3_smulCharLp]
      split_ifs with h
      · subst n; rfl
      · rw [smul_zero]
  intro φ hφ
  have htest := hH (Complex.ofReal ∘ φ) (Complex.ofRealCLM.contDiff.comp hφ)
  have hd : periodicPartial j (Complex.ofReal ∘ φ) = Complex.ofReal ∘ periodicPartialReal j φ := by
    funext x
    let t : Fin 3 → ℝ := fun i => (x i).out
    change fderiv ℝ (Complex.ofRealCLM ∘ (φ ∘ torusLift)) t _ = _
    rw [fderiv_comp t Complex.ofRealCLM.differentiableAt (hφ.differentiable (by simp)).differentiableAt,
      Complex.ofRealCLM.fderiv]
    rfl
  rw [hd] at htest
  have hkey (ψ : C(Torus3, ℝ)) (c : ℂ) :
      (∫ x, (ψ x : ℂ) • smulCharLp k c x ∂haarTorus3).re =
      ∫ x, ψ x * (char3 k x * c).re ∂haarTorus3 := by
    have hi := ((Lp.memLp (smulCharLp k c)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul
      (Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable
      (.of_forall fun x => (Complex.norm_real (ψ x)) ▸ ψ.norm_coe_le_norm x)
    refine (Complex.reCLM.integral_comp_comm hi).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [coeFn_smulCharLp k c] with x hx
    change ((ψ x : ℂ) * smulCharLp k c x).re = _
    simp [hx, smul_eq_mul]
  let ψ : C(Torus3, ℝ) := ⟨_, continuous_periodicPartialReal hφ j⟩
  let ψ₀ : C(Torus3, ℝ) := ⟨_, continuous_of_contDiff_torusLift hφ⟩
  have htest' := congrArg Complex.re htest
  have he : (∫ x, ψ x * (char3 k x * a).re ∂haarTorus3) =
      -(∫ x, ψ₀ x * (char3 k x * b).re ∂haarTorus3) :=
    (hkey ψ a).symm.trans (htest'.trans (congrArg Neg.neg (hkey ψ₀ b)))
  have hc (P : Torus3 → ℝ) (c : ℂ) :
      (∫ x, P x • physicalRealMode p k c x ∂lebesgueTorus3CZ) =
      (ENNReal.ofReal ((2*Real.pi)^3)).toReal * (∫ x, P x * (char3 k x*c).re ∂haarTorus3) := by
    calc
      _ = ∫ x, P x * (char3 k x*c).re ∂lebesgueTorus3CZ := by
        apply integral_congr_ae
        filter_upwards [coeFn_physicalRealMode p k c] with x hx using congrArg (P x * ·) hx
      _ = _ := integral_smul_measure _ _
  rw [hc, hc]
  change _ * (∫ x, ψ x * (char3 k x * a).re ∂haarTorus3) = _
  rw [he, mul_neg]
  rfl

def latticeFrequency3 (k : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (k i : ℝ)

theorem norm_sq_latticeFrequency3 (k : Fin 3 → ℤ) : ‖latticeFrequency3 k‖^2 = freqSq k :=
  EuclideanSpace.real_norm_sq_eq _

theorem regularizedFreqSq_latticeFrequency3 {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    regularizedFreqSq (latticeFrequency3 k) = freqSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hh : (1 : ℝ) ≤ ‖latticeFrequency3 k‖ :=
    (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans
      (by simpa [latticeFrequency3, Real.norm_eq_abs] using PiLp.norm_apply_le (latticeFrequency3 k) i)
  rw [regularizedFreqSq_eq (by linarith), norm_sq_latticeFrequency3]

def poissonModeCoeff (k : Fin 3 → ℤ) : ℂ := ((2 / freqSq k : ℝ) : ℂ)
def derivModeCoeff (j : Fin 3) (k : Fin 3 → ℤ) : ℂ := Complex.I * k j

section PoissonMultipliers

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem weightedCharPolyLp_single (m : (Fin 3 → ℤ) → ℂ) (k : Fin 3 → ℤ) (z : ℂ) :
    weightedCharPolyLp p m (Finsupp.single k z) = (z * m k) • physicalMode p k := by
  simp [weightedCharPolyLp, weightedCharPoly, physicalMode, smul_smul]

theorem torusMihlinMultiplierCLM_mode (hp : 1 < p) (ht : p ≠ ⊤)
    (m : EuclideanSpace ℝ (Fin 3) → ℂ) (hm : ContDiffOn ℝ ∞ m {0}ᶜ)
    {A : ℝ≥0} (hA : ∀ k ≤ 2, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    (k : Fin 3 → ℤ) (z : ℂ) :
    torusMihlinMultiplierCLM p m (z • physicalMode p k) =
      ((if k = 0 then 0 else m (latticeFrequency3 k)) * z) • physicalMode p k := by
  simpa only [weightedCharPolyLp_single, Pi.one_apply, one_mul, mul_one, latticeFrequency3, mul_comm z] using
    torusMihlinMultiplierCLM_poly p m hm hA hp ht (Finsupp.single k z)

def poissonValueL : Lp ℂ p lebesgueTorus3CZ →L[ℝ] Lp ℝ p lebesgueTorus3CZ :=
  Complex.reCLM.compLpL p lebesgueTorus3CZ ∘L
    (torusMihlinMultiplierCLM p inverseLaplacianSymbol3).restrictScalars ℝ

def poissonFirstL (j : Fin 3) : Lp ℂ p lebesgueTorus3CZ →L[ℝ] Lp ℝ p lebesgueTorus3CZ :=
  Complex.reCLM.compLpL p lebesgueTorus3CZ ∘L
    (torusMihlinMultiplierCLM p (inverseGradientSymbol3 j)).restrictScalars ℝ

def poissonSecondL (i j : Fin 3) : Lp ℂ p lebesgueTorus3CZ →L[ℝ] Lp ℝ p lebesgueTorus3CZ :=
  Complex.reCLM.compLpL p lebesgueTorus3CZ ∘L ((-2 : ℂ) •
    torusMihlinMultiplierCLM p (TauCeti.hessianSymbol (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1))).restrictScalars ℝ

theorem poissonValueL_mode (hp : 1 < p) (ht : p ≠ ⊤) (k : Fin 3 → ℤ) (z : ℂ) :
    poissonValueL p (z • physicalMode p k) = physicalRealMode p k (poissonModeCoeff k * z) := by
  obtain ⟨A, hA⟩ := mihlin_inverseLaplacianSymbol3.2
  change Complex.reCLM.compLp (torusMihlinMultiplierCLM p _ _) = _
  rw [torusMihlinMultiplierCLM_mode p hp ht _ mihlin_inverseLaplacianSymbol3.1.contDiffOn hA]
  by_cases hk : k = 0
  · simp [hk, poissonModeCoeff, freqSq, physicalRealMode]
  · simp [hk, inverseLaplacianSymbol3, regularizedFreqSq_latticeFrequency3 hk, poissonModeCoeff, physicalRealMode]

theorem poissonFirstL_mode (hp : 1 < p) (ht : p ≠ ⊤) (j : Fin 3) (k : Fin 3 → ℤ) (z : ℂ) :
    poissonFirstL p j (z • physicalMode p k) =
      physicalRealMode p k (derivModeCoeff j k * (poissonModeCoeff k * z)) := by
  obtain ⟨A, hA⟩ := (mihlin_inverseGradientSymbol3 j).2
  change Complex.reCLM.compLp (torusMihlinMultiplierCLM p _ _) = _
  rw [torusMihlinMultiplierCLM_mode p hp ht _ (mihlin_inverseGradientSymbol3 j).1.contDiffOn hA]
  by_cases hk : k = 0
  · simp [hk, derivModeCoeff, physicalRealMode]
  · simp only [hk, ↓reduceIte, inverseGradientSymbol3, regularizedFreqSq_latticeFrequency3 hk,
      derivModeCoeff, poissonModeCoeff, physicalRealMode]
    congr 2
    change Complex.I * ↑(2 * (k j : ℝ) / freqSq k) * z = _
    push_cast
    ring

theorem poissonSecondL_mode (hp : 1 < p) (ht : p ≠ ⊤) (i j : Fin 3) (k : Fin 3 → ℤ) (z : ℂ) :
    poissonSecondL p i j (z • physicalMode p k) =
      physicalRealMode p k (derivModeCoeff j k * (derivModeCoeff i k * (poissonModeCoeff k * z))) := by
  let v := EuclideanSpace.single (𝕜 := ℝ) i 1
  let w := EuclideanSpace.single (𝕜 := ℝ) j 1
  obtain ⟨A, hA⟩ := mihlin_hessianSymbol3 v w
  change Complex.reCLM.compLp ((-2 : ℂ) • torusMihlinMultiplierCLM p (TauCeti.hessianSymbol v w) _) = _
  rw [torusMihlinMultiplierCLM_mode p hp ht _ (contDiffOn_hessianSymbol3 v w) hA, smul_smul]
  by_cases hk : k = 0
  · simp [hk, derivModeCoeff, physicalRealMode]
  · simp only [hk, ↓reduceIte, TauCeti.hessianSymbol_apply, v, w, EuclideanSpace.inner_single_right,
      norm_sq_latticeFrequency3, derivModeCoeff, poissonModeCoeff, physicalRealMode]
    congr 2
    simp only [RCLike.conj_to_real, one_mul]
    change (-2 : ℂ) * (↑((k i : ℝ) * (k j : ℝ) / freqSq k) * z) = _
    push_cast
    linear_combination -(k j : ℂ) * k i * (2 / (freqSq k : ℂ)) * z * Complex.I_sq

end PoissonMultipliers

section PoissonSolution

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem mem_closedSubmodule_of_physicalModes (ht : p ≠ ⊤)
    (S : ClosedSubmodule ℝ (Lp ℂ p lebesgueTorus3CZ))
    (hS : ∀ k (z : ℂ), z • physicalMode p k ∈ S) (f : Lp ℂ p lebesgueTorus3CZ) : f ∈ S := by
  apply S.isClosed.closure_subset_iff.mpr _ ((denseRange_weightedCharPolyLp_one p ht) f)
  rintro _ ⟨c, rfl⟩
  change weightedCharPolyLp p 1 c ∈ S
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | single k z => rw [weightedCharPolyLp_single, Pi.one_apply, mul_one]; exact hS k z

theorem physicalRealMode_zeroFreq (z : ℂ) :
    physicalRealMode p 0 z = Lp.const p lebesgueTorus3CZ z.re := by
  apply Lp.ext
  filter_upwards [coeFn_physicalRealMode p 0 z, Lp.coeFn_const p lebesgueTorus3CZ z.re] with x hx hy
  simp_all [char3]

theorem integral_physicalRealMode (ht : p ≠ ⊤) (k : Fin 3 → ℤ) (z : ℂ) :
    integralTorus3CLM p ht (physicalRealMode p k z) =
      (2*Real.pi)^3 * (if k = 0 then z.re else 0) := by
  have hmode : (∫ x, char3 k x ∂haarTorus3) = if k = 0 then 1 else 0 := by
    simpa [char3, eq_comm] using integral_char3_conj_mul 0 k
  rw [integralTorus3CLM_apply, integral_congr_ae (coeFn_physicalRealMode p k z),
    lebesgueTorus3CZ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)^3)]
  have hi : Integrable (fun x => char3 k x * z) haarTorus3 :=
    ((continuous_char3 k).mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := Complex.reCLM.integral_comp_comm hi
  change (∫ x, (char3 k x * z).re ∂haarTorus3) = (∫ x, char3 k x * z ∂haarTorus3).re at he
  rw [he, integral_mul_const, hmode]
  split_ifs <;> simp

theorem poissonSolution_hasDeriv1 (hp : 1 < p) (ht : p ≠ ⊤) (f : Lp ℂ p lebesgueTorus3CZ) (i : Fin 3) :
    HasWeakPeriodicDerivLp hp.le (poissonValueL p f) (poissonFirstL p i f) i := by
  apply (mem_periodicWeakGraph p _ _ _ _).mp
  apply mem_closedSubmodule_of_physicalModes ht
  intro k z
  apply (mem_periodicWeakGraph p _ _ _ _).mpr
  rw [poissonValueL_mode p hp ht, poissonFirstL_mode p hp ht]
  exact hasWeakPeriodicDerivLp_physicalRealMode p k _ i

theorem poissonSolution_hasDeriv2 (hp : 1 < p) (ht : p ≠ ⊤) (f : Lp ℂ p lebesgueTorus3CZ) (i j : Fin 3) :
    HasWeakPeriodicDerivLp hp.le (poissonFirstL p i f) (poissonSecondL p i j f) j := by
  apply (mem_periodicWeakGraph p _ _ _ _).mp
  apply mem_closedSubmodule_of_physicalModes ht
  intro k z
  apply (mem_periodicWeakGraph p _ _ _ _).mpr
  rw [poissonFirstL_mode p hp ht, poissonSecondL_mode p hp ht]
  exact hasWeakPeriodicDerivLp_physicalRealMode p k _ j

theorem integral_poissonValueL (hp : 1 < p) (ht : p ≠ ⊤) (f : Lp ℂ p lebesgueTorus3CZ) :
    integralTorus3CLM p ht (poissonValueL p f) = 0 := by
  let L := (integralTorus3CLM p ht).comp (poissonValueL p)
  change f ∈ (⟨L.ker, L.isClosed_ker⟩ : ClosedSubmodule ℝ _)
  apply mem_closedSubmodule_of_physicalModes ht
  intro k z
  change integralTorus3CLM p ht (poissonValueL p _) = 0
  rw [poissonValueL_mode p hp ht, integral_physicalRealMode ht]
  split_ifs with hk
  · simp [hk, poissonModeCoeff, freqSq]
  · simp

def physicalRealModeL (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin 3 → ℤ) : ℂ →L[ℝ] Lp ℝ p lebesgueTorus3CZ :=
  Complex.reCLM.compLpL p lebesgueTorus3CZ ∘L
    ((1 : ℂ →L[ℂ] ℂ).smulRight (physicalMode p k)).restrictScalars ℝ

theorem poissonModeCoeff_trace (k : Fin 3 → ℤ) (z : ℂ) :
    -(1 / 2 : ℝ) • ∑ i : Fin 3, derivModeCoeff i k *
      (derivModeCoeff i k * (poissonModeCoeff k * z)) = if k = 0 then 0 else z := by
  by_cases hk : k = 0
  · simp [hk, derivModeCoeff]
  · have hterm (i : Fin 3) : derivModeCoeff i k * (derivModeCoeff i k * (poissonModeCoeff k * z)) =
        -(k i : ℂ)^2 * (poissonModeCoeff k * z) := by
      unfold derivModeCoeff
      linear_combination ((k i : ℂ)^2 * (poissonModeCoeff k * z)) * Complex.I_sq
    have hfreq : freqSq k ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
      exact (Finset.sum_pos' (fun j _ => sq_nonneg (k j : ℝ))
        ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩).ne'
    simp_rw [hterm]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, Complex.real_smul]
    have hs : (∑ i : Fin 3, (k i : ℂ)^2) = (freqSq k : ℂ) := by push_cast [freqSq]; rfl
    simp only [hk, ↓reduceIte]
    rw [hs, poissonModeCoeff]
    push_cast
    field_simp [show (freqSq k : ℂ) ≠ 0 by exact_mod_cast hfreq]

theorem poissonSolution_trace (hp : 1 < p) (ht : p ≠ ⊤) (f : Lp ℂ p lebesgueTorus3CZ) :
    -(1/2 : ℝ) • ∑ i : Fin 3, poissonSecondL p i i f =
      Complex.reCLM.compLp f -
        Lp.const p lebesgueTorus3CZ (integralTorus3CLM p ht (Complex.reCLM.compLp f) / (2*Real.pi)^3) := by
  let R := Complex.reCLM.compLpL p lebesgueTorus3CZ
  let B := -(1/2 : ℝ) • ∑ i : Fin 3, poissonSecondL p i i
  let M := (Lp.constL p lebesgueTorus3CZ ℝ) ∘L
    (((2*Real.pi)^3)⁻¹ • (integralTorus3CLM p ht ∘L R))
  let D := B - (R - M)
  have key : f ∈ (⟨D.ker, D.isClosed_ker⟩ : ClosedSubmodule ℝ _) := by
    apply mem_closedSubmodule_of_physicalModes ht
    intro k z
    change D (z • physicalMode p k) = 0
    simp only [D, B, M, sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Lp.constL_apply]
    change -(1/2 : ℝ) • ∑ i, poissonSecondL p i i (z • physicalMode p k) -
      (physicalRealMode p k z - Lp.const p lebesgueTorus3CZ
        (((2*Real.pi)^3)⁻¹ * integralTorus3CLM p ht (physicalRealMode p k z))) = 0
    rw [integral_physicalRealMode ht, inv_mul_cancel_left₀ (by positivity : (2*Real.pi)^3 ≠ 0)]
    simp_rw [poissonSecondL_mode p hp ht]
    change -(1/2 : ℝ) • ∑ i, physicalRealModeL p k _ - _ = 0
    rw [← map_sum, ← map_smul]
    have htrace := congrArg (physicalRealModeL p k) (poissonModeCoeff_trace k z)
    apply sub_eq_zero.mpr
    refine htrace.trans ?_
    by_cases hk : k = 0
    · simp [hk, physicalRealMode_zeroFreq]
    · simp only [hk, ↓reduceIte, map_zero, sub_zero]
      change Complex.reCLM.compLpL p lebesgueTorus3CZ (z • physicalMode p k) = Complex.reCLM.compLp (z • physicalMode p k)
      exact Lp.ext ((Complex.reCLM.coeFn_compLpL (z • physicalMode p k)).trans
        (Complex.reCLM.coeFn_compLp' (z • physicalMode p k)).symm)
  change D f = 0 at key
  simp only [D, B, M, sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Lp.constL_apply,
    sub_eq_zero] at key
  change -(1/2 : ℝ) • ∑ i : Fin 3, poissonSecondL p i i f = R f - _
  have hc : (integralTorus3CLM p ht (R f)) / (2*Real.pi)^3 = ((2*Real.pi)^3)⁻¹ • integralTorus3CLM p ht (R f) := div_eq_inv_mul ..
  change _ = R f - Lp.const p lebesgueTorus3CZ (integralTorus3CLM p ht (R f) / (2*Real.pi)^3)
  rw [hc]
  exact key

end PoissonSolution

theorem exists_poisson_preimage (hp : 1 < p) (ht : p ≠ ⊤) (g : Lp0Torus3 p hp.le ht) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ∃ u : PeriodicW2p0 p hp ht, negHalfLaplacianCLM hp ht u = g ∧
      ∀ i, u.val.d1 i = poissonFirstL p i (Complex.ofRealCLM.compLp g.val) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let f := Complex.ofRealCLM.compLp g.val
  have hf : Complex.reCLM.compLp f = g.val := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g.val] with x hx hy
    rw [hx, hy]
    rfl
  let u : PeriodicW2p p hp ht :=
    ⟨WithLp.toLp 2 (poissonValueL p f, WithLp.toLp 2 (fun i => poissonFirstL p i f),
        WithLp.toLp 2 (fun i j => poissonSecondL p i j f)), by
      change _ ∈ periodicW2pClosed p
      simp only [periodicW2pClosed, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf, mem_periodicWeakGraph]
      exact ⟨poissonSolution_hasDeriv1 hp ht f, poissonSolution_hasDeriv2 hp ht f⟩⟩
  let u₀ : PeriodicW2p0 p hp ht := ⟨u, integral_poissonValueL hp ht f⟩
  refine ⟨u₀, Subtype.ext ?_, fun _ => rfl⟩
  rw [negHalfLaplacianCLM_apply]
  change -(1/2 : ℝ) • ∑ i : Fin 3, poissonSecondL p i i f = g.val
  have hg : integralTorus3CLM p ht g.val = 0 := g.property
  rw [poissonSolution_trace hp ht, hf, hg, zero_div, map_zero, sub_zero]

theorem negHalfLaplacianCLM_surjective (hp : 1 < p) (ht : p ≠ ⊤) :
    Function.Surjective (negHalfLaplacianCLM hp ht) := fun g =>
  (exists_poisson_preimage hp ht g).imp fun _ h => h.1

def negHalfLaplacianCLE (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    PeriodicW2p0 p hp1 hp_top ≃L[ℝ] Lp0Torus3 p hp1.le hp_top :=
  ContinuousLinearEquiv.ofBijective (negHalfLaplacianCLM hp1 hp_top)
    (LinearMap.ker_eq_bot.mpr (negHalfLaplacianCLM_injective hp1 hp_top))
    (LinearMap.range_eq_top.mpr (negHalfLaplacianCLM_surjective hp1 hp_top))

theorem negHalfLaplacianCLE_apply (hp1 : 1 < p) (hp_top : p ≠ ⊤) (u : PeriodicW2p0 p hp1 hp_top) :
    (negHalfLaplacianCLE hp1 hp_top u).val = -(1/2 : ℝ) • ∑ i : Fin 3, u.val.d2 i i :=
  negHalfLaplacianCLM_apply hp1 hp_top u

theorem volume_eq_lebesgueTorus3CZ : (volume : Measure Torus3) = lebesgueTorus3CZ := by
  rw [volume_pi]
  apply Measure.pi_eq
  intro s hs
  simp only [lebesgueTorus3CZ, haarTorus3, smul_apply, Measure.pi_pi, AddCircle.volume_eq_smul_haarAddCircle,
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi)]

def torusCube (a : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun i => Set.Ioc (a i) (a i + 2 * Real.pi)

theorem measurePreserving_torusLift_cube (a : Fin 3 → ℝ) :
    MeasurePreserving torusLift (volume.restrict (torusCube a)) lebesgueTorus3CZ := by
  rw [← volume_eq_lebesgueTorus3CZ, volume_pi, torusCube, Measure.restrict_pi_pi, volume_pi]
  exact measurePreserving_pi _ _ (fun i => AddCircle.measurePreserving_mk (2*Real.pi) (a i))

def coulombRadius3 (x : Torus3) : ℝ := Real.sqrt (∑ i, ‖x i‖^2)

theorem continuous_coulombRadius3 : Continuous coulombRadius3 := by
  unfold coulombRadius3
  fun_prop

theorem coulombRadius3_even (x : Torus3) : coulombRadius3 (-x) = coulombRadius3 x := by
  simp [coulombRadius3]

theorem coulombRadius3_torusLift {x : Fin 3 → ℝ} (hx : x ∈ torusCube (fun _ => -Real.pi)) :
    coulombRadius3 (torusLift x) = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ := by
  have he (i : Fin 3) : ‖torusLift x i‖ = |x i| := by
    apply (AddCircle.norm_coe_eq_abs_iff _ two_pi_ne_zero).2
    have hi := hx i (Set.mem_univ i)
    change -Real.pi < x i ∧ x i ≤ -Real.pi + 2*Real.pi at hi
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_le]
    constructor <;> linarith
  unfold coulombRadius3
  simp only [he, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]

def coulombRadialCutoff : ContDiffBump (0 : ℝ) :=
  ⟨(Real.pi/4)^2, (3*Real.pi/8)^2, by positivity, by nlinarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos]⟩

def localizedCoulomb3 (x : Torus3) : ℝ :=
  coulombRadialCutoff ((coulombRadius3 x)^2) / coulombRadius3 x

theorem localizedCoulomb3_even (x : Torus3) : localizedCoulomb3 (-x) = localizedCoulomb3 x := by
  simp only [localizedCoulomb3, coulombRadius3_even]

theorem localizedCoulomb3_nonneg (x : Torus3) : 0 ≤ localizedCoulomb3 x :=
  div_nonneg coulombRadialCutoff.nonneg (Real.sqrt_nonneg _)

theorem measurable_localizedCoulomb3 : Measurable localizedCoulomb3 :=
  (coulombRadialCutoff.continuous.measurable.comp (continuous_coulombRadius3.measurable.pow_const 2)).div
    continuous_coulombRadius3.measurable

theorem localizedCoulomb3_eq_inv {x : Torus3} (hx : coulombRadius3 x ≤ Real.pi/4) :
    localizedCoulomb3 x = (coulombRadius3 x)⁻¹ := by
  have hpos : 0 ≤ coulombRadius3 x := Real.sqrt_nonneg _
  have he : coulombRadialCutoff ((coulombRadius3 x)^2) = 1 := by
    apply coulombRadialCutoff.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [Real.pi_pos]) hx
  simp [localizedCoulomb3, he]

theorem localizedCoulomb3_eq_zero {x : Torus3} (hx : 3*Real.pi/8 ≤ coulombRadius3 x) :
    localizedCoulomb3 x = 0 := by
  have he : coulombRadialCutoff ((coulombRadius3 x)^2) = 0 := by
    apply coulombRadialCutoff.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [Real.pi_pos]) hx
  simp [localizedCoulomb3, he]

theorem localizedCoulomb3_memLp {r : ℝ≥0∞} (hr : 1 ≤ r) (hr3 : r < 3) :
    MemLp localizedCoulomb3 r lebesgueTorus3CZ := by
  let Q := torusCube (fun _ => -Real.pi)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hpres := measurePreserving_torusLift_cube (fun _ => -Real.pi)
  have h3 : r.toReal < 3 := by
    simpa using (ENNReal.toReal_strict_mono (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hr3)
  have hc : Q ⊆ Metric.ball 0 (Real.pi + 1) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖x‖ ≤ Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun i => by
      have hi := hx i (Set.mem_univ i)
      change -Real.pi < x i ∧ x i ≤ -Real.pi + 2*Real.pi at hi
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hi.1.le, by linarith [hi.2]⟩
    linarith
  have hkernel : IntegrableOn (fun x : Fin 3 → ℝ => ‖x‖ ^ (-r.toReal)) Q volume := by
    apply IntegrableOn.mono_set _ hc
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := r.toReal) (by simp)
    · simpa using h3
    · filter_upwards with x
      simp [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  rw [← hpres.map_eq]
  apply (memLp_map_measure_iff measurable_localizedCoulomb3.aestronglyMeasurable hpres.aemeasurable).2
  apply (integrable_norm_rpow_iff (measurable_localizedCoulomb3.comp hpres.measurable).aestronglyMeasurable
    (zero_lt_one.trans_le hr).ne' (ne_top_of_lt hr3)).1
  apply hkernel.mono' ((measurable_localizedCoulomb3.comp hpres.measurable).norm.pow_const _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hQ] with x hx
  change ‖‖localizedCoulomb3 (torusLift x)‖ ^ r.toReal‖ ≤ ‖x‖ ^ (-r.toReal)
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (localizedCoulomb3_nonneg _) _),
    Real.norm_of_nonneg (localizedCoulomb3_nonneg _), Real.rpow_neg (norm_nonneg x), ← Real.inv_rpow (norm_nonneg x)]
  apply Real.rpow_le_rpow (localizedCoulomb3_nonneg _) _ ENNReal.toReal_nonneg
  unfold localizedCoulomb3
  rw [coulombRadius3_torusLift hx]
  by_cases hzero : x = 0
  · simp [hzero]
  have hle : ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) i
  exact (div_le_div_of_nonneg_right coulombRadialCutoff.le_one (norm_nonneg _)).trans
    (by rw [one_div]; exact inv_anti₀ (norm_pos_iff.mpr hzero) hle)

abbrev invNegHalfLaplacianCLM (hp1 : 1 < p) (ht : p ≠ ⊤) :
    Lp0Torus3 p hp1.le ht →L[ℝ] PeriodicW2p0 p hp1 ht :=
  (negHalfLaplacianCLE hp1 ht).symm.toContinuousLinearMap

section MeanZeroMultipliers
variable (hp : 1 < p) (ht : p ≠ ⊤)

def poissonValue0L : Lp0Torus3 p hp.le ht →L[ℝ] Lp0Torus3 p hp.le ht := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  let T := (PeriodicW2p0Submodule p hp ht).subtypeL ∘L invNegHalfLaplacianCLM hp ht
  exact ((W2pAmbient.valueL p ∘L (PeriodicW2pSubmodule p hp ht).subtypeL) ∘L T).codRestrict _
    fun u => (invNegHalfLaplacianCLM hp ht u).property

def poissonFirst0L (i : Fin 3) : Lp0Torus3 p hp.le ht →L[ℝ] Lp0Torus3 p hp.le ht := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  let T := (PeriodicW2pSubmodule p hp ht).subtypeL ∘L (PeriodicW2p0Submodule p hp ht).subtypeL ∘L invNegHalfLaplacianCLM hp ht
  refine (W2pAmbient.firstL p i ∘L T).codRestrict _ fun u => ?_
  let v := (invNegHalfLaplacianCLM hp ht u).val
  change integralTorus3CLM p ht (v.d1 i) = 0
  rw [integralTorus3CLM_apply]
  exact (v.hasDeriv1 i).integral_eq_zero

def poissonSecond0L (i j : Fin 3) : Lp0Torus3 p hp.le ht →L[ℝ] Lp0Torus3 p hp.le ht := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  let T := (PeriodicW2pSubmodule p hp ht).subtypeL ∘L (PeriodicW2p0Submodule p hp ht).subtypeL ∘L invNegHalfLaplacianCLM hp ht
  refine (W2pAmbient.secondL p i j ∘L T).codRestrict _ fun u => ?_
  let v := (invNegHalfLaplacianCLM hp ht u).val
  change integralTorus3CLM p ht (v.d2 i j) = 0
  rw [integralTorus3CLM_apply]
  exact (v.hasDeriv2 i j).integral_eq_zero
end MeanZeroMultipliers

theorem invNegHalfLaplacian_fourierMoment {hp : 1 < p} {ht : p ≠ ⊤}
    (f : Lp0Torus3 p hp.le ht) (k : Fin 3 → ℤ) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    physicalFourierMoment p k ((invNegHalfLaplacianCLM hp ht f).val.toLp) =
      if k = 0 then 0 else (2/(freqSq k : ℂ)) * physicalFourierMoment p k f.val := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let u := invNegHalfLaplacianCLM hp ht f
  by_cases hk : k = 0
  · subst k
    have h0 : integralTorus3CLM p ht u.val.toLp = 0 := u.property
    simp only [↓reduceIte,physicalFourierMoment,periodicComplexTest_apply,ContinuousMap.star_apply,
      char3C_apply,char3,Pi.zero_apply,fourier_zero,Finset.prod_const_one,star_one,one_mul,integral_complex_ofReal]
    rw [← integralTorus3CLM_apply p ht,h0,Complex.ofReal_zero]
  · simp only [hk, ↓reduceIte]
    have he : negHalfLaplacianCLE hp ht u = f := (negHalfLaplacianCLE hp ht).apply_symm_apply f
    have he' := congrArg (fun v : Lp0Torus3 p hp.le ht => physicalFourierMoment p k v.val) he
    change physicalFourierMoment p k (negHalfLaplacianCLE hp ht u).val = physicalFourierMoment p k f.val at he'
    rw [negHalfLaplacianCLE_apply,map_smul,map_sum] at he'
    simp_rw [(u.val.hasDeriv2 _ _).fourierMoment, (u.val.hasDeriv1 _).fourierMoment] at he'
    have hterm (i : Fin 3) : Complex.I * (k i : ℂ) * (Complex.I * (k i : ℂ) * physicalFourierMoment p k u.val.toLp) =
        -(k i : ℂ)^2 * physicalFourierMoment p k u.val.toLp := by
      linear_combination ((k i : ℂ)^2 * physicalFourierMoment p k u.val.toLp) * Complex.I_sq
    simp_rw [hterm] at he'
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,Complex.real_smul] at he'
    have hf : (freqSq k:ℂ) = ∑ i, (k i:ℂ)^2 := by simp [freqSq]
    have hn : (freqSq k : ℂ) ≠ 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
      unfold freqSq
      exact_mod_cast (Finset.sum_pos' (fun j _ => sq_nonneg (k j:ℝ))
        ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (by exact_mod_cast hi)⟩).ne'
    change physicalFourierMoment p k u.val.toLp = _
    rw [← hf] at he'
    push_cast at he'
    field_simp [hn]
    linear_combination 2 * he'

theorem norm_hessian_le_cz (hp : 1 < p) (ht : p ≠ ⊤) :
    ∃ C : ℝ, ∀ u : PeriodicW2p0 p hp ht,
        ∑ i, ∑ j, ‖u.val.d2 i j‖ ≤ C * ‖negHalfLaplacianCLE hp ht u‖ := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let T := (PeriodicW2pSubmodule p hp ht).subtypeL ∘L
    (PeriodicW2p0Submodule p hp ht).subtypeL ∘L invNegHalfLaplacianCLM hp ht
  let D := fun i j => W2pAmbient.secondL p i j ∘L T
  refine ⟨∑ i, ∑ j, ‖D i j‖, fun u => ?_⟩
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have he : T (negHalfLaplacianCLE hp ht u) = u.val.val := by
    simp [T, invNegHalfLaplacianCLM]
  have h := (D i j).le_opNorm (negHalfLaplacianCLE hp ht u)
  simp only [D, ContinuousLinearMap.comp_apply, he] at h
  exact h

/-- The smooth radial profile of the difference between the cutoff and full Newton kernels. -/
def coulombRadialDifference (s : ℝ) : ℝ := (coulombRadialCutoff s - 1) / Real.sqrt s

theorem contDiff_coulombRadialDifference : ContDiff ℝ ∞ coulombRadialDifference := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : ℝ => (0 : ℝ))
    filter_upwards [coulombRadialCutoff.eventuallyEq_one] with t ht
    simp [coulombRadialDifference, ht]
  · rcases lt_or_gt_of_ne hs with hneg | hpos
    · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : ℝ => (0 : ℝ))
      filter_upwards [gt_mem_nhds hneg] with t ht
      simp [coulombRadialDifference, Real.sqrt_eq_zero_of_nonpos ht.le]
    · exact (coulombRadialCutoff.contDiff.contDiffAt.sub contDiffAt_const).div
        (Real.contDiffAt_sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne'

def coulombCutoffLaplacian (r : ℝ) : ℝ :=
  4*r^2 * deriv (deriv coulombRadialDifference) (r^2) + 6 * deriv coulombRadialDifference (r^2)

theorem continuous_coulombCutoffLaplacian : Continuous coulombCutoffLaplacian := by
  have h1 := (contDiff_infty_iff_deriv.mp contDiff_coulombRadialDifference).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  exact ((continuous_const.mul (continuous_pow 2)).mul (h2.continuous.comp (continuous_pow 2))).add
    (continuous_const.mul (h1.continuous.comp (continuous_pow 2)))
/-- Half the regular part of the Laplacian of the cutoff Newton kernel. -/
def coulombRegularSource : C(Torus3, ℝ) :=
  ⟨fun x => (1/2 : ℝ) * coulombCutoffLaplacian (coulombRadius3 x),
    continuous_const.mul (continuous_coulombCutoffLaplacian.comp continuous_coulombRadius3)⟩

theorem lebesgueTorus3CZ_real_univ :
    lebesgueTorus3CZ.real Set.univ = (2*Real.pi)^3 := by
  simp [Measure.real, lebesgueTorus3CZ, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)^3)]

def coulombRegularSource0 : Lp0Torus3 4 (by norm_num) (by norm_num) := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let f := ContinuousMap.toLp 4 lebesgueTorus3CZ ℝ coulombRegularSource
  let I := integralTorus3CLM 4 (by norm_num)
  let V := (2*Real.pi)^3
  refine ⟨f - Lp.const 4 lebesgueTorus3CZ (I f / V), ?_⟩
  change I (f - _) = 0
  rw [map_sub, sub_eq_zero]
  change I f = integralTorus3CLM 4 _ _
  rw [integralTorus3CLM_apply 4 _ (Lp.const 4 lebesgueTorus3CZ _), integral_congr_ae (Lp.coeFn_const 4 lebesgueTorus3CZ _)]
  change I f = ∫ _ : Torus3, I f / V ∂lebesgueTorus3CZ
  rw [integral_const, lebesgueTorus3CZ_real_univ]
  change I f = V * (I f / V)
  field_simp [show V ≠ 0 by positivity]

def coulombPoissonCorrection : PeriodicW2p0 4 (by norm_num) (by norm_num) :=
  invNegHalfLaplacianCLM (by norm_num) (by norm_num) coulombRegularSource0

theorem negHalfLaplacian_coulombPoissonCorrection :
    negHalfLaplacianCLE (by norm_num) (by norm_num) coulombPoissonCorrection = coulombRegularSource0 :=
  (negHalfLaplacianCLE _ _).apply_symm_apply _

def coulombContinuousCorrection : C(Torus3, ℝ) :=
  let g := coulombPoissonCorrection.val.contRep (by norm_num)
  ⟨fun x => (g x + g (-x))/2, (g.continuous.add (g.continuous.comp continuous_neg)).div_const _⟩

def periodicCoulombGreen (x : Torus3) : ℝ :=
  localizedCoulomb3 x + coulombContinuousCorrection x - ∫ y, localizedCoulomb3 y ∂haarTorus3

theorem periodicCoulombGreen_even (x : Torus3) : periodicCoulombGreen (-x) = periodicCoulombGreen x := by
  simp [periodicCoulombGreen, coulombContinuousCorrection, localizedCoulomb3_even, add_comm]

theorem measurable_periodicCoulombGreen : Measurable periodicCoulombGreen :=
  (measurable_localizedCoulomb3.add coulombContinuousCorrection.continuous.measurable).sub measurable_const

theorem periodicCoulombGreen_lower_bound (x : Torus3) :
    -‖coulombContinuousCorrection‖ - (∫ y, localizedCoulomb3 y ∂haarTorus3) ≤ periodicCoulombGreen x := by
  have h := coulombContinuousCorrection.norm_coe_le_norm x
  rw [Real.norm_eq_abs, abs_le] at h
  unfold periodicCoulombGreen
  linarith [localizedCoulomb3_nonneg x]

theorem periodicCoulombGreen_bddBelow :
    ∃ m : ℝ, ∀ᵐ x ∂lebesgueTorus3CZ, m ≤ periodicCoulombGreen x :=
  ⟨_, .of_forall periodicCoulombGreen_lower_bound⟩

theorem periodicCoulombGreen_memLp {r : ℝ≥0∞} (hr : 1 ≤ r) (hr3 : r < 3) :
    MemLp periodicCoulombGreen r lebesgueTorus3CZ := by
  have hg : MemLp (coulombContinuousCorrection : Torus3 → ℝ) r lebesgueTorus3CZ :=
    coulombContinuousCorrection.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact ((localizedCoulomb3_memLp hr hr3).add hg).sub (memLp_const (∫ y, localizedCoulomb3 y ∂haarTorus3))

def periodicCoulombGreenLp1 : Lp ℂ 1 haarTorus3 := by
  have h : MemLp periodicCoulombGreen 1 haarTorus3 := (periodicCoulombGreen_memLp le_rfl (by norm_num)).mono_measure haarTorus3_le_lebesgueTorus3CZ
  exact (h.ofReal (K := ℂ)).toLp (fun x => (periodicCoulombGreen x : ℂ))

structure AdmissiblePairInteraction where
  pot : Torus3 → ℝ
  measurable : Measurable pot
  even : ∀ x, pot (-x) = pot x
  lowerBound : ℝ
  ae_ge : ∀ᵐ x ∂lebesgueTorus3CZ, lowerBound ≤ pot x
  isCoulombOrL3 : (pot =ᵐ[lebesgueTorus3CZ] periodicCoulombGreen) ∨ MemLp pot 3 lebesgueTorus3CZ

namespace AdmissiblePairInteraction

def coulomb : AdmissiblePairInteraction :=
  ⟨periodicCoulombGreen, measurable_periodicCoulombGreen, periodicCoulombGreen_even, _,
    .of_forall periodicCoulombGreen_lower_bound, .inl .rfl⟩

def ofL3 (w : Torus3 → ℝ) (hm : Measurable w) (he : ∀ x, w (-x) = w x) (m : ℝ)
    (hl : ∀ᵐ x ∂lebesgueTorus3CZ, m ≤ w x) (h3 : MemLp w 3 lebesgueTorus3CZ) :
    AdmissiblePairInteraction := ⟨w, hm, he, m, hl, .inr h3⟩

def shifted (w : AdmissiblePairInteraction) (x : Torus3) : ℝ := w.pot x - w.lowerBound

theorem shifted_nonneg (w : AdmissiblePairInteraction) : ∀ᵐ x ∂lebesgueTorus3CZ, 0 ≤ w.shifted x :=
  w.ae_ge.mono fun _ hx => sub_nonneg.mpr hx

theorem pot_even (w : AdmissiblePairInteraction) (x : Torus3) : w.pot (-x) = w.pot x := w.even x

theorem pot_memLp (w : AdmissiblePairInteraction) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr3 : r < 3) :
    MemLp w.pot r lebesgueTorus3CZ :=
  w.isCoulombOrL3.elim (fun he => (periodicCoulombGreen_memLp hr hr3).ae_eq he.symm)
    (fun h => h.mono_exponent hr3.le)

theorem ofL3_pot_memLp (w : Torus3 → ℝ) (hm : Measurable w) (he : ∀ x, w (-x) = w x) (m : ℝ)
    (hl : ∀ᵐ x ∂lebesgueTorus3CZ, m ≤ w x) (h3 : MemLp w 3 lebesgueTorus3CZ) :
    MemLp (ofL3 w hm he m hl h3).pot 3 lebesgueTorus3CZ := h3

end AdmissiblePairInteraction

open scoped Laplacian Distributions

def euclideanCutoffCoulomb (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  coulombRadialCutoff (‖x‖^2) / ‖x‖

def euclideanCoulombDifference (x : EuclideanSpace ℝ (Fin 3)) : ℝ := coulombRadialDifference (‖x‖^2)

theorem contDiff_euclideanCoulombDifference : ContDiff ℝ ∞ euclideanCoulombDifference :=
  contDiff_coulombRadialDifference.comp (contDiff_norm_sq ℝ)

theorem laplacian_euclideanCoulombDifference (x : EuclideanSpace ℝ (Fin 3)) :
    Δ euclideanCoulombDifference x = coulombCutoffLaplacian ‖x‖ := by
  unfold euclideanCoulombDifference
  simpa only [ coulombCutoffLaplacian, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, show (2:ℝ)*3=6 by norm_num] using
    (contDiff_coulombRadialDifference.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).laplacian_comp_norm_sq x

theorem euclideanCutoffCoulomb_decomp (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCutoffCoulomb x = 4*Real.pi * TauCeti.newtonianKernel 3 x + euclideanCoulombDifference x := by
  rw [euclideanCutoffCoulomb, euclideanCoulombDifference, coulombRadialDifference,
    TauCeti.newtonianKernel_three, Real.sqrt_sq (norm_nonneg _)]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [Real.pi_ne_zero, (norm_ne_zero_iff.mpr hx)]
    ring

theorem euclideanCutoffCoulomb_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : 3*Real.pi/8 ≤ ‖x‖) :
    euclideanCutoffCoulomb x = 0 := by
  have hcut : coulombRadialCutoff (‖x‖^2) = 0 := by
    apply coulombRadialCutoff.zero_of_le_dist
    change (3*Real.pi/8)^2 ≤ dist (‖x‖^2) 0
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [Real.pi_pos]) hx
  simp [euclideanCutoffCoulomb, hcut]

theorem coulombCutoffLaplacian_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : 3*Real.pi/8 < ‖x‖) :
    coulombCutoffLaplacian ‖x‖ = 0 := by
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith [Real.pi_pos])
  have he : euclideanCoulombDifference =ᶠ[𝓝 x] (-(4*Real.pi) : ℝ) • TauCeti.newtonianKernel 3 := by
    filter_upwards [(isOpen_lt (continuous_const (y := 3*Real.pi/8)) continuous_norm).mem_nhds hx] with y hy
    have h := euclideanCutoffCoulomb_decomp y
    rw [euclideanCutoffCoulomb_eq_zero hy.le] at h
    change _ = -(4*Real.pi) * _
    linarith
  rw [← laplacian_euclideanCoulombDifference, (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
    InnerProductSpace.laplacian_smul _ (TauCeti.contDiffAt_newtonianKernel 3 hn),
    TauCeti.laplacian_newtonianKernel 3 hn, smul_zero]

theorem integral_euclideanCutoffCoulomb_laplacian (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, Δ φ x * euclideanCutoffCoulomb x) =
      -(4 * Real.pi * φ 0) + ∫ x, φ x * coulombCutoffLaplacian ‖x‖ := by
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) ℝ ⊤ :=
    ⟨φ, hφ, hc, Set.subset_univ _⟩
  have hφ2 := hφ.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hr := contDiff_euclideanCoulombDifference.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hi := (TauCeti.locallyIntegrable_newtonianKernel 3).integrable_smul_left_of_hasCompactSupport
    hφ2.continuous_laplacian hc.laplacian
  have hs := hr.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
  change (∫ x, Δ φ x * euclideanCoulombDifference x) = ∫ x, φ x * Δ euclideanCoulombDifference x at hs
  have hsplit (x : EuclideanSpace ℝ (Fin 3)) :
      Δ φ x * euclideanCutoffCoulomb x = 4*Real.pi * (Δ φ x * TauCeti.newtonianKernel 3 x) +
        Δ φ x * euclideanCoulombDifference x := by rw [euclideanCutoffCoulomb_decomp]; ring
  simp_rw [hsplit]
  have hi₁ : Integrable (fun x => 4*Real.pi * (Δ φ x * TauCeti.newtonianKernel 3 x)) volume := hi.const_mul _
  have hi₂ : Integrable (fun x => Δ φ x * euclideanCoulombDifference x) volume :=
    (hφ2.continuous_laplacian.mul hr.continuous).integrable_of_hasCompactSupport hc.laplacian.mul_right
  rw [integral_add hi₁ hi₂, integral_const_mul, TauCeti.integral_laplacian_mul_newtonianKernel (by decide)
    (by decide) hφ2 hc, hs]
  simp only [laplacian_euclideanCoulombDifference, mul_neg]

theorem integral_euclideanCutoffCoulomb_laplacian_of_smooth
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, Δ φ x * euclideanCutoffCoulomb x) =
      -(4 * Real.pi * φ 0) + ∫ x, φ x * coulombCutoffLaplacian ‖x‖ := by
  let θ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨Real.pi, 2*Real.pi, Real.pi_pos, by linarith [Real.pi_pos]⟩
  let g := fun x => θ x * φ x
  have hh := integral_euclideanCutoffCoulomb_laplacian g (θ.contDiff.mul hφ) θ.hasCompactSupport.mul_right
  have he {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < Real.pi) : g =ᶠ[𝓝 x] φ := by
    have hball : x ∈ Metric.ball 0 θ.rIn := by simpa [θ] using hx
    filter_upwards [θ.eventuallyEq_one_of_mem_ball hball] with y hy
    change θ y * φ y = φ y
    rw [show θ y = 1 from hy, one_mul]
  have hleft (x : EuclideanSpace ℝ (Fin 3)) : Δ g x * euclideanCutoffCoulomb x = Δ φ x * euclideanCutoffCoulomb x := by
    by_cases hx : ‖x‖ < Real.pi
    · rw [(InnerProductSpace.laplacian_congr_nhds (he hx)).eq_of_nhds]
    · simp [euclideanCutoffCoulomb_eq_zero (by linarith [Real.pi_pos] : 3*Real.pi/8 ≤ ‖x‖)]
  have hright (x : EuclideanSpace ℝ (Fin 3)) :
      g x * coulombCutoffLaplacian ‖x‖ = φ x * coulombCutoffLaplacian ‖x‖ := by
    by_cases hx : ‖x‖ < Real.pi
    · rw [(he hx).eq_of_nhds]
    · simp [coulombCutoffLaplacian_eq_zero (by linarith [Real.pi_pos] : 3*Real.pi/8 < ‖x‖)]
  simpa only [hleft, hright, (he (x := 0) (by simpa using Real.pi_pos)).eq_of_nhds] using hh

open scoped Laplacian

def euclideanToTorus3 (x : EuclideanSpace ℝ (Fin 3)) : Torus3 := torusLift x.ofLp

def centeredEuclideanCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  WithLp.ofLp ⁻¹' torusCube (fun _ => -Real.pi)

theorem measurableSet_centeredEuclideanCube : MeasurableSet centeredEuclideanCube :=
  (PiLp.volume_preserving_ofLp (Fin 3)).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem measurePreserving_euclideanToTorus3 :
    MeasurePreserving euclideanToTorus3 (volume.restrict centeredEuclideanCube) lebesgueTorus3CZ :=
  (measurePreserving_torusLift_cube _).comp ((PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc))

theorem norm_ge_pi_of_notMem_centeredEuclideanCube {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ centeredEuclideanCube) : Real.pi ≤ ‖x‖ := by
  by_contra! h
  apply hx
  intro i _
  have hi := (PiLp.norm_apply_le x i).trans_lt h
  rw [Real.norm_eq_abs, abs_lt] at hi
  exact ⟨hi.1, by linarith [hi.2]⟩

theorem integral_coulomb_lift {φ : Torus3 → ℝ} (hm : Measurable φ)
    {F : Torus3 → ℝ} (hF : Measurable F) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hin : ∀ x ∈ centeredEuclideanCube, F (euclideanToTorus3 x) = f x)
    (hout : ∀ x ∉ centeredEuclideanCube, f x = 0) :
    (∫ x, φ x * F x ∂lebesgueTorus3CZ) = ∫ x, φ (euclideanToTorus3 x) * f x := by
  have h := measurePreserving_euclideanToTorus3
  calc
    _ = ∫ x in centeredEuclideanCube, φ (euclideanToTorus3 x) * F (euclideanToTorus3 x) := by
      rw [← h.map_eq]
      exact integral_map h.aemeasurable (hm.mul hF).aestronglyMeasurable
    _ = ∫ x in centeredEuclideanCube, φ (euclideanToTorus3 x) * f x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_centeredEuclideanCube] with x hx
      rw [hin x hx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hout x hx, mul_zero]

theorem integral_torus_cutoff_eigenfunction {φ : Torus3 → ℝ} (hm : Measurable φ)
    (hs : ContDiff ℝ ∞ (φ ∘ euclideanToTorus3)) (l : ℝ)
    (heig : ∀ x, Δ (φ ∘ euclideanToTorus3) x = -l * φ (euclideanToTorus3 x)) :
    l * (∫ x, φ x * localizedCoulomb3 x ∂lebesgueTorus3CZ) =
      4 * Real.pi * φ 0 - 2 * (∫ x, φ x * coulombRegularSource x ∂lebesgueTorus3CZ) := by
  rw [integral_coulomb_lift hm measurable_localizedCoulomb3 euclideanCutoffCoulomb, integral_coulomb_lift hm
    coulombRegularSource.continuous.measurable (fun x => (1/2:ℝ) * coulombCutoffLaplacian ‖x‖)]
  · have h := integral_euclideanCutoffCoulomb_laplacian_of_smooth (φ ∘ euclideanToTorus3) hs
    simp only [heig, mul_assoc, integral_const_mul, Function.comp_apply] at h
    have hzero : euclideanToTorus3 0 = 0 := rfl
    rw [hzero] at h
    have hfac (x) : φ (euclideanToTorus3 x) * (1/2 * coulombCutoffLaplacian ‖x‖) =
        (1/2) * (φ (euclideanToTorus3 x) * coulombCutoffLaplacian ‖x‖) := by ring
    simp_rw [hfac, integral_const_mul]
    linarith
  · intro x hx
    change (1/2:ℝ) * coulombCutoffLaplacian (coulombRadius3 (torusLift x.ofLp)) = _
    rw [coulombRadius3_torusLift hx, WithLp.toLp_ofLp]
  · intro x hx
    rw [coulombCutoffLaplacian_eq_zero (by linarith [norm_ge_pi_of_notMem_centeredEuclideanCube hx, Real.pi_pos]), mul_zero]
  · intro x hx
    simp only [localizedCoulomb3, euclideanToTorus3, coulombRadius3_torusLift hx, WithLp.toLp_ofLp,
      euclideanCutoffCoulomb]
  · intro x hx
    exact euclideanCutoffCoulomb_eq_zero (by linarith [norm_ge_pi_of_notMem_centeredEuclideanCube hx, Real.pi_pos])

def euclideanConjChar3 (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  conj (char3 k (euclideanToTorus3 x))

theorem contDiff_euclideanConjChar3 (k : Fin 3 → ℤ) : ContDiff ℝ ∞ (euclideanConjChar3 k) :=
  (isSmoothPeriodic_star_char3 k).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff

theorem fderiv_euclideanConjChar3 (k : Fin 3 → ℤ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (euclideanConjChar3 k) x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      -derivModeCoeff i k * euclideanConjChar3 k x := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let ψ := fun t => star (char3 k t)
  change fderiv ℝ ((ψ ∘ torusLift) ∘ L) x _ = _
  rw [fderiv_comp x ((isSmoothPeriodic_star_char3 k).differentiable (by simp)).differentiableAt
    L.differentiableAt, L.fderiv]
  rw [ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply]
  change fderiv ℝ (ψ ∘ torusLift) x.ofLp (Pi.single i 1) = _
  rw [← periodicPartial_torusLift]
  exact periodicPartial_star_char3 i k _

theorem laplacian_euclideanConjChar3 (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (euclideanConjChar3 k) x = -(freqSq k : ℝ) • euclideanConjChar3 k x := by
  let F := euclideanConjChar3 k
  have hF := contDiff_euclideanConjChar3 k
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
    (((hF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x)]
  have he (i) : fderiv ℝ (fun y => fderiv ℝ F y (EuclideanSpace.basisFun (Fin 3) ℝ i)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) = -(k i : ℂ)^2 * F x := by
    simp_rw [show (fun y => fderiv ℝ F y (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      fun y => -derivModeCoeff i k * F y from funext (fderiv_euclideanConjChar3 k i)]
    rw [fderiv_const_mul ((hF.differentiable (by simp)) x), smul_apply, fderiv_euclideanConjChar3]
    change -(Complex.I * k i) * (-(Complex.I * k i) * F x) = _
    linear_combination ((k i : ℂ)^2 * F x) * Complex.I_sq
  change ∑ i, fderiv ℝ (fun y => fderiv ℝ F y _) x _ = _
  simp_rw [he]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, Complex.real_smul]
  push_cast [freqSq]
  rfl

open scoped Laplacian

def coulombModeTest (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℤ) : C(Torus3, ℝ) :=
  ⟨fun x => L (conj (char3 k x)), L.continuous.comp (Complex.continuous_conj.comp (continuous_char3 k))⟩

theorem map_physicalFourierMoment [Fact (1 ≤ p)] (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℤ) (u : Lp ℝ p lebesgueTorus3CZ) :
    L (physicalFourierMoment p k u) = ∫ x, coulombModeTest L k x * u x ∂lebesgueTorus3CZ := by
  have hi : Integrable (fun x => (u x : ℂ)) lebesgueTorus3CZ :=
    Complex.ofRealCLM.integrable_comp ((Lp.memLp u).integrable Fact.out)
  have hχ := Complex.continuous_conj.comp (continuous_char3 k)
  have hb : ∀ᵐ x ∂lebesgueTorus3CZ, ‖conj (char3 k x)‖ ≤ 1 :=
    .of_forall fun x => by simp [norm_char3]
  rw [physicalFourierMoment, periodicComplexTest_apply]
  change L (∫ x, conj (char3 k x) * (u x : ℂ) ∂lebesgueTorus3CZ) = _
  refine (L.integral_comp_comm (hi.bdd_mul hχ.aestronglyMeasurable hb)).symm.trans ?_
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change L (conj (char3 k x) * (u x : ℂ)) = L (conj (char3 k x)) * u x
  rw [mul_comm (conj _), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

theorem moment_negHalfLaplacian (hp : 1 < p) (ht : p ≠ ⊤) (k : Fin 3 → ℤ) (u : PeriodicW2p0 p hp ht) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    physicalFourierMoment p k (negHalfLaplacianCLE hp ht u).val =
      (freqSq k / 2) • physicalFourierMoment p k u.val.toLp := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  rw [negHalfLaplacianCLE_apply, map_smul, map_sum]
  simp_rw [(u.val.hasDeriv2 _ _).fourierMoment, (u.val.hasDeriv1 _).fourierMoment]
  let a := physicalFourierMoment p k u.val.toLp
  have hterm (i : Fin 3) : Complex.I * (k i : ℂ) * (Complex.I * (k i : ℂ) * a) =
      -(k i : ℂ)^2 * a := by linear_combination ((k i : ℂ)^2 * a) * Complex.I_sq
  change -(1/2 : ℝ) • ∑ i, Complex.I * (k i : ℂ) * (Complex.I * (k i : ℂ) * a) = (freqSq k / 2) • a
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, Complex.real_smul, Complex.real_smul]
  push_cast [freqSq]
  ring

theorem integral_coulombModeTest_of_ne_zero (L : ℂ →L[ℝ] ℝ) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (∫ x, coulombModeTest L k x ∂lebesgueTorus3CZ) = 0 := by
  have hχ := Complex.continuous_conj.comp (continuous_char3 k)
  have hmain : (∫ x, conj (char3 k x) ∂haarTorus3) = 0 := by
    simpa [char3, hk] using integral_char3_conj_mul k 0
  rw [lebesgueTorus3CZ, integral_smul_measure]
  change _ • (∫ x, L (conj (char3 k x)) ∂haarTorus3) = _
  have hi : Integrable (fun x => conj (char3 k x)) haarTorus3 := hχ.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [L.integral_comp_comm hi, hmain, map_zero, smul_zero]

theorem integral_coulombModeTest_cutoff (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℤ) :
    freqSq k * (∫ x, coulombModeTest L k x * localizedCoulomb3 x ∂lebesgueTorus3CZ) =
      4*Real.pi * L 1 - 2 * (∫ x, coulombModeTest L k x * coulombRegularSource x ∂lebesgueTorus3CZ) := by
  have hzero : coulombModeTest L k 0 = L 1 := by simp [coulombModeTest, char3]
  rw [← hzero]
  apply integral_torus_cutoff_eigenfunction (coulombModeTest L k).continuous.measurable
    (L.contDiff.comp (contDiff_euclideanConjChar3 k))
  intro x
  change Δ (L ∘ euclideanConjChar3 k) x = _
  rw [((contDiff_euclideanConjChar3 k).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffAt.laplacian_CLM_comp_left,
    Function.comp_apply, laplacian_euclideanConjChar3, map_smul]
  rfl

theorem integral_coulombModeTest_source0 (L : ℂ →L[ℝ] ℝ) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (∫ x, coulombModeTest L k x * coulombRegularSource0.val x ∂lebesgueTorus3CZ) =
    ∫ x, coulombModeTest L k x * coulombRegularSource x ∂lebesgueTorus3CZ := by
  let : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let f := ContinuousMap.toLp (p := 4) lebesgueTorus3CZ ℝ coulombRegularSource
  let c := integralTorus3CLM 4 (by norm_num) f / (2*Real.pi)^3
  let K := Lp.const 4 lebesgueTorus3CZ c
  let ψ := coulombModeTest L k
  have hψ := ψ.continuous.integrable_of_hasCompactSupport (μ := lebesgueTorus3CZ) (.of_compactSpace _)
  have hmain : (∫ x, ψ x * (f-K) x ∂lebesgueTorus3CZ) = ∫ x, ψ x * (coulombRegularSource x - c) ∂lebesgueTorus3CZ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f K, Lp.coeFn_const 4 lebesgueTorus3CZ c,
      ContinuousMap.coeFn_toLp (p := 4) lebesgueTorus3CZ (𝕜 := ℝ) coulombRegularSource] with x hx hy hz
    rw [hx, Pi.sub_apply]
    exact congrArg (ψ x * ·) (congrArg₂ Sub.sub hz hy)
  change (∫ x, ψ x * (f-K) x ∂lebesgueTorus3CZ) = _
  rw [hmain]
  simp_rw [mul_sub]
  rw [integral_sub (f := fun x => ψ x * coulombRegularSource x) ((ψ.continuous.mul coulombRegularSource.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hψ.mul_const c), integral_mul_const, integral_coulombModeTest_of_ne_zero L hk,
    zero_mul, sub_zero]

def coulombUnreflectedCorrection : C(Torus3, ℝ) := coulombPoissonCorrection.val.contRep (by norm_num)

theorem integral_coulombModeTest_correction (L : ℂ →L[ℝ] ℝ) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    freqSq k * (∫ x, coulombModeTest L k x * coulombUnreflectedCorrection x ∂lebesgueTorus3CZ) =
      2 * (∫ x, coulombModeTest L k x * coulombRegularSource x ∂lebesgueTorus3CZ) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h := congrArg L (moment_negHalfLaplacian (p := 4) (by norm_num) (by norm_num) k coulombPoissonCorrection)
  rw [negHalfLaplacian_coulombPoissonCorrection, map_smul, map_physicalFourierMoment,
    map_physicalFourierMoment, integral_coulombModeTest_source0 L hk] at h
  have he : (∫ x, coulombModeTest L k x * coulombUnreflectedCorrection x ∂lebesgueTorus3CZ) =
      ∫ x, coulombModeTest L k x * coulombPoissonCorrection.val.toLp x ∂lebesgueTorus3CZ := by
    apply integral_congr_ae
    filter_upwards [coulombPoissonCorrection.val.contRep_ae_eq (by norm_num)] with x hx using congrArg (_ * ·) hx
  rw [he]
  simp only [smul_eq_mul] at h
  linarith

theorem char3_neg_argument (k : Fin 3 → ℤ) (x : Torus3) : char3 k (-x) = char3 (-k) x := by
  simp [char3, fourier_apply]

theorem freqSq_neg (k : Fin 3 → ℤ) : freqSq (-k) = freqSq k := by simp [freqSq]

theorem integral_coulombModeTest_evenCorrection (L : ℂ →L[ℝ] ℝ) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    freqSq k * (∫ x, coulombModeTest L k x * coulombContinuousCorrection x ∂lebesgueTorus3CZ) =
      2 * (∫ x, coulombModeTest L k x * coulombRegularSource x ∂lebesgueTorus3CZ) := by
  have : lebesgueTorus3CZ.IsNegInvariant := by rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
  let ψ := coulombModeTest L k
  let σ := coulombModeTest L (-k)
  let g := coulombUnreflectedCorrection
  have hψ (x) : ψ (-x) = σ x := congrArg (fun z => L (conj z)) (char3_neg_argument k x)
  have hs (x) : coulombRegularSource (-x) = coulombRegularSource x := by simp [coulombRegularSource, coulombRadius3_even]
  have href : (∫ x, ψ x * g (-x) ∂lebesgueTorus3CZ) = ∫ x, σ x * g x ∂lebesgueTorus3CZ := by
    rw [← integral_neg_eq_self (fun x => ψ x * g (-x)) lebesgueTorus3CZ]
    simp only [hψ, neg_neg]
  have hsref : (∫ x, σ x * coulombRegularSource x ∂lebesgueTorus3CZ) =
      ∫ x, ψ x * coulombRegularSource x ∂lebesgueTorus3CZ := by
    rw [← integral_neg_eq_self (fun x => ψ x * coulombRegularSource x) lebesgueTorus3CZ]
    simp only [hψ, hs]
  have heval (x) : ψ x * coulombContinuousCorrection x = (ψ x * g x + ψ x * g (-x))/2 := by
    change _ * ((g x + g (-x))/2) = _
    ring
  change freqSq k * (∫ x, ψ x * coulombContinuousCorrection x ∂lebesgueTorus3CZ) = _
  simp_rw [heval, integral_div]
  rw [integral_add (f := fun x => ψ x * g x) (g := fun x => ψ x * g (-x)) ((ψ.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((ψ.continuous.mul (g.continuous.comp continuous_neg)).integrable_of_hasCompactSupport (.of_compactSpace _)), href]
  have h₁ := integral_coulombModeTest_correction L hk
  have h₂ := integral_coulombModeTest_correction L (neg_ne_zero.mpr hk)
  change freqSq (-k) * (∫ x, σ x * g x ∂lebesgueTorus3CZ) = 2 * (∫ x, σ x * coulombRegularSource x ∂lebesgueTorus3CZ) at h₂
  rw [freqSq_neg, hsref] at h₂
  change freqSq k * (∫ x, ψ x * g x ∂lebesgueTorus3CZ) = _ at h₁
  linarith

theorem integral_coulombContinuousCorrection :
    (∫ x, coulombContinuousCorrection x ∂lebesgueTorus3CZ) = 0 := by
  have : lebesgueTorus3CZ.IsNegInvariant := by rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
  let g := coulombUnreflectedCorrection
  have hg : (∫ x, g x ∂lebesgueTorus3CZ) = 0 := by
    change (∫ x, (coulombPoissonCorrection.val.contRep (by norm_num)) x ∂lebesgueTorus3CZ) = 0
    rw [integral_congr_ae (coulombPoissonCorrection.val.contRep_ae_eq (by norm_num))]
    let : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    rw [← integralTorus3CLM_apply 4 (by norm_num)]
    exact coulombPoissonCorrection.property
  change (∫ x, (g x + g (-x))/2 ∂lebesgueTorus3CZ) = 0
  rw [integral_div, integral_add (f := fun x => g x) (g := fun x => g (-x))
    (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((g.continuous.comp continuous_neg).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_neg_eq_self, hg]
  norm_num

theorem integral_periodicCoulombGreen : (∫ x, periodicCoulombGreen x ∂lebesgueTorus3CZ) = 0 := by
  have hK := memLp_one_iff_integrable.mp (localizedCoulomb3_memLp le_rfl (by norm_num))
  have hg := coulombContinuousCorrection.continuous.integrable_of_hasCompactSupport
    (μ := lebesgueTorus3CZ) (.of_compactSpace _)
  let c := ∫ x, localizedCoulomb3 x ∂haarTorus3
  change (∫ x, localizedCoulomb3 x + coulombContinuousCorrection x - c ∂lebesgueTorus3CZ) = 0
  rw [integral_sub (f := fun x => localizedCoulomb3 x + coulombContinuousCorrection x) (hK.add hg) (integrable_const _), integral_add hK hg,
    integral_coulombContinuousCorrection, add_zero, integral_const, lebesgueTorus3CZ_real_univ,
    lebesgueTorus3CZ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)^3)]
  exact sub_self _

theorem integral_mode_periodicCoulombGreen (L : ℂ →L[ℝ] ℝ) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    freqSq k * (∫ x, coulombModeTest L k x * periodicCoulombGreen x ∂lebesgueTorus3CZ) = 4*Real.pi * L 1 := by
  let ψ := coulombModeTest L k
  let c := ∫ x, localizedCoulomb3 x ∂haarTorus3
  have hψ := ψ.continuous.integrable_of_hasCompactSupport (μ := lebesgueTorus3CZ) (.of_compactSpace _)
  have hiK : Integrable (fun x => ψ x * localizedCoulomb3 x) lebesgueTorus3CZ :=
    (memLp_one_iff_integrable.mp (localizedCoulomb3_memLp le_rfl (by norm_num))).bdd_mul
      ψ.continuous.aestronglyMeasurable (.of_forall ψ.norm_coe_le_norm)
  have hig : Integrable (fun x => ψ x * coulombContinuousCorrection x) lebesgueTorus3CZ :=
    (ψ.continuous.mul coulombContinuousCorrection.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  change freqSq k * (∫ x, ψ x * (localizedCoulomb3 x + coulombContinuousCorrection x - c) ∂lebesgueTorus3CZ) = _
  simp_rw [mul_sub, mul_add]
  rw [integral_sub (f := fun x => ψ x * localizedCoulomb3 x + ψ x * coulombContinuousCorrection x)
    (hiK.add hig) (hψ.mul_const c), integral_add hiK hig, integral_mul_const,
    integral_coulombModeTest_of_ne_zero L hk, zero_mul, sub_zero, mul_add,
    integral_coulombModeTest_cutoff, integral_coulombModeTest_evenCorrection L hk]
  ring

theorem fourierCoeff3_periodicCoulombGreen (k : Fin 3 → ℤ) :
    fourierCoeff3L1 periodicCoulombGreenLp1 k = if k = 0 then 0 else
      (((4 * Real.pi / (2 * Real.pi)^3 : ℝ) / freqSq k : ℝ) : ℂ) := by
  have hG : MemLp periodicCoulombGreen 1 haarTorus3 :=
    (periodicCoulombGreen_memLp le_rfl (by norm_num)).mono_measure haarTorus3_le_lebesgueTorus3CZ
  let c := fourierCoeff3L1 periodicCoulombGreenLp1 k
  have hc : c = ∫ x, conj (char3 k x) * (periodicCoulombGreen x : ℂ) ∂haarTorus3 := by
    apply integral_congr_ae
    filter_upwards [(hG.ofReal (K := ℂ)).coeFn_toLp] with x hx
    exact congrArg (conj (char3 k x) * ·) hx
  have hi : Integrable (fun x => conj (char3 k x) * (periodicCoulombGreen x : ℂ)) haarTorus3 :=
    (memLp_one_iff_integrable.mp (hG.ofReal (K := ℂ))).bdd_mul (c := 1)
      (Complex.continuous_conj.comp (continuous_char3 k)).aestronglyMeasurable
      (.of_forall fun x => by simp [norm_char3])
  have htest (L : ℂ →L[ℝ] ℝ) :
      (2*Real.pi)^3 * L c = ∫ x, coulombModeTest L k x * periodicCoulombGreen x ∂lebesgueTorus3CZ := by
    rw [hc, ← L.integral_comp_comm hi, lebesgueTorus3CZ, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)^3)]
    apply congrArg ((2*Real.pi)^3 * ·)
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change L (conj (char3 k x) * (periodicCoulombGreen x : ℂ)) = L (conj (char3 k x)) * periodicCoulombGreen x
    rw [mul_comm (conj _), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  by_cases hk : k = 0
  · subst k
    change c = if (0 : Fin 3 → ℤ) = 0 then 0 else _
    simp only [↓reduceIte]
    have he (L : ℂ →L[ℝ] ℝ) : L c = 0 := by
      have h := htest L
      simp only [coulombModeTest, char3, Pi.zero_apply, fourier_zero, ContinuousMap.coe_mk,
        Finset.prod_const_one, map_one, integral_const_mul,
        integral_periodicCoulombGreen, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    exact Complex.ext (z := c) (w := 0) (he Complex.reCLM) (he Complex.imCLM)
  · change c = if k = 0 then 0 else _
    simp only [hk, ↓reduceIte]
    have hfreq : freqSq k ≠ 0 := by
      obtain ⟨i, hi'⟩ := Function.ne_iff.mp hk
      exact (Finset.sum_pos' (fun j _ => sq_nonneg (k j : ℝ))
        ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hi')⟩).ne'
    have hV : (2*Real.pi)^3 ≠ 0 := by positivity
    have he (L : ℂ →L[ℝ] ℝ) : L c = (4*Real.pi / (2*Real.pi)^3 / freqSq k) * L 1 := by
      have hh := integral_mode_periodicCoulombGreen L hk
      rw [← htest L] at hh
      calc
        L c = (freqSq k * ((2*Real.pi)^3 * L c)) / ((2*Real.pi)^3 * freqSq k) := by
          apply (eq_div_iff (mul_ne_zero hV hfreq)).2
          ring
        _ = _ := by rw [hh]; ring
    apply Complex.ext
    · simpa only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero] using he Complex.reCLM
    · simpa only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero] using he Complex.imCLM

theorem coeFn_periodicCoulombGreenL2 :
    periodicCoulombGreenL2 =ᵐ[haarTorus3] fun x => (periodicCoulombGreen x : ℂ) := by
  have hm := ((periodicCoulombGreen_memLp (r := 2) (by norm_num) (by norm_num)).mono_measure
    haarTorus3_le_lebesgueTorus3CZ).ofReal (K := ℂ)
  let v := hm.toLp _
  have he : Lp.ofExponentLEL ℂ ℂ one_le_two v = periodicCoulombGreenLp1 := by
    apply Lp.ext
    rw [Lp.coeFn_ofExponentLEL]
    exact hm.coeFn_toLp.trans ((hm.mono_exponent one_le_two).coeFn_toLp).symm
  have hv : periodicCoulombGreenL2 = v := by
    apply (parsevalEquivTorus3 ℂ).injective
    apply lp.ext
    funext k
    simp only [parsevalEquivTorus3_apply]
    rw [← fourierCoeff3L1_eq_fourierCoeff3 v, he, fourierCoeff3_periodicCoulombGreenL2, fourierCoeff3_periodicCoulombGreen]
  exact hv ▸ hm.coeFn_toLp

theorem localizedCoulomb3_on_fundamental_cube {x : Fin 3 → ℝ}
    (hx : ∀ i, x i ∈ Set.Ico (-Real.pi) Real.pi) :
    localizedCoulomb3 (torusLift x) = euclideanCutoffCoulomb (WithLp.toLp 2 x) := by
  have he (i : Fin 3) : ‖torusLift x i‖ = |x i| := by
    apply (AddCircle.norm_coe_eq_abs_iff _ two_pi_ne_zero).2
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_le]
    obtain ⟨hl,hr⟩ := hx i
    constructor <;> linarith
  have hrad : coulombRadius3 (torusLift x) = ‖(WithLp.toLp 2 x : Pos3)‖ := by
    simp only [coulombRadius3, he, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp only [localizedCoulomb3,hrad,euclideanCutoffCoulomb]

theorem densityConeWPlus_eq_image (p : ℝ≥0∞) (hp2 : 2 < p) (hp3 : p < 3) (N : ℕ) :
    DensityConeWPlus p hp2 hp3 N = (fun w => w.val + constW2p ((N:ℝ)/(2*Real.pi)^3)) ''
      centeredDensityConeWPlus p hp2 hp3 N := by
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let W := PeriodicW2p p hp ht
  let c : W := constW2p ((N:ℝ)/(2*Real.pi)^3)
  let I := integralTorus3CLM p ht ∘L W2pAmbient.valueL p ∘L (PeriodicW2pSubmodule p hp ht).subtypeL
  have hI (u : W) : I u = ∫ x, u.toLp x ∂lebesgueTorus3CZ :=
    integralTorus3CLM_apply p ht u.toLp
  have hc : I c = N := by
    rw [hI]
    change (∫ x, (Lp.const p lebesgueTorus3CZ ((N:ℝ)/(2*Real.pi)^3)) x ∂lebesgueTorus3CZ) = _
    rw [integral_congr_ae (Lp.coeFn_const ..)]
    change (∫ _ : Torus3, (N:ℝ)/(2*Real.pi)^3 ∂lebesgueTorus3CZ) = _
    rw [integral_const, lebesgueTorus3CZ_real_univ, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  ext u
  constructor
  · intro hu
    have huI : I u = N := (hI u).trans hu.1
    let w : PeriodicW2p0 p hp ht := ⟨u-c, show I (u-c) = 0 by rw [map_sub,huI,hc,sub_self]⟩
    have he : w.val+c = u := sub_add_cancel u c
    exact ⟨w, show 0 < sInf (Set.range ((w.val+c).contRep hp2)) from he.symm ▸ hu.2,he⟩
  · rintro ⟨w,hw,rfl⟩
    refine ⟨(hI (w.val+c)).symm.trans ?_,hw⟩
    rw [map_add, show I w.val = 0 from w.property,hc,zero_add]

theorem convex_DensityConeWPlus (p : ℝ≥0∞) (hp2 : 2 < p) (hp3 : p < 3) (N : ℕ) :
    Convex ℝ (DensityConeWPlus p hp2 hp3 N) := by
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2
  let ht := ne_top_of_lt hp3
  let c : PeriodicW2p p hp ht := constW2p ((N:ℝ)/(2*Real.pi)^3)
  rw [densityConeWPlus_eq_image]
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v, convex_centeredDensityConeWPlus p hp2 hp3 N hu hv ha hb hab, ?_⟩
  change a • u.val + b • v.val + c = a • (u.val+c) + b • (v.val+c)
  rw [smul_add,smul_add,show a • u.val + a • c + (b • v.val + b • c) =
    a • u.val + b • v.val + (a • c + b • c) by abel, ← add_smul,hab,one_smul]

theorem exists_map_restrict_torusLift_le (K : Set (Fin 3 → ℝ)) (hK : IsCompact K) :
    ∃ n : ℕ, (volume.restrict K).map torusLift ≤ (n : ℝ≥0∞) • lebesgueTorus3CZ := by
  classical
  let a := fun (x : Fin 3 → ℝ) i => x i - Real.pi
  let U (x : Fin 3 → ℝ) := Set.univ.pi (fun i => Set.Ioo (a x i) (a x i + 2*Real.pi))
  have ho (x) : IsOpen (U x) := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
  have hcov : K ⊆ ⋃ x, U x := fun x _ => Set.mem_iUnion.mpr ⟨x, fun i _ => by
    dsimp [a]; constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U ho hcov
  refine ⟨S.card, Measure.le_iff.mpr ?_⟩
  intro t ht
  have hm := (measurePreserving_torusLift_cube (fun _ => 0)).measurable
  rw [Measure.map_apply hm ht, Measure.restrict_apply (hm ht), smul_apply, smul_eq_mul]
  calc
    _ ≤ volume (⋃ x ∈ S, torusLift ⁻¹' t ∩ torusCube (a x)) := by
      apply measure_mono
      intro y hy
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hS hy.2)
      obtain ⟨hxS, hxy⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxS, hy.1, fun i _ => ⟨(hxy i trivial).1, (hxy i trivial).2.le⟩⟩⟩
    _ ≤ ∑ x ∈ S, volume (torusLift ⁻¹' t ∩ torusCube (a x)) := measure_biUnion_finset_le _ _
    _ = _ := by
      have hval (x) : volume (torusLift ⁻¹' t ∩ torusCube (a x)) = lebesgueTorus3CZ t := by
        rw [← Measure.restrict_apply (hm ht)]
        exact (measurePreserving_torusLift_cube _).measure_preimage ht.nullMeasurableSet
      simp [hval, nsmul_eq_mul]

theorem norm_clm_pi_three_le (L : (Fin 3 → ℝ) →L[ℝ] ℝ) : ‖L‖ ≤ ∑ i : Fin 3, ‖L (Pi.single i 1)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _)
  intro x
  have he : ∑ i : Fin 3, x i • (Pi.single i (1:ℝ) : Fin 3 → ℝ) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖L x‖ = ‖∑ i : Fin 3, x i • L (Pi.single i 1)‖ := by simp only [← map_smul, ← map_sum, he]
    _ ≤ ∑ i : Fin 3, ‖x i • L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ (∑ i : Fin 3, ‖L (Pi.single i 1)‖) * ‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_comm]
      gcongr
      exact norm_le_pi_norm x i

def sobolevLocalization : ContDiffBump (0 : Fin 3 → ℝ) :=
  ⟨2*Real.pi, 3*Real.pi, by positivity, by linarith [Real.pi_pos]⟩

theorem sobolevLocalization_one {x : Fin 3 → ℝ} (hx : x ∈ torusCube (fun _ => -Real.pi)) :
    sobolevLocalization x = 1 := by
  apply sobolevLocalization.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by change 0 ≤ 2*Real.pi; positivity)).2
  intro i
  have h := hx i (Set.mem_univ i)
  change -Real.pi < x i ∧ x i ≤ -Real.pi + 2*Real.pi at h
  change ‖x i‖ ≤ 2*Real.pi
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h.1, h.2, Real.pi_pos]

theorem periodic_sobolev_smooth_bound (p q : ℝ≥0) (hp : 1 ≤ p)
    (he : (q:ℝ)⁻¹ = (p:ℝ)⁻¹ - (3:ℝ)⁻¹) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (u : C(Torus3, ℝ)) (d : Fin 3 → C(Torus3, ℝ)),
      ContDiff ℝ ∞ (u ∘ torusLift) →
      (∀ x i, fderiv ℝ (u ∘ torusLift) x (Pi.single i 1) = d i (torusLift x)) →
      eLpNorm u q lebesgueTorus3CZ ≤ A *
        (eLpNorm u p lebesgueTorus3CZ + ∑ i, eLpNorm (d i) p lebesgueTorus3CZ) := by
  let θ := sobolevLocalization
  let K := tsupport (θ : (Fin 3 → ℝ) → ℝ)
  obtain ⟨n,hn⟩ := exists_map_restrict_torusLift_le K θ.hasCompactSupport
  obtain ⟨M,hM⟩ := θ.hasCompactSupport.exists_bound_of_continuousOn
    ((show ContDiff ℝ ∞ _ from θ.contDiff).continuous_fderiv (by simp)).continuousOn
  let G := MeasureTheory.eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Fin 3 → ℝ)) p
  let B := max M 1
  let C : ℝ≥0∞ := ENNReal.ofReal B * (n : ℝ≥0∞) ^ (1 / (p : ℝ≥0∞)).toReal
  refine ⟨(G:ℝ≥0∞)*C, by dsimp [C]; finiteness, ?_⟩
  intro u d hu hd
  let F := fun x => θ x * u (torusLift x)
  have hF : ContDiff ℝ ∞ F := θ.contDiff.mul hu
  have hsupport : Function.support (fderiv ℝ F) ⊆ K := by
    intro x hx
    by_contra hn
    have hz : F =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      simp [F, show θ y = 0 from hy]
    exact hx (by rw [hz.fderiv_eq]; simp)
  let w := fun y : Torus3 => ‖u y‖ + ∑ i, ‖d i y‖
  have hw : Continuous w := u.continuous.norm.add (continuous_finsetSum _ fun i _ => (d i).continuous.norm)
  have hmeas := (measurePreserving_torusLift_cube (fun _ => 0)).measurable
  have hgrad : eLpNorm (fderiv ℝ F) p volume ≤ C * eLpNorm w p lebesgueTorus3CZ := by
    rw [← eLpNorm_restrict_eq_of_support_subset (hF.continuous_fderiv (by simp)).aestronglyMeasurable hsupport]
    calc
      _ ≤ ENNReal.ofReal B * eLpNorm (w ∘ torusLift) p (volume.restrict K) := by
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hF.continuous_fderiv (by simp)).aestronglyMeasurable
        filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with x hx
        have hu' := norm_clm_pi_three_le (fderiv ℝ (u ∘ torusLift) x)
        simp_rw [hd] at hu'
        change ‖fderiv ℝ (fun t => θ t * (u ∘ torusLift) t) x‖ ≤ _
        rw [fderiv_fun_mul ((show ContDiff ℝ ∞ _ from θ.contDiff).differentiable (by simp)).differentiableAt (hu.differentiable (by simp)).differentiableAt]
        apply (norm_add_le _ _).trans
        simp only [norm_smul, Real.norm_of_nonneg θ.nonneg]
        have hB : ‖fderiv ℝ (⇑θ) x‖ ≤ B := (hM x hx).trans (le_max_left _ _)
        have hB1 : 1 ≤ B := le_max_right _ _
        have hpos : 0 ≤ ∑ i, ‖d i (torusLift x)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        change _ ≤ B * ‖‖u (torusLift x)‖ + ∑ i, ‖d i (torusLift x)‖‖
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hpos), mul_add, add_comm (B * ‖u (torusLift x)‖)]
        exact add_le_add ((mul_le_mul θ.le_one hu' (norm_nonneg _) zero_le_one).trans
          (mul_le_mul_of_nonneg_right hB1 hpos)) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      _ ≤ C * eLpNorm w p lebesgueTorus3CZ := by
        rw [← eLpNorm_map_measure (f := torusLift) hw.aestronglyMeasurable hmeas.aemeasurable]
        dsimp [C]
        rw [mul_assoc]
        exact mul_le_mul_right (eLpNorm_le_of_measure_le_smul hn) _
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hw' : eLpNorm w p lebesgueTorus3CZ ≤
      eLpNorm u p lebesgueTorus3CZ + ∑ i, eLpNorm (d i) p lebesgueTorus3CZ := by
    have hs := eLpNorm_sum_le (μ := lebesgueTorus3CZ) (s := Finset.univ) (f := fun i x => ‖d i x‖) hp'
    have hsum : (fun x => ∑ i, ‖d i x‖) = ∑ i, fun x => ‖d i x‖ := by funext x; simp
    change eLpNorm ((fun x => ‖u x‖) + fun x => ∑ i, ‖d i x‖) _ _ ≤ _
    rw [hsum]
    simp_rw [eLpNorm_norm (d _) (d _).continuous.aestronglyMeasurable] at hs
    exact (eLpNorm_add_le hp').trans (add_le_add (eLpNorm_norm u u.continuous.aestronglyMeasurable).le hs)
  let hpres := measurePreserving_torusLift_cube (fun _ => -Real.pi)
  calc
    _ = eLpNorm (u ∘ torusLift) q (volume.restrict (torusCube fun _ => -Real.pi)) :=
      (eLpNorm_comp_measurePreserving u.continuous.aestronglyMeasurable hpres).symm
    _ = eLpNorm F q (volume.restrict (torusCube fun _ => -Real.pi)) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc :
        MeasurableSet (torusCube fun _ => -Real.pi))] with x hx
      simp [F, θ, sobolevLocalization_one hx]
    _ ≤ eLpNorm F q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ G * eLpNorm (fderiv ℝ F) p volume :=
      eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (hF.of_le (by simp)) θ.hasCompactSupport.mul_right hp
        (by simp) (by simpa using he)
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact hgrad.trans (mul_le_mul_right hw' C)

def realChar3C (k : Fin 3 → ℤ) (z : ℂ) : C(Torus3, ℝ) :=
  ⟨fun x => (char3 k x * z).re, Complex.continuous_re.comp ((continuous_char3 k).mul continuous_const)⟩

theorem conj_char3_neg (k : Fin 3 → ℤ) (x : Torus3) : conj (char3 (-k) x) = char3 k x := by
  simp [char3]

theorem realChar3C_smooth_and_deriv (k : Fin 3 → ℤ) (z : ℂ) :
    ContDiff ℝ ∞ (realChar3C k z ∘ torusLift) ∧ ∀ x i,
    fderiv ℝ (realChar3C k z ∘ torusLift) x (Pi.single i 1) =
      realChar3C k (derivModeCoeff i k * z) (torusLift x) := by
  let F := fun y => star (char3 (-k) y)
  let M : ℂ →L[ℝ] ℝ := Complex.reCLM ∘L ((ContinuousLinearMap.mul ℂ ℂ z).restrictScalars ℝ)
  have he : (realChar3C k z : Torus3 → ℝ) = M ∘ F := by
    funext y
    change (char3 k y * z).re = (z * conj (char3 (-k) y)).re
    rw [conj_char3_neg, mul_comm]
  rw [he]
  have hf : ContDiff ℝ ∞ (F ∘ torusLift) := isSmoothPeriodic_star_char3 (-k)
  refine ⟨M.contDiff.comp hf, fun x i => ?_⟩
  change fderiv ℝ (M ∘ (F ∘ torusLift)) x (Pi.single i 1) = _
  rw [fderiv_comp x M.differentiableAt (hf.differentiable (by simp)).differentiableAt, M.fderiv,
    ContinuousLinearMap.comp_apply, ← periodicPartial_torusLift]
  have hφ := periodicPartial_star_char3 i (-k) (torusLift x)
  change periodicPartial i F _ = _ at hφ
  rw [hφ]
  change (z * (-(Complex.I * ↑((-k) i)) * conj (char3 (-k) (torusLift x)))).re = _
  rw [conj_char3_neg]
  change _ = (char3 k (torusLift x) * ((Complex.I * k i) * z)).re
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_neg]
  congr 1
  ring

theorem exists_poisson_trig_jet [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ⊤) (i : Fin 3)
    (c : (Fin 3 → ℤ) →₀ ℂ) :
    ∃ (U : C(Torus3, ℝ)) (D : Fin 3 → C(Torus3, ℝ)), ContDiff ℝ ∞ (U ∘ torusLift) ∧
      (∀ x j, fderiv ℝ (U ∘ torusLift) x (Pi.single j 1) = D j (torusLift x)) ∧
      (poissonFirstL p i (weightedCharPolyLp p 1 c) : Torus3 → ℝ) =ᵐ[lebesgueTorus3CZ] U ∧
      ∀ j, (poissonSecondL p i j (weightedCharPolyLp p 1 c) : Torus3 → ℝ) =ᵐ[lebesgueTorus3CZ] D j := by
  induction c using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, fun _ => 0, contDiff_const, ?_, ?_, ?_⟩
    · simp [Function.comp_def]
    · simp only [map_zero]; exact Lp.coeFn_zero ℝ p lebesgueTorus3CZ
    · intro j; simp only [map_zero]; exact Lp.coeFn_zero ℝ p lebesgueTorus3CZ
  | single k z =>
    let a := derivModeCoeff i k * (poissonModeCoeff k * z)
    refine ⟨realChar3C k a, fun j => realChar3C k (derivModeCoeff j k * a),
      (realChar3C_smooth_and_deriv k a).1, (realChar3C_smooth_and_deriv k a).2, ?_, ?_⟩
    · rw [weightedCharPolyLp_single, Pi.one_apply, mul_one, poissonFirstL_mode p hp ht]
      exact coeFn_physicalRealMode p k a
    · intro j
      rw [weightedCharPolyLp_single, Pi.one_apply, mul_one, poissonSecondL_mode p hp ht]
      exact coeFn_physicalRealMode p k _
  | add a b ha hb =>
    obtain ⟨U,D,hU,hD,hf,hg⟩ := ha
    obtain ⟨V,E,hV,hE,hv,he⟩ := hb
    refine ⟨U+V, D+E, hU.add hV, fun x j => ?_, ?_, fun j => ?_⟩
    · change fderiv ℝ ((U ∘ torusLift) + (V ∘ torusLift)) x _ = _
      rw [fderiv_add ((hU.differentiable (by simp)) x) ((hV.differentiable (by simp)) x), add_apply, hD, hE]
      rfl
    · simp only [map_add]
      exact (Lp.coeFn_add _ _).trans (hf.add hv)
    · simp only [map_add]
      exact (Lp.coeFn_add _ _).trans ((hg j).add (he j))

theorem poissonFirst_memLp_sobolev [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ⊤)
    (q : ℝ≥0) (he : (q:ℝ)⁻¹ = p.toReal⁻¹ - (3:ℝ)⁻¹) (i : Fin 3) (f : Lp ℂ p lebesgueTorus3CZ) :
    MemLp (poissonFirstL p i f) q lebesgueTorus3CZ := by
  have hp' : 1 ≤ p.toNNReal := by exact_mod_cast (ENNReal.toNNReal_mono ht hp.le)
  obtain ⟨A,hA,hbound⟩ := periodic_sobolev_smooth_bound p.toNNReal q hp' he
  let B := poissonFirstL p i
  let D := poissonSecondL p i
  let C : ℝ≥0∞ := A * (‖B‖ₑ + ∑ j, ‖D j‖ₑ)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hA (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, ENNReal.sum_ne_top.mpr fun _ _ => eNorm_ne_top⟩)
  have hpoly (c) : eLpNorm (B (weightedCharPolyLp p 1 c)) q lebesgueTorus3CZ ≤
      C * ‖weightedCharPolyLp p 1 c‖ₑ := by
    let v := weightedCharPolyLp p 1 c
    obtain ⟨U,D',hU,hD,h₁,h₂⟩ := exists_poisson_trig_jet hp ht i c
    have h := hbound U D' hU hD
    rw [ENNReal.coe_toNNReal ht] at h
    have hDj (j) : eLpNorm (D' j) p lebesgueTorus3CZ = ‖D j v‖ₑ := by
      rw [Lp.eNorm_def]; exact (eLpNorm_congr_ae (h₂ j)).symm
    simp_rw [hDj] at h
    refine (eLpNorm_congr_ae h₁).le.trans (h.trans ?_)
    rw [← eLpNorm_congr_ae (p := p) h₁, ← Lp.eNorm_def]
    change A * (‖B v‖ₑ + ∑ j, ‖D j v‖ₑ) ≤ (A * (‖B‖ₑ + ∑ j, ‖D j‖ₑ)) * ‖v‖ₑ
    rw [mul_assoc, add_mul, Finset.sum_mul]
    gcongr
    · exact B.le_opENorm v
    · exact (D _).le_opENorm v
  obtain ⟨s,hs,hsf⟩ := mem_closure_iff_seq_limit.mp (denseRange_weightedCharPolyLp_one p ht f)
  have hlim := (B.continuous.tendsto f).comp hsf
  let b := ENNReal.ofReal (‖f‖+1)
  have hb : ∀ᶠ n in Filter.atTop, ‖s n‖ₑ ≤ b := by
    filter_upwards [hsf.norm.eventually_lt_const (by linarith : ‖f‖ < ‖f‖+1)] with n hn
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hn.le
  refine lt_of_le_of_lt (eLpNorm_le_of_tendstoInMeasure (C := C*b) ?_
    (tendstoInMeasure_of_tendsto_Lp hlim) (fun n => Lp.aestronglyMeasurable (B (s n)))) (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top)
  filter_upwards [hb] with n hn
  obtain ⟨c,hc⟩ := hs n
  exact (hc ▸ hpoly c).trans (mul_le_mul_right hn _)

theorem PeriodicW2p.exists_poissonFirst {hp : 1 < p} {ht : p ≠ ⊤}
    (u : PeriodicW2p p hp ht) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ∃ f : Lp ℂ p lebesgueTorus3CZ, ∀ i, u.d1 i = poissonFirstL p i f := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let V := (2*Real.pi)^3
  let I := integralTorus3CLM p ht
  let c := I u.toLp / V
  let w : PeriodicW2p p hp ht := u - constW2p c
  have hw : w ∈ PeriodicW2p0Submodule p hp ht := by
    change I (u.toLp - Lp.const p lebesgueTorus3CZ c) = 0
    rw [map_sub, sub_eq_zero]
    change I u.toLp = integralTorus3CLM p ht _
    rw [integralTorus3CLM_apply p ht (Lp.const p lebesgueTorus3CZ c),
      integral_congr_ae (Lp.coeFn_const p lebesgueTorus3CZ c)]
    change I u.toLp = ∫ _ : Torus3, c ∂lebesgueTorus3CZ
    rw [integral_const, lebesgueTorus3CZ_real_univ]
    change I u.toLp = V * (I u.toLp / V)
    field_simp [show V ≠ 0 by positivity]
  let w₀ : PeriodicW2p0 p hp ht := ⟨w, hw⟩
  let g := negHalfLaplacianCLM hp ht w₀
  obtain ⟨v,hv,h⟩ := exists_poisson_preimage hp ht g
  have heq : v = w₀ := negHalfLaplacianCLM_injective hp ht hv
  refine ⟨Complex.ofRealCLM.compLp g.val, fun i => ?_⟩
  rw [← h, heq]
  change u.d1 i = u.d1 i - 0
  rw [sub_zero]

def periodicSobolevExponent (p : ℝ≥0∞) : ℝ≥0 := (3*p.toNNReal)/(3-p.toNNReal)

theorem periodicSobolevExponent_spec {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3) :
    ((periodicSobolevExponent p : ℝ≥0) : ℝ)⁻¹ = p.toReal⁻¹ - (3:ℝ)⁻¹ ∧
    2*p ≤ (periodicSobolevExponent p : ℝ≥0∞) := by
  have ht : p ≠ ⊤ := ne_top_of_lt hp3
  have h2 : 2 < p.toReal := by simpa using ENNReal.toReal_strict_mono ht hp2
  have h3 : p.toReal < 3 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hp3
  have hn : p.toNNReal ≤ 3 := by exact_mod_cast h3.le
  have he : ((periodicSobolevExponent p : ℝ≥0) : ℝ) = 3*p.toReal / (3-p.toReal) := by
    simp [periodicSobolevExponent, NNReal.coe_sub hn, ENNReal.coe_toNNReal_eq_toReal]
  constructor
  · rw [he]
    field_simp [show p.toReal ≠ 0 by linarith, sub_ne_zero.mpr h3.ne']
  · apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.coe_ne_top).mp
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, he]
    norm_num
    apply (le_div_iff₀ (by linarith)).2
    nlinarith [mul_pos (by linarith : 0 < p.toReal) (by linarith : 0 < p.toReal-2)]

theorem PeriodicW2p.grad_memLp_sobolev {hp : 1 < p} {ht : p ≠ ⊤}
    (u : PeriodicW2p p hp ht) (hp2 : 2 < p) (hp3 : p < 3) (i : Fin 3) :
    MemLp (u.d1 i) (periodicSobolevExponent p) lebesgueTorus3CZ := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨f,hf⟩ := u.exists_poissonFirst
  rw [hf]
  exact poissonFirst_memLp_sobolev hp ht _ (periodicSobolevExponent_spec hp2 hp3).1 i f

theorem DensityConeWPlus.inv_contRep_memLp_top {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)}
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N) :
    MemLp (fun x => (ρ.contRep hp2 x)⁻¹) ⊤ lebesgueTorus3CZ := by
  have hK := isCompact_range (ρ.contRep hp2).continuous
  have hpos (x) := hρ.2.trans_le (csInf_le hK.bddBelow ⟨x,rfl⟩)
  exact ((ρ.contRep hp2).continuous.inv₀ (fun x => (hpos x).ne')).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def PeriodicW2p.gradNormSq {hp : 1 < p} {ht : p ≠ ⊤} (u : PeriodicW2p p hp ht) (x : Torus3) : ℝ :=
  ∑ i, (u.d1 i x)^2

theorem PeriodicW2p.gradNormSq_memLp {hp : 1 < p} {ht : p ≠ ⊤} (u : PeriodicW2p p hp ht)
    (hp2 : 2 < p) (hp3 : p < 3) : MemLp u.gradNormSq p lebesgueTorus3CZ := by
  apply memLp_finsetSum
  intro i _
  have h := (u.grad_memLp_sobolev hp2 hp3 i).mono_exponent (periodicSobolevExponent_spec hp2 hp3).2
  change eLpNorm (fun x => (u.d1 i x)^2) p lebesgueTorus3CZ < ⊤
  have he (x : Torus3) : (u.d1 i x)^2 = ‖u.d1 i x‖ ^ (2:ℝ) := by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable _) (by norm_num : (0:ℝ) < 2)]
  norm_num [mul_comm p 2] at *
  finiteness

theorem grad_div_rho_sq_memLp {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)}
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N) :
    MemLp (fun x => ρ.gradNormSq x / (ρ.contRep hp2 x)^2) p lebesgueTorus3CZ := by
  have h := DensityConeWPlus.inv_contRep_memLp_top hρ
  have he := (ρ.gradNormSq_memLp hp2 hp3).fun_mul (h.fun_mul h (r := ⊤)) (r := p)
  simpa only [div_eq_mul_inv, sq, mul_inv_rev] using he

theorem grad_div_rho_sq_memLp_sobolev {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)}
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N) :
    MemLp (fun x => ρ.gradNormSq x / (ρ.contRep hp2 x)^2)
      ((periodicSobolevExponent p : ℝ≥0∞)/2) lebesgueTorus3CZ := by
  let q : ℝ≥0∞ := periodicSobolevExponent p
  have hsq : MemLp ρ.gradNormSq (q/2) lebesgueTorus3CZ := by
    apply memLp_finsetSum
    intro i _
    have h := ρ.grad_memLp_sobolev hp2 hp3 i
    change eLpNorm (fun x => (ρ.d1 i x)^2) (q/2) lebesgueTorus3CZ < ⊤
    have he (x : Torus3) : (ρ.d1 i x)^2 = ‖ρ.d1 i x‖ ^ (2:ℝ) := by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    simp_rw [he]
    rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable _) (by norm_num : (0:ℝ) < 2)]
    norm_num [ENNReal.div_mul_cancel, q] at *
    finiteness
  have h := DensityConeWPlus.inv_contRep_memLp_top hρ
  simpa only [div_eq_mul_inv, sq, mul_inv_rev] using
    hsq.fun_mul (h.fun_mul h (r := ⊤)) (r := q/2)

theorem laplacian_sqrt_memLp {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)}
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N) :
    MemLp (fun x => (∑ i, ρ.d2 i i x) / (4*ρ.contRep hp2 x) -
      ρ.gradNormSq x / (8*(ρ.contRep hp2 x)^2)) p lebesgueTorus3CZ := by
  have hl : MemLp (fun x => ∑ i, ρ.d2 i i x) p lebesgueTorus3CZ :=
    memLp_finsetSum _ fun i _ => Lp.memLp _
  have h₁ := (hl.fun_mul (DensityConeWPlus.inv_contRep_memLp_top hρ) (r := p)).const_mul (1/4 : ℝ)
  have h₂ := (grad_div_rho_sq_memLp hρ).const_mul (1/8 : ℝ)
  convert h₁.sub h₂ using 1
  funext x
  simp only [Pi.sub_apply, div_eq_mul_inv, mul_inv_rev]
  ring

theorem integral_sq_norm_complexLp2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (u : Lp H 2 μ) :
    (∫ x, ‖u x‖^2 ∂μ) = ‖u‖^2 := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem hardy3D_scalar_smooth {f : Pos3 → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => (‖x‖^2)⁻¹ * ‖f x‖^2) volume ∧
    (∫ x, (‖x‖^2)⁻¹ * ‖f x‖^2) ≤ 4 * ∑ i : Fin 3, ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖^2 := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.uniqueProd (Fin 3) (Fin 1))
  have he (X : Config 1) : e X = particlePos 0 X := by
    ext j
    simp [e, Equiv.piCongrLeft', particlePos_apply]
  let s : SpinSpace 1 1 := EuclideanSpace.single (fun _ => 0) 1
  let σ := ((ContinuousLinearMap.id ℂ ℂ).smulRight s).restrictScalars ℝ
  have hσ (z : ℂ) : ‖σ z‖ = ‖z‖ := by
    change ‖z • s‖ = ‖z‖
    simp [s, norm_smul, EuclideanSpace.single, PiLp.norm_single]
  let F := σ ∘ f ∘ e
  have hF : ContDiff ℝ ∞ F := σ.contDiff.comp (hf.comp e.toContinuousLinearEquiv.contDiff)
  have hFc : HasCompactSupport F := (hc.comp_homeomorph e.toHomeomorph).comp_left σ.map_zero
  let u := SobolevH1.ofSmoothCompact F hF hFc
  let J := fun x : Pos3 => (‖x‖^2)⁻¹ * ‖f x‖^2
  have hJ : J ∘ e =ᵐ[volume] fun X => (‖particlePos 0 X - 0‖^2)⁻¹ * ‖u.toL2 X‖^2 := by
    filter_upwards [SobolevH1.ofSmoothCompact_toL2_ae F hF hFc] with X hX
    change (‖e X‖^2)⁻¹ * ‖f (e X)‖^2 = _ * ‖u.toL2 X‖^2
    rw [show u.toL2 X = F X from hX, sub_zero, ← he]
    change _ = _ * ‖σ (f (e X))‖^2
    rw [hσ]
  have hi := (hardy3D_shifted_integrable u 0 0).congr hJ.symm
  have hm := e.measurePreserving
  have hme := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine ⟨(hm.integrable_comp_emb hme).mp hi, ?_⟩
  have h := hardy3D_shifted u 0 0
  rw [← integral_congr_ae hJ] at h
  change (∫ x, J (e x)) ≤ _ at h
  rw [hm.integral_comp hme J] at h
  have hdir (i : Fin 3) (X : Config 1) :
      fderiv ℝ F X (EuclideanSpace.single (0,i) 1) =
        σ (fderiv ℝ f (e X) (EuclideanSpace.single i 1)) := by
    change fderiv ℝ (σ ∘ f ∘ e.toContinuousLinearEquiv) X _ = _
    rw [fderiv_comp X σ.differentiableAt
      ((hf.comp e.toContinuousLinearEquiv.contDiff).differentiable (by simp)).differentiableAt, σ.fderiv,
      fderiv_comp X (hf.differentiable (by simp) _) e.toContinuousLinearEquiv.differentiableAt]
    rw [e.toContinuousLinearEquiv.fderiv]
    change σ (fderiv ℝ f (e X) (e (EuclideanSpace.single (0,i) 1))) = _
    rw [show e (EuclideanSpace.single (0,i) 1) = EuclideanSpace.single i 1 from
      EuclideanSpace.piLpCongrLeft_single ..]
  have hgrad (i : Fin 3) : ‖SobolevH1.weakDeriv (0,i) u‖^2 =
      ∫ x, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖^2 := by
    rw [← integral_sq_norm_complexLp2, ← hm.integral_comp hme (fun x => ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖^2)]
    apply integral_congr_ae
    filter_upwards [SobolevH1.ofSmoothCompact_weakDeriv_ae F hF hFc (0,i)] with X hX
    rw [show SobolevH1.weakDeriv (0,i) u X = _ from hX, hdir, hσ]
  simpa only [SobolevH1.particleGradNormSq, hgrad] using h

def euclideanCoulombCutoff (x : Pos3) : ℝ := coulombRadialCutoff (‖x‖^2)

theorem euclideanCoulombCutoff_compact : HasCompactSupport euclideanCoulombCutoff := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos3) Real.pi) fun x hx => ?_
  have hn : Real.pi < ‖x‖ := by simpa using hx
  apply coulombRadialCutoff.zero_of_le_dist
  change (3*Real.pi/8)^2 ≤ dist (‖x‖^2) 0
  rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem contDiff_euclideanCoulombCutoff : ContDiff ℝ ∞ euclideanCoulombCutoff :=
  coulombRadialCutoff.contDiff.comp (contDiff_norm_sq ℝ)

theorem euclideanCoulombCutoff_eventually_zero {x : Pos3} (hx : x ∉ centeredEuclideanCube) :
    euclideanCoulombCutoff =ᶠ[𝓝 x] 0 := by
  have hn : 3*Real.pi/8 < ‖x‖ := by linarith [norm_ge_pi_of_notMem_centeredEuclideanCube hx, Real.pi_pos]
  filter_upwards [(isOpen_lt (continuous_const (y := 3*Real.pi/8)) continuous_norm).mem_nhds hn] with y hy
  apply coulombRadialCutoff.zero_of_le_dist
  change (3*Real.pi/8)^2 ≤ dist (‖y‖^2) 0
  rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [Real.pi_pos]) hy.le

theorem integral_shifted_coulomb_smooth_bound (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : C(Torus3, ℂ)) (D : Fin 3 → C(Torus3, ℂ)),
      ContDiff ℝ ∞ (U ∘ euclideanToTorus3) →
      (∀ i x, fderiv ℝ (U ∘ euclideanToTorus3) x (EuclideanSpace.single i 1) = D i (euclideanToTorus3 x)) →
      (∫ x, (periodicCoulombGreen x - m)^2 * ‖U x‖^2 ∂lebesgueTorus3CZ) ≤
      C * ((∫ x, ‖U x‖^2 ∂lebesgueTorus3CZ) + ∑ i, ∫ x, ‖D i x‖^2 ∂lebesgueTorus3CZ) := by
  let χ := euclideanCoulombCutoff
  have hχ := contDiff_euclideanCoulombCutoff
  have hc := euclideanCoulombCutoff_compact
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hχ.continuous_fderiv (by simp)).continuousOn
  let B := m + ∫ y, localizedCoulomb3 y ∂haarTorus3
  let b := ‖coulombContinuousCorrection‖ + |B|
  refine ⟨48 * (|M|+1)^2 + 16 + 2*b^2, by positivity, ?_⟩
  intro U D hU hD
  let F (x : Pos3) := χ x • U (euclideanToTorus3 x)
  have hF : ContDiff ℝ ∞ F := hχ.smul hU
  have hFc : HasCompactSupport F := hc.smul_right
  let I := ∫ x, ‖U x‖^2 ∂lebesgueTorus3CZ
  let J (i : Fin 3) := ∫ x, ‖D i x‖^2 ∂lebesgueTorus3CZ
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hJ (i) : 0 ≤ J i := integral_nonneg fun _ => sq_nonneg _
  have htransfer (P : C(Torus3, ℂ)) :
      (∫ x in centeredEuclideanCube, ‖P (euclideanToTorus3 x)‖^2) =
      ∫ x, ‖P x‖^2 ∂lebesgueTorus3CZ := by
    rw [← measurePreserving_euclideanToTorus3.map_eq]
    exact (integral_map measurePreserving_euclideanToTorus3.aemeasurable
      (P.continuous.norm.pow 2).aestronglyMeasurable).symm
  have hDi (i : Fin 3) : (∫ x, ‖fderiv ℝ F x (EuclideanSpace.single i 1)‖^2) ≤
      2*(|M|+1)^2 * I + 2 * J i := by
    let v : Pos3 := EuclideanSpace.single i 1
    have hsupport {x : Pos3} (hx : x ∉ centeredEuclideanCube) : fderiv ℝ F x = 0 := by
      have hz : F =ᶠ[𝓝 x] 0 := (euclideanCoulombCutoff_eventually_zero hx).mono fun y hy => by
        change χ y • _ = 0; rw [show χ y = 0 from hy, zero_smul]
      simpa using hz.fderiv_eq
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := centeredEuclideanCube)
      (f := fun x => ‖fderiv ℝ F x (EuclideanSpace.single i 1)‖^2) (fun x hx => by simp [hsupport hx])]
    let α := 2*(|M|+1)^2
    have hUI (P : C(Torus3, ℂ)) : IntegrableOn (fun x => ‖P (euclideanToTorus3 x)‖^2) centeredEuclideanCube volume :=
      measurePreserving_euclideanToTorus3.integrable_comp_of_integrable
        ((P.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    calc
      _ ≤ ∫ x in centeredEuclideanCube, α * ‖U (euclideanToTorus3 x)‖^2 +
            2*‖D i (euclideanToTorus3 x)‖^2 := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (((hUI U).const_mul α).add ((hUI (D i)).const_mul 2))
        filter_upwards with x
        have hbχ : ‖fderiv ℝ χ x v‖ ≤ |M|+1 := by
          by_cases hx : x ∈ tsupport χ
          · have hn : ‖v‖ = 1 := by simp [v, EuclideanSpace.single]
            exact ((fderiv ℝ χ x).le_opNorm v).trans (by rw [hn,mul_one]; linarith [hM x hx, le_abs_self M])
          · have hz := (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq (𝕜 := ℝ)
            rw [hz, fderiv_zero]
            change ‖(0:ℝ)‖ ≤ |M| + 1
            rw [norm_zero]
            positivity
        have hχ1 : ‖χ x‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (show 0 ≤ χ x from coulombRadialCutoff.nonneg)]
          exact coulombRadialCutoff.le_one
        have hdf := ((hχ.differentiable (by simp) x).hasFDerivAt.smul
          (hU.differentiable (by simp) x).hasFDerivAt).fderiv
        change ‖fderiv ℝ F x v‖^2 ≤ _
        have hnorm : ‖fderiv ℝ F x v‖ ≤ ‖D i (euclideanToTorus3 x)‖ + (|M|+1)*‖U (euclideanToTorus3 x)‖ := by
          change ‖fderiv ℝ (euclideanCoulombCutoff • (U ∘ euclideanToTorus3)) x (EuclideanSpace.single i 1)‖ ≤ _
          rw [hdf, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hD]
          apply (norm_add_le _ _).trans
          rw [norm_smul, norm_smul]
          exact add_le_add ((mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)).trans_eq (one_mul _))
            (mul_le_mul_of_nonneg_right hbχ (norm_nonneg _))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        dsimp [α]
        nlinarith [sq_nonneg (‖D i (euclideanToTorus3 x)‖ - (|M|+1)*‖U (euclideanToTorus3 x)‖)]
      _ = _ := by rw [integral_add ((hUI U).const_mul α) ((hUI (D i)).const_mul _), integral_const_mul,
                        integral_const_mul, htransfer, htransfer]
  have hK : (∫ x, ‖U x‖^2 * (localizedCoulomb3 x)^2 ∂lebesgueTorus3CZ) ≤
      4 * ∑ i, (2*(|M|+1)^2 * I + 2*J i) := by
    rw [integral_coulomb_lift (φ := fun x => ‖U x‖^2) (F := fun x => localizedCoulomb3 x^2) (U.continuous.norm.pow 2).measurable (measurable_localizedCoulomb3.pow_const 2)
      (fun x => (euclideanCutoffCoulomb x)^2)]
    · have he (x) : ‖U (euclideanToTorus3 x)‖^2 * (euclideanCutoffCoulomb x)^2 =
          (‖x‖^2)⁻¹ * ‖F x‖^2 := by
        simp [F, Real.norm_eq_abs, sq_abs, euclideanCutoffCoulomb, χ, euclideanCoulombCutoff,
          div_eq_mul_inv, mul_pow]
        ring
      simp_rw [he]
      exact (hardy3D_scalar_smooth hF hFc).2.trans (by gcongr with i; exact hDi i)
    · intro x hx
      simp [localizedCoulomb3, euclideanToTorus3, coulombRadius3_torusLift hx, euclideanCutoffCoulomb]
    · intro x hx
      simp [euclideanCutoffCoulomb_eq_zero (by linarith [Real.pi_pos, norm_ge_pi_of_notMem_centeredEuclideanCube hx] : 3*Real.pi/8 ≤ ‖x‖)]
  have hUi : Integrable (fun x => ‖U x‖^2) lebesgueTorus3CZ := (U.continuous.norm.pow 2).integrable_of_hasCompactSupport (μ := lebesgueTorus3CZ) (.of_compactSpace _)
  have hKi : Integrable (fun x => ‖U x‖^2 * (localizedCoulomb3 x)^2) lebesgueTorus3CZ := by
    have h := (localizedCoulomb3_memLp (r := 2) (by norm_num) (by norm_num)).integrable_norm_pow (p := 2) (by decide)
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.bdd_mul (U.continuous.norm.pow 2).aestronglyMeasurable
      (.of_forall fun x => by
        change ‖‖U x‖^2‖ ≤ ‖U‖^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (U.norm_coe_le_norm x) 2)
  calc
    _ ≤ ∫ x, 2*(‖U x‖^2 * localizedCoulomb3 x^2) + (2*b^2)*‖U x‖^2 ∂lebesgueTorus3CZ := by
      apply integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        ((hKi.const_mul 2).add (hUi.const_mul _))
      filter_upwards with x
      have hb : |coulombContinuousCorrection x - B| ≤ b :=
        (abs_sub _ _).trans (add_le_add (show |coulombContinuousCorrection x| ≤ ‖coulombContinuousCorrection‖ by simpa only [← Real.norm_eq_abs] using coulombContinuousCorrection.norm_coe_le_norm x) le_rfl)
      have hs : (coulombContinuousCorrection x - B)^2 ≤ b^2 := by
        rw [← sq_abs (coulombContinuousCorrection x - B)]
        exact pow_le_pow_left₀ (abs_nonneg _) hb _
      change (localizedCoulomb3 x + coulombContinuousCorrection x - _ - m)^2 * ‖U x‖^2 ≤ _
      have he : (localizedCoulomb3 x + coulombContinuousCorrection x - (∫ y, localizedCoulomb3 y ∂haarTorus3) - m)^2
          ≤ 2*localizedCoulomb3 x^2 + 2*b^2 := by
        dsimp [B] at hs
        nlinarith [sq_nonneg (localizedCoulomb3 x - (coulombContinuousCorrection x - (m + ∫ y, localizedCoulomb3 y ∂haarTorus3)))]
      exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by simp only [Pi.add_apply]; ring)
    _ ≤ _ := by
      rw [integral_add (f := fun x => 2*(‖U x‖^2*localizedCoulomb3 x^2)) (g := fun x => 2*b^2*‖U x‖^2) (hKi.const_mul 2) (hUi.const_mul (2*b^2)), integral_const_mul, integral_const_mul]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum] at hK
      change _ + _ * I ≤ _ * (I + ∑ i, J i)
      have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ => hJ i
      norm_num1 at hK
      nlinarith only [hK, hI, mul_nonneg (sq_nonneg (|M|+1)) hsum, mul_nonneg (sq_nonneg b) hsum]

def modeSumC (s : Finset (Fin 3 → ℤ)) (u : Lp ℂ 2 haarTorus3) : C(Torus3, ℂ) :=
  ∑ k ∈ s, fourierCoeff3 u k • char3C k

theorem toLp_modeSumC (s : Finset (Fin 3 → ℤ)) (u : Lp ℂ 2 haarTorus3) :
    ContinuousMap.toLp 2 haarTorus3 ℂ (modeSumC s u) = ∑ k ∈ s, smulCharLp k (fourierCoeff3 u k) := by
  rw [modeSumC, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℂ) (fourierCoeff3 u k • char3C k),
    coeFn_smulCharLp k (fourierCoeff3 u k)] with x hx hy
  rw [hx, hy]
  exact mul_comm _ _

theorem tendsto_modeSumC (u : Lp ℂ 2 haarTorus3) :
    Filter.Tendsto (fun s => ContinuousMap.toLp 2 haarTorus3 ℂ (modeSumC s u)) Filter.atTop (𝓝 u) := by
  have h := isHilbertSum_modeIsometry.hasSum_linearIsometryEquiv_symm (parsevalEquivTorus3 ℂ u)
  change HasSum (fun k => modeIsometry k (parsevalEquivTorus3 ℂ u k))
    ((parsevalEquivTorus3 ℂ).symm (parsevalEquivTorus3 ℂ u)) at h
  simp_rw [toLp_modeSumC]
  simp only [LinearIsometryEquiv.symm_apply_apply, modeIsometry_apply, parsevalEquivTorus3_apply] at h
  exact h

theorem modeSumC_lift (s : Finset (Fin 3 → ℤ)) (u : Lp ℂ 2 haarTorus3) :
    modeSumC s u ∘ euclideanToTorus3 = ∑ k ∈ s, fourierCoeff3 u k • euclideanConjChar3 (-k) := by
  funext x
  simp [modeSumC, euclideanConjChar3, conj_char3_neg]

theorem modeSumC_smooth (s : Finset (Fin 3 → ℤ)) (u : Lp ℂ 2 haarTorus3) :
    ContDiff ℝ ∞ (modeSumC s u ∘ euclideanToTorus3) := by
  rw [modeSumC_lift]
  convert ContDiff.sum (s := s) (fun k _ => (contDiff_euclideanConjChar3 (-k)).const_smul (fourierCoeff3 u k)) using 1
  funext x
  simp

theorem fderiv_modeSumC (s : Finset (Fin 3 → ℤ)) {u d : Lp ℂ 2 haarTorus3} {i : Fin 3}
    (hd : HasWeakPeriodicDeriv u d i) (x : Pos3) :
    fderiv ℝ (modeSumC s u ∘ euclideanToTorus3) x (EuclideanSpace.single i 1) =
      modeSumC s d (euclideanToTorus3 x) := by
  rw [modeSumC_lift]
  have hf (k : Fin 3 → ℤ) : Differentiable ℝ (euclideanConjChar3 (-k)) :=
    (contDiff_euclideanConjChar3 (-k)).differentiable (by simp)
  rw [fderiv_sum (fun k _ => ((hf k).const_smul (fourierCoeff3 u k)) x), sum_apply]
  change ∑ k ∈ s, _ = (∑ k ∈ s, fourierCoeff3 d k • char3C k) (euclideanToTorus3 x)
  rw [ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_const_smul (hf k x), smul_apply, ← EuclideanSpace.basisFun_apply,
    fderiv_euclideanConjChar3, hd.fourierCoeff3]
  simp [euclideanConjChar3, conj_char3_neg, derivModeCoeff, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc]

theorem integral_norm_sq_of_continuous_torus (U : C(Torus3, ℂ)) :
    (∫ x, ‖U x‖^2 ∂lebesgueTorus3CZ) = (2*Real.pi)^3 * ‖ContinuousMap.toLp 2 haarTorus3 ℂ U‖^2 := by
  rw [lebesgueTorus3CZ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)^3)]
  apply congrArg ((2*Real.pi)^3 * ·)
  rw [← integral_sq_norm_complexLp2]
  exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℂ) U).symm.fun_comp
    (fun z : ℂ => ‖z‖^2))

theorem periodic_hardy_coulomb_estimates (m : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (u : Lp ℂ 2 haarTorus3) (d : Fin 3 → Lp ℂ 2 haarTorus3),
      (∀ i, HasWeakPeriodicDeriv u (d i) i) →
      Integrable (fun x => (periodicCoulombGreen x - m)^2 * ‖u x‖^2) lebesgueTorus3CZ ∧
      (∫ x, (periodicCoulombGreen x - m)^2 * ‖u x‖^2 ∂lebesgueTorus3CZ) ≤
        a^2 * (‖u‖^2 + ∑ i, ‖d i‖^2) := by
  obtain ⟨C,hC,hsmooth⟩ := integral_shifted_coulomb_smooth_bound m
  let A := C * (2*Real.pi)^3
  have hA : 0 ≤ A := mul_nonneg hC (by positivity)
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, fun u d hd => ?_⟩
  rw [Real.sq_sqrt hA]
  obtain ⟨S, hS⟩ := Filter.exists_seq_tendsto (Filter.atTop : Filter (Finset (Fin 3 → ℤ)))
  let U := fun n => modeSumC (S n) u
  let D := fun n i => modeSumC (S n) (d i)
  let T := ContinuousMap.toLp (E := ℂ) 2 haarTorus3 ℂ
  have hU : Filter.Tendsto (fun n => T (U n)) Filter.atTop (𝓝 u) := (tendsto_modeSumC u).comp hS
  have hD (i) : Filter.Tendsto (fun n => T (D n i)) Filter.atTop (𝓝 (d i)) := (tendsto_modeSumC (d i)).comp hS
  obtain ⟨s,hinc,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hU).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂haarTorus3, ∀ n, T (U n) x = U n x :=
    ae_all_iff.mpr fun n => ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℂ) (U n)
  let W := fun x => (periodicCoulombGreen x - m)^2
  let H := fun x => W x * ‖u x‖^2
  let Hn := fun n x => W x * ‖U (s n) x‖^2
  have hW : Integrable W lebesgueTorus3CZ := by
    have h : MemLp (fun x => periodicCoulombGreen x - m) 2 lebesgueTorus3CZ :=
      (periodicCoulombGreen_memLp (by norm_num) (by norm_num)).sub (memLp_const _)
    simpa only [Real.norm_eq_abs, sq_abs] using h.integrable_norm_pow (by decide : 2 ≠ 0)
  have hi (n) : Integrable (Hn n) lebesgueTorus3CZ := hW.mul_bdd
    ((U (s n)).continuous.norm.pow 2).aestronglyMeasurable
    (.of_forall fun x => by
      change ‖‖U (s n) x‖^2‖ ≤ ‖U (s n)‖^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((U _).norm_coe_le_norm x) 2)
  have hlim : ∀ᵐ x ∂lebesgueTorus3CZ, Filter.Tendsto (fun n => ENNReal.ofReal (Hn n x)) Filter.atTop
      (𝓝 (ENNReal.ofReal (H x))) := by
    apply Measure.ae_smul_measure
    filter_upwards [hae,hrep] with x hx hy
    change Filter.Tendsto (fun n => T (U (s n)) x) _ _ at hx
    simp only [hy] at hx
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hx.norm.pow 2).const_mul _)
  let E := fun n => ‖T (U (s n))‖^2 + ∑ i, ‖T (D (s n) i)‖^2
  let E0 := ‖u‖^2 + ∑ i, ‖d i‖^2
  have hE : Filter.Tendsto E Filter.atTop (𝓝 E0) := ((hU.comp hinc.tendsto_atTop).norm.pow 2).add
    (tendsto_finsetSum _ fun i _ => ((hD i).comp hinc.tendsto_atTop).norm.pow 2)
  have hb (n) : (∫ x, Hn n x ∂lebesgueTorus3CZ) ≤ A * E n := by
    have hh := hsmooth (U (s n)) (D (s n)) (modeSumC_smooth _ _) (fun i => fderiv_modeSumC (S (s n)) (hd i))
    simp_rw [integral_norm_sq_of_continuous_torus] at hh
    rw [← Finset.mul_sum, ← mul_add, ← mul_assoc] at hh
    exact hh
  have hbound : (∫⁻ x, ENNReal.ofReal (H x) ∂lebesgueTorus3CZ) ≤ ENNReal.ofReal (A*E0) := calc
    _ = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (Hn n x)) Filter.atTop ∂lebesgueTorus3CZ :=
        lintegral_congr_ae (hlim.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (Hn n x) ∂lebesgueTorus3CZ) Filter.atTop :=
        lintegral_liminf_le' fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hi n).aemeasurable
    _ ≤ Filter.liminf (fun n => ENNReal.ofReal (A*E n)) Filter.atTop := by
        apply Filter.liminf_le_liminf (.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hb n)
    _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp (hE.const_mul A)).liminf_eq
  have hnon : 0 ≤ᵐ[lebesgueTorus3CZ] H := .of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hHi : Integrable H lebesgueTorus3CZ :=
    ⟨hW.aestronglyMeasurable.mul (((Lp.aestronglyMeasurable u).smul_measure _).norm.pow 2),
      (hasFiniteIntegral_iff_ofReal hnon).mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hHi, ?_⟩
  have hpos : 0 ≤ A*E0 := mul_nonneg hA (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp ((ofReal_integral_eq_lintegral_ofReal hHi hnon).le.trans hbound)

theorem periodic_hardy_coulomb_bound (m : ℝ) :
    ∃ a_G : ℝ, 0 ≤ a_G ∧ ∀ (u : Lp ℂ 2 haarTorus3) (d1 : Fin 3 → Lp ℂ 2 haarTorus3),
      (∀ i, HasWeakPeriodicDeriv u (d1 i) i) →
      (∫ x, (periodicCoulombGreen x - m)^2 * ‖u x‖^2 ∂lebesgueTorus3CZ) ≤
        a_G^2 * (‖u‖^2 + ∑ i, ‖d1 i‖^2) := by
  obtain ⟨a,ha,h⟩ := periodic_hardy_coulomb_estimates m
  exact ⟨a,ha,fun u d hd => (h u d hd).2⟩

open scoped Laplacian

theorem contDiff_coulombRegularSource : ContDiff ℝ ∞ (coulombRegularSource ∘ torusLift) := by
  have hR : Continuous (coulombRadius3 ∘ torusLift) := continuous_coulombRadius3.comp
    (continuous_pi fun i => (AddCircle.continuous_mk' (2*Real.pi)).comp (continuous_apply i))
  let R := fun x : Fin 3 → ℝ => coulombCutoffLaplacian ‖(WithLp.toLp 2 x : Pos3)‖
  have hRs : ContDiff ℝ ∞ R := by
    have h := (contDiff_euclideanCoulombDifference.laplacian (m := ∞) (by simp)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff
    change ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => Δ euclideanCoulombDifference (WithLp.toLp 2 x)) at h
    simpa only [laplacian_euclideanCoulombDifference] using h
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases hr : 3*Real.pi/8 < coulombRadius3 (torusLift t)
  · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : Fin 3 → ℝ => (0 : ℝ))
    filter_upwards [(isOpen_lt (continuous_const (y := 3*Real.pi/8)) hR).mem_nhds hr] with y hy
    let x := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) (coulombRadius3 (torusLift y))
    have hx : ‖x‖ = coulombRadius3 (torusLift y) := by
      simp [x, EuclideanSpace.single, Real.norm_of_nonneg (show 0 ≤ coulombRadius3 (torusLift y) from Real.sqrt_nonneg _)]
    have h0 := coulombCutoffLaplacian_eq_zero (x := x) (hx ▸ hy)
    change (1/2:ℝ)*coulombCutoffLaplacian (coulombRadius3 (torusLift y)) = 0
    rw [← hx, h0, mul_zero]
  · let y := fun i => (AddCircle.equivIoc (2*Real.pi) (-Real.pi) (torusLift t i) : ℝ)
    have hy : torusLift y = torusLift t := funext fun _ => AddCircle.coe_equivIoc
    have hcube : y ∈ torusCube (fun _ => -Real.pi) := fun i _ => (AddCircle.equivIoc _ _ _).property
    have hnorm : ‖(WithLp.toLp 2 y : Pos3)‖ ≤ 3*Real.pi/8 := by
      rw [← coulombRadius3_torusLift hcube, hy]; exact le_of_not_gt hr
    let O := Set.univ.pi fun _ : Fin 3 => Set.Ioo (-Real.pi) Real.pi
    have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hyO : y ∈ O := by
      intro i _
      have h := (PiLp.norm_apply_le (WithLp.toLp 2 y : Pos3) i).trans hnorm
      have h' : |y i| < Real.pi := lt_of_le_of_lt h (by linarith [Real.pi_pos])
      exact abs_lt.mp h'
    have he : (coulombRegularSource ∘ torusLift) =ᶠ[𝓝 y] fun x => (1/2:ℝ)*R x := by
      filter_upwards [hO.mem_nhds hyO] with x hx
      have hxQ : x ∈ torusCube (fun _ => -Real.pi) := fun i _ => ⟨(hx i trivial).1, by linarith [(hx i trivial).2]⟩
      change _ * coulombCutoffLaplacian _ = _
      rw [coulombRadius3_torusLift hxQ]
    have hloc := (contDiff_const.mul hRs).contDiffAt.congr_of_eventuallyEq he
    let b := y - t
    have hb : torusLift b = 0 := by change torusLift y - torusLift t = 0; rw [hy, sub_self]
    have hcomp : (coulombRegularSource ∘ torusLift) ∘ (fun s => s + b) = coulombRegularSource ∘ torusLift := by
      funext s
      change coulombRegularSource (torusLift s + torusLift b) = _
      rw [hb,add_zero]
      rfl
    rw [← hcomp]
    have hyt : t + b = y := by dsimp [b]; abel
    exact (hyt ▸ hloc : ContDiffAt ℝ ∞ (coulombRegularSource ∘ torusLift) (t+b)).comp t
      (contDiffAt_id.add contDiffAt_const)

theorem unitToTorus3_lift (t : Fin 3 → ℝ) :
    unitToTorus3 (fun i => (t i : UnitAddCircle)) = torusLift ((2*Real.pi) • t) := by
  funext i
  change AddCircle.equivAddCircle 1 (2*Real.pi) _ _ (t i : UnitAddCircle) = _
  rw [AddCircle.equivAddCircle_apply_mk]
  simp [torusLift, mul_comm (t i)]

def unitComplexPull (f : C(Torus3, ℝ)) : C(UnitAddTorus (Fin 3), ℂ) :=
  ⟨fun x => (f (unitToTorus3 x) : ℂ), Complex.continuous_ofReal.comp (f.continuous.comp unitToTorus3.continuous)⟩

theorem unitComplexPull_smooth (f : C(Torus3, ℝ)) :
    (unitComplexPull f : UnitAddTorus (Fin 3) → ℂ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 3) ↔
    ContDiff ℝ ∞ (f ∘ torusLift) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  change ContDiff ℝ ∞ (fun t : Fin 3 → ℝ => (f (unitToTorus3 fun i => (t i : UnitAddCircle)) : ℂ)) ↔ _
  simp_rw [unitToTorus3_lift]
  constructor
  · intro h
    have H := (Complex.reCLM.contDiff.comp h).comp ((contDiff_id (𝕜 := ℝ) (E := Fin 3 → ℝ)).const_smul (2*Real.pi)⁻¹)
    change ContDiff ℝ ∞ (fun t : Fin 3 → ℝ => ((f (torusLift ((2*Real.pi) • ((2*Real.pi)⁻¹ • t))) : ℂ)).re) at H
    change ContDiff ℝ ∞ (fun t => f (torusLift t))
    simpa only [smul_smul, mul_inv_cancel₀ two_pi_ne_zero, one_smul, Complex.ofReal_re] using H
  · intro h
    exact Complex.ofRealCLM.contDiff.comp (h.comp ((contDiff_id (𝕜 := ℝ) (E := Fin 3 → ℝ)).const_smul (2*Real.pi)))

theorem map_unitComplexPull_coeff (L : ℂ →L[ℝ] ℝ) (f : C(Torus3, ℝ)) (k : Fin 3 → ℤ) :
    (2*Real.pi)^3 * L (UnitAddTorus.mFourierCoeff (unitComplexPull f) k) =
    ∫ x, coulombModeTest L k x * f x ∂lebesgueTorus3CZ := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, lebesgueTorus3CZ, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)^3)]
  apply congrArg ((2*Real.pi)^3 * ·)
  have hI : Integrable (fun x => UnitAddTorus.mFourier (-k) x • unitComplexPull f x) volume :=
    ((UnitAddTorus.mFourier (-k)).continuous.smul (unitComplexPull f).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← L.integral_comp_comm hI, ← measurePreserving_unitToTorus3.integral_comp
    unitToTorus3.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [unitComplexPull, coulombModeTest, ContinuousMap.coe_mk, char3_comp_unitToTorus3,
    UnitAddTorus.mFourier_neg, smul_eq_mul]
  rw [mul_comm (conj _), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

theorem contDiff_coulombUnreflectedCorrection : ContDiff ℝ ∞ (coulombUnreflectedCorrection ∘ torusLift) := by
  let g := unitComplexPull coulombUnreflectedCorrection
  let h := unitComplexPull coulombRegularSource
  have hs : (h : UnitAddTorus (Fin 3) → ℂ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 3) :=
    (unitComplexPull_smooth _).2 contDiff_coulombRegularSource
  have hcoeff {k : Fin 3 → ℤ} (hk : k ≠ 0) :
      (freqSq k : ℝ) • UnitAddTorus.mFourierCoeff g k = 2 • UnitAddTorus.mFourierCoeff h k := by
    have he (L : ℂ →L[ℝ] ℝ) :
        L ((freqSq k:ℝ) • UnitAddTorus.mFourierCoeff g k) =
        L (2 • UnitAddTorus.mFourierCoeff h k) := by
      have ht := integral_coulombModeTest_correction L hk
      rw [← map_unitComplexPull_coeff, ← map_unitComplexPull_coeff] at ht
      rw [map_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul]
      apply mul_left_cancel₀ (by positivity : (2*Real.pi)^3 ≠ 0)
      linear_combination ht
    exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)
  have hbound {k : Fin 3 → ℤ} (hk : k ≠ 0) :
      ‖UnitAddTorus.mFourierCoeff g k‖ ≤ 2 * ‖UnitAddTorus.mFourierCoeff h k‖ := by
    have hfreq : 1 ≤ freqSq k := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
      have hi' : (1:ℝ) ≤ |(k i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => (k j:ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      nlinarith [sq_abs (k i : ℝ), sq_le_sq' (by linarith : -|(k i:ℝ)| ≤ 1) hi']
    have he := congrArg norm (hcoeff hk)
    rw [norm_smul, Real.norm_of_nonneg (freqSq_nonneg _), two_smul, ← two_smul ℝ, norm_smul] at he
    norm_num at he
    exact (le_mul_of_one_le_left (norm_nonneg _) hfreq).trans_eq he
  have hsum (n : ℕ) : Summable fun k => ‖UnitAddTorus.mFourierCoeff g k‖ * ‖k‖^n := by
    apply Summable.of_norm_bounded_eventually ((TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hs (R := 1) zero_le_one n).mul_left 2)
    filter_upwards [(Set.finite_singleton (0 : Fin 3 → ℤ)).compl_mem_cofinite] with k hk
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity)), ← mul_assoc]
    exact mul_le_mul (hbound hk) (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖k‖ ≤ 1+1*‖k‖) n)
      (by positivity) (by positivity)
  have habs : Summable (UnitAddTorus.mFourierCoeff g) := Summable.of_norm (by simpa using hsum 0)
  have heq : (fun x => ∑' k, UnitAddTorus.mFourierCoeff g k • UnitAddTorus.mFourier k x) = g := by
    funext x
    exact (UnitAddTorus.hasSum_mFourier_series_apply_of_summable habs x).tsum_eq
  apply (unitComplexPull_smooth _).1
  exact heq ▸ TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions hsum

theorem contDiff_coulombContinuousCorrection : ContDiff ℝ ∞ (coulombContinuousCorrection ∘ torusLift) := by
  have h := contDiff_coulombUnreflectedCorrection
  exact (h.add (h.comp contDiff_neg)).div_const 2

theorem integral_coulombRegularSource : (∫ x, coulombRegularSource x ∂lebesgueTorus3CZ) = 2*Real.pi := by
  have h := integral_coulombModeTest_cutoff Complex.reCLM 0
  simp only [freqSq, Pi.zero_apply, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    zero_mul, Complex.reCLM_apply, Complex.one_re, mul_one] at h
  have ht : (coulombModeTest Complex.reCLM 0 : Torus3 → ℝ) = 1 := by
    funext x; simp [coulombModeTest, char3]
  simp only [ht, Pi.one_apply, one_mul] at h
  linarith

theorem coulombContinuousCorrection_eq : coulombContinuousCorrection = coulombUnreflectedCorrection := by
  have : lebesgueTorus3CZ.IsOpenPosMeasure := by rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
  let T := ContinuousMap.toLp (E := ℝ) 2 lebesgueTorus3CZ ℝ
  apply (ContinuousMap.toLp_injective lebesgueTorus3CZ (𝕜 := ℝ) (p := 2))
  change T coulombContinuousCorrection = T coulombUnreflectedCorrection
  apply sub_eq_zero.mp
  apply eq_zero_of_physicalFourierMoment (by norm_num) (by norm_num)
  intro k
  rw [map_sub, sub_eq_zero]
  have he (L : ℂ →L[ℝ] ℝ) (g : C(Torus3, ℝ)) : L (physicalFourierMoment 2 k (T g)) =
      ∫ x, coulombModeTest L k x * g x ∂lebesgueTorus3CZ := by
    rw [map_physicalFourierMoment]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) lebesgueTorus3CZ (𝕜 := ℝ) g] with x hx using congrArg (_ * ·) hx
  have hL (L : ℂ →L[ℝ] ℝ) : L (physicalFourierMoment 2 k (T coulombContinuousCorrection)) =
      L (physicalFourierMoment 2 k (T coulombUnreflectedCorrection)) := by
    rw [he,he]
    by_cases hk : k = 0
    · subst k
      have ht : (coulombModeTest L 0 : Torus3 → ℝ) = fun _ => L 1 := by funext x; simp [coulombModeTest, char3]
      simp only [ht, integral_const_mul, integral_coulombContinuousCorrection]
      have hzero : (∫ x, coulombUnreflectedCorrection x ∂lebesgueTorus3CZ) = 0 := by
        change (∫ x, (coulombPoissonCorrection.val.contRep (by norm_num)) x ∂lebesgueTorus3CZ) = 0
        rw [integral_congr_ae (coulombPoissonCorrection.val.contRep_ae_eq (by norm_num))]
        let : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
        rw [← integralTorus3CLM_apply 4 (by norm_num)]
        exact coulombPoissonCorrection.property
      rw [hzero]
    · have hfreq : freqSq k ≠ 0 := by
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
        exact (Finset.sum_pos' (fun j _ => sq_nonneg (k j : ℝ))
          ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩).ne'
      exact mul_left_cancel₀ hfreq ((integral_coulombModeTest_evenCorrection L hk).trans (integral_coulombModeTest_correction L hk).symm)
  exact Complex.ext (hL Complex.reCLM) (hL Complex.imCLM)

theorem coulombPoissonCorrection_equation :
    (fun x => - ∑ i : Fin 3, coulombPoissonCorrection.val.d2 i i x) =ᵐ[lebesgueTorus3CZ]
      fun x => coulombCutoffLaplacian (coulombRadius3 x) - 4*Real.pi/(2*Real.pi)^3 := by
  let : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let f := ContinuousMap.toLp (E := ℝ) 4 lebesgueTorus3CZ ℝ coulombRegularSource
  let I := integralTorus3CLM 4 (by norm_num)
  let V := (2*Real.pi)^3
  let d (i : Fin 3) := coulombPoissonCorrection.val.d2 i i
  let k := Lp.const 4 lebesgueTorus3CZ (I f / V)
  have he := congrArg Subtype.val negHalfLaplacian_coulombPoissonCorrection
  rw [negHalfLaplacianCLE_apply] at he
  change -(1/2:ℝ) • ∑ i, d i = f - k at he
  have hI : I f = 2*Real.pi := by
    rw [show I f = _ from integralTorus3CLM_apply 4 (by norm_num) f, integral_congr_ae
      (ContinuousMap.coeFn_toLp (p := 4) lebesgueTorus3CZ (𝕜 := ℝ) coulombRegularSource), integral_coulombRegularSource]
  have hsum : (↑↑(∑ i, d i) : Torus3 → ℝ) =ᵐ[lebesgueTorus3CZ] fun x => ∑ i, d i x := by
    simp only [Fin.sum_univ_three]
    filter_upwards [Lp.coeFn_add (d 0+d 1) (d 2), Lp.coeFn_add (d 0) (d 1)] with x h1 h2
    exact h1.trans (congrArg (· + d 2 x) h2)
  filter_upwards [hsum, Lp.coeFn_smul (-(1/2:ℝ)) (∑ i, d i), Lp.coeFn_sub f k,
    ContinuousMap.coeFn_toLp (p := 4) lebesgueTorus3CZ (𝕜 := ℝ) coulombRegularSource,
    Lp.coeFn_const 4 lebesgueTorus3CZ (I f / V)] with x hsumx hleft hright hf hk
  have hx := congrArg (fun z : Lp ℝ 4 lebesgueTorus3CZ => z x) he
  change (-(1/2:ℝ) • ∑ i, d i) x = (f-k) x at hx
  rw [hleft,hright, Pi.smul_apply, Pi.sub_apply, hsumx, show f x = _ from hf, show k x = I f / V from hk, hI] at hx
  change -(1/2:ℝ) * (∑ i, d i x) = (1/2:ℝ) * coulombCutoffLaplacian (coulombRadius3 x) - 2*Real.pi/V at hx
  change -(∑ i, d i x) = _ - 4*Real.pi/V
  simp only [div_eq_mul_inv] at hx ⊢
  linarith

theorem contDiff_periodicPartialReal {φ : Torus3 → ℝ} (h : ContDiff ℝ ∞ (φ ∘ torusLift)) (i : Fin 3) :
    ContDiff ℝ ∞ (periodicPartialReal i φ ∘ torusLift) := by
  change ContDiff ℝ ∞ (fun t => periodicPartialReal i φ (torusLift t))
  simp_rw [periodicPartialReal_torusLift]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := Pi.single i 1))

theorem periodicPartialReal_mul {φ ψ : Torus3 → ℝ} (hφ : ContDiff ℝ ∞ (φ ∘ torusLift))
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusLift)) (i : Fin 3) (x : Torus3) :
    periodicPartialReal i (φ*ψ) x = φ x * periodicPartialReal i ψ x + ψ x * periodicPartialReal i φ x := by
  let t : Fin 3 → ℝ := fun i => (x i).out
  have ht : torusLift t = x := funext fun i => Quotient.out_eq (x i)
  rw [← ht]
  simp only [periodicPartialReal_torusLift]
  change (fderiv ℝ ((φ ∘ torusLift) * (ψ ∘ torusLift)) t) _ = _
  rw [fderiv_mul (hφ.differentiable (by simp) t) (hψ.differentiable (by simp) t), add_apply, smul_apply, smul_apply]
  rfl

theorem periodicPartialReal_comp {φ : Torus3 → ℝ} (hφ : ContDiff ℝ ∞ (φ ∘ torusLift))
    (F : ℝ → ℝ) (hF : Differentiable ℝ F) (i : Fin 3) (x : Torus3) :
    periodicPartialReal i (F ∘ φ) x = deriv F (φ x) * periodicPartialReal i φ x := by
  let t : Fin 3 → ℝ := fun i => (x i).out
  have ht : torusLift t = x := funext fun i => Quotient.out_eq (x i)
  rw [← ht]
  simp only [periodicPartialReal_torusLift]
  change (fderiv ℝ (F ∘ (φ ∘ torusLift)) t) _ = _
  rw [((hF _).hasDerivAt.comp_hasFDerivAt t (hφ.differentiable (by simp) t).hasFDerivAt).fderiv, smul_apply]
  rfl

theorem integral_by_parts_periodicReal {φ ψ : Torus3 → ℝ} (hφ : ContDiff ℝ ∞ (φ ∘ torusLift))
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusLift)) (i : Fin 3) :
    (∫ x, periodicPartialReal i φ x * ψ x ∂haarTorus3) = -(∫ x, φ x * periodicPartialReal i ψ x ∂haarTorus3) := by
  have h := integral_periodicPartialReal_eq_zero (φ := φ*ψ) (hφ.mul hψ) i
  simp_rw [periodicPartialReal_mul hφ hψ] at h
  rw [lebesgueTorus3CZ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*Real.pi)^3),
    smul_eq_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left (by positivity : (2*Real.pi)^3 ≠ 0)
  have h1 : Integrable (fun x => φ x * periodicPartialReal i ψ x) haarTorus3 :=
    ((continuous_of_contDiff_torusLift hφ).mul (continuous_periodicPartialReal hψ i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun x => ψ x * periodicPartialReal i φ x) haarTorus3 :=
    ((continuous_of_contDiff_torusLift hψ).mul (continuous_periodicPartialReal hφ i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add h1 h2] at hz
  simp_rw [mul_comm (periodicPartialReal i φ _)]
  linarith

def realModeSum (s : Finset (Fin 3 → ℤ)) (u : Lp ℂ 2 haarTorus3) : C(Torus3, ℝ) :=
  (⟨Complex.re, Complex.continuous_re⟩ : C(ℂ, ℝ)).comp (modeSumC s u)

theorem realModeSum_eq (s : Finset (Fin 3 → ℤ)) (u : Lp ℂ 2 haarTorus3) :
    realModeSum s u = ∑ k ∈ s, realChar3C k (fourierCoeff3 u k) := by
  ext x
  simp [realModeSum, modeSumC, realChar3C, ContinuousMap.sum_apply, Complex.re_sum, mul_comm]

theorem realModeSum_smooth (s : Finset (Fin 3 → ℤ)) (u : Lp ℂ 2 haarTorus3) :
    ContDiff ℝ ∞ (realModeSum s u ∘ torusLift) := by
  rw [realModeSum_eq]
  change ContDiff ℝ ∞ (fun x => (∑ k ∈ s, realChar3C k (fourierCoeff3 u k)) (torusLift x))
  simp_rw [ContinuousMap.sum_apply]
  exact ContDiff.sum fun k _ => (realChar3C_smooth_and_deriv k _).1

theorem periodicPartialReal_modeSum (s : Finset (Fin 3 → ℤ)) {u d : Lp ℂ 2 haarTorus3} {i : Fin 3}
    (h : HasWeakPeriodicDeriv u d i) : periodicPartialReal i (realModeSum s u) = realModeSum s d := by
  funext x
  let t : Fin 3 → ℝ := fun j => (x j).out
  have ht : torusLift t = x := funext fun j => Quotient.out_eq (x j)
  rw [← ht, periodicPartialReal_torusLift, realModeSum_eq, realModeSum_eq, ContinuousMap.sum_apply]
  change fderiv ℝ (fun t => (∑ k ∈ s, realChar3C k (fourierCoeff3 u k)) (torusLift t)) t _ = _
  simp_rw [ContinuousMap.sum_apply]
  rw [fderiv_fun_sum (u := s) (A := fun k t => realChar3C k (fourierCoeff3 u k) (torusLift t)) (fun k _ => (realChar3C_smooth_and_deriv k (fourierCoeff3 u k)).1.differentiable (by simp) t), sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact ((realChar3C_smooth_and_deriv k _).2 t i).trans (by rw [h.fourierCoeff3]; rfl)

theorem realModeSum_tendsto_lp (u : Lp ℂ 2 haarTorus3) :
    Filter.Tendsto (fun s => ContinuousMap.toLp 2 haarTorus3 ℝ (realModeSum s u)) Filter.atTop
      (𝓝 (Complex.reCLM.compLp u)) := by
  have hn (s) : ContinuousMap.toLp 2 haarTorus3 ℝ (realModeSum s u) =
      Complex.reCLM.compLpL 2 haarTorus3 (ContinuousMap.toLp 2 haarTorus3 ℂ (modeSumC s u)) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℝ) (realModeSum s u),
      Complex.reCLM.coeFn_compLpL (ContinuousMap.toLp 2 haarTorus3 ℂ (modeSumC s u)),
      ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℂ) (modeSumC s u)] with x hx hy hz
    rw [hx,hy,hz]
    rfl
  simp_rw [hn]
  exact ((Complex.reCLM.compLpL 2 haarTorus3).continuous.tendsto _).comp (tendsto_modeSumC u)

theorem PeriodicW2p.realModeSum_tendsto_contRep {hp : 1 < p} {ht : p ≠ ⊤} (u : PeriodicW2p p hp ht) (hp2 : 2 < p) :
    Filter.Tendsto (fun s => realModeSum s (u.toComplexH2 hp2.le).toL2) Filter.atTop (𝓝 (u.contRep hp2)) := by
  let v := (u.toComplexH2 hp2.le).toL2
  let a := fun k => fourierCoeff3 v k • char3C k
  have hsum : Summable a := .of_norm_bounded (u.toComplexH2 hp2.le).summable_norm_coeff
    (fun k => by simp [a, v, norm_smul, char3C_norm])
  let f : C(Torus3, ℂ) := ∑' k, a k
  have hC : Filter.Tendsto (fun s => modeSumC s v) Filter.atTop (𝓝 f) := hsum.hasSum
  let R := fun z : C(Torus3, ℂ) => (⟨Complex.re, Complex.continuous_re⟩ : C(ℂ, ℝ)).comp z
  have hR : Continuous R := ContinuousMap.continuous_postcomp _
  have hRlim := (hR.tendsto f).comp hC
  let T := ContinuousMap.toLp (E := ℝ) 2 haarTorus3 ℝ
  have he : T (R f) = Complex.reCLM.compLp v := tendsto_nhds_unique ((T.continuous.tendsto _).comp hRlim)
    (realModeSum_tendsto_lp v)
  have : haarTorus3.IsOpenPosMeasure := by unfold haarTorus3; infer_instance
  have heq : R f = u.contRep hp2 := by
    apply ContinuousMap.toLp_injective haarTorus3 (𝕜 := ℝ) (p := 2)
    rw [show ContinuousMap.toLp 2 haarTorus3 ℝ (R f) = _ from he]
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp v, coeFn_complexHaarL2OfLp hp2.le u.toLp,
      ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℝ) (u.contRep hp2),
      (ae_mono haarTorus3_le_lebesgueTorus3CZ (u.contRep_ae_eq hp2))] with x hx hy hz ht'
    exact hx.trans ((congrArg Complex.re hy).trans (ht'.symm.trans hz.symm))
  exact heq ▸ hRlim

def weightedHaarL2Pair (w : C(Torus3, ℝ)) (a b : Lp ℝ 2 haarTorus3) : ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing haarTorus3 ⊤ 1 (ContinuousMap.toLp ⊤ haarTorus3 ℝ w)
    ((ContinuousLinearMap.mul ℝ ℝ).holderL haarTorus3 2 2 1 a b)

theorem weightedHaarL2Pair_eq (w : C(Torus3, ℝ)) (a b : Lp ℝ 2 haarTorus3) :
    weightedHaarL2Pair w a b = ∫ x, w x * (a x * b x) ∂haarTorus3 := by
  rw [weightedHaarL2Pair, ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.holderL_apply_apply]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) haarTorus3 (𝕜 := ℝ) w,
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) a b] with x hx hy
  rw [hx, hy]
  rfl

def haarRealContinuousL2 : C(Torus3,ℝ) →L[ℝ] Lp ℝ 2 haarTorus3 :=
  ContinuousMap.toLp 2 haarTorus3 ℝ

def haarRealContinuousLinf : C(Torus3,ℝ) →L[ℝ] Lp ℝ ⊤ haarTorus3 :=
  ContinuousMap.toLp ⊤ haarTorus3 ℝ

def haarL2Multiply : Lp ℝ 2 haarTorus3 →L[ℝ] Lp ℝ 2 haarTorus3 →L[ℝ] Lp ℝ 1 haarTorus3 :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL haarTorus3 2 2 1

def haarL1Pair : Lp ℝ ⊤ haarTorus3 →L[ℝ] Lp ℝ 1 haarTorus3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing haarTorus3 ⊤ 1

theorem tendsto_bilinear_torus {ι E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (M : E →L[ℝ] F →L[ℝ] G) {l : Filter ι} {a : ι → E} {b : ι → F} {A : E} {B : F}
    (ha : Filter.Tendsto a l (𝓝 A)) (hb : Filter.Tendsto b l (𝓝 B)) :
    Filter.Tendsto (fun i => M (a i) (b i)) l (𝓝 (M A B)) :=
  (M.continuous₂.tendsto (A,B)).comp (ha.prodMk_nhds hb)

theorem haarL1Pair_integral (w : C(Torus3,ℝ)) (a b : Lp ℝ 2 haarTorus3) :
    haarL1Pair (haarRealContinuousLinf w) (haarL2Multiply a b) =
      ∫ x, w x * (a x * b x) ∂haarTorus3 := weightedHaarL2Pair_eq w a b

theorem haarL1Pair_integral_cont (w a b : C(Torus3,ℝ)) :
    haarL1Pair (haarRealContinuousLinf w) (haarL2Multiply (haarRealContinuousL2 a) (haarRealContinuousL2 b)) =
      ∫ x, w x * (a x * b x) ∂haarTorus3 := by
  rw [haarL1Pair_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℝ) a,
    ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℝ) b] with x h1 h2
  exact congrArg (w x * ·) (congrArg₂ (·*·) h1 h2)

theorem tendsto_integral_weighted_continuous {ι : Type*} {l : Filter ι}
    (w : ι → C(Torus3, ℝ)) {W : C(Torus3, ℝ)} (hw : Filter.Tendsto w l (𝓝 W))
    (a b : ι → C(Torus3, ℝ)) (A B : Lp ℝ 2 haarTorus3)
    (ha : Filter.Tendsto (fun i => ContinuousMap.toLp 2 haarTorus3 ℝ (a i)) l (𝓝 A))
    (hb : Filter.Tendsto (fun i => ContinuousMap.toLp 2 haarTorus3 ℝ (b i)) l (𝓝 B)) :
    Filter.Tendsto (fun i => ∫ x, w i x * (a i x * b i x) ∂haarTorus3) l
      (𝓝 (∫ x, W x * (A x * B x) ∂haarTorus3)) := by
  change Filter.Tendsto (fun i => haarRealContinuousL2 (a i)) l (𝓝 A) at ha
  change Filter.Tendsto (fun i => haarRealContinuousL2 (b i)) l (𝓝 B) at hb
  simp_rw [← haarL1Pair_integral_cont, ← haarL1Pair_integral]
  exact tendsto_bilinear_torus haarL1Pair (haarRealContinuousLinf.continuous.tendsto W |>.comp hw)
    (tendsto_bilinear_torus haarL2Multiply ha hb)

theorem integral_second_chain_smooth (φ U D H : C(Torus3, ℝ)) (F : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) (hU : ContDiff ℝ ∞ (U ∘ torusLift)) (hF : ContDiff ℝ ∞ F)
    (i : Fin 3) (hD : periodicPartialReal i U = D) (hH : periodicPartialReal i D = H) :
    (∫ x, periodicPartialReal i (periodicPartialReal i φ) x * F (U x) ∂haarTorus3) =
      (∫ x, (φ x * deriv (deriv F) (U x)) * (D x * D x) ∂haarTorus3) +
      ∫ x, (φ x * deriv F (U x)) * H x ∂haarTorus3 := by
  have hF' := (contDiff_infty_iff_deriv.mp hF).2
  have hF'' := (contDiff_infty_iff_deriv.mp hF').2
  have hDU := contDiff_periodicPartialReal hU i
  rw [hD] at hDU
  have hfirst : periodicPartialReal i (F ∘ U) = (deriv F ∘ U) * D := by
    funext x
    rw [periodicPartialReal_comp hU F (hF.differentiable (by simp)), hD]
    rfl
  have hent := integral_by_parts_periodicReal (ψ := F ∘ U) (contDiff_periodicPartialReal hφ i) (hF.comp hU) i
  rw [hfirst, integral_by_parts_periodicReal (ψ := (deriv F ∘ U) * D) hφ ((hF'.comp hU).mul hDU) i, neg_neg] at hent
  refine hent.trans ?_
  have he (x : Torus3) : φ x * periodicPartialReal i ((deriv F ∘ U) * D) x =
      (φ x * deriv (deriv F) (U x)) * (D x * D x) + (φ x * deriv F (U x)) * H x := by
    rw [periodicPartialReal_mul (hF'.comp hU) hDU, periodicPartialReal_comp hU (deriv F) (hF'.differentiable (by simp)),
      hH,hD]
    simp only [Function.comp_apply]
    ring
  simp_rw [he]
  exact integral_add
    (((φ.continuous.mul (hF''.continuous.comp U.continuous)).mul (D.continuous.mul D.continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((φ.continuous.mul (hF'.continuous.comp U.continuous)).mul H.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))

theorem integral_second_chain_periodicW2p {hp : 1 < p} {ht : p ≠ ⊤}
    (u : PeriodicW2p p hp ht) (hp2 : 2 < p) (φ : C(Torus3, ℝ))
    (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (i : Fin 3) :
    (∫ x, periodicPartialReal i (periodicPartialReal i φ) x * F (u.contRep hp2 x) ∂haarTorus3) =
      (∫ x, (φ x * deriv (deriv F) (u.contRep hp2 x)) * (u.d1 i x * u.d1 i x) ∂haarTorus3) +
      ∫ x, (φ x * deriv F (u.contRep hp2 x)) * u.d2 i i x ∂haarTorus3 := by
  let v := u.toComplexH2 hp2.le
  let U (s : Finset (Fin 3 → ℤ)) := realModeSum s v.toL2
  let D (s : Finset (Fin 3 → ℤ)) := realModeSum s (v.d1 i)
  let H (s : Finset (Fin 3 → ℤ)) := realModeSum s (v.d2 i i)
  let d := Complex.reCLM.compLp (v.d1 i)
  let h := Complex.reCLM.compLp (v.d2 i i)
  have hds : d =ᵐ[haarTorus3] u.d1 i := by
    filter_upwards [Complex.reCLM.coeFn_compLp (v.d1 i), coeFn_complexHaarL2OfLp hp2.le (u.d1 i)] with x hx hy
    exact hx.trans (congrArg Complex.re hy)
  have hhs : h =ᵐ[haarTorus3] u.d2 i i := by
    filter_upwards [Complex.reCLM.coeFn_compLp (v.d2 i i), coeFn_complexHaarL2OfLp hp2.le (u.d2 i i)] with x hx hy
    exact hx.trans (congrArg Complex.re hy)
  let r := u.contRep hp2
  let dφ : C(Torus3, ℝ) := ⟨_, continuous_periodicPartialReal (contDiff_periodicPartialReal hφ i) i⟩
  let T := ContinuousMap.toLp (E := ℝ) 2 haarTorus3 ℝ
  let one := (1 : C(Torus3, ℝ))
  have hone := ContinuousMap.coeFn_toLp (p := 2) haarTorus3 (𝕜 := ℝ) one
  have hU : Filter.Tendsto U Filter.atTop (𝓝 r) := u.realModeSum_tendsto_contRep hp2
  have hD : Filter.Tendsto (fun s => T (D s)) Filter.atTop (𝓝 d) := realModeSum_tendsto_lp _
  have hH : Filter.Tendsto (fun s => T (H s)) Filter.atTop (𝓝 h) := realModeSum_tendsto_lp _
  have hweight (a : C(Torus3, ℝ)) (G : C(ℝ, ℝ)) : Filter.Tendsto (fun s => a * G.comp (U s))
      Filter.atTop (𝓝 (a * G.comp r)) := tendsto_const_nhds.mul ((ContinuousMap.continuous_postcomp G).tendsto _ |>.comp hU)
  let F₀ : C(ℝ,ℝ) := ⟨F,hF.continuous⟩
  let F₁ : C(ℝ,ℝ) := ⟨deriv F,(contDiff_infty_iff_deriv.mp hF).2.continuous⟩
  let F₂ : C(ℝ,ℝ) := ⟨deriv (deriv F),(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hF).2).2.continuous⟩
  have hL := tendsto_integral_weighted_continuous _ (hweight dφ F₀) (fun _ => one) (fun _ => one)
    (T one) (T one) tendsto_const_nhds tendsto_const_nhds
  have hR := (tendsto_integral_weighted_continuous _ (hweight φ F₂) D D d d hD hD).add
    (tendsto_integral_weighted_continuous _ (hweight φ F₁) H (fun _ => one) h (T one) hH tendsto_const_nhds)
  have he (s) := integral_second_chain_smooth φ (U s) (D s) (H s) F hφ (realModeSum_smooth _ _) hF i
    (periodicPartialReal_modeSum s (v.hasDeriv1 i)) (periodicPartialReal_modeSum s (v.hasDeriv2 i i))
  simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, one, ContinuousMap.one_apply,
    mul_one, ContinuousMap.coe_mk, F₀, F₁, F₂] at hL hR
  have heq := tendsto_nhds_unique_of_eventuallyEq hL hR (Filter.Eventually.of_forall he)
  calc
    _ = ∫ x, dφ x * F (r x) * (T one x * T one x) ∂haarTorus3 := by
      apply integral_congr_ae
      filter_upwards [hone] with x hx
      rw [show T one x = 1 from hx, one_mul, mul_one]
      rfl
    _ = _ := heq
    _ = _ := by
      congr 1
      · apply integral_congr_ae
        filter_upwards [hds] with x hx using congrArg (fun t => φ x * deriv (deriv F) (r x) * (t*t)) hx
      · apply integral_congr_ae
        filter_upwards [hhs,hone] with x hx hy
        change _ * (h x * T one x) = _
        rw [hx, show T one x = 1 from hy, mul_one]

theorem exists_smooth_sqrt_extension {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ t, δ ≤ t →
      F t = Real.sqrt t ∧ deriv F t = 1/(2*Real.sqrt t) ∧
        deriv (deriv F) t = -(1/(4*(Real.sqrt t)^3)) := by
  let θ : ContDiffBump (0 : ℝ) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let F (x : ℝ) := (1-θ x)*Real.sqrt x
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [θ.eventuallyEq_one] with y hy
      simp [F, show θ y = 1 from hy]
    · exact (contDiffAt_const.sub θ.contDiffAt).mul (Real.contDiffAt_sqrt hx)
  · intro t ht
    have hpos := hδ.trans_le ht
    have he : F =ᶠ[𝓝 t] Real.sqrt := by
      filter_upwards [lt_mem_nhds (show δ/2 < t by linarith)] with y hy
      have hz : θ y = 0 := θ.zero_of_le_dist (by
        change δ/2 ≤ dist y 0
        rw [Real.dist_eq, sub_zero,abs_of_pos (by linarith)]
        exact hy.le)
      simp [F,hz]
    refine ⟨he.self_of_nhds, he.deriv_eq.trans (Real.hasDerivAt_sqrt hpos.ne').deriv, ?_⟩
    have he' : deriv F =ᶠ[𝓝 t] fun y => (2*Real.sqrt y)⁻¹ := by
      filter_upwards [he.deriv, lt_mem_nhds hpos] with y hy hz
      rw [hy,(Real.hasDerivAt_sqrt hz.ne').deriv,one_div]
    rw [he'.deriv_eq]
    refine (((Real.hasDerivAt_sqrt hpos.ne').const_mul (2:ℝ)).inv (by positivity)).deriv.trans ?_
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
    ring

theorem laplacian_sqrt_weak_eq {hp2 : 2 < p} {hp3 : p < 3} {N : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2) (ne_top_of_lt hp3)}
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 N) (φ : C(Torus3, ℝ))
    (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    (∫ x, (∑ i : Fin 3, periodicPartialReal i (periodicPartialReal i φ) x) *
        Real.sqrt (ρ.contRep hp2 x) ∂lebesgueTorus3CZ) =
      ∫ x, φ x * (2 * Real.sqrt (ρ.contRep hp2 x)) *
        ((∑ i, ρ.d2 i i x) / (4*ρ.contRep hp2 x) -
          ρ.gradNormSq x / (8*(ρ.contRep hp2 x)^2)) ∂lebesgueTorus3CZ := by
  let r := ρ.contRep hp2
  let δ := sInf (Set.range r)
  have hδ : 0 < δ := hρ.2
  have hr (x) : δ ≤ r x := csInf_le (isCompact_range r.continuous).bddBelow ⟨x,rfl⟩
  obtain ⟨F,hF,hFt⟩ := exists_smooth_sqrt_extension hδ
  let A (i : Fin 3) (x : Torus3) := (φ x * deriv (deriv F) (r x)) * (ρ.d1 i x * ρ.d1 i x)
  let B (i : Fin 3) (x : Torus3) := (φ x * deriv F (r x)) * ρ.d2 i i x
  let L (i : Fin 3) (x : Torus3) := periodicPartialReal i (periodicPartialReal i φ) x * F (r x)
  have hA (i) : Integrable (A i) haarTorus3 := by
    have hw : MemLp (fun x => φ x * deriv (deriv F) (r x)) ⊤ haarTorus3 :=
      (φ.continuous.mul ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hF).2).2.continuous.comp r.continuous)).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hd := ((Lp.memLp (ρ.d1 i)).mono_measure haarTorus3_le_lebesgueTorus3CZ).mono_exponent hp2.le
    have hdd : Integrable (fun x => ρ.d1 i x * ρ.d1 i x) haarTorus3 := by
      simpa only [Real.norm_eq_abs, sq_abs, ← sq] using hd.integrable_norm_pow (by decide : 2 ≠ 0)
    exact memLp_one_iff_integrable.mp (hw.fun_mul (memLp_one_iff_integrable.mpr hdd) (r := 1))
  have hB (i) : Integrable (B i) haarTorus3 := by
    have hw : MemLp (fun x => φ x * deriv F (r x)) ⊤ haarTorus3 :=
      (φ.continuous.mul ((contDiff_infty_iff_deriv.mp hF).2.continuous.comp r.continuous)).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hd := ((Lp.memLp (ρ.d2 i i)).mono_measure haarTorus3_le_lebesgueTorus3CZ).mono_exponent (le_trans (by norm_num : (1:ℝ≥0∞) ≤ 2) hp2.le)
    exact memLp_one_iff_integrable.mp (hw.fun_mul hd (r := 1))
  have hL (i) : Integrable (L i) haarTorus3 :=
    ((continuous_periodicPartialReal (contDiff_periodicPartialReal hφ i) i).mul (hF.continuous.comp r.continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum : (∫ x, ∑ i, L i x ∂haarTorus3) = ∫ x, ∑ i, (A i x + B i x) ∂haarTorus3 := by
    rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum (f := fun i x => A i x + B i x) _ (fun i _ => (hA i).add (hB i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_add (f := A i) (g := B i) (hA i) (hB i)]
    exact integral_second_chain_periodicW2p ρ hp2 φ hφ F hF i
  simp only [lebesgueTorus3CZ,integral_smul_measure]
  congr 1
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) (hsum.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  · simp only [L, Finset.sum_mul, (hFt _ (hr x)).1,r]
  · have hx := hδ.trans_le (hr x)
    have hs := Real.sq_sqrt hx.le
    have hspos := Real.sqrt_pos.mpr hx
    change ∑ i, (A i x + B i x) = φ x * (2*Real.sqrt (r x)) *
      ((∑ i, ρ.d2 i i x)/(4*r x) - (∑ i, (ρ.d1 i x)^2)/(8*(r x)^2))
    simp only [A,B,(hFt _ (hr x)).2.1,(hFt _ (hr x)).2.2, ← sq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hs]
    simp only [Real.sqrt_sq hspos.le]
    field_simp [hspos.ne']
    ring

end FormalChemPDE.Periodic
