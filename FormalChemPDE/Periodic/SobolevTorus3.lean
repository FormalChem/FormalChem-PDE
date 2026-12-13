/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.FiberOperatorSquare8A9
public import FormalChemPDE.ManyBody.Antisymmetric
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.PSeries
public import FormalChemPDE.ManyBody.SobolevL6
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Algebra.Module.ZLattice.Summable
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Pi
public import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
public import TauCeti.Data.ENNReal.InterpolatedExponent
public import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
public import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
public import TauCeti.MeasureTheory.Function.Lp.Exponent
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.Normed.Lp.Interchange
public import TauCeti.MeasureTheory.Function.Lp.PiLp
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

abbrev torusVol : ℝ := (2 * Real.pi) ^ 3

theorem torusVol_pos : 0 < torusVol := by unfold torusVol; positivity

abbrev lebesgueTorus3 : Measure Torus3 := ENNReal.ofReal torusVol • haarTorus3

abbrev Torus3N (N : ℕ) := Fin N → Torus3

def haarTorus3N (N : ℕ) : Measure (Torus3N N) :=
  Measure.pi fun _ => haarTorus3

def lebesgueTorus3N (N : ℕ) : Measure (Torus3N N) :=
  Measure.pi fun _ => lebesgueTorus3

instance (N : ℕ) : IsProbabilityMeasure (haarTorus3N N) := by
  unfold haarTorus3N
  infer_instance

instance : IsFiniteMeasure lebesgueTorus3 :=
  ⟨by simp [lebesgueTorus3]⟩

instance (N : ℕ) : IsFiniteMeasure (lebesgueTorus3N N) := by
  unfold lebesgueTorus3N
  infer_instance

theorem lebesgueTorus3N_eq_smul_haarTorus3N (N : ℕ) :
    lebesgueTorus3N N = ENNReal.ofReal torusVol ^ N • haarTorus3N N := by
  refine Measure.pi_eq fun s _ => ?_
  simp [haarTorus3N, lebesgueTorus3, Measure.pi_pi, Finset.prod_mul_distrib]

def torusSplit {n : ℕ} (i : Fin (n + 1)) :
    Torus3N (n + 1) ≃ᵐ Torus3 × Torus3N n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => Torus3) i

theorem measurePreserving_torusSplit {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (torusSplit i) (lebesgueTorus3N (n + 1))
      (lebesgueTorus3.prod (lebesgueTorus3N n)) :=
  measurePreserving_piFinSuccAbove (fun _ => lebesgueTorus3) i

theorem measurePreserving_torusSplit_haar {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (torusSplit i) (haarTorus3N (n + 1))
      (haarTorus3.prod (haarTorus3N n)) :=
  measurePreserving_piFinSuccAbove (fun _ => haarTorus3) i

def torusSplitPair {n : ℕ} (i j : Fin (n + 2)) (h : j ≠ i := by first | exact Ne.symm Fin.zero_ne_one | decide) :
    Torus3N (n + 2) ≃ᵐ (Torus3 × Torus3) × Torus3N n :=
  ((torusSplit i).trans ((MeasurableEquiv.refl _).prodCongr
    (torusSplit ((finSuccAboveEquiv i).symm ⟨j, h⟩)))).trans MeasurableEquiv.prodAssoc.symm

theorem measurePreserving_torusSplitPair {n : ℕ} (i j : Fin (n + 2)) (h : j ≠ i) :
    MeasurePreserving (torusSplitPair i j h) (lebesgueTorus3N (n + 2))
      ((lebesgueTorus3.prod lebesgueTorus3).prod (lebesgueTorus3N n)) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp
    (((MeasurePreserving.id lebesgueTorus3).prod
      (measurePreserving_torusSplit ((finSuccAboveEquiv i).symm ⟨j, h⟩))).comp
      (measurePreserving_torusSplit i))

def spinSpaceSplit {n q : ℕ} (i : Fin (n + 1)) :
    SpinSpace (n + 1) q ≃ₗᵢ[ℂ] WithLp 2 (Fin q → SpinSpace n q) :=
  let e := (Fin.insertNthEquiv (fun _ => Fin q) i).symm.trans
    (Equiv.sigmaEquivProd (Fin q) (Fin n → Fin q)).symm
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
    (.piLpCurry ℂ 2 (fun _ _ => ℂ))

abbrev L2Torus3N (N q : ℕ) := Lp (SpinSpace N q) 2 (lebesgueTorus3N N)

abbrev RealSpinSpace (N q : ℕ) := EuclideanSpace ℝ (Fin N → Fin q)


/-- The particle permutation on wavefunctions acts on both positions and spins. -/
def torusPermL2 (𝕜 : Type*) [RCLike 𝕜] {N q : ℕ} (π : Equiv.Perm (Fin N)) :
    Lp (EuclideanSpace 𝕜 (Fin N → Fin q)) 2 (lebesgueTorus3N N) →L[𝕜]
      Lp (EuclideanSpace 𝕜 (Fin N → Fin q)) 2 (lebesgueTorus3N N) :=
  let S := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (π.arrowCongr (Equiv.refl (Fin q)))
  (S.toContinuousLinearMap.compLpL 2 _).comp
    (Lp.compMeasurePreservingₗᵢ 𝕜 _
      (measurePreserving_piCongrLeft (fun _ : Fin N => lebesgueTorus3) π.symm)).toContinuousLinearMap

def antisymmetricL2TorusSubspace (𝕜 : Type*) [RCLike 𝕜] (N q : ℕ) :
    ClosedSubmodule 𝕜 (Lp (EuclideanSpace 𝕜 (Fin N → Fin q)) 2 (lebesgueTorus3N N)) :=
  ⨅ π : Equiv.Perm (Fin N),
    let T := torusPermL2 𝕜 (q := q) π -
      (((Equiv.Perm.sign π : ℤ) : 𝕜) • ContinuousLinearMap.id 𝕜 _)
    (⟨T.ker, T.isClosed_ker⟩ : ClosedSubmodule 𝕜 _)

abbrev L2AsTorus (N q : ℕ) := ↥(antisymmetricL2TorusSubspace ℂ N q)


def L2AsTorus.toL2 {N q : ℕ} : L2AsTorus N q →L[ℂ] L2Torus3N N q :=
  (antisymmetricL2TorusSubspace ℂ N q).toSubmodule.subtypeL

def periodicDensity {n q : ℕ} (Ψ : L2AsTorus (n + 1) q) (x : Torus3) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ∫ Y : Torus3N n,
    ‖Ψ.toL2 ((torusSplit 0).symm (x, Y))‖ ^ 2 ∂lebesgueTorus3N n

theorem periodicDensity_integral {n q : ℕ} (Ψ : L2AsTorus (n + 1) q) :
    ∫ x, periodicDensity Ψ x ∂lebesgueTorus3 = ((n + 1 : ℕ) : ℝ) * ‖Ψ‖ ^ 2 := by
  let u := Ψ.toL2
  let F := fun X => ‖u X‖ ^ 2
  have hF : Integrable F (lebesgueTorus3N (n + 1)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hp := (measurePreserving_torusSplit (n := n) 0).symm
  have hi := (hp.integrable_comp_emb (torusSplit 0).symm.measurableEmbedding).mpr hF
  simp only [periodicDensity, integral_const_mul]
  congr 1
  change (∫ x, ∫ Y, (F ∘ (torusSplit 0).symm) (x, Y) ∂_ ∂_) = ‖u‖ ^ 2
  rw [← integral_prod _ hi]
  exact (hp.integral_comp' F).trans (by
    have h := L2.inner_def (𝕜 := ℂ) u u
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
    exact_mod_cast h.symm)

def periodicPairDensity {N q : ℕ} (Ψ : L2AsTorus N q) : Torus3 × Torus3 → ℝ :=
  match N, Ψ with
  | 0, _ | 1, _ => 0
  | n + 2, u => fun xy =>
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ∫ Y : Torus3N n,
        ‖u.toL2 ((torusSplitPair 0 1 (Ne.symm Fin.zero_ne_one)).symm (xy, Y))‖ ^ 2 ∂lebesgueTorus3N n

theorem norm_lebesgueTorus3N_eq_haar {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    (f : Torus3N N → H) :
    lpNorm f 2 (lebesgueTorus3N N) =
      torusVol ^ ((N : ℝ) / 2) * lpNorm f 2 (haarTorus3N N) := by
  let V : ℝ≥0 := ⟨torusVol, torusVol_pos.le⟩
  rw [lebesgueTorus3N_eq_smul_haarTorus3N]
  have hV : ENNReal.ofReal torusVol = (V : ℝ≥0∞) := by change ENNReal.ofReal (V : ℝ) = ↑V; simp
  rw [hV, ← ENNReal.coe_pow]
  change lpNorm f 2 ((V ^ N) • haarTorus3N N) = _
  rw [lpNorm_smul_measure_of_ne_top (by norm_num)]
  simp only [ENNReal.toReal_ofNat, NNReal.smul_def, smul_eq_mul, NNReal.coe_rpow, NNReal.coe_pow]
  change (torusVol ^ N) ^ (2 : ℝ)⁻¹ * _ = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul torusVol_pos.le, div_eq_mul_inv]


/-- Physical-to-probability normalization multiplies a wavefunction by √(Vᴺ). -/
def lebesgueToHaarL2Equiv (N q : ℕ) :
    L2Torus3N N q ≃ₗᵢ[ℂ] Lp (SpinSpace N q) 2 (haarTorus3N N) := by
  have hm : lebesgueTorus3N N = (haarTorus3N N).withDensity
      (fun _ => ENNReal.ofReal (torusVol ^ N)) := by
    rw [lebesgueTorus3N_eq_smul_haarTorus3N, withDensity_const,
      ENNReal.ofReal_pow torusVol_pos.le]
  unfold L2Torus3N
  rw [hm]
  exact TauCeti.weightL2Isometry ℂ _ (fun _ => torusVol ^ N)
    (.of_forall fun _ => pow_pos torusVol_pos _) aemeasurable_const

/-- The Fourier transform applies the tensor product of the character bases to each spin component. -/
def haarSpinFourier (N M q : ℕ) :
    Lp (SpinSpace M q) 2 (haarTorus3N N) ≃ₗᵢ[ℂ]
      lp (fun _ : Fin N → Fin 3 → ℤ => SpinSpace M q) 2 :=
  let B := TauCeti.piHilbertBasis (fun _ : Fin N => char3HilbertBasis)
  ((Lp.piLpEquiv 2 ℂ (fun _ : Fin M → Fin q => ℂ) (haarTorus3N N)).trans
    (.piLpCongrRight 2 fun _ => B.repr)).trans
    (lp.piLpEquiv 2 ℂ (fun (_ : Fin N → Fin 3 → ℤ) (_ : Fin M → Fin q) => ℂ)).symm


def parsevalEquivTorus3N (N q : ℕ) :
    Lp (SpinSpace N q) 2 (haarTorus3N N) ≃ₗᵢ[ℂ]
      lp (fun _ : Fin N → Fin 3 → ℤ => SpinSpace N q) 2 := haarSpinFourier N N q

/-- The closed Hilbert graph of the first derivatives, tested coefficient by coefficient.
`C k` evaluates the value coefficient; `D k i` includes the derivative multiplier. -/
def firstDerivativeGraph {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {K I : Type*} [Fintype I] (C : K → E →L[𝕜] F) (D : K → I → E →L[𝕜] F) :
    ClosedSubmodule 𝕜 (WithLp 2 (E × PiLp 2 (fun _ : I => E))) :=
  ⨅ k, ⨅ i,
    let T := (C k).comp ((PiLp.proj 2 (fun _ : I => E) i).comp (WithLp.sndL 2 𝕜 _ _)) -
      (D k i).comp (WithLp.fstL 2 𝕜 _ _)
    (⟨T.ker, T.isClosed_ker⟩ : ClosedSubmodule 𝕜 _)

section SingleParticle

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def lebesgueToHaarSingle :
    Lp H 2 lebesgueTorus3 ≃ₗᵢ[ℂ] Lp H 2 haarTorus3 := by
  unfold lebesgueTorus3
  rw [← withDensity_const]
  exact TauCeti.weightL2Isometry ℂ _ (fun _ => torusVol)
    (.of_forall fun _ => torusVol_pos) aemeasurable_const

def normalizedFourierCoeff (k : Fin 3 → ℤ) : Lp H 2 lebesgueTorus3 →L[ℂ] H :=
  (lp.evalCLM ℂ _ 2 k).comp
    ((lebesgueToHaarSingle H).trans (parsevalEquivTorus3 H)).toContinuousLinearEquiv.toContinuousLinearMap

abbrev PeriodicH1 :=
  ↥(firstDerivativeGraph (normalizedFourierCoeff H)
    (fun k (i : Fin 3) => (Complex.I * (k i : ℂ)) • normalizedFourierCoeff H k))

variable {H}

def PeriodicH1.toL2 : PeriodicH1 H →L[ℂ] Lp H 2 lebesgueTorus3 :=
  (WithLp.fstL 2 ℂ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL

def PeriodicH1.d1 (i : Fin 3) : PeriodicH1 H →L[ℂ] Lp H 2 lebesgueTorus3 :=
  (PiLp.proj 2 _ i).comp ((WithLp.sndL 2 ℂ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL)

theorem PeriodicH1.hasWeakPeriodicDeriv (u : PeriodicH1 H) (i : Fin 3) :
    HasWeakPeriodicDeriv (lebesgueToHaarSingle H u.toL2)
      (lebesgueToHaarSingle H (u.d1 i)) i := by
  apply fourierCoeff3_hasWeakPeriodicDeriv.mpr
  intro k
  have hu := u.property
  simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf] at hu
  have hi := sub_eq_zero.mp (hu k i)
  rw [← parsevalEquivTorus3_apply, ← parsevalEquivTorus3_apply]
  exact hi

end SingleParticle


abbrev TorusMode (N : ℕ) := Fin N → Fin 3 → ℤ

def physicalFourierCoeff {N q : ℕ} (k : TorusMode N) : L2Torus3N N q →L[ℂ] SpinSpace N q :=
  (lp.evalCLM ℂ _ 2 k).comp
    ((lebesgueToHaarL2Equiv N q).trans (parsevalEquivTorus3N N q)).toContinuousLinearEquiv.toContinuousLinearMap

abbrev H1Torus3N (N q : ℕ) :=
  ↥(firstDerivativeGraph (physicalFourierCoeff (N := N) (q := q))
    (fun k (a : Fin N × Fin 3) => (Complex.I * (k a.1 a.2 : ℂ)) • physicalFourierCoeff k))

instance (N q : ℕ) : NormedAddCommGroup (H1Torus3N N q) := by unfold H1Torus3N; infer_instance
instance (N q : ℕ) : Module ℂ (H1Torus3N N q) := by unfold H1Torus3N; infer_instance
instance (N q : ℕ) : NormedSpace ℂ (H1Torus3N N q) := by unfold H1Torus3N; infer_instance
instance (N q : ℕ) : InnerProductSpace ℂ (H1Torus3N N q) := by unfold H1Torus3N; infer_instance
instance (N q : ℕ) : CompleteSpace (H1Torus3N N q) := by unfold H1Torus3N; infer_instance

def H1Torus3N.toL2 {N q : ℕ} : H1Torus3N N q →L[ℂ] L2Torus3N N q :=
  (WithLp.fstL 2 ℂ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL

def H1Torus3N.d1 {N q : ℕ} (j : Fin N) (i : Fin 3) :
    H1Torus3N N q →L[ℂ] L2Torus3N N q :=
  (PiLp.proj 2 _ (j,i)).comp ((WithLp.sndL 2 ℂ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL)

/-- In the iterated graph the first derivatives occur twice, giving exactly
`(1 + |K|²)²` as the squared second-order Fourier weight. -/
def secondDerivativeGraph (N q : ℕ) :
    ClosedSubmodule ℂ (WithLp 2 (H1Torus3N N q ×
      PiLp 2 (fun _ : Fin N × Fin 3 => H1Torus3N N q))) :=
  ⨅ a : Fin N × Fin 3,
    let A := H1Torus3N N q
    let B := PiLp 2 (fun _ : Fin N × Fin 3 => A)
    let T : WithLp 2 (A × B) →L[ℂ] L2Torus3N N q :=
      (H1Torus3N.toL2 (N := N) (q := q)).comp
        ((PiLp.proj 2 (fun _ : Fin N × Fin 3 => A) a).comp (WithLp.sndL 2 ℂ A B)) -
      (H1Torus3N.d1 (q := q) a.1 a.2).comp (WithLp.fstL 2 ℂ A B)
    (⟨T.ker, T.isClosed_ker⟩ : ClosedSubmodule ℂ _)

abbrev H2Torus3N (N q : ℕ) := ↥(secondDerivativeGraph N q)

instance (N q : ℕ) : NormedAddCommGroup (H2Torus3N N q) := by unfold H2Torus3N; infer_instance
instance (N q : ℕ) : Module ℂ (H2Torus3N N q) := by unfold H2Torus3N; infer_instance
instance (N q : ℕ) : NormedSpace ℂ (H2Torus3N N q) := by unfold H2Torus3N; infer_instance
instance (N q : ℕ) : InnerProductSpace ℂ (H2Torus3N N q) := by unfold H2Torus3N; infer_instance
instance (N q : ℕ) : CompleteSpace (H2Torus3N N q) := by unfold H2Torus3N; infer_instance

def H2Torus3N.toH1 {N q : ℕ} : H2Torus3N N q →L[ℂ] H1Torus3N N q :=
  (WithLp.fstL 2 ℂ _ _).comp (secondDerivativeGraph N q).toSubmodule.subtypeL

def H2Torus3N.toL2 {N q : ℕ} : H2Torus3N N q →L[ℂ] L2Torus3N N q :=
  H1Torus3N.toL2.comp H2Torus3N.toH1

def H2Torus3N.d1 {N q : ℕ} (j : Fin N) (i : Fin 3) : H2Torus3N N q →L[ℂ] H1Torus3N N q :=
  (PiLp.proj 2 _ (j,i)).comp
    ((WithLp.sndL 2 ℂ _ _).comp (secondDerivativeGraph N q).toSubmodule.subtypeL)

def H2Torus3N.d2 {N q : ℕ} (j : Fin N) (i : Fin 3) (l : Fin N) (b : Fin 3) :
    H2Torus3N N q →L[ℂ] L2Torus3N N q :=
  (H1Torus3N.d1 l b).comp (H2Torus3N.d1 j i)

abbrev H1AsTorus (N q : ℕ) := ↥((antisymmetricL2TorusSubspace ℂ N q).comap H1Torus3N.toL2)
def antisymmetricH2Subspace (N q : ℕ) : ClosedSubmodule ℂ (H2Torus3N N q) :=
  (antisymmetricL2TorusSubspace ℂ N q).comap (H2Torus3N.toL2 (N := N) (q := q))

abbrev H2AsTorus (N q : ℕ) := ↥(antisymmetricH2Subspace N q).toSubmodule
instance (N q : ℕ) : NormedAddCommGroup (H2AsTorus N q) := by unfold H2AsTorus; infer_instance
instance (N q : ℕ) : Module ℂ (H2AsTorus N q) := by unfold H2AsTorus; infer_instance
instance (N q : ℕ) : NormedSpace ℂ (H2AsTorus N q) := by unfold H2AsTorus; infer_instance
instance (N q : ℕ) : InnerProductSpace ℂ (H2AsTorus N q) := by unfold H2AsTorus; infer_instance
instance (N q : ℕ) : CompleteSpace (H2AsTorus N q) := (antisymmetricH2Subspace N q).isClosed'.completeSpace_coe


def H1AsTorus.toL2 {N q : ℕ} : H1AsTorus N q →L[ℂ] L2Torus3N N q :=
  H1Torus3N.toL2.comp (ClosedSubmodule.toSubmodule _).subtypeL

def H1AsTorus.toL2As {N q : ℕ} : H1AsTorus N q →L[ℂ] L2AsTorus N q :=
  H1AsTorus.toL2.codRestrict _ fun u => u.property

def H1AsTorus.d1 {N q : ℕ} (j : Fin N) (i : Fin 3) : H1AsTorus N q →L[ℂ] L2Torus3N N q :=
  (H1Torus3N.d1 j i).comp (ClosedSubmodule.toSubmodule _).subtypeL

def H1AsTorus.kineticEnergy {N q : ℕ} (u : H1AsTorus N q) : ℝ :=
  (1 / 2) * ∑ j : Fin N, ∑ i : Fin 3, ‖H1AsTorus.d1 (q := q) j i u‖ ^ 2

def H2AsTorus.toL2 {N q : ℕ} : H2AsTorus N q →L[ℂ] L2Torus3N N q :=
  (H2Torus3N.toL2 (N := N) (q := q)).comp (antisymmetricH2Subspace N q).toSubmodule.subtypeL

def H2AsTorus.toL2As {N q : ℕ} : H2AsTorus N q →L[ℂ] L2AsTorus N q :=
  (H2AsTorus.toL2 (N := N) (q := q)).codRestrict _ fun u => u.property

def periodicForm {N q : ℕ} (v : Lp ℝ 2 lebesgueTorus3) (w : Torus3 → ℝ)
    (lam : ℝ) (u z : H1AsTorus N q) : ℂ :=
  (1 / 2 : ℂ) * (∑ j : Fin N, ∑ i : Fin 3, ⟪H1AsTorus.d1 (q := q) j i u, H1AsTorus.d1 (q := q) j i z⟫_ℂ)
    + ∑ j : Fin N, ∫ X, (v (X j) : ℂ) * ⟪H1AsTorus.toL2 (N := N) (q := q) u X, H1AsTorus.toL2 (N := N) (q := q) z X⟫_ℂ ∂lebesgueTorus3N N
    + (lam : ℂ) * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        ∫ X, (w (X i - X j) : ℂ) * ⟪H1AsTorus.toL2 (N := N) (q := q) u X, H1AsTorus.toL2 (N := N) (q := q) z X⟫_ℂ ∂lebesgueTorus3N N

def periodicGroundEnergy (N q : ℕ) (v : Lp ℝ 2 lebesgueTorus3) (w : Torus3 → ℝ)
    (lam : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ u : H1AsTorus N q, ‖H1AsTorus.toL2As (N := N) (q := q) u‖ = 1 ∧ E = (periodicForm v w lam u u).re}

/-- The shifted pair multiplier has finite squared norm on each first-order state,
with a uniform bound by the physical first-order energy. -/
def HasPeriodicHardyBound (w : Torus3 → ℝ) : Prop :=
  Measurable w ∧ (∀ x, w (-x) = w x) ∧
  ∃ m a : ℝ, 0 ≤ a ∧ (∀ᵐ x ∂lebesgueTorus3, m ≤ w x) ∧ ∀ u : PeriodicH1 ℂ,
    Integrable (fun x => (w x - m) ^ 2 * ‖u.toL2 x‖ ^ 2) lebesgueTorus3 ∧
    (∫ x, (w x - m) ^ 2 * ‖u.toL2 x‖ ^ 2 ∂lebesgueTorus3) ≤
      a ^ 2 * (‖u.toL2‖ ^ 2 + ∑ i : Fin 3, ‖u.d1 i‖ ^ 2)


/-- Complex scalar extension on each spin component. -/
def complexifySpin (N q : ℕ) : RealSpinSpace N q →L[ℝ] SpinSpace N q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N → Fin q => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun σ => Complex.ofRealCLM.comp (PiLp.proj 2 _ σ))

def complexifyL2Torus (N q : ℕ) :
    Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N) →L[ℝ] L2Torus3N N q :=
  (complexifySpin N q).compLpL 2 (lebesgueTorus3N N)

def realAntisymmetricSubspace (N q : ℕ) :
    ClosedSubmodule ℝ (Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N)) :=
  let S := antisymmetricL2TorusSubspace ℂ N q
  let R : ClosedSubmodule ℝ (L2Torus3N N q) := ⟨S.toSubmodule.restrictScalars ℝ, S.isClosed'⟩
  R.comap (complexifyL2Torus N q)

abbrev L2AsTorusReal (N q : ℕ) := ↥(realAntisymmetricSubspace N q)

def L2AsTorusReal.complexify {N q : ℕ} : L2AsTorusReal N q →L[ℝ] L2AsTorus N q :=
  let S := antisymmetricL2TorusSubspace ℂ N q
  let T := (complexifyL2Torus N q).comp (realAntisymmetricSubspace N q).toSubmodule.subtypeL
  T.codRestrict (S.toSubmodule.restrictScalars ℝ) (fun u => u.property)

def realSingleCoeff (k : Fin 3 → ℤ) : Lp ℝ 2 lebesgueTorus3 →L[ℝ] ℂ :=
  ((normalizedFourierCoeff ℂ k).restrictScalars ℝ).comp (Complex.ofRealCLM.compLpL 2 _)

abbrev PeriodicH1Real :=
  ↥(firstDerivativeGraph realSingleCoeff (fun k (i : Fin 3) =>
    (Complex.I * (k i : ℂ)) • realSingleCoeff k))

def PeriodicH1Real.toL2 : PeriodicH1Real →L[ℝ] Lp ℝ 2 lebesgueTorus3 :=
  (WithLp.fstL 2 ℝ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL

def PeriodicH1Real.d1 (i : Fin 3) : PeriodicH1Real →L[ℝ] Lp ℝ 2 lebesgueTorus3 :=
  (PiLp.proj 2 _ i).comp ((WithLp.sndL 2 ℝ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL)

def realManyBodyCoeff {N q : ℕ} (k : TorusMode N) :
    Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N) →L[ℝ] SpinSpace N q :=
  ((physicalFourierCoeff k).restrictScalars ℝ).comp (complexifyL2Torus N q)

abbrev H1Torus3NReal (N q : ℕ) :=
  ↥(firstDerivativeGraph (realManyBodyCoeff (N := N) (q := q)) (fun k (a : Fin N × Fin 3) =>
    (Complex.I * (k a.1 a.2 : ℂ)) • realManyBodyCoeff k))

def H1Torus3NReal.toL2 {N q : ℕ} :
    H1Torus3NReal N q →L[ℝ] Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N) :=
  (WithLp.fstL 2 ℝ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL

abbrev H1AsTorusReal (N q : ℕ) :=
  ↥((realAntisymmetricSubspace N q).comap (H1Torus3NReal.toL2 (N := N) (q := q)))

def H1AsTorusReal.toL2As {N q : ℕ} : H1AsTorusReal N q →L[ℝ] L2AsTorusReal N q :=
  let T := (H1Torus3NReal.toL2 (N := N) (q := q)).comp
    ((realAntisymmetricSubspace N q).comap H1Torus3NReal.toL2).toSubmodule.subtypeL
  T.codRestrict _ fun u => u.property

/-- Fourier coefficients with the Bessel weight (1 + |k|²)^s in the squared norm.
Coefficients use the unitary physical normalization of `normalizedFourierCoeff`. -/
abbrev PeriodicHs (s : ℝ) (H : Type*) [NormedAddCommGroup H] :=
  Lp H 2 ((Measure.count : Measure (Fin 3 → ℤ)).withDensity
    (fun k => ENNReal.ofReal ((1 + freqSq k) ^ s)))

def torusFreqSq {N : ℕ} (k : TorusMode N) : ℝ := ∑ j, freqSq (k j)

/-- The lattice series controlling the singular values of the order-two inclusion. -/
theorem H2As_to_L2As_singular_summable (N _q : ℕ) {r : ℝ} (hr : 3 * (N : ℝ) / 2 < r) :
    Summable (fun k : TorusMode N => (1 + torusFreqSq k) ^ (-r)) := by
  let e := Equiv.curry (Fin N) (Fin 3) ℤ
  have h := TauCeti.summable_pi_int_norm_rpow (d := Fin N × Fin 3) (-2 * r) (by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith)
  apply e.summable_iff.mp
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [(Set.finite_singleton (0 : Fin N × Fin 3 → ℤ)).compl_mem_cofinite] with k hk
  have hk0 : k ≠ 0 := hk
  have hS : 0 ≤ torusFreqSq (e k) := Finset.sum_nonneg fun _ _ => freqSq_nonneg _
  have hsup : ‖k‖ ≤ Real.sqrt (torusFreqSq (e k)) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro a
    apply (Real.le_sqrt (norm_nonneg _) hS).mpr
    rw [← Int.norm_cast_real, Real.norm_eq_abs, sq_abs]
    exact (Finset.single_le_sum (fun b _ => sq_nonneg ((k (a.1,b) : ℤ) : ℝ))
      (Finset.mem_univ a.2)).trans
      (Finset.single_le_sum (fun j _ => freqSq_nonneg ((e k) j)) (Finset.mem_univ a.1))
  have hsq : ‖k‖ ^ 2 ≤ 1 + torusFreqSq (e k) := by
    nlinarith [Real.sq_sqrt hS, sq_le_sq' (by linarith [norm_nonneg k, Real.sqrt_nonneg (torusFreqSq (e k))]) hsup]
  change ‖(1 + torusFreqSq (e k)) ^ (-r)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    show -2 * r = ((2 : ℕ) : ℝ) * (-r) by ring, Real.rpow_natCast_mul (norm_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (pow_pos (norm_pos_iff.mpr hk0) 2) hsq
    (by linarith [Nat.cast_nonneg (α := ℝ) N])


theorem torusPermL2_one {N q : ℕ} (u : L2Torus3N N q) :
    torusPermL2 ℂ (1 : Equiv.Perm (Fin N)) u = u := by
  let π : Equiv.Perm (Fin N) := 1
  let S := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (π.arrowCongr (Equiv.refl (Fin q)))
  have hp := measurePreserving_piCongrLeft (fun _ : Fin N => lebesgueTorus3) π.symm
  apply Lp.ext
  refine (S.toContinuousLinearMap.coeFn_compLp' (Lp.compMeasurePreserving _ hp u)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving u hp] with x hx
  exact hx

def singletonPiL2 {ι E : Type*} [Unique ι] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] : PiLp 2 (fun _ : ι => E) ≃ₗᵢ[ℂ] E := by
  classical
  let L := PiLp.singleLI (𝕜 := ℂ) 2 (fun _ : ι => E) default
  refine (LinearIsometryEquiv.ofSurjective L (fun v => ⟨v default, ?_⟩)).symm
  ext i
  obtain rfl := Unique.eq_default i
  simp [L]

/-- With zero particles there is one configuration, one spin assignment and one Fourier mode. -/
def vacuumL2AsEquiv (q : ℕ) : L2AsTorus 0 q ≃ₗᵢ[ℂ] ℂ := by
  let S := (antisymmetricL2TorusSubspace ℂ 0 q).toSubmodule
  have hmem (v : L2Torus3N 0 q) : v ∈ S := by
    change v ∈ antisymmetricL2TorusSubspace ℂ 0 q
    simp only [antisymmetricL2TorusSubspace, ClosedSubmodule.mem_iInf]
    intro π
    obtain rfl : π = 1 := Subsingleton.elim _ _
    change torusPermL2 ℂ 1 v - _ = 0
    simp [torusPermL2_one]
  let E := LinearIsometryEquiv.ofSurjective S.subtypeₗᵢ fun v => ⟨⟨v, hmem v⟩, rfl⟩
  exact E.trans <| (lebesgueToHaarL2Equiv 0 q).trans <| (parsevalEquivTorus3N 0 q).trans <|
    (lpPiLpₗᵢ (𝕜 := ℂ) (E := fun _ : TorusMode 0 => SpinSpace 0 q) (p := 2)).trans <| (singletonPiL2 (ι := TorusMode 0)).trans (singletonPiL2 (ι := Fin 0 → Fin q))


/-- Fourier coefficients of weak derivatives include the physical periodic frequency. -/
theorem H1Torus3N.fourierCoeff_d1 {N q : ℕ} (u : H1Torus3N N q) (a : Fin N × Fin 3)
    (k : TorusMode N) :
    physicalFourierCoeff k (H1Torus3N.d1 (q := q) a.1 a.2 u) =
      (Complex.I * (k a.1 a.2 : ℂ)) • physicalFourierCoeff k (H1Torus3N.toL2 (q := q) u) := by
  have hu := u.property
  simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf] at hu
  exact sub_eq_zero.mp (hu k a)

theorem hasSum_physicalFourierCoeff_sq {N q : ℕ} (u : L2Torus3N N q) :
    HasSum (fun k => ‖physicalFourierCoeff k u‖ ^ 2) (‖u‖ ^ 2) := by
  let U := (lebesgueToHaarL2Equiv N q).trans (parsevalEquivTorus3N N q)
  change HasSum (fun k => ‖(U u) k‖ ^ 2) _
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map]
    using lp.hasSum_norm (p := 2) (by norm_num) (U u)

theorem H1Torus3N.hasSum_norm {N q : ℕ} (u : H1Torus3N N q) :
    HasSum (fun k => (1 + torusFreqSq k) *
      ‖physicalFourierCoeff k (H1Torus3N.toL2 (N := N) (q := q) u)‖ ^ 2) (‖u‖ ^ 2) := by
  let v := H1Torus3N.toL2 (N := N) (q := q) u
  let d := fun a : Fin N × Fin 3 => H1Torus3N.d1 (q := q) a.1 a.2 u
  have hn : ‖u‖ ^ 2 = ‖v‖ ^ 2 + ∑ a, ‖d a‖ ^ 2 := by
    change ‖u.val‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hn]
  refine ((hasSum_physicalFourierCoeff_sq v).add
    (hasSum_sum (s := Finset.univ) (fun a _ => hasSum_physicalFourierCoeff_sq (d a)))).congr_fun ?_
  intro k
  symm
  change ‖physicalFourierCoeff k v‖ ^ 2 + ∑ a, ‖physicalFourierCoeff k (d a)‖ ^ 2 = _
  simp only [d, u.fourierCoeff_d1, norm_smul, norm_mul, Complex.norm_I, Complex.norm_intCast,
    one_mul, mul_pow, sq_abs, torusFreqSq, freqSq, add_mul, Fintype.sum_prod_type,
    Finset.sum_mul, v]

theorem H2Torus3N.d1_toL2 {N q : ℕ} (u : H2Torus3N N q) (a : Fin N × Fin 3) :
    H1Torus3N.toL2 (N := N) (q := q) (H2Torus3N.d1 (q := q) a.1 a.2 u) =
      H1Torus3N.d1 (q := q) a.1 a.2 (H2Torus3N.toH1 (N := N) (q := q) u) := by
  have hu := u.property
  simp only [secondDerivativeGraph, ClosedSubmodule.mem_iInf] at hu
  exact sub_eq_zero.mp (hu a)

theorem H2Torus3N.hasSum_norm {N q : ℕ} (u : H2Torus3N N q) :
    HasSum (fun k => (1 + torusFreqSq k) ^ 2 *
      ‖physicalFourierCoeff k (H2Torus3N.toL2 (N := N) (q := q) u)‖ ^ 2) (‖u‖ ^ 2) := by
  let v := H2Torus3N.toH1 (N := N) (q := q) u
  let d := fun a : Fin N × Fin 3 => H2Torus3N.d1 (q := q) a.1 a.2 u
  have hn : ‖u‖ ^ 2 = ‖v‖ ^ 2 + ∑ a, ‖d a‖ ^ 2 := by
    change ‖u.val‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hn]
  refine ((H1Torus3N.hasSum_norm (N := N) (q := q) v).add (hasSum_sum (s := Finset.univ) (fun a _ => H1Torus3N.hasSum_norm (N := N) (q := q) (d a)))).congr_fun ?_
  intro k
  symm
  let c := physicalFourierCoeff k (H2Torus3N.toL2 (N := N) (q := q) u)
  change (1 + torusFreqSq k) * ‖c‖ ^ 2 +
    ∑ a, (1 + torusFreqSq k) * ‖physicalFourierCoeff k
      (H1Torus3N.toL2 (N := N) (q := q) (d a))‖ ^ 2 = (1 + torusFreqSq k) ^ 2 * ‖c‖ ^ 2
  simp only [d, u.d1_toL2, H1Torus3N.fourierCoeff_d1, norm_smul, norm_mul, Complex.norm_I,
    Complex.norm_intCast, one_mul, mul_pow, sq_abs]
  change _ + ∑ a : Fin N × Fin 3, (1 + torusFreqSq k) * ((k a.1 a.2 : ℝ) ^ 2 * ‖c‖ ^ 2) = _
  rw [← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
  change _ + _ * (torusFreqSq k * ‖c‖ ^ 2) = _
  ring


def besselWeight {N : ℕ} (k : TorusMode N) : ℝ := Real.sqrt (1 + torusFreqSq k)

theorem one_le_besselWeight {N : ℕ} (k : TorusMode N) : 1 ≤ besselWeight k := by
  have h : 0 ≤ torusFreqSq k := Finset.sum_nonneg fun _ _ => freqSq_nonneg _
  apply (Real.le_sqrt zero_le_one (by linarith : 0 ≤ 1 + torusFreqSq k)).mpr
  linarith

theorem weightedH1_sum {N q : ℕ} (u : H1Torus3N N q) :
    HasSum (fun k => ‖(besselWeight k : ℂ) • physicalFourierCoeff k
      (H1Torus3N.toL2 (N := N) (q := q) u)‖ ^ 2) (‖u‖ ^ 2) := by
  refine (H1Torus3N.hasSum_norm (N := N) (q := q) u).congr_fun fun k => ?_
  have h : 0 ≤ torusFreqSq k := Finset.sum_nonneg fun _ _ => freqSq_nonneg _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    besselWeight, Real.sq_sqrt (by linarith)]

def weightedH1 {N q : ℕ} (u : H1Torus3N N q) : lp (fun _ : TorusMode N => SpinSpace N q) 2 :=
  ⟨fun k => (besselWeight k : ℂ) • physicalFourierCoeff k (H1Torus3N.toL2 (N := N) (q := q) u),
    (memℓp_gen_iff (by norm_num)).mpr (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (weightedH1_sum u).summable)⟩

def H1Torus3N.weightedCoeffs {N q : ℕ} :
    H1Torus3N N q →ₗᵢ[ℂ] lp (fun _ : TorusMode N => SpinSpace N q) 2 where
  toFun := weightedH1
  map_add' u v := by
    apply Subtype.ext
    funext k
    change _ • physicalFourierCoeff k (H1Torus3N.toL2 (N := N) (q := q) (u + v)) = _ + _
    rw [map_add, map_add, smul_add]
    rfl
  map_smul' c u := by
    apply Subtype.ext
    funext k
    change _ • physicalFourierCoeff k (H1Torus3N.toL2 (N := N) (q := q) (c • u)) = c • _
    rw [map_smul, map_smul, smul_comm (besselWeight k : ℂ) c]
    rfl
  norm_map' u := by
    change ‖weightedH1 u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (weightedH1_sum u).tsum_eq]
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (weightedH1 u)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h

open Filter Topology in
private theorem inv_besselWeight_tendsto (N : ℕ) :
    Tendsto (fun k : TorusMode N => (besselWeight k)⁻¹) cofinite (𝓝 0) := by
  let r : ℝ := 2 * N + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hs := H2As_to_L2As_singular_summable N 0 (r := r) (by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) N])
  have ht := hs.tendsto_cofinite_zero.rpow_const_nhds_zero (p := 1 / (2 * r)) (by positivity)
  refine ht.congr fun k => ?_
  have hx : 0 ≤ 1 + torusFreqSq k := le_trans zero_le_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => freqSq_nonneg _))
  rw [← Real.rpow_mul hx, besselWeight, Real.sqrt_eq_rpow, ← Real.rpow_neg hx]
  congr 1
  field_simp

private def inverseBesselDiagonal (N : ℕ) : lp (fun _ : TorusMode N => ℂ) ⊤ :=
  ⟨fun k => (((besselWeight k)⁻¹ : ℝ) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    have hw := one_le_besselWeight k
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw))]
      using (inv_le_one_of_one_le₀ hw)⟩⟩

/-- Rellich compactness in the full many-body space, using the cofinite decay
of the diagonal `(1 + |K|²)^(-1/2)` in the finite spin fiber. -/
theorem isCompactOperator_H1Torus3N_to_L2 (N q : ℕ) :
    IsCompactOperator (H1Torus3N.toL2 (N := N) (q := q)) := by
  let E := (lebesgueToHaarL2Equiv N q).trans (parsevalEquivTorus3N N q)
  let P := lp.piLpEquiv 2 ℂ (fun (_ : TorusMode N) (_ : Fin N → Fin q) => ℂ)
  let U := P.toLinearIsometry.comp (H1Torus3N.weightedCoeffs (N := N) (q := q))
  let d := inverseBesselDiagonal N
  let D := lp.diagonalCLM (p := 2) d
  have hD : IsCompactOperator D := by
    apply lp.isCompactOperator_diagonalCLM
    have h := inv_besselWeight_tendsto N
    refine h.congr fun k => ?_
    change (besselWeight k)⁻¹ = ‖(((besselWeight k)⁻¹ : ℝ) : ℂ)‖
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (inv_nonneg.mpr (zero_le_one.trans (one_le_besselWeight k)))]
  let V := PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin N → Fin q => lp (fun _ : TorusMode N => ℂ) 2)
  have hπ := IsCompactOperator.pi (fun σ : Fin N → Fin q =>
    hD.comp_clm ((PiLp.proj 2 _ σ).comp U.toContinuousLinearMap))
  have hc := (hπ.continuous_comp V.symm.continuous).continuous_comp
    (P.symm.trans E.symm).continuous
  convert! hc using 1
  funext u
  apply E.injective
  apply P.injective
  ext σ k
  simp only [Function.comp_apply, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  simp only [P, lp.piLpEquiv_apply, V, PiLp.coe_symm_continuousLinearEquiv,
    PiLp.toLp_apply, D, lp.diagonalCLM_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  change _ = d k * ((P (weightedH1 u)) σ) k
  rw [show ((P (weightedH1 u)) σ) k = (weightedH1 u k) σ from lp.piLpEquiv_apply ..]
  change (physicalFourierCoeff k (H1Torus3N.toL2 (N := N) (q := q) u)) σ =
    (((besselWeight k)⁻¹ : ℝ) : ℂ) *
    ((besselWeight k : ℂ) * (physicalFourierCoeff k (H1Torus3N.toL2 (N := N) (q := q) u)) σ)
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀
    (ne_of_gt (zero_lt_one.trans_le (one_le_besselWeight _)))]
  simp

theorem isCompactOperator_H1As_to_L2As (N q : ℕ) :
    IsCompactOperator (H1AsTorus.toL2As (N := N) (q := q)) :=
  ((isCompactOperator_H1Torus3N_to_L2 N q).comp_clm
    (((antisymmetricL2TorusSubspace ℂ N q).comap H1Torus3N.toL2).toSubmodule.subtypeL)).codRestrict
      (fun u => u.property) (antisymmetricL2TorusSubspace ℂ N q).isClosed'

theorem isCompactOperator_H2As_to_L2As (N q : ℕ) :
    IsCompactOperator (H2AsTorus.toL2As (N := N) (q := q)) :=
  (((isCompactOperator_H1Torus3N_to_L2 N q).comp_clm (H2Torus3N.toH1 (N := N) (q := q))).comp_clm
    (antisymmetricH2Subspace N q).toSubmodule.subtypeL).codRestrict
      (fun u => u.property) (antisymmetricL2TorusSubspace ℂ N q).isClosed'

def realPartSpin (N q : ℕ) : SpinSpace N q →L[ℝ] RealSpinSpace N q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N → Fin q => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun σ => Complex.reCLM.comp (PiLp.proj 2 _ σ))

def realPartL2Torus (N q : ℕ) :
    L2Torus3N N q →L[ℝ] Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N) :=
  (realPartSpin N q).compLpL 2 (lebesgueTorus3N N)

theorem realPartL2Torus_complexify (N q : ℕ) (u : Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N)) :
    realPartL2Torus N q (complexifyL2Torus N q u) = u := by
  apply Lp.ext
  filter_upwards [(realPartSpin N q).coeFn_compLpL (complexifyL2Torus N q u),
    (complexifySpin N q).coeFn_compLpL u] with x hx hy
  exact hx.trans (congrArg (realPartSpin N q) hy |>.trans (by ext; rfl))

def complexifyH1Jet {N q : ℕ} : H1Torus3NReal N q →L[ℝ]
    WithLp 2 (L2Torus3N N q × PiLp 2 (fun _ : Fin N × Fin 3 => L2Torus3N N q)) := by
  let R := Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N)
  let I := Fin N × Fin 3
  let A := WithLp 2 (L2Torus3N N q × PiLp 2 (fun _ : I => L2Torus3N N q))
  let v := H1Torus3NReal.toL2 (N := N) (q := q)
  let d (a : I) : H1Torus3NReal N q →L[ℝ] R :=
    (PiLp.proj 2 _ a).comp ((WithLp.sndL 2 ℝ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL)
  let C := complexifyL2Torus N q
  let g := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => L2Torus3N N q)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => C.comp (d a))
  let G : H1Torus3NReal N q →L[ℝ] A := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((C.comp v).prod g)
  exact G

set_option maxHeartbeats 650000 in
def complexifyH1Torus {N q : ℕ} : H1Torus3NReal N q →L[ℝ] H1Torus3N N q := by
  let I := Fin N × Fin 3
  let G := complexifyH1Jet (N := N) (q := q)
  let S := firstDerivativeGraph (physicalFourierCoeff (N := N) (q := q))
    (fun k (a : I) => (Complex.I * (k a.1 a.2 : ℂ)) • physicalFourierCoeff k)
  refine G.codRestrict (S.toSubmodule.restrictScalars ℝ) fun u => ?_
  have h := u.property
  change G u ∈ S
  simp only [S, firstDerivativeGraph, ClosedSubmodule.mem_iInf] at h ⊢
  intro k a
  exact h k a

theorem isCompactOperator_H1As_to_L2As_real (N q : ℕ) :
    IsCompactOperator (H1AsTorusReal.toL2As (N := N) (q := q)) := by
  let U := complexifyH1Torus (N := N) (q := q)
  have hc := ((isCompactOperator_H1Torus3N_to_L2 N q).comp_clm U).clm_comp (realPartL2Torus N q)
  have he : ⇑(H1Torus3NReal.toL2 (N := N) (q := q)) =
      ⇑(realPartL2Torus N q) ∘ ⇑(H1Torus3N.toL2 (N := N) (q := q)) ∘ ⇑U := by
    funext u
    exact (realPartL2Torus_complexify N q (H1Torus3NReal.toL2 (N := N) (q := q) u)).symm
  have hr : IsCompactOperator (H1Torus3NReal.toL2 (N := N) (q := q)) := by rw [he]; exact hc
  exact (hr.comp_clm (((realAntisymmetricSubspace N q).comap H1Torus3NReal.toL2).toSubmodule.subtypeL)).codRestrict
    (fun u => u.property) (realAntisymmetricSubspace N q).isClosed'

instance (N q : ℕ) : AddCommMonoid (H2Torus3N N q) := (instNormedAddCommGroupH2Torus3N N q).toAddCommMonoid
instance (N q : ℕ) : SeminormedAddCommGroup (H2Torus3N N q) := (instNormedAddCommGroupH2Torus3N N q).toSeminormedAddCommGroup
instance (N q : ℕ) : InnerProductSpace ℝ (H1Torus3NReal N q) :=
  ClosedSubmodule.innerProductSpace _
instance (N q : ℕ) : InnerProductSpace ℝ (H1AsTorusReal N q) :=
  ((realAntisymmetricSubspace N q).comap (H1Torus3NReal.toL2 (N := N) (q := q))).innerProductSpace
instance (N q : ℕ) : InnerProductSpace ℂ (H1AsTorus N q) :=
  ((antisymmetricL2TorusSubspace ℂ N q).comap (H1Torus3N.toL2 (N := N) (q := q))).innerProductSpace

def H2AsTorus.toH1As {N q : ℕ} : H2AsTorus N q →L[ℂ] H1AsTorus N q :=
  ((H2Torus3N.toH1 (N := N) (q := q)).comp (antisymmetricH2Subspace N q).toSubmodule.subtypeL).codRestrict
    _ (fun u => u.property)

def H2AsTorus.d1 {N q : ℕ} (j : Fin N) (i : Fin 3) : H2AsTorus N q →L[ℂ] H1Torus3N N q :=
  (H2Torus3N.d1 (q := q) j i).comp (antisymmetricH2Subspace N q).toSubmodule.subtypeL

def H2AsTorus.d2 {N q : ℕ} (j : Fin N) (i : Fin 3) (l : Fin N) (b : Fin 3) :
    H2AsTorus N q →L[ℂ] L2Torus3N N q :=
  (H2Torus3N.d2 (q := q) j i l b).comp (antisymmetricH2Subspace N q).toSubmodule.subtypeL

def H1Torus3NReal.d1 {N q : ℕ} (j : Fin N) (i : Fin 3) :
    H1Torus3NReal N q →L[ℝ] Lp (RealSpinSpace N q) 2 (lebesgueTorus3N N) :=
  (PiLp.proj 2 _ (j,i)).comp ((WithLp.sndL 2 ℝ _ _).comp (ClosedSubmodule.toSubmodule _).subtypeL)

def toL2Lp {p : ℝ≥0∞} (v : Lp ℝ p lebesgueTorus3) (hp : 2 ≤ p := by first | assumption | exact le_of_lt (by assumption) | norm_num) :
    Lp ℝ 2 lebesgueTorus3 :=
  ((Lp.memLp v).mono_exponent hp).toLp v

/-- For nonnegative order every Fourier mode has weight at least one. -/
theorem count_le_periodicHsMeasure {s : ℝ} (hs : 0 ≤ s) :
    (Measure.count : Measure (Fin 3 → ℤ)) ≤ Measure.count.withDensity
      (fun k => ENNReal.ofReal ((1 + freqSq k) ^ s)) := by
  conv_lhs => rw [← withDensity_one (μ := (Measure.count : Measure (Fin 3 → ℤ)))]
  refine withDensity_mono (.of_forall fun k => ?_)
  change 1 ≤ ENNReal.ofReal ((1 + freqSq k) ^ s)
  exact_mod_cast (ENNReal.ofReal_le_ofReal (Real.one_le_rpow
    (le_add_of_nonneg_right (freqSq_nonneg k)) hs))

def PeriodicHs.toFourierL2 {s : ℝ} (hs : 0 ≤ s)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    PeriodicHs s H →L[ℂ] FourierL2 H := by
  let μ : Measure (Fin 3 → ℤ) := Measure.count.withDensity (fun k => ENNReal.ofReal ((1 + freqSq k) ^ s))
  let hμ : Measure.count ≤ μ := count_le_periodicHsMeasure hs
  let c (f : PeriodicHs s H) : FourierL2 H :=
    ⟨⇑f, (memℓp_iff_eLpNorm_count_lt_top (by norm_num)).mpr ((Lp.memLp f).mono_measure hμ).eLpNorm_lt_top⟩
  refine LinearMap.mkContinuous (⟨⟨c, ?_⟩, ?_⟩ : PeriodicHs s H →ₗ[ℂ] FourierL2 H) 1 ?_
  · intro f g
    apply Subtype.ext
    exact funext (Measure.ae_count_iff.mp (Filter.Eventually.filter_mono (Measure.absolutelyContinuous_of_le hμ |>.ae_le) (Lp.coeFn_add f g)))
  · intro z f
    apply Subtype.ext
    exact funext (Measure.ae_count_iff.mp (Filter.Eventually.filter_mono (Measure.absolutelyContinuous_of_le hμ |>.ae_le) (Lp.coeFn_smul z f)))
  · intro f
    change ‖c f‖ ≤ 1 * ‖f‖
    rw [one_mul, ← toReal_eNorm (c f), ← lp.eLpNorm_count, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne (eLpNorm_mono_measure _ hμ)

def PeriodicHs.toL2 {s : ℝ} (hs : 0 ≤ s)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    PeriodicHs s H →L[ℂ] Lp H 2 lebesgueTorus3 :=
  (((parsevalEquivTorus3 H).symm.trans (lebesgueToHaarSingle H).symm).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (PeriodicHs.toFourierL2 hs)

abbrev SliceModes (n q : ℕ) := lp (fun _ : TorusMode n => SpinSpace (n + 1) q) 2
abbrev SliceL2 (n q : ℕ) := Lp (SpinSpace (n + 1) q) 2 (lebesgueTorus3N n)

abbrev SpectatorL2 (n N q : ℕ) := Lp (SpinSpace N q) 2 (lebesgueTorus3N n)

def spectatorParseval (n N q : ℕ) : SpectatorL2 n N q ≃ₗᵢ[ℂ] lp (fun _ : TorusMode n => SpinSpace N q) 2 := by
  refine LinearIsometryEquiv.trans ?_ (haarSpinFourier n N q)
  have hm : lebesgueTorus3N n = (haarTorus3N n).withDensity
      (fun _ => ENNReal.ofReal (torusVol ^ n)) := by
    rw [lebesgueTorus3N_eq_smul_haarTorus3N, withDensity_const, ENNReal.ofReal_pow torusVol_pos.le]
  change Lp (SpinSpace N q) 2 (lebesgueTorus3N n) ≃ₗᵢ[ℂ] _
  rw [hm]
  exact TauCeti.weightL2Isometry ℂ _ _ (.of_forall fun _ => pow_pos torusVol_pos n) aemeasurable_const

def sliceFourierEquiv (n q : ℕ) : SliceL2 n q ≃ₗᵢ[ℂ] SliceModes n q :=
  spectatorParseval n (n+1) q

def splitMode {n : ℕ} : ((Fin 3 → ℤ) × TorusMode n) ≃ TorusMode (n+1) :=
  Fin.insertNthEquiv (fun _ => Fin 3 → ℤ) 0

theorem splitMode_freqSq {n : ℕ} (l : Fin 3 → ℤ) (k : TorusMode n) :
    torusFreqSq (splitMode (l,k)) = freqSq l + torusFreqSq k := by
  unfold torusFreqSq
  rw [Fin.sum_univ_succ]
  simp [splitMode, Fin.insertNthEquiv]

def modeRow {n q : ℕ} (u : L2Torus3N (n+1) q) (l : Fin 3 → ℤ) : SliceModes n q :=
  ⟨fun k => physicalFourierCoeff (splitMode (l,k)) u, (memℓp_gen_iff (E := fun _ : TorusMode n => SpinSpace (n+1) q) (p := 2) (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def] using
      (hasSum_physicalFourierCoeff_sq u).summable.comp_injective
        (splitMode.injective.comp (Prod.mk_right_injective l)))⟩

theorem modeRow_norm_sq {n q : ℕ} (u : L2Torus3N (n+1) q) (l : Fin 3 → ℤ) :
    ‖modeRow u l‖ ^ 2 = ∑' k, ‖physicalFourierCoeff (splitMode (l,k)) u‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (modeRow u l)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

theorem modeRow_H2_weighted {n q : ℕ} (u : H2Torus3N (n+1) q) :
    let v := H2Torus3N.toL2 (N := n+1) (q := q) u
    Summable (fun l => (1 + freqSq l) ^ 2 * ‖modeRow v l‖ ^ 2) ∧
      ∑' l, (1 + freqSq l) ^ 2 * ‖modeRow v l‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  dsimp only
  let v := H2Torus3N.toL2 (N := n+1) (q := q) u
  let F := fun p : (Fin 3 → ℤ) × TorusMode n =>
    (1 + freqSq p.1) ^ 2 * ‖physicalFourierCoeff (splitMode p) v‖ ^ 2
  let G := fun K => (1 + torusFreqSq K) ^ 2 * ‖physicalFourierCoeff K v‖ ^ 2
  have hG : HasSum (G ∘ splitMode) (‖u‖ ^ 2) := splitMode.hasSum_iff.mpr u.hasSum_norm
  have h0 : 0 ≤ F := fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hle (p) : F p ≤ (G ∘ splitMode) p := by
    obtain ⟨l,k⟩ := p
    dsimp [F, G]
    rw [splitMode_freqSq]
    gcongr
    · linarith [freqSq_nonneg l]
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => freqSq_nonneg _)
  have hF := hG.summable.of_nonneg_of_le h0 hle
  have row (l : Fin 3 → ℤ) : (∑' k, F (l,k)) = (1 + freqSq l) ^ 2 * ‖modeRow v l‖ ^ 2 := by
    rw [modeRow_norm_sq, ← tsum_mul_left]
  have h := (summable_prod_of_nonneg h0).mp hF
  exact ⟨h.2.congr row, (tsum_congr row).symm.le.trans
    (hF.tsum_prod.symm.le.trans ((hF.tsum_le_tsum hle hG.summable).trans_eq hG.tsum_eq))⟩

theorem summable_inverse_freqSq_sq :
    Summable (fun l : Fin 3 → ℤ => ((1 + freqSq l)⁻¹) ^ 2) := by
  let e : (Fin 3 → ℤ) ≃ TorusMode 1 := (Equiv.funUnique (Fin 1) (Fin 3 → ℤ)).symm
  have h := e.summable_iff.mpr (H2As_to_L2As_singular_summable 1 0 (r := 2) (by norm_num))
  refine h.congr fun l => ?_
  have hvol : torusFreqSq (e l) = freqSq l := by simp [torusFreqSq, e]
  change (1 + torusFreqSq (e l)) ^ (-2 : ℝ) = _
  rw [hvol, Real.rpow_neg (by linarith [freqSq_nonneg l]), Real.rpow_two, inv_pow]

def sliceEmbeddingConstant : ℝ := Real.sqrt (∑' l : Fin 3 → ℤ, ((1 + freqSq l)⁻¹) ^ 2)

set_option maxHeartbeats 500000 in
theorem H2Torus3N.summable_modeRow {n q : ℕ} (u : H2Torus3N (n+1) q) :
    let v := H2Torus3N.toL2 (N := n+1) (q := q) u
    Summable (fun l => ‖modeRow v l‖) ∧ ∑' l, ‖modeRow v l‖ ≤ sliceEmbeddingConstant * ‖u‖ := by
  dsimp only
  let v := H2Torus3N.toL2 (N := n+1) (q := q) u
  let w := fun l => 1 + freqSq l
  have hw (l) : 0 < w l := by dsimp [w]; linarith [freqSq_nonneg l]
  have h := modeRow_H2_weighted u
  let g := fun l => w l * ‖modeRow v l‖
  have hg : Summable (fun l => g l ^ (2 : ℝ)) := by
    simpa only [g, w, Real.rpow_two, mul_pow] using h.1
  have hf : Summable (fun l => (w l)⁻¹ ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two] using summable_inverse_freqSq_sq
  obtain ⟨h₁,h₂⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun l => (inv_pos.mpr (hw l)).le)
    (fun l => mul_nonneg (hw l).le (norm_nonneg (modeRow v l))) hf hg
  simp only [← mul_assoc, inv_mul_cancel₀ (hw _).ne', one_mul] at h₁ h₂
  refine ⟨h₁, h₂.trans ?_⟩
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  simpa only [mul_pow] using h.2

def sliceMonomial {n q : ℕ} (l : Fin 3 → ℤ) (v : L2Torus3N (n+1) q) :
    C(Torus3, SliceL2 n q) :=
  char3C l • ContinuousMap.const Torus3 ((sliceFourierEquiv n q).symm (modeRow v l))

theorem norm_sliceMonomial {n q : ℕ} (l : Fin 3 → ℤ) (v : L2Torus3N (n+1) q) :
    ‖sliceMonomial l v‖ = ‖modeRow v l‖ := by
  simp [sliceMonomial, char3C_norm]

def sliceSeries {n q : ℕ} (u : H2Torus3N (n+1) q) : C(Torus3, SliceL2 n q) :=
  ∑' l, sliceMonomial l (H2Torus3N.toL2 (N := n+1) (q := q) u)

theorem summable_sliceMonomial {n q : ℕ} (u : H2Torus3N (n+1) q) :
    Summable (fun l => sliceMonomial l (H2Torus3N.toL2 (N := n+1) (q := q) u)) := by
  apply Summable.of_norm
  simpa only [norm_sliceMonomial] using u.summable_modeRow.1

theorem modeRow_add {n q : ℕ} (u v : L2Torus3N (n+1) q) (l : Fin 3 → ℤ) :
    modeRow (u + v) l = modeRow u l + modeRow v l := by
  apply Subtype.ext
  funext k
  exact map_add (physicalFourierCoeff _) u v

theorem modeRow_smul {n q : ℕ} (z : ℂ) (u : L2Torus3N (n+1) q) (l : Fin 3 → ℤ) :
    modeRow (z • u) l = z • modeRow u l := by
  apply Subtype.ext
  funext k
  exact map_smul (physicalFourierCoeff _) z u


theorem norm_modeRow_le {n q : ℕ} (v : L2Torus3N (n+1) q) (l : Fin 3 → ℤ) :
    ‖modeRow v l‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [modeRow_norm_sq, ← (hasSum_physicalFourierCoeff_sq v).tsum_eq]
  exact tsum_comp_le_tsum_of_inj (hasSum_physicalFourierCoeff_sq v).summable
    (fun _ => sq_nonneg _) (splitMode.injective.comp (Prod.mk_right_injective l))

def sliceMonomialCLM {n q : ℕ} (l : Fin 3 → ℤ) :
    L2Torus3N (n+1) q →L[ℂ] C(Torus3, SliceL2 n q) :=
  LinearMap.mkContinuous {
    toFun := sliceMonomial l
    map_add' := fun u v => by apply ContinuousMap.ext; intro x; simp [sliceMonomial, modeRow_add, smul_add]
    map_smul' := fun z u => by apply ContinuousMap.ext; intro x; simp [sliceMonomial, modeRow_smul, smul_comm (char3 l x) z] }
    1 (fun u => by rw [one_mul]; exact (norm_sliceMonomial l u).le.trans (norm_modeRow_le u l))



def boundedSeries {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : I → E →L[ℂ] F) (hT : ∀ u, Summable (fun i => ‖T i u‖))
    (C : ℝ) (hC : ∀ u, ∑' i, ‖T i u‖ ≤ C * ‖u‖) : E →L[ℂ] F :=
  LinearMap.mkContinuous {
    toFun := fun u => ∑' i, T i u
    map_add' := fun u v => by
      simp only [map_add]
      exact (hT u).of_norm.tsum_add (hT v).of_norm
    map_smul' := fun z u => by simp only [map_smul, RingHom.id_apply, tsum_const_smul''] }
    C (fun u => (norm_tsum_le_tsum_norm (hT u)).trans (hC u))

def sliceSeriesCLM (n q : ℕ) : H2Torus3N (n+1) q →L[ℂ] C(Torus3, SliceL2 n q) :=
  boundedSeries (fun l => (sliceMonomialCLM l).comp (H2Torus3N.toL2 (N := n+1) (q := q)))
    (fun u => by change Summable (fun l => ‖sliceMonomial l (H2Torus3N.toL2 (N := n+1) (q := q) u)‖)
                 simpa only [norm_sliceMonomial] using (H2Torus3N.summable_modeRow u).1)
    sliceEmbeddingConstant (fun u => by
      change ∑' l, ‖sliceMonomial l (H2Torus3N.toL2 (N := n+1) (q := q) u)‖ ≤ _
      simpa only [norm_sliceMonomial] using (H2Torus3N.summable_modeRow u).2)

/-- Continuous first-coordinate representative in physical Lebesgue normalization. -/
def embedding_H2_C0L2 (n q : ℕ) :
    H2Torus3N (n + 1) q →L[ℂ] C(Torus3, Lp (SpinSpace (n + 1) q) 2 (lebesgueTorus3N n)) :=
  (((Real.sqrt torusVol)⁻¹ : ℝ) : ℂ) • sliceSeriesCLM n q

def sliceH2 {n q : ℕ} (u : H2Torus3N (n+1) q) (x : Torus3) : SliceL2 n q :=
  embedding_H2_C0L2 n q u x
theorem H2Torus3N.tsum_modeRow_compl_le {n q : ℕ} (u : H2Torus3N (n+1) q) (s : Finset (Fin 3 → ℤ)) :
    let v := H2Torus3N.toL2 (N := n+1) (q := q) u
    ∑' l : {l : Fin 3 → ℤ // l ∉ s}, ‖modeRow v l‖ ≤
      Real.sqrt (∑' l : {l : Fin 3 → ℤ // l ∉ s}, ((1 + freqSq l)⁻¹)^2) * ‖u‖ := by
  dsimp only
  let v := H2Torus3N.toL2 (N := n+1) (q := q) u
  let w := fun l => 1 + freqSq l
  have hw (l) : 0 < w l := by dsimp [w]; linarith [freqSq_nonneg l]
  have hg := (modeRow_H2_weighted u).1.subtype (· ∉ s)
  have hf := summable_inverse_freqSq_sq.subtype (· ∉ s)
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun l : {l : Fin 3 → ℤ // l ∉ s} => (inv_pos.mpr (hw l)).le)
    (fun l => mul_nonneg (hw l).le (norm_nonneg (modeRow v l)))
    (by simpa only [w, Function.comp_def, Real.rpow_two] using hf) (by simpa only [w, v, Function.comp_def, Real.rpow_two, mul_pow] using hg)
  simp only [← mul_assoc, inv_mul_cancel₀ (hw _).ne', one_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  simp only [mul_pow]
  exact (tsum_comp_le_tsum_of_inj (modeRow_H2_weighted u).1
    (fun l => mul_nonneg (sq_nonneg _) (sq_nonneg _)) Subtype.val_injective).trans
      (modeRow_H2_weighted u).2

open Filter Topology in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1400000 in
theorem isCompactOperator_H2_to_C0L2 (n q : ℕ) : IsCompactOperator (embedding_H2_C0L2 n q) := by
  classical
  let A := H2Torus3N (n+1) q
  let B := C(Torus3, SliceL2 n q)
  let c : ℂ := ((Real.sqrt torusVol)⁻¹ : ℝ)
  let F := fun (s : Finset (Fin 3 → ℤ)) => c • ∑ l ∈ s,
    (sliceMonomialCLM l).comp (H2Torus3N.toL2 (N := n+1) (q := q))
  have hlim := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_tsum_compl_atTop_zero (fun l : Fin 3 → ℤ => ((1 + freqSq l)⁻¹)^2))
  refine isCompactOperator_of_tendsto (F := F) (l := atTop) ?_ (.of_forall fun s => ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun s : Finset (Fin 3 → ℤ) => ‖c‖ *
        Real.sqrt (∑' l : {l : Fin 3 → ℤ // l ∉ s}, ((1 + freqSq l)⁻¹)^2))
    · intro s
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      let v := H2Torus3N.toL2 (N := n+1) (q := q) u
      change ‖(F s) u - c • sliceSeries u‖ ≤ _
      simp only [F, smul_apply, sum_apply, ContinuousLinearMap.comp_apply]
      change ‖c • (∑ l ∈ s, sliceMonomial l v) - c • sliceSeries u‖ ≤ _
      rw [← smul_sub, norm_smul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      unfold sliceSeries
      rw [← (summable_sliceMonomial u).sum_add_tsum_subtype_compl s]
      change ‖(∑ l ∈ s, sliceMonomial l v) - ((∑ l ∈ s, sliceMonomial l v) +
        ∑' l : {l : Fin 3 → ℤ // l ∉ s}, sliceMonomial l v)‖ ≤ _
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
      refine (norm_tsum_le_tsum_norm (by simpa only [Function.comp_def, norm_sliceMonomial] using u.summable_modeRow.1.subtype (· ∉ s))).trans ?_
      simpa only [norm_sliceMonomial] using u.tsum_modeRow_compl_le s
    · simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using hlim.const_mul ‖c‖
  · change IsCompactOperator (c • ⇑(∑ l ∈ s, (sliceMonomialCLM l).comp (H2Torus3N.toL2 (N := n+1) (q := q))))
    apply IsCompactOperator.smul
    apply Finset.sum_induction (s := s) (fun l => (sliceMonomialCLM l).comp (H2Torus3N.toL2 (N := n+1) (q := q))) (fun G : A →L[ℂ] B => IsCompactOperator G)
    · intro f g hf hg
      exact hf.add hg
    · exact isCompactOperator_zero
    · intro l _
      exact ((isCompactOperator_H1Torus3N_to_L2 (n+1) q).comp_clm
        (H2Torus3N.toH1 (N := n+1) (q := q))).clm_comp (sliceMonomialCLM l)


abbrev SpinModes (N q : ℕ) := lp (fun _ : TorusMode N => SpinSpace N q) 2

def spinModeVector {N q : ℕ} (j : TorusMode N × (Fin N → Fin q)) : SpinModes N q :=
  lp.single 2 j.1 (EuclideanSpace.single j.2 1)

theorem inner_spinModeVector {N q : ℕ} (j : TorusMode N × (Fin N → Fin q)) (v : SpinModes N q) :
    ⟪spinModeVector j, v⟫_ℂ = (v j.1) j.2 := by
  rw [spinModeVector, lp.inner_single_left, EuclideanSpace.inner_single_left]
  simp

def spinModeBasis (N q : ℕ) : HilbertBasis (TorusMode N × (Fin N → Fin q)) ℂ (SpinModes N q) := by
  classical
  apply HilbertBasis.mkOfOrthogonalEqBot (v := spinModeVector)
  · apply orthonormal_iff_ite.mpr
    rintro ⟨k,s⟩ ⟨l,t⟩
    rw [inner_spinModeVector]
    by_cases h : k = l
    · subst l
      simp [spinModeVector, lp.single_apply, PiLp.single_apply]
    · simp [spinModeVector, lp.single_apply, h]
  · apply le_antisymm _ bot_le
    intro v hv
    apply (Submodule.mem_bot ℂ).mpr
    apply Subtype.ext
    funext k
    ext s
    have h := ((Submodule.mem_orthogonal _ _).mp hv) (spinModeVector (k,s)) (Submodule.subset_span ⟨(k,s),rfl⟩)
    change (v k) s = 0
    simpa only [inner_spinModeVector] using h

set_option maxHeartbeats 700000 in
theorem H2Torus3N.weighted_sum {N q : ℕ} (u : H2Torus3N N q) :
    HasSum (fun k => ‖((1 + torusFreqSq k : ℝ) : ℂ) • physicalFourierCoeff k
      (H2Torus3N.toL2 (N := N) (q := q) u)‖ ^ 2) (‖u‖ ^ 2) := by
  refine (H2Torus3N.hasSum_norm u).congr_fun fun k => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

set_option maxHeartbeats 700000 in
def H2Torus3N.weightedArray {N q : ℕ} (u : H2Torus3N N q) : SpinModes N q :=
  ⟨fun k => ((1 + torusFreqSq k : ℝ) : ℂ) • physicalFourierCoeff k (H2Torus3N.toL2 (N := N) (q := q) u),
    (memℓp_gen_iff (by norm_num)).mpr (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (H2Torus3N.weighted_sum u).summable)⟩

def H2Torus3N.weightedCoeffs {N q : ℕ} : H2Torus3N N q →ₗᵢ[ℂ] SpinModes N q where
  toFun := H2Torus3N.weightedArray
  map_add' u v := by
    apply Subtype.ext
    funext k
    change _ • physicalFourierCoeff k (H2Torus3N.toL2 (N := N) (q := q) (u + v)) = _ + _
    rw [map_add, map_add, smul_add]
    rfl
  map_smul' z u := by
    apply Subtype.ext
    funext k
    change _ • physicalFourierCoeff k (H2Torus3N.toL2 (N := N) (q := q) (z • u)) = z • _
    rw [map_smul, map_smul, smul_comm ((1 + torusFreqSq k : ℝ) : ℂ) z]
    rfl
  norm_map' u := by
    change ‖H2Torus3N.weightedArray u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (H2Torus3N.weighted_sum u).tsum_eq]
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (H2Torus3N.weightedArray u)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h

def inverseBesselSq {N : ℕ} (k : TorusMode N) : ℝ := (1 + torusFreqSq k)⁻¹

theorem torusFreqSq_nonneg {N : ℕ} (k : TorusMode N) : 0 ≤ torusFreqSq k :=
  Finset.sum_nonneg fun _ _ => freqSq_nonneg _

def inverseBesselSqMap (N q : ℕ) : SpinModes N q →L[ℂ] SpinModes N q :=
  lp.mapCLM 2 (fun k : TorusMode N => (inverseBesselSq k : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N q))
    zero_le_one (fun k => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, inverseBesselSq,
        abs_of_pos (inv_pos.mpr (by linarith [torusFreqSq_nonneg k]) : 0 < (1 + torusFreqSq k)⁻¹)]
      calc
        _ ≤ 1 * ‖ContinuousLinearMap.id ℂ (SpinSpace N q)‖ := mul_le_mul_of_nonneg_right
          (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (torusFreqSq_nonneg k))) (norm_nonneg _)
        _ ≤ 1 := by simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := SpinSpace N q)))

theorem inverseBesselSqMap_vector {N q : ℕ} (j : TorusMode N × (Fin N → Fin q)) :
    inverseBesselSqMap N q (spinModeVector j) =
      (inverseBesselSq j.1 : ℂ) • spinModeVector j := by
  classical
  rw [spinModeVector, inverseBesselSqMap, lp.mapCLM_single, ← lp.single_smul]
  rfl

theorem spinModeBasis_apply {N q : ℕ} (j : TorusMode N × (Fin N → Fin q)) :
    spinModeBasis N q j = spinModeVector j := by
  classical
  simp [spinModeBasis]

set_option maxHeartbeats 900000 in
theorem H2AsTorus.factor_toL2As {N q : ℕ} :
    ∃ (B : SpinModes N q →L[ℂ] L2AsTorus N q) (A : H2AsTorus N q →L[ℂ] SpinModes N q),
      H2AsTorus.toL2As (N := N) (q := q) = B.comp ((inverseBesselSqMap N q).comp A) := by
  let P := (antisymmetricL2TorusSubspace ℂ N q).toSubmodule
  let e := (lebesgueToHaarL2Equiv N q).trans (parsevalEquivTorus3N N q)
  have cancel (k : TorusMode N) (x : SpinSpace N q) :
      (inverseBesselSq k : ℂ) • (((1 + torusFreqSq k : ℝ) : ℂ) • x) = x := by
    rw [smul_smul, ← Complex.ofReal_mul, inverseBesselSq, inv_mul_cancel₀
      (by linarith [torusFreqSq_nonneg k]), Complex.ofReal_one, one_smul]
  let D := inverseBesselSqMap N q
  let R := (H2Torus3N.weightedCoeffs (N := N) (q := q)).toContinuousLinearMap
  let A := R.comp (antisymmetricH2Subspace N q).toSubmodule.subtypeL
  let B := P.orthogonalProjectionOnto.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨B,A,?_⟩
  ext1 u
  have he : D (A u) = e (H2AsTorus.toL2 (N := N) (q := q) u) := by
    apply Subtype.ext
    funext k
    exact cancel k (physicalFourierCoeff k (H2AsTorus.toL2 (N := N) (q := q) u))
  change _ = P.orthogonalProjectionOnto (e.symm (D (A u)))
  rw [he, e.symm_apply_apply]
  exact (P.orthogonalProjectionOnto_mem_subspace_eq_self (H2AsTorus.toL2As (N := N) (q := q) u)).symm

section Products

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def factoredProduct (J : X →L[ℂ] Y) :
    List ((E →L[ℂ] X) × (Y →L[ℂ] E)) → E →L[ℂ] E
  | [] => ContinuousLinearMap.id ℂ _
  | (A,B) :: L => (B.comp (J.comp A)).comp (factoredProduct J L)

def factorNormBound (L : List ((E →L[ℂ] X) × (Y →L[ℂ] E))) : ℝ≥0 :=
  (L.map fun z => ‖z.1‖₊ * ‖z.2‖₊).prod

theorem singularValue_factoredProduct (J : X →L[ℂ] Y)
    (L : List ((E →L[ℂ] X) × (Y →L[ℂ] E))) (n : ℕ) :
    (factoredProduct J L).singularValue (L.length * n) ≤ factorNormBound L * J.singularValue n ^ L.length := by
  induction L with
  | nil =>
    simpa [factoredProduct, factorNormBound] using (show ‖ContinuousLinearMap.id ℂ E‖₊ ≤ 1 by exact_mod_cast (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)))
  | cons z L ih =>
    rcases z with ⟨A,B⟩
    simp only [factoredProduct, List.length_cons, Nat.succ_mul, Nat.add_comm (L.length * n) n]
    refine ((B.comp (J.comp A)).singularValue_comp_add_le_mul (factoredProduct J L) n _).trans ?_
    refine (mul_le_mul' (B.singularValue_comp_comp_le J A n) ih).trans_eq ?_
    simp only [factorNormBound, List.map_cons, List.prod_cons, pow_succ]
    ring

private theorem factoredProduct_series_bound (J : X →L[ℂ] Y)
    (L : List ((E →L[ℂ] X) × (Y →L[ℂ] E))) (hm : 0 < L.length)
    (hJ : Summable fun n => (J.singularValue n : ℝ) ^ (2 * L.length)) :
    Summable (fun n => ((factoredProduct J L).singularValue n : ℝ) ^ 2) ∧
      ∑' n, ((factoredProduct J L).singularValue n : ℝ) ^ 2 ≤
        (L.length : ℝ) * ((factorNormBound L : ℝ) ^ 2 * ∑' n, (J.singularValue n : ℝ) ^ (2 * L.length)) := by
  let m := L.length
  let : NeZero m := ⟨hm.ne'⟩
  let e := (Nat.divModEquiv m).symm
  let f := fun n => ((factoredProduct J L).singularValue n : ℝ) ^ 2
  let g := fun n => (factorNormBound L : ℝ) ^ 2 * (J.singularValue n : ℝ) ^ (2 * L.length)
  have hg : Summable g := hJ.mul_left _
  have hg' : Summable (fun p : ℕ × Fin m => g p.1) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg (NNReal.coe_nonneg _) _))).mpr
    exact ⟨fun _ => (hasSum_fintype _).summable, by simpa [tsum_fintype, nsmul_eq_mul] using hg.mul_left (m : ℝ)⟩
  have hle (p : ℕ × Fin m) : f (e p) ≤ g p.1 := by
    have hn : m * p.1 ≤ e p := by change m * p.1 ≤ p.1 * m + ↑p.2; rw [Nat.mul_comm]; omega
    have h := ((factoredProduct J L).antitone_singularValue hn).trans (singularValue_factoredProduct J L p.1)
    have h' := pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr h) 2
    simpa only [f,g,NNReal.coe_mul,NNReal.coe_pow,mul_pow, ← pow_mul, Nat.mul_comm L.length 2] using h'
  have hF : Summable (f ∘ e) := hg'.of_nonneg_of_le (fun _ => sq_nonneg _) hle
  refine ⟨e.summable_iff.mp hF, ?_⟩
  change (∑' n, f n) ≤ _
  rw [← e.tsum_eq f]
  refine (hF.tsum_le_tsum hle hg').trans_eq ?_
  rw [hg'.tsum_prod]
  simp [tsum_fintype, nsmul_eq_mul, g, tsum_mul_left, m]

end Products

instance (N q : ℕ) : NormedSpace ℂ (L2AsTorus N q) := (antisymmetricL2TorusSubspace ℂ N q).toSubmodule.normedSpace
instance (N q : ℕ) : InnerProductSpace ℂ (L2AsTorus N q) :=
  (antisymmetricL2TorusSubspace ℂ N q).innerProductSpace

theorem singularValue_rpow_le_average {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (hT : Pairwise fun i j => ⟪T (b i), T (b j)⟫_ℂ = 0)
    {r : ℝ} (hr : 0 < r) (hs : Summable fun i => ‖T (b i)‖ ^ r) (n : ℕ) :
    (T.singularValue n : ℝ) ^ r ≤ (∑' i, ‖T (b i)‖ ^ r) / (n + 1 : ℝ) := by
  classical
  let a : ℝ := (∑' i, ‖T (b i)‖ ^ r) / (n + 1 : ℝ)
  have ha : 0 ≤ a := div_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  change _ ≤ a
  by_contra! h
  let t := a ^ r⁻¹
  have ht : 0 ≤ t := Real.rpow_nonneg ha _
  have htt : t ^ r = a := Real.rpow_inv_rpow ha hr.ne'
  have hlt : t < T.singularValue n := (Real.rpow_lt_rpow_iff ht (NNReal.coe_nonneg _) hr).mp (htt.trans_lt h)
  rw [b.singularValue_eq_decreasingRearrangement hT] at hlt
  have hb : BddAbove (Set.range fun i => ‖T (b i)‖) := ⟨‖T‖, by
    rintro _ ⟨i,rfl⟩; simpa [b.orthonormal.1 i] using T.le_opNorm (b i)⟩
  obtain ⟨s,hcard,hlarge⟩ := (TauCeti.lt_decreasingRearrangement_iff hb ht n).mp hlt
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hh := Finset.sum_lt_sum_of_nonempty hne (fun i hi => Real.rpow_lt_rpow ht (hlarge i hi) hr)
  have ht' := hh.trans_le (hs.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (norm_nonneg _) _))
  simp only [Finset.sum_const, nsmul_eq_mul, htt, hcard, Nat.cast_add, Nat.cast_one, a] at ht'
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp at ht'
  exact (lt_irrefl _ ht')

theorem inverseBesselSqMap_summable_singularValue {N : ℕ} (q : ℕ) (hN : 0 < N) :
    Summable fun n => ((inverseBesselSqMap N q).singularValue n : ℝ) ^ (2 * N) := by
  let D := inverseBesselSqMap N q
  let b := spinModeBasis N q
  let r : ℝ := 7 * N / 4
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : 3 * (N : ℝ) / 2 < r := by dsimp [r]; linarith
  have hd (j : TorusMode N × (Fin N → Fin q)) : D (b j) = (inverseBesselSq j.1 : ℂ) • b j := by
    simpa only [D,b,spinModeBasis_apply] using inverseBesselSqMap_vector j
  have hd0 (k : TorusMode N) : 0 ≤ inverseBesselSq k := inv_nonneg.mpr (by linarith [torusFreqSq_nonneg k])
  have hnorm j : ‖D (b j)‖ = inverseBesselSq j.1 := by
    rw [hd, norm_smul, b.orthonormal.1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd0 _)]
  have horth : Pairwise fun i j => ⟪D (b i), D (b j)⟫_ℂ = 0 := by
    intro i j hij
    rw [hd, hd, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hs : Summable fun k : TorusMode N => inverseBesselSq k ^ r := by
    refine (H2As_to_L2As_singular_summable N q hr').congr fun k => ?_
    rw [inverseBesselSq, Real.inv_rpow (by linarith [torusFreqSq_nonneg k]),
      Real.rpow_neg (by linarith [torusFreqSq_nonneg k])]
  have hsb : Summable fun j => ‖D (b j)‖ ^ r := by
    simp_rw [hnorm]
    apply (summable_prod_of_nonneg (fun p => Real.rpow_nonneg (hd0 p.1) r)).mpr
    exact ⟨fun _ => (hasSum_fintype _).summable, by
      simpa [tsum_fintype, nsmul_eq_mul] using hs.mul_left (Fintype.card (Fin N → Fin q) : ℝ)⟩
  let C := ∑' j, ‖D (b j)‖ ^ r
  have hC : 0 ≤ C := tsum_nonneg fun j => Real.rpow_nonneg (norm_nonneg _) _
  have hh : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(8 / 7 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective Nat.succ_injective
  refine (hh.mul_left (C ^ (8 / 7 : ℝ))).of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) r)
    (singularValue_rpow_le_average D b horth hr hsb n) (by norm_num : (0 : ℝ) ≤ 8 / 7)
  have he : r * (8 / 7) = ((2 * N : ℕ) : ℝ) := by dsimp [r]; push_cast; ring
  rw [← Real.rpow_mul (NNReal.coe_nonneg _), he, Real.rpow_natCast,
    Real.div_rpow hC (by positivity)] at h
  simpa only [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1),
    div_eq_mul_inv] using h

set_option maxHeartbeats 650000 in
theorem H2AsTorus.summable_singularValue_pow {N : ℕ} (q : ℕ) (hN : 0 < N) :
    Summable fun n => ((H2AsTorus.toL2As (N := N) (q := q)).singularValue n : ℝ) ^ (2*N) := by
  obtain ⟨B,A,h⟩ := H2AsTorus.factor_toL2As (N := N) (q := q)
  rw [h]
  apply ((inverseBesselSqMap_summable_singularValue q hN).mul_left ((‖B‖ * ‖A‖)^(2*N))).of_nonneg_of_le
    (fun _ => by positivity)
  intro n
  have ht := pow_le_pow_left₀ (NNReal.coe_nonneg _)
    (NNReal.coe_le_coe.mpr (B.singularValue_comp_comp_le (inverseBesselSqMap N q) A n)) (2*N)
  refine ht.trans_eq ?_
  push_cast
  ring

theorem factoredProduct_hilbertSchmidtNorm_le {X Y E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : X →L[ℂ] Y) (L : List ((E →L[ℂ] X) × (Y →L[ℂ] E))) {m : ℕ}
    (hm : 0 < m) (hL : L.length = m) (hJ : Summable fun n => (J.singularValue n : ℝ) ^ (2*m)) :
    (factoredProduct J L).hilbertSchmidtNorm ≤ Real.sqrt
      ((m : ℝ) * ((factorNormBound L : ℝ) ^ 2 * ∑' n, (J.singularValue n : ℝ) ^ (2*m))) := by
  subst m
  apply Real.le_sqrt_of_sq_le
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq]
  exact (factoredProduct_series_bound J L hm hJ).2

section PowerIdeal

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {N q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem hilbertSchmidtEnergy_comp_H2_pow_lt_top {ι : Type*} (hN : 0 < N)
    (L : List ((E →L[ℂ] H2AsTorus N q) × (L2AsTorus N q →L[ℂ] E))) (hL : L.length = N)
    (b : HilbertBasis ι ℂ E) :
    (factoredProduct (H2AsTorus.toL2As (N := N) (q := q)) L).hilbertSchmidtEnergy b < ⊤ := by
  let J := H2AsTorus.toL2As (N := N) (q := q)
  apply lt_top_iff_ne_top.mpr
  apply ((factoredProduct J L).hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mpr
  exact (factoredProduct_series_bound J L (by simpa only [hL] using hN)
    (by simpa only [hL] using H2AsTorus.summable_singularValue_pow q hN)).1

/-- A product of `N` operators, each factoring through the antisymmetric order-two
inclusion, belongs to the finite-energy Hilbert–Schmidt ideal. -/
theorem hilbertSchmidt_comp_H2_pow_mem (hN : 0 < N)
    (L : List ((E →L[ℂ] H2AsTorus N q) × (L2AsTorus N q →L[ℂ] E))) (hL : L.length = N) :
    factoredProduct (H2AsTorus.toL2As (N := N) (q := q)) L ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge E E).finiteSubmodule := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ E
  exact (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).mpr
    (hilbertSchmidtEnergy_comp_H2_pow_lt_top hN L hL b).ne

theorem hilbertSchmidtNorm_comp_H2_pow_le (hN : 0 < N)
    (L : List ((E →L[ℂ] H2AsTorus N q) × (L2AsTorus N q →L[ℂ] E))) (hL : L.length = N) :
    let J := H2AsTorus.toL2As (N := N) (q := q)
    (factoredProduct J L).hilbertSchmidtNorm ≤ Real.sqrt
      ((N : ℝ) * ((factorNormBound L : ℝ) ^ 2 * ∑' n, (J.singularValue n : ℝ) ^ (2*N))) := by
  exact factoredProduct_hilbertSchmidtNorm_le (H2AsTorus.toL2As (N := N) (q := q))
    L hN hL (H2AsTorus.summable_singularValue_pow q hN)

end PowerIdeal

theorem lebesgueTorus3_eq_volume : lebesgueTorus3 = volume := by
  have h : (volume : Measure Torus3) = ENNReal.ofReal torusVol • haarTorus3 := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure (AddCircle (2 * Real.pi)))) = _
    refine Measure.pi_eq fun s _ => ?_
    simp only [haarTorus3, smul_apply, Measure.pi_pi, smul_eq_mul, AddCircle.volume_eq_smul_haarAddCircle,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, torusVol,
      ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi)]
  exact h.symm

def periodCube (t : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi (fun j => Set.Ioc (t j) (t j + 2 * Real.pi))

theorem measurePreserving_torusLift (t : Fin 3 → ℝ) :
    MeasurePreserving torusLift (volume.restrict (periodCube t)) lebesgueTorus3 := by
  rw [lebesgueTorus3_eq_volume]
  have h := measurePreserving_pi (fun j : Fin 3 =>
    (volume : Measure ℝ).restrict (Set.Ioc (t j) (t j + 2 * Real.pi)))
    (fun _ : Fin 3 => (volume : Measure (AddCircle (2 * Real.pi))))
    (fun j => AddCircle.measurePreserving_mk (2 * Real.pi) (t j))
  change MeasurePreserving (fun t : Fin 3 → ℝ => fun j => (t j : AddCircle (2 * Real.pi))) _ _
  rw [show volume.restrict (periodCube t) = _ from Measure.restrict_pi_pi _ _]
  exact h

/-- On a finite union of fundamental cells the push-forward is bounded by
the number of cells times the physical torus measure. -/
theorem torusLift_cover_bound {ι : Type*} [Fintype ι] (t : ι → Fin 3 → ℝ) :
    (volume.restrict (⋃ i, periodCube (t i))).map torusLift ≤
      (Fintype.card ι : ℝ≥0∞) • lebesgueTorus3 := by
  classical
  have hm : Measurable torusLift := (measurePreserving_torusLift 0).measurable
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply hm hA]
  calc
    _ ≤ (Measure.sum fun i => volume.restrict (periodCube (t i))) (torusLift ⁻¹' A) :=
      Measure.restrict_iUnion_le _
    _ = ∑' i, (volume.restrict (periodCube (t i))) (torusLift ⁻¹' A) :=
      Measure.sum_apply _ (hm hA)
    _ = ∑' _ : ι, lebesgueTorus3 A := tsum_congr fun i =>
      (measurePreserving_torusLift (t i)).measure_preimage hA.nullMeasurableSet
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

def coverOrigin (i : Fin 3 → Fin 3) (j : Fin 3) : ℝ :=
  (2 * (i j : ℕ) - 3 : ℝ) * Real.pi

theorem mem_periodCover {x : Fin 3 → ℝ} (h : ∀ j, |x j| ≤ 2 * Real.pi) :
    x ∈ ⋃ i : Fin 3 → Fin 3, periodCube (coverOrigin i) := by
  let i (j : Fin 3) : Fin 3 := if x j ≤ -Real.pi then 0 else if x j ≤ Real.pi then 1 else 2
  refine Set.mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
  have hx := abs_le.mp (h j)
  change coverOrigin i j < x j ∧ x j ≤ coverOrigin i j + 2 * Real.pi
  by_cases h₀ : x j ≤ -Real.pi
  · norm_num [i, coverOrigin, h₀]; constructor <;> linarith [Real.pi_pos]
  · by_cases h₁ : x j ≤ Real.pi
    · norm_num [i, coverOrigin, h₀, h₁]; constructor <;> linarith
    · norm_num [i, coverOrigin, h₀, h₁]; constructor <;> linarith

def periodBump : ContDiffBump (0 : ℝ) := ⟨Real.pi, 2 * Real.pi, Real.pi_pos, by linarith [Real.pi_pos]⟩

def periodCutoff (x : Fin 3 → ℝ) : ℝ := ∏ j, periodBump (x j)

open scoped ContDiff in
theorem contDiff_periodCutoff : ContDiff ℝ ∞ periodCutoff := by
  unfold periodCutoff
  have hh : ContDiff ℝ ∞ (periodBump : ℝ → ℝ) := periodBump.contDiff
  fun_prop

theorem periodCutoff_eq_one {x : Fin 3 → ℝ} (hx : x ∈ periodCube (fun _ => -Real.pi)) :
    periodCutoff x = 1 := by
  unfold periodCutoff
  refine Finset.prod_eq_one fun j _ => periodBump.one_of_mem_closedBall ?_
  have h := hx j (Set.mem_univ _)
  change -Real.pi < x j ∧ x j ≤ -Real.pi + 2*Real.pi at h
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
  exact ⟨h.1.le, by change x j ≤ Real.pi; linarith⟩

theorem tsupport_periodCutoff_subset : tsupport periodCutoff ⊆ {x : Fin 3 → ℝ | ∀ j, |x j| ≤ 2*Real.pi} := by
  apply closure_minimal
  swap
  · rw [Set.ofPred_forall]
    exact isClosed_iInter (fun j : Fin 3 => isClosed_le (continuous_apply j).abs continuous_const)
  intro x hx j
  by_contra! hn
  have h0 : periodBump (x j) = 0 := periodBump.zero_of_le_dist (by change 2 * Real.pi ≤ dist (x j) 0; simpa only [Real.dist_eq, sub_zero] using hn.le)
  exact hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)

theorem hasCompactSupport_periodCutoff : HasCompactSupport periodCutoff := by
  apply IsCompact.of_isClosed_subset (s := Metric.closedBall 0 (2 * Real.pi)) (isCompact_closedBall _ _)
    (isClosed_tsupport _)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  exact tsupport_periodCutoff_subset hx


theorem norm_clm_coord_le_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : (Fin 3 → ℝ) →L[ℝ] H) :
    ‖D‖ ≤ ∑ j : Fin 3, ‖D (Pi.single j 1)‖ := by
  classical
  refine D.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  have hx : (∑ j : Fin 3, x j • Pi.single j (1 : ℝ)) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, apply_ite]
  calc
    ‖D x‖ = ‖∑ j, x j • D (Pi.single j 1)‖ := congrArg norm (by simpa only [map_sum, map_smul] using congrArg D hx.symm)
    _ ≤ ∑ j, ‖x j • D (Pi.single j 1)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)

def coverCells : Set (Fin 3 → ℝ) := ⋃ i : Fin 3 → Fin 3, periodCube (coverOrigin i)

theorem measurableSet_coverCells : MeasurableSet coverCells :=
  MeasurableSet.iUnion fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem cutoff_norm_le_one (x : Fin 3 → ℝ) : ‖periodCutoff x‖ ≤ 1 := by
  unfold periodCutoff
  rw [norm_prod]
  calc
    _ ≤ ∏ _j : Fin 3, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => by rw [Real.norm_eq_abs, abs_of_nonneg periodBump.nonneg]; exact periodBump.le_one)
    _ = _ := by simp

def cutoffBound : ℝ := max 1 ((contDiff_periodCutoff.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hasCompactSupport_periodCutoff.fderiv (𝕜 := ℝ))).choose

theorem cutoffBound_spec (x : Fin 3 → ℝ) : 1 ≤ cutoffBound ∧ ‖fderiv ℝ periodCutoff x‖ ≤ cutoffBound := by
  let h := (contDiff_periodCutoff.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hasCompactSupport_periodCutoff.fderiv (𝕜 := ℝ))
  exact ⟨le_max_left _ _, (h.choose_spec x).trans (le_max_right _ _)⟩

theorem cutoffDifferential_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : C(Torus3,H)) (g : Fin 3 → C(Torus3,H))
    (hf : ContDiff ℝ 1 (⇑f ∘ torusLift))
    (hd : ∀ t j, fderiv ℝ (⇑f ∘ torusLift) t (Pi.single j 1) = g j (torusLift t)) (t : Fin 3 → ℝ) :
    ‖fderiv ℝ (periodCutoff • (⇑f ∘ torusLift)) t‖ ≤
      coverCells.indicator (fun t => cutoffBound *
        (‖f (torusLift t)‖ + ∑ j : Fin 3, ‖g j (torusLift t)‖)) t := by
  classical
  by_cases ht : t ∈ coverCells
  · rw [Set.indicator_of_mem ht, fderiv_smul (contDiff_periodCutoff.differentiable (by norm_num) t)
      (hf.differentiable one_ne_zero t)]
    apply (norm_add_le ..).trans
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, mul_add, add_comm]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (cutoffBound_spec t).2 (norm_nonneg _)
    · apply mul_le_mul _ _ (norm_nonneg _) (zero_le_one.trans (cutoffBound_spec t).1)
      · exact (cutoff_norm_le_one t).trans (cutoffBound_spec t).1
      · simpa only [hd] using norm_clm_coord_le_sum (fderiv ℝ (⇑f ∘ torusLift) t)
  · rw [Set.indicator_of_notMem ht, fderiv_of_notMem_tsupport, norm_zero]
    exact fun h => ht (mem_periodCover (tsupport_periodCutoff_subset (tsupport_smul_subset_left _ _ h)))

theorem cover_eLpNorm {H : Type*} [NormedAddCommGroup H] (f : C(Torus3,H)) :
    eLpNorm (⇑f ∘ torusLift) 2 (volume.restrict coverCells) ≤
      (27 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 lebesgueTorus3 := by
  have hm := (measurePreserving_torusLift 0).measurable
  rw [← eLpNorm_map_measure f.continuous.aestronglyMeasurable hm.aemeasurable]
  have h := eLpNorm_mono_measure (p := 2) (⇑f) (torusLift_cover_bound coverOrigin)
  refine h.trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ f.continuous.aestronglyMeasurable]
  norm_num [Fintype.card_fun, smul_eq_mul, ENNReal.toReal_div]

def smoothTorusSobolevConstant : ℝ≥0∞ :=
  (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Fin 3 → ℝ)) 2 : ℝ≥0∞) *
    (ENNReal.ofReal cutoffBound * (27 : ℝ≥0∞) ^ (1 / 2 : ℝ))

theorem smoothTorusSobolevConstant_lt_top : smoothTorusSobolevConstant < ⊤ := by
  unfold smoothTorusSobolevConstant
  finiteness

theorem smoothTorusSobolevL6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : C(Torus3,H)) (g : Fin 3 → C(Torus3,H))
    (hf : ContDiff ℝ 1 (⇑f ∘ torusLift))
    (hd : ∀ t j, fderiv ℝ (⇑f ∘ torusLift) t (Pi.single j 1) = g j (torusLift t)) :
    eLpNorm f 6 lebesgueTorus3 ≤ smoothTorusSobolevConstant *
      (eLpNorm f 2 lebesgueTorus3 + ∑ j, eLpNorm (g j) 2 lebesgueTorus3) := by
  classical
  let F := periodCutoff • (⇑f ∘ torusLift)
  let G : C(Torus3, ℝ) := ⟨fun x => ‖f x‖ + ∑ j, ‖g j x‖, by fun_prop⟩
  have hF : ContDiff ℝ 1 F := (contDiff_periodCutoff.of_le (by norm_cast)).smul hf
  have hc : HasCompactSupport F := hasCompactSupport_periodCutoff.smul_right
  have hL := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (Fin 3 → ℝ))
    hF hc (p := 2) (p' := 6) (by norm_num) (by simp) (by norm_num)
  let core := periodCube (fun _ => -Real.pi)
  have hcore : MeasurableSet core := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hL0 : eLpNorm f 6 lebesgueTorus3 ≤ eLpNorm F 6 volume := by
    rw [← eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable (measurePreserving_torusLift (fun _ => -Real.pi))]
    apply le_trans (le_of_eq (eLpNorm_congr_ae (g := F) ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem hcore] with x hx
    change f (torusLift x) = periodCutoff x • f (torusLift x)
    rw [periodCutoff_eq_one hx, one_smul]
  have hG : eLpNorm G 2 lebesgueTorus3 ≤ eLpNorm f 2 lebesgueTorus3 + ∑ j, eLpNorm (g j) 2 lebesgueTorus3 := by
    change eLpNorm ((fun x => ‖f x‖) + ∑ j, fun x => ‖g j x‖) 2 _ ≤ _
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_norm f f.continuous.aestronglyMeasurable).le
    · exact (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun j _ => (eLpNorm_norm (g j) (g j).continuous.aestronglyMeasurable).le)
  have hD : eLpNorm (fderiv ℝ F) 2 volume ≤ ENNReal.ofReal cutoffBound *
      ((27 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm G 2 lebesgueTorus3) := by
    refine (eLpNorm_mono_real (hF.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (cutoffDifferential_bound f g hf hd)).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_coverCells.nullMeasurableSet]
    change eLpNorm (cutoffBound • (⇑G ∘ torusLift)) 2 _ ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (zero_le_one.trans (cutoffBound_spec 0).1)]
    exact mul_le_mul_right (cover_eLpNorm G) _
  refine hL0.trans <| hL.trans <| le_trans (mul_le_mul_right hD _) ?_
  unfold smoothTorusSobolevConstant
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num

theorem char3_as_star (k : Fin 3 → ℤ) (x : Torus3) :
    char3 k x = star (char3 (-k) x) := by
  have h := congrArg (fun f : C(Torus3, ℂ) => f x) (char3C_star (-k))
  simpa only [neg_neg, ContinuousMap.star_apply, char3C_apply] using h.symm

open scoped ContDiff in
theorem char3_contDiff_lift (k : Fin 3 → ℤ) : ContDiff ℝ ∞ ((char3 k) ∘ torusLift) := by
  rw [funext (char3_as_star k)]
  exact isSmoothPeriodic_star_char3 (-k)

theorem char3_lift_partial (k : Fin 3 → ℤ) (t : Fin 3 → ℝ) (j : Fin 3) :
    fderiv ℝ (char3 k ∘ torusLift) t (Pi.single j 1) = (Complex.I * (k j : ℂ)) * char3 k (torusLift t) := by
  rw [funext (char3_as_star k), ← periodicPartial_torusLift, periodicPartial_star_char3]
  simp

section Polynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def periodicPoly (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) : C(Torus3,H) :=
  ∑ k ∈ S, char3C k • ContinuousMap.const _ (c k)

theorem periodicPoly_apply (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) (x : Torus3) :
    periodicPoly S c x = ∑ k ∈ S, char3 k x • c k := by simp [periodicPoly, char3C_apply]

theorem periodicPoly_contDiff_lift (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) :
    ContDiff ℝ 1 (⇑(periodicPoly S c) ∘ torusLift) := by
  simp only [Function.comp_def, periodicPoly_apply]
  exact ContDiff.sum (fun k _ => ((char3_contDiff_lift k).of_le (by norm_cast)).smul contDiff_const)

theorem periodicPoly_lift_partial (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) (t : Fin 3 → ℝ) (j : Fin 3) :
    fderiv ℝ (⇑(periodicPoly S c) ∘ torusLift) t (Pi.single j 1) =
      periodicPoly S (fun k => (Complex.I * (k j : ℂ)) • c k) (torusLift t) := by
  have hc (k : Fin 3 → ℤ) := (char3_contDiff_lift k).differentiable (by norm_num) t
  simp only [Function.comp_def, periodicPoly_apply]
  have hh := fderiv_fun_sum (u := S) (fun k _ => (hc k).smul_const (c k))
  simp only [Function.comp_def] at hh
  rw [hh, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (fderiv ℝ (fun t => (char3 k ∘ torusLift) t • c k) t) (Pi.single j 1) = _
  rw [fderiv_smul_const (hc k), ContinuousLinearMap.smulRight_apply, char3_lift_partial, ← mul_smul, mul_comm]

theorem periodicPoly_toLp_haar [CompleteSpace H] (S : Finset (Fin 3 → ℤ)) (u : Lp H 2 haarTorus3) :
    ContinuousMap.toLp 2 haarTorus3 ℂ (periodicPoly S (fourierCoeff3 u)) = trigProj S u := by
  apply Lp.ext
  have h := (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (μ := haarTorus3) (p := 2)
    (periodicPoly S (fourierCoeff3 u)))
  refine h.trans ?_
  refine (Filter.EventuallyEq.trans ?_ (Lp.coeFn_finsetSum S (fun k => smulCharLp k (fourierCoeff3 u k))).symm)
  filter_upwards [ae_all_iff.mpr (fun k => coeFn_smulCharLp k (fourierCoeff3 u k))] with x hx
  simp only [periodicPoly_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => (hx k).symm)

theorem trigProj_coefficient [CompleteSpace H] (S : Finset (Fin 3 → ℤ)) (u : Lp H 2 haarTorus3) (k : Fin 3 → ℤ) :
    (parsevalEquivTorus3 H (trigProj S u)) k = if k ∈ S then (parsevalEquivTorus3 H u) k else 0 := by
  classical
  have hs (l : Fin 3 → ℤ) : parsevalEquivTorus3 H (smulCharLp l (fourierCoeff3 u l)) =
      lp.single 2 l ((parsevalEquivTorus3 H u) l) := by
    rw [← parsevalEquivTorus3_symm_single, LinearIsometryEquiv.apply_symm_apply, parsevalEquivTorus3_apply]
  simp only [trigProj, map_sum, hs, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]

theorem norm_trigProj_le [CompleteSpace H] (S : Finset (Fin 3 → ℤ)) (u : Lp H 2 haarTorus3) :
    ‖trigProj S u‖ ≤ ‖u‖ := by
  rw [← (parsevalEquivTorus3 H).norm_map (trigProj S u), ← (parsevalEquivTorus3 H).norm_map u]
  apply lp.norm_mono (by norm_num)
  intro k
  rw [trigProj_coefficient]
  split <;> simp

open Filter Topology in
theorem tendsto_trigProj [CompleteSpace H] (u : Lp H 2 haarTorus3) :
    Tendsto (fun S => trigProj S u) atTop (𝓝 u) := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) ((parsevalEquivTorus3 H) u)).mapL
    (parsevalEquivTorus3 H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change HasSum (fun k => smulCharLp k (fourierCoeff3 u k)) u
  simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply, parsevalEquivTorus3_apply,
    parsevalEquivTorus3_symm_single] using h
end Polynomials

section SobolevBound
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def haarPhysicalL2Scale : ℝ≥0∞ := ENNReal.ofReal torusVol ^ (1/2 : ℝ)

theorem eLpNorm_poly_le (S : Finset (Fin 3 → ℤ)) (z : Lp H 2 haarTorus3) :
    eLpNorm (periodicPoly S (fourierCoeff3 z)) 2 lebesgueTorus3 ≤ haarPhysicalL2Scale * ‖z‖ₑ := by
  let P := periodicPoly S (fourierCoeff3 z)
  have h := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (μ := haarTorus3) (p := 2) P
  rw [lebesgueTorus3, eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ P.continuous.aestronglyMeasurable,
    ← eLpNorm_congr_ae h, ← Lp.eNorm_def, periodicPoly_toLp_haar]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, haarPhysicalL2Scale]
  exact mul_le_mul_right (eNorm_le_iff_norm_le.mpr (norm_trigProj_le S z)) _

open Filter Topology in
theorem eLpNorm_haar_wave_le (z : Lp H 2 haarTorus3) (g : Fin 3 → Lp H 2 haarTorus3)
    (hg : ∀ i, HasWeakPeriodicDeriv z (g i) i) :
    eLpNorm z 6 lebesgueTorus3 ≤ smoothTorusSobolevConstant * haarPhysicalL2Scale *
      (‖z‖ₑ + ∑ i, ‖g i‖ₑ) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let f := fun S => periodicPoly S (fourierCoeff3 z)
  have hS (S) : eLpNorm (f S) 6 lebesgueTorus3 ≤ smoothTorusSobolevConstant * haarPhysicalL2Scale * (‖z‖ₑ + ∑ i, ‖g i‖ₑ) := by
    have hd (t i) := periodicPoly_lift_partial S (fourierCoeff3 z) t i
    have h := smoothTorusSobolevL6 (f S) (fun i => periodicPoly S (fourierCoeff3 (g i)))
      (periodicPoly_contDiff_lift S _) (by
        intro t i
        rw [show fourierCoeff3 (g i) = _ from funext (hg i).fourierCoeff3]
        exact hd t i)
    refine h.trans ?_
    calc
      _ ≤ smoothTorusSobolevConstant * (haarPhysicalL2Scale * ‖z‖ₑ + ∑ i, haarPhysicalL2Scale * ‖g i‖ₑ) :=
        mul_le_mul_right (add_le_add (eLpNorm_poly_le S z) (Finset.sum_le_sum fun i _ => eLpNorm_poly_le S (g i))) _
      _ = _ := by rw [← Finset.mul_sum, ← mul_add, mul_assoc]
  have ht := tendstoInMeasure_of_tendsto_Lp (tendsto_trigProj z)
  obtain ⟨ns, _, hns⟩ := ht.exists_seq_tendsto_ae'
  have hlim : ∀ᵐ x ∂haarTorus3, Tendsto (fun n => f (ns n) x) atTop (𝓝 (z x)) := by
    have he (n : ℕ) : ⇑(trigProj (ns n) z) =ᵐ[haarTorus3] f (ns n) := by
      rw [← periodicPoly_toLp_haar]
      exact ContinuousMap.coeFn_toLp ..
    filter_upwards [hns, ae_all_iff.mpr he] with x hx h
    exact hx.congr h
  exact Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (.of_forall fun n => hS (ns n))
    (fun n => (f (ns n)).continuous.aestronglyMeasurable)
    ((Lp.aestronglyMeasurable z).smul_measure _) (Measure.ae_smul_measure hlim _)

end SobolevBound

def physicalHaarTransport {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure α) (w : ℝ) (hw : 0 < w) (ν : Measure α)
    (h : ν = μ.withDensity (fun _ => ENNReal.ofReal w)) : Lp H 2 ν ≃ₗᵢ[ℂ] Lp H 2 μ :=
  Eq.mpr (congrArg (fun m => Lp H 2 m ≃ₗᵢ[ℂ] Lp H 2 μ) h)
    (TauCeti.weightL2Isometry ℂ μ (fun _ => w) (.of_forall fun _ => hw) aemeasurable_const)

theorem physicalHaarTransport_ae {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure α) (w : ℝ) (hw : 0 < w) (ν : Measure α) (h : ν = μ.withDensity (fun _ => ENNReal.ofReal w)) (u : Lp H 2 ν) :
    ⇑(physicalHaarTransport μ w hw ν h u) =ᵐ[μ] fun X => Real.sqrt w • u X := by
  subst ν
  exact TauCeti.coeFn_weightL2Isometry ℂ _ (fun _ => w) (.of_forall fun _ => hw) aemeasurable_const u


section PhysBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def torusWeightTransport (w : ℝ) (hw : 0 < w) (ν : Measure Torus3)
    (h : ν = haarTorus3.withDensity (fun _ => ENNReal.ofReal w)) :
    Lp H 2 ν ≃ₗᵢ[ℂ] Lp H 2 haarTorus3 :=
  physicalHaarTransport haarTorus3 w hw ν h

theorem torusWeightTransport_ae (w : ℝ) (hw : 0 < w) (ν : Measure Torus3)
    (h : ν = haarTorus3.withDensity (fun _ => ENNReal.ofReal w)) (u : Lp H 2 ν) :
    ⇑(torusWeightTransport w hw ν h u) =ᵐ[haarTorus3] fun x => Real.sqrt w • u x :=
  physicalHaarTransport_ae haarTorus3 w hw ν h u

theorem lebesgueToHaarSingle_ae [CompleteSpace H] (u : Lp H 2 lebesgueTorus3) :
    ⇑(lebesgueToHaarSingle H u) =ᵐ[haarTorus3] fun x => Real.sqrt torusVol • u x := by
  have h : lebesgueTorus3 = haarTorus3.withDensity (fun _ => ENNReal.ofReal torusVol) :=
    (withDensity_const _).symm
  have he : lebesgueToHaarSingle H = torusWeightTransport (H := H) torusVol torusVol_pos _ h := by rfl
  rw [he]
  exact torusWeightTransport_ae _ _ _ h u
end PhysBridge
def periodicSobolevL6Constant : ℝ≥0∞ :=
  ‖(Real.sqrt torusVol)⁻¹‖ₑ * (smoothTorusSobolevConstant * haarPhysicalL2Scale)

theorem periodicSobolevL6Constant_lt_top : periodicSobolevL6Constant < ⊤ := by
  unfold periodicSobolevL6Constant haarPhysicalL2Scale
  have h := smoothTorusSobolevConstant_lt_top
  finiteness

theorem physicalWaveL6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Lp H 2 lebesgueTorus3) (g : Fin 3 → Lp H 2 lebesgueTorus3)
    (hg : ∀ i, HasWeakPeriodicDeriv (lebesgueToHaarSingle H v) (lebesgueToHaarSingle H (g i)) i) :
    eLpNorm v 6 lebesgueTorus3 ≤ periodicSobolevL6Constant * (‖v‖ₑ + ∑ i, ‖g i‖ₑ) := by
  let z := lebesgueToHaarSingle H v
  have h := eLpNorm_haar_wave_le z (fun i => lebesgueToHaarSingle H (g i)) hg
  have hz : ⇑v =ᵐ[lebesgueTorus3] (Real.sqrt torusVol)⁻¹ • ⇑z := by
    apply Measure.ae_smul_measure (μ := haarTorus3)
    filter_upwards [lebesgueToHaarSingle_ae v] with x hx
    change v x = (Real.sqrt torusVol)⁻¹ • (lebesgueToHaarSingle H v) x
    rw [hx, inv_smul_smul₀ (Real.sqrt_pos.mpr torusVol_pos).ne']
  rw [eLpNorm_congr_ae hz, eLpNorm_const_smul, periodicSobolevL6Constant, mul_assoc]
  apply mul_le_mul_right _ _
  simpa only [z, LinearIsometryEquiv.eNorm_map] using h

theorem sobolev_periodic_H1_L6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : PeriodicH1 H) :
    MemLp (⇑u.toL2) 6 lebesgueTorus3 ∧
      eLpNorm u.toL2 6 lebesgueTorus3 ≤ (4 * periodicSobolevL6Constant) * ‖u‖ₑ := by
  have hv : ‖u.toL2‖ₑ ≤ ‖u‖ₑ := WithLp.eNorm_fst_le _ u.val
  have hd (i : Fin 3) : ‖u.d1 i‖ₑ ≤ ‖u‖ₑ := (PiLp.eNorm_apply_le u.val.snd i).trans (WithLp.eNorm_snd_le _ u.val)
  have h := physicalWaveL6 u.toL2 (fun i => u.d1 i) u.hasWeakPeriodicDeriv
  have hb : eLpNorm u.toL2 6 lebesgueTorus3 ≤ (4 * periodicSobolevL6Constant) * ‖u‖ₑ := by
    refine h.trans <| le_trans (mul_le_mul_right (add_le_add hv (Finset.sum_le_sum fun i _ => hd i)) _) ?_
    simp [nsmul_eq_mul]
    ring_nf
    rfl
  exact ⟨hb.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) periodicSobolevL6Constant_lt_top) (by finiteness)), hb⟩

theorem hasSum_sliceRows {n q : ℕ} (u : L2Torus3N (n+1) q) :
    HasSum (fun l => ‖(sliceFourierEquiv n q).symm (modeRow u l)‖ ^ 2) (‖u‖ ^ 2) := by
  let F := fun p : (Fin 3 → ℤ) × TorusMode n => ‖physicalFourierCoeff (splitMode p) u‖ ^ 2
  have hF : HasSum F (‖u‖ ^ 2) := splitMode.hasSum_iff.mpr (hasSum_physicalFourierCoeff_sq u)
  have hr := ((summable_prod_of_nonneg (show 0 ≤ F from fun _ => sq_nonneg _)).mp hF.summable).2
  simp only [LinearIsometryEquiv.norm_map, modeRow_norm_sq]
  rw [← hF.tsum_eq, hF.summable.tsum_prod]
  exact hr.hasSum

def sliceRows {n q : ℕ} (u : L2Torus3N (n+1) q) : FourierL2 (SliceL2 n q) :=
  ⟨fun l => (sliceFourierEquiv n q).symm (modeRow u l),
    (memℓp_gen_iff (by norm_num)).mpr (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hasSum_sliceRows u).summable)⟩

def sliceRowsLI (n q : ℕ) : L2Torus3N (n+1) q →ₗᵢ[ℂ] FourierL2 (SliceL2 n q) where
  toFun := sliceRows
  map_add' u v := by
    apply Subtype.ext
    funext l
    change (sliceFourierEquiv n q).symm (modeRow (u + v) l) = _ + _
    rw [modeRow_add, map_add]
    rfl
  map_smul' z u := by
    apply Subtype.ext
    funext l
    change (sliceFourierEquiv n q).symm (modeRow (z • u) l) = z • _
    rw [modeRow_smul, map_smul]
    rfl
  norm_map' u := by
    change ‖sliceRows u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (hasSum_sliceRows u).tsum_eq]
    change ‖sliceRows u‖ ^ 2 = ∑' l, ‖(sliceRows u) l‖ ^ 2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (sliceRows u)

def outerWave (n q : ℕ) : L2Torus3N (n+1) q →ₗᵢ[ℂ] Lp (SliceL2 n q) 2 lebesgueTorus3 :=
  (((lebesgueToHaarSingle _).trans (parsevalEquivTorus3 _)).symm.toLinearIsometry).comp (sliceRowsLI n q)

set_option maxHeartbeats 1200000 in
theorem outerWave_fourier {n q : ℕ} (u : L2Torus3N (n+1) q) (l : Fin 3 → ℤ) :
    normalizedFourierCoeff _ l (outerWave n q u) = (sliceFourierEquiv n q).symm (modeRow u l) := by
  let e := (lebesgueToHaarSingle (SliceL2 n q)).trans (parsevalEquivTorus3 _)
  change (e (e.symm (sliceRows u))) l = _
  rw [e.apply_symm_apply]
  rfl

set_option maxHeartbeats 1200000 in
theorem outerWave_hasDeriv {n q : ℕ} (u : H1Torus3N (n+1) q) (i : Fin 3) :
    HasWeakPeriodicDeriv (lebesgueToHaarSingle _ (outerWave n q (H1Torus3N.toL2 (q := q) u)))
      (lebesgueToHaarSingle _ (outerWave n q (H1Torus3N.d1 (q := q) 0 i u))) i := by
  apply fourierCoeff3_hasWeakPeriodicDeriv.mpr
  intro l
  rw [← parsevalEquivTorus3_apply, ← parsevalEquivTorus3_apply]
  change normalizedFourierCoeff (SliceL2 n q) l (outerWave n q (H1Torus3N.d1 (q := q) 0 i u)) = (Complex.I * (l i : ℂ)) • normalizedFourierCoeff (SliceL2 n q) l (outerWave n q (H1Torus3N.toL2 (q := q) u))
  rw [outerWave_fourier, outerWave_fourier, ← map_smul]
  congr 1
  apply Subtype.ext
  funext k
  change physicalFourierCoeff (splitMode (l,k)) (H1Torus3N.d1 (q := q) 0 i u) = (Complex.I * (l i : ℂ)) • physicalFourierCoeff (splitMode (l,k)) (H1Torus3N.toL2 (q := q) u)
  rw [u.fourierCoeff_d1 (0,i)]
  simp [splitMode, Fin.insertNthEquiv]

set_option maxHeartbeats 1200000 in
theorem outerWave_eLpNorm_six {n q : ℕ} (u : H1Torus3N (n+1) q) :
    eLpNorm (outerWave n q (H1Torus3N.toL2 (q := q) u)) 6 lebesgueTorus3 ≤
      (4 * periodicSobolevL6Constant) * ‖u‖ₑ := by
  have hv : ‖H1Torus3N.toL2 (q := q) u‖ₑ ≤ ‖u‖ₑ := WithLp.eNorm_fst_le _ u.val
  have hd (i : Fin 3) : ‖H1Torus3N.d1 (q := q) 0 i u‖ₑ ≤ ‖u‖ₑ :=
    (PiLp.eNorm_apply_le u.val.snd (0,i)).trans (WithLp.eNorm_snd_le _ u.val)
  have h := physicalWaveL6 _ _ (outerWave_hasDeriv u)
  simp only [LinearIsometry.eNorm_map] at h
  refine h.trans <| le_trans (mul_le_mul_right (add_le_add hv (Finset.sum_le_sum fun i _ => hd i)) _) ?_
  simp [nsmul_eq_mul]
  ring_nf
  rfl

instance factOneLeSixENNReal : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

section LiftExponent

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (T : X →L[ℂ] Lp E 2 lebesgueTorus3) {C : ℝ≥0∞} (hC : C < ⊤)
  (hb : ∀ x, eLpNorm (T x) 6 lebesgueTorus3 ≤ C * ‖x‖ₑ)

def liftSixValue (x : X) : Lp E 6 lebesgueTorus3 :=
  (show MemLp (T x) 6 lebesgueTorus3 from
    (hb x).trans_lt (ENNReal.mul_lt_top hC (by finiteness))).toLp _

theorem liftSixValue_ae (x : X) : ⇑(liftSixValue T hC hb x) =ᵐ[lebesgueTorus3] ⇑(T x) :=
  MemLp.coeFn_toLp _

def liftSix : X →L[ℂ] Lp E 6 lebesgueTorus3 := by
  let J := Lp.ofExponentLEL (ν := lebesgueTorus3) ℂ E (show (2 : ℝ≥0∞) ≤ 6 by norm_num)
  have he (x : X) : J (liftSixValue T hC hb x) = T x := by
    apply Lp.ext
    simp only [J, Lp.coeFn_ofExponentLEL]
    exact liftSixValue_ae T hC hb x
  have inj : Function.Injective J := Lp.ofExponentLEL_injective (𝕜 := ℂ) (F := E) _
  refine LinearMap.mkContinuous { toFun := liftSixValue T hC hb
                                  map_add' := fun x y => inj (by rw [map_add, he, he, he, map_add])
                                  map_smul' := fun z x => inj (by rw [map_smul, he, he, map_smul]; rfl) }
    C.toReal fun x => ?_
  change ‖liftSixValue T hC hb x‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae (liftSixValue_ae T hC hb x)]
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hC.ne (by finiteness)) (hb x)

end LiftExponent

def firstParticleL6 (n q : ℕ) :
    H1Torus3N (n+1) q →L[ℂ] Lp (SliceL2 n q) 6 lebesgueTorus3 :=
  liftSix ((outerWave n q).toContinuousLinearMap.comp H1Torus3N.toL2)
    (ENNReal.mul_lt_top (by norm_num) periodicSobolevL6Constant_lt_top) outerWave_eLpNorm_six

theorem firstParticleL6_ae {n q : ℕ} (u : H1Torus3N (n+1) q) :
    ⇑(firstParticleL6 n q u) =ᵐ[lebesgueTorus3] ⇑(outerWave n q (H1Torus3N.toL2 (q := q) u)) :=
  liftSixValue_ae ((outerWave n q).toContinuousLinearMap.comp H1Torus3N.toL2)
    (ENNReal.mul_lt_top (by norm_num) periodicSobolevL6Constant_lt_top) outerWave_eLpNorm_six u

theorem one_le_ofReal_exp {r : ℝ} (hr : 1 ≤ r) : 1 ≤ ENNReal.ofReal r := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr

def embedding_H1_LqL2 (n q : ℕ) {r : ℝ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by linarith)⟩
    H1Torus3N (n+1) q →L[ℂ] Lp (SliceL2 n q) (ENNReal.ofReal r) lebesgueTorus3 := by
  letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by linarith)⟩
  have h : ENNReal.ofReal r ≤ 6 := by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr6
  exact (Lp.ofExponentLEL ℂ _ h).comp (firstParticleL6 n q)

def embedding_H2_grad_L6L2 (n q : ℕ) (j : Fin (n+1)) (i : Fin 3) :
    H2Torus3N (n+1) q →L[ℂ] Lp (SliceL2 n q) 6 lebesgueTorus3 :=
  (firstParticleL6 n q).comp (H2Torus3N.d1 j i)

theorem compact_lower_six {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T : X →L[ℂ] Lp H 2 lebesgueTorus3) (hT : IsCompactOperator T)
    (U : X →L[ℂ] Lp H 6 lebesgueTorus3)
    (he : ∀ x, ⇑(U x) =ᵐ[lebesgueTorus3] ⇑(T x))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r < 6) :
    IsCompactOperator ((Lp.ofExponentLEL ℂ H hr.le).comp U) := by
  have hU (x : X) : ⇑(((Lp.ofExponentLEL ℂ H hr.le).comp U) x) =ᵐ[lebesgueTorus3] ⇑(U x) := by
    simp only [ContinuousLinearMap.comp_apply, Lp.coeFn_ofExponentLEL]
    exact .rfl
  by_cases h : r ≤ 2
  · exact hT.of_forall_ae_eq_of_le h (fun x => (hU x).trans (he x))
  · obtain ⟨θ, hθ, hh⟩ := TauCeti.exists_inv_eq_of_mem_Ioo (s₀ := 2) (s₁ := 6)
      (s := r) (by norm_num) ⟨lt_of_not_ge h, hr⟩
    exact hT.of_forall_ae_eq_of_interpolation U hθ.1.le hθ.2 hh (fun x => (hU x).trans (he x)) hU

theorem isCompactOperator_H1_to_LqL2 (n q : ℕ) {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p < 3) :
    let r := 6*p/(6-p)
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)⟩
    IsCompactOperator (embedding_H1_LqL2 n q (r := r)
      (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)
      (by dsimp [r]; apply (div_le_iff₀ (by linarith)).mpr; linarith)) := by
  let r := 6*p/(6-p)
  have hr : r < 6 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hr2 : 2 ≤ r := (le_div_iff₀ (by linarith)).mpr (by linarith)
  let : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by linarith)⟩
  have hr' : ENNReal.ofReal r < 6 := by
    simpa only [ENNReal.ofReal_ofNat] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 6)).mpr hr
  exact compact_lower_six ((outerWave n q).toContinuousLinearMap.comp H1Torus3N.toL2)
    ((isCompactOperator_H1Torus3N_to_L2 (n+1) q).clm_comp (outerWave n q).toContinuousLinearMap)
    (firstParticleL6 n q) firstParticleL6_ae hr'

def singlePhysicalParseval : Lp ℂ 2 lebesgueTorus3 ≃ₗᵢ[ℂ] FourierL2 ℂ :=
  (lebesgueToHaarSingle ℂ).trans (parsevalEquivTorus3 ℂ)

theorem singleFourier_hasSum (v : Lp ℂ 2 lebesgueTorus3) :
    HasSum (fun k => ‖singlePhysicalParseval v k‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (p := 2) (by norm_num) (singlePhysicalParseval v)

def singleBesselWeight (k : Fin 3 → ℤ) := Real.sqrt (1 + freqSq k)

theorem singleBesselWeight_ge_one (k : Fin 3 → ℤ) : 1 ≤ singleBesselWeight k := by
  apply (Real.le_sqrt zero_le_one (by linarith [freqSq_nonneg k])).mpr
  linarith [freqSq_nonneg k]

theorem single_weighted_hasSum (u : PeriodicH1 ℂ) :
    HasSum (fun k => ‖(singleBesselWeight k : ℂ) * singlePhysicalParseval u.toL2 k‖ ^ 2)
      (‖u‖ ^ 2) := by
  have hd (j k) : singlePhysicalParseval (u.d1 j) k = (Complex.I * (k j : ℂ)) • singlePhysicalParseval u.toL2 k := by
    have h := (u.hasWeakPeriodicDeriv j).fourierCoeff3 k
    rwa [← parsevalEquivTorus3_apply, ← parsevalEquivTorus3_apply] at h
  have hn : ‖u‖^2 = ‖u.toL2‖^2 + ∑ j, ‖u.d1 j‖^2 := by
    change ‖u.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hn]
  refine ((singleFourier_hasSum u.toL2).add
    (hasSum_sum (s := Finset.univ) (fun i _ => singleFourier_hasSum (u.d1 i)))).congr_fun ?_
  intro k
  symm
  simp only [hd, norm_smul, norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul, mul_pow,
    sq_abs, Complex.norm_real, Real.norm_eq_abs, singleBesselWeight]
  rw [Real.sq_sqrt (show 0 ≤ 1 + freqSq k by linarith [freqSq_nonneg k])]
  simp only [freqSq, add_mul, one_mul, Finset.sum_mul]

def singleWeightedArray (u : PeriodicH1 ℂ) : FourierL2 ℂ :=
  ⟨fun k => (singleBesselWeight k : ℂ) * singlePhysicalParseval u.toL2 k,
   (memℓp_gen_iff (by norm_num)).mpr (by
     simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (single_weighted_hasSum u).summable)⟩

def singleWeightedLI : PeriodicH1 ℂ →ₗᵢ[ℂ] FourierL2 ℂ where
  toFun := singleWeightedArray
  map_add' u v := by
    apply Subtype.ext
    funext k
    change _ * singlePhysicalParseval (PeriodicH1.toL2 (u+v)) k = _ + _
    rw [map_add, map_add, lp.coeFn_add, Pi.add_apply, mul_add]
    rfl
  map_smul' z u := by
    apply Subtype.ext
    funext k
    change _ * singlePhysicalParseval (PeriodicH1.toL2 (z • u)) k = z * _
    rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rfl
  norm_map' u := by
    change ‖singleWeightedArray u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (single_weighted_hasSum u).tsum_eq]
    change ‖singleWeightedArray u‖^2 = ∑' k, ‖singleWeightedArray u k‖^2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (singleWeightedArray u)

def singleInverseBessel : lp (fun _ : Fin 3 → ℤ => ℂ) ⊤ :=
  ⟨fun k => (((singleBesselWeight k)⁻¹ : ℝ) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    have h := singleBesselWeight_ge_one k
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
      using inv_le_one_of_one_le₀ h⟩⟩

open Filter Topology in
set_option maxHeartbeats 1200000 in
theorem isCompactOperator_singleH1_to_L2 : IsCompactOperator (PeriodicH1.toL2 (H := ℂ)) := by
  let D := lp.diagonalCLM (p := 2) singleInverseBessel
  have hD : IsCompactOperator D := by
    apply lp.isCompactOperator_diagonalCLM
    have h := summable_inverse_freqSq_sq.tendsto_cofinite_zero
    have ht := h.sqrt.sqrt
    simp only [Real.sqrt_zero] at ht
    refine ht.congr fun k => ?_
    change Real.sqrt (Real.sqrt (((1 + freqSq k)⁻¹)^2)) = ‖(((singleBesselWeight k)⁻¹ : ℝ) : ℂ)‖
    have hbase : 0 ≤ 1 + freqSq k := by linarith [freqSq_nonneg k]
    rw [Real.sqrt_sq (inv_nonneg.mpr hbase), Real.sqrt_inv, Complex.norm_real, Real.norm_eq_abs,
      singleBesselWeight, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hc := (hD.comp_clm singleWeightedLI.toContinuousLinearMap).clm_comp
    singlePhysicalParseval.symm.toContinuousLinearEquiv.toContinuousLinearMap
  convert! hc using 1
  funext u
  apply singlePhysicalParseval.injective
  change singlePhysicalParseval u.toL2 = singlePhysicalParseval (singlePhysicalParseval.symm (D (singleWeightedArray u)))
  rw [singlePhysicalParseval.apply_symm_apply]
  apply Subtype.ext
  funext k
  rw [lp.diagonalCLM_apply]
  change _ = (((singleBesselWeight k)⁻¹ : ℝ) : ℂ) * ((singleBesselWeight k : ℂ) * _)
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith [singleBesselWeight_ge_one k]), Complex.ofReal_one, one_mul]

def singleParticleL6 : PeriodicH1 ℂ →L[ℂ] Lp ℂ 6 lebesgueTorus3 :=
  liftSix PeriodicH1.toL2 (ENNReal.mul_lt_top (by norm_num) periodicSobolevL6Constant_lt_top)
    (fun u => (sobolev_periodic_H1_L6 u).2)

theorem singleParticleL6_ae (u : PeriodicH1 ℂ) : ⇑(singleParticleL6 u) =ᵐ[lebesgueTorus3] ⇑u.toL2 :=
  liftSixValue_ae PeriodicH1.toL2 (ENNReal.mul_lt_top (by norm_num) periodicSobolevL6Constant_lt_top)
    (fun v => (sobolev_periodic_H1_L6 v).2) u

def singleParticleLp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 6) : PeriodicH1 ℂ →L[ℂ] Lp ℂ r lebesgueTorus3 :=
  (Lp.ofExponentLEL ℂ ℂ hr).comp singleParticleL6

theorem isCompactOperator_H1Torus3_to_Lp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r < 6) :
    IsCompactOperator (singleParticleLp hr.le) :=
  compact_lower_six PeriodicH1.toL2 isCompactOperator_singleH1_to_L2 singleParticleL6 singleParticleL6_ae hr

def complexifySingleJet : PeriodicH1Real →L[ℝ]
    WithLp 2 (Lp ℂ 2 lebesgueTorus3 × PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 lebesgueTorus3)) := by
  let C := Complex.ofRealCLM.compLpL 2 lebesgueTorus3
  let g := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => Lp ℂ 2 lebesgueTorus3)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => C.comp (PeriodicH1Real.d1 i))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((C.comp PeriodicH1Real.toL2).prod g)

def complexifySingleH1 : PeriodicH1Real →L[ℝ] PeriodicH1 ℂ := by
  let S := firstDerivativeGraph (normalizedFourierCoeff ℂ) (fun k (i : Fin 3) =>
    (Complex.I * (k i : ℂ)) • normalizedFourierCoeff ℂ k)
  refine complexifySingleJet.codRestrict (S.toSubmodule.restrictScalars ℝ) fun u => ?_
  have h := u.property
  change complexifySingleJet u ∈ S
  simp only [S, firstDerivativeGraph, ClosedSubmodule.mem_iInf] at h ⊢
  exact h

def singleRealLp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 6) :
    PeriodicH1Real →L[ℝ] Lp ℝ r lebesgueTorus3 :=
  (Complex.reCLM.compLpL r lebesgueTorus3).comp (((singleParticleLp hr).restrictScalars ℝ).comp complexifySingleH1)

theorem singleRealLp_ae {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 6) (u : PeriodicH1Real) :
    ⇑(singleRealLp hr u) =ᵐ[lebesgueTorus3] ⇑u.toL2 := by
  let z := complexifySingleH1 u
  have h0 : ⇑z.toL2 =ᵐ[lebesgueTorus3] (fun x => (u.toL2 x : ℂ)) :=
    Complex.ofRealCLM.coeFn_compLpL u.toL2
  have h1 : ⇑(singleParticleLp hr z) =ᵐ[lebesgueTorus3] ⇑z.toL2 := by
    simp only [singleParticleLp, ContinuousLinearMap.comp_apply, Lp.coeFn_ofExponentLEL]
    exact singleParticleL6_ae z
  filter_upwards [Complex.reCLM.coeFn_compLpL (singleParticleLp hr z), h0, h1] with x h₂ hx hy
  exact h₂.trans ((congrArg Complex.re (hy.trans hx)).trans (Complex.ofReal_re _))

theorem isCompactOperator_H1Torus3Real_to_Lp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r < 6) :
    IsCompactOperator (singleRealLp hr.le) :=
  (((isCompactOperator_H1Torus3_to_Lp hr).comp_clm complexifySingleH1).clm_comp (Complex.reCLM.compLpL r lebesgueTorus3))

private theorem ehrling_square_bound {a b d ε C η : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hεη : 8*ε^2 ≤ η)
    (h : a ≤ 2*ε*d + 2*C*b) : a^2 ≤ η*d^2 + (8*C^2+1)*b^2 := by
  have h2 := (sq_le_sq₀ ha (show 0 ≤ 2*ε*d + 2*C*b by positivity)).mpr h
  nlinarith [sq_nonneg (2*ε*d - 2*C*b), mul_le_mul_of_nonneg_right hεη (sq_nonneg d), sq_nonneg b]

private theorem ehrling_absorb {a b d x K ε C : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hK : ε*K ≤ 1/2) (h : x ≤ K*a+d) (hy : a ≤ ε*x + C*b) : a ≤ 2*ε*d + 2*C*b := by
  nlinarith [mul_le_mul_of_nonneg_left h hε, mul_le_mul_of_nonneg_right hK ha]

set_option maxHeartbeats 900000 in
theorem realSobolev_ehrling {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr2 : 2 ≤ r) (hr6 : r < 6)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicH1Real,
    lpNorm u.toL2 r lebesgueTorus3 ^ 2 ≤ η * (∑ i, ‖u.d1 i‖ ^ 2) +
      C * lpNorm u.toL2 1 lebesgueTorus3 ^ 2 := by
  let J := Lp.ofExponentLEL (ν := lebesgueTorus3) ℝ ℝ (show (1 : ℝ≥0∞) ≤ r from Fact.out)
  let K := Lp.ofExponentLEL (ν := lebesgueTorus3) ℝ ℝ hr2
  let U := singleRealLp hr6.le
  let δ := min ((2 * (‖K‖ + 1))⁻¹) (Real.sqrt η / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδK : δ * ‖K‖ ≤ 1/2 := by
    have h : δ ≤ (2*(‖K‖+1))⁻¹ := min_le_left _ _
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hδε : 8 * δ^2 ≤ η := by
    have h : δ ≤ Real.sqrt η/4 := min_le_right _ _
    nlinarith [sq_le_sq₀ hδ.le (show 0 ≤ Real.sqrt η/4 by positivity) |>.mpr h, Real.sq_sqrt hη.le]
  have hc : IsCompactOperator U.toLinearMap := isCompactOperator_H1Torus3Real_to_Lp hr6
  obtain ⟨C,hC,he⟩ := hc.exists_norm_le_mul_norm_add_mul_norm
    (j := J) (Lp.ofExponentLEL_injective (𝕜 := ℝ) (F := ℝ) _) hδ
  refine ⟨8*C^2+1, by positivity, fun u => ?_⟩
  have hU := singleRealLp_ae hr6.le u
  have hK : K (U u) = u.toL2 := by
    apply Lp.ext
    simpa only [K, Lp.coeFn_ofExponentLEL] using hU
  have hJ : ‖J (U u)‖ = lpNorm u.toL2 1 lebesgueTorus3 := by
    rw [Lp.norm_def, show ⇑(J (U u)) = ⇑(U u) from Lp.coeFn_ofExponentLEL _ _, eLpNorm_congr_ae hU]
    rfl
  have hUr : ‖U u‖ = lpNorm u.toL2 r lebesgueTorus3 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hU]; rfl
  let d := ‖u.val.snd‖
  have hd : d^2 = ∑ i, ‖u.d1 i‖^2 := PiLp.norm_sq_eq_of_L2 _ u.val.snd
  have hn : ‖u‖^2 = ‖u.toL2‖^2 + d^2 := WithLp.prod_norm_sq_eq_of_L2 u.val
  have hkd := K.le_opNorm (U u)
  rw [hK] at hkd
  have hh : ‖u‖ ≤ ‖u.toL2‖ + d := by
    have hd0 : 0 ≤ d := norm_nonneg _
    nlinarith [mul_nonneg (norm_nonneg u.toL2) hd0, norm_nonneg u, norm_nonneg u.toL2]
  have hreach : ‖u‖ ≤ ‖K‖ * ‖U u‖ + d := hh.trans (add_le_add hkd le_rfl)
  have hsub := he u
  change ‖U u‖ ≤ δ * ‖u‖ + C * ‖J (U u)‖ at hsub
  have hB := ehrling_absorb (norm_nonneg (U u)) hδ.le hδK hreach hsub
  rw [← hUr, ← hJ, ← hd]
  exact ehrling_square_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hδ.le hC hδε hB

/-- Real periodic interpolation with prescribed coefficient on the gradient energy. -/
theorem gagliardo_nirenberg_L2p'_H1_L1 {p η : ℝ} (hp2 : 2 < p) (hp3 : p < 3)
    (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicH1Real,
    lpNorm u.toL2 (ENNReal.ofReal (2*p/(p-1))) lebesgueTorus3 ^ 2 ≤
      η * (∑ i, ‖u.d1 i‖ ^ 2) + C * lpNorm u.toL2 1 lebesgueTorus3 ^ 2 := by
  let r := 2*p/(p-1)
  have hr2 : (2:ℝ) ≤ r := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hr6 : r < 6 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by linarith)⟩
  apply realSobolev_ehrling (r := ENNReal.ofReal r) _ _ hη
  · simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr2
  · simpa only [ENNReal.ofReal_ofNat] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 6)).mpr hr6

def interiorSymbol {N : ℕ} (j : Fin N) (θ : ℝ) (k : TorusMode N) : ℝ :=
  (1 + freqSq (k j)) ^ (θ/2) / (1 + torusFreqSq k)

theorem interiorSymbol_estimate {N : ℕ} (j : Fin N) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (k : TorusMode N) :
    0 ≤ interiorSymbol j θ k ∧ interiorSymbol j θ k ≤ 1 ∧
      ∀ a : Fin N × Fin 3, |(k a.1 a.2 : ℝ)| * interiorSymbol j θ k ≤ 1 := by
  let B := 1 + torusFreqSq k
  have hB : 1 ≤ B := le_add_of_nonneg_right (torusFreqSq_nonneg _)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hf (i : Fin N) : freqSq (k i) ≤ torusFreqSq k :=
    Finset.single_le_sum (fun m _ => freqSq_nonneg (k m)) (Finset.mem_univ i)
  have hw : (1+freqSq (k j))^(θ/2) ≤ Real.sqrt B := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow (by linarith [freqSq_nonneg (k j)]) (by dsimp [B]; linarith [hf j]) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith))
  have hs : 1 ≤ Real.sqrt B := (Real.le_sqrt zero_le_one hBpos.le).mpr (by linarith)
  have hs' := Real.sq_sqrt hBpos.le
  change 0 ≤ _ / B ∧ _ / B ≤ 1 ∧ _
  refine ⟨div_nonneg (Real.rpow_nonneg (by linarith [freqSq_nonneg (k j)]) _) hBpos.le,
    (div_le_one hBpos).mpr (hw.trans (by nlinarith)), fun a => ?_⟩
  have hk : |(k a.1 a.2 : ℝ)| ≤ Real.sqrt B := by
    apply (Real.le_sqrt (abs_nonneg _) hBpos.le).mpr
    rw [sq_abs]
    refine (Finset.single_le_sum (fun b _ => sq_nonneg ((k a.1 b : ℤ) : ℝ)) (Finset.mem_univ a.2)).trans ?_
    exact (hf a.1).trans (by dsimp [B]; linarith)
  change |(k a.1 a.2 : ℝ)| * (_ / B) ≤ 1
  rw [← mul_div_assoc, div_le_one hBpos]
  exact (mul_le_mul hk hw (Real.rpow_nonneg (by linarith [freqSq_nonneg (k j)]) _) (Real.sqrt_nonneg _)).trans
    (by nlinarith)

def boundedModeMultiplier {N q : ℕ} (d : TorusMode N → ℂ) (hd : ∀ k, ‖d k‖ ≤ 1) :
    SpinModes N q →L[ℂ] SpinModes N q :=
  lp.mapCLM 2 (fun k => d k • ContinuousLinearMap.id ℂ (SpinSpace N q)) zero_le_one
    (fun k => (norm_smul (d k) _).le.trans <| (mul_le_mul_of_nonneg_right (hd k) (norm_nonneg _)).trans
      (by simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := SpinSpace N q))))

def modeMultiplierWave {N q : ℕ} (d : TorusMode N → ℂ) (hd : ∀ k, ‖d k‖ ≤ 1) :
    H2Torus3N N q →L[ℂ] L2Torus3N N q :=
  (((lebesgueToHaarL2Equiv N q).trans (parsevalEquivTorus3N N q)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((boundedModeMultiplier d hd).comp H2Torus3N.weightedCoeffs.toContinuousLinearMap)

theorem modeMultiplierWave_coeff {N q : ℕ} (d : TorusMode N → ℂ) (hd : ∀ k, ‖d k‖ ≤ 1)
    (u : H2Torus3N N q) (k : TorusMode N) :
    physicalFourierCoeff k (modeMultiplierWave d hd u) = d k • H2Torus3N.weightedArray u k := by
  let e := (lebesgueToHaarL2Equiv N q).trans (parsevalEquivTorus3N N q)
  change (e (e.symm (boundedModeMultiplier d hd (H2Torus3N.weightedArray u)))) k = _
  rw [e.apply_symm_apply]
  rfl

def interiorBesselH1 {N q : ℕ} (j : Fin N) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    H2Torus3N N q →L[ℂ] H1Torus3N N q := by
  let d := fun k => ((interiorSymbol j θ k : ℝ) : ℂ)
  let e := fun (a : Fin N × Fin 3) (k : TorusMode N) => (Complex.I * (k a.1 a.2 : ℂ)) * d k
  have hd (k) : ‖d k‖ ≤ 1 := by
    simpa only [d, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (interiorSymbol_estimate j hθ₀ hθ₁ k).1]
      using (interiorSymbol_estimate j hθ₀ hθ₁ k).2.1
  have he (a k) : ‖e a k‖ ≤ 1 := by
    simpa only [e, d, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (interiorSymbol_estimate j hθ₀ hθ₁ k).1]
      using (interiorSymbol_estimate j hθ₀ hθ₁ k).2.2 a
  let v := modeMultiplierWave (q := q) d hd
  let g := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N × Fin 3 => L2Torus3N N q)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => modeMultiplierWave (q := q) (e a) (he a))
  let T := (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp (v.prod g)
  refine T.codRestrict _ fun u => ?_
  change (T u) ∈ firstDerivativeGraph (physicalFourierCoeff (N := N) (q := q))
    (fun k (a : Fin N × Fin 3) => (Complex.I * (k a.1 a.2 : ℂ)) • physicalFourierCoeff k)
  simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf]
  intro k a
  apply sub_eq_zero.mpr
  change physicalFourierCoeff k (modeMultiplierWave (e a) (he a) u) =
    (Complex.I * (k a.1 a.2 : ℂ)) • physicalFourierCoeff k (modeMultiplierWave d hd u)
  rw [modeMultiplierWave_coeff, modeMultiplierWave_coeff, ← mul_smul]

section RowSplitting

variable {A B I V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : A × B ≃ I)

def spectralRow (f : lp (fun _ : I => V) 2) (a : A) : lp (fun _ : B => V) 2 :=
  ⟨fun b => f (e (a,b)), (memℓp_gen_iff (by norm_num)).mpr
    (((memℓp_gen_iff (by norm_num)).mp (lp.memℓp f)).comp_injective (e.injective.comp (Prod.mk_right_injective a)))⟩

omit [NormedSpace ℂ V] in
theorem spectralRows_hasSum (f : lp (fun _ : I => V) 2) :
    HasSum (fun a => ‖spectralRow e f a‖ ^ 2) (‖f‖ ^ 2) := by
  let F := fun p : A × B => ‖f (e p)‖^2
  have h : HasSum (fun i => ‖f i‖^2) (‖f‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) f
  have hF : HasSum F (‖f‖^2) := e.hasSum_iff.mpr h
  have row a : ‖spectralRow e f a‖^2 = ∑' b, F (a,b) := by
    change ‖spectralRow e f a‖^2 = ∑' b, ‖spectralRow e f a b‖^2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (spectralRow e f a)
  simp_rw [row]
  rw [← hF.tsum_eq, hF.summable.tsum_prod]
  exact ((summable_prod_of_nonneg (show 0 ≤ F from fun _ => sq_nonneg _)).mp hF.summable).2.hasSum

def spectralRows (f : lp (fun _ : I => V) 2) : lp (fun _ : A => lp (fun _ : B => V) 2) 2 :=
  ⟨spectralRow e f, (memℓp_gen_iff (by norm_num)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (spectralRows_hasSum e f).summable)⟩

def splitSpectralRows : lp (fun _ : I => V) 2 →ₗᵢ[ℂ] lp (fun _ : A => lp (fun _ : B => V) 2) 2 where
  toFun := spectralRows e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change ‖spectralRows e f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← (spectralRows_hasSum e f).tsum_eq]
    change ‖spectralRows e f‖^2 = ∑' a, ‖spectralRows e f a‖^2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (spectralRows e f)

end RowSplitting

def spectralToCountL2 {A V : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] :
    lp (fun _ : A => V) 2 →ₗᵢ[ℂ] Lp V 2 (Measure.count : Measure A) := by
  let h (f : lp (fun _ : A => V) 2) : MemLp (⇑f) 2 (Measure.count : Measure A) :=
    (memℓp_iff_eLpNorm_count_lt_top (by norm_num)).mp (lp.memℓp f)
  refine { toFun := fun f => (h f).toLp f, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro f g
    apply Lp.ext
    filter_upwards [(h (f+g)).coeFn_toLp, Lp.coeFn_add ((h f).toLp f) ((h g).toLp g),
      (h f).coeFn_toLp, (h g).coeFn_toLp] with x hs hx hf hg
    rw [hs, hx, Pi.add_apply, hf, hg]
    rfl
  · intro z f
    apply Lp.ext
    filter_upwards [(h (z • f)).coeFn_toLp, Lp.coeFn_smul z ((h f).toLp f), (h f).coeFn_toLp] with x hs hx hf
    rw [RingHom.id_apply, hs, hx, Pi.smul_apply, hf]
    rfl
  · intro f
    change ‖(h f).toLp f‖ = ‖f‖
    rw [Lp.norm_toLp, lp.eLpNorm_count, toReal_eNorm]

def interiorHsMap (n q : ℕ) (j : Fin (n+1)) (θ : ℝ) :
    SliceL2 (n+1) q →L[ℂ] PeriodicHs θ (SpectatorL2 n (n+2) q) := by
  let E := (spectatorParseval n (n+2) q).symm
  let split := Fin.insertNthEquiv (fun _ : Fin (n+1) => Fin 3 → ℤ) j
  let U := (splitSpectralRows (V := SpinSpace (n+2) q) split).toContinuousLinearMap.comp
    (sliceFourierEquiv (n+1) q).toContinuousLinearEquiv.toContinuousLinearMap
  let V := lp.mapCLM 2 (fun _ : Fin 3 → ℤ => E.toContinuousLinearEquiv.toContinuousLinearMap)
    zero_le_one (fun _ => E.toLinearIsometry.norm_toContinuousLinearMap_le)
  let w := fun k => (1 + freqSq k) ^ θ
  have hw : ∀ᵐ k ∂(Measure.count : Measure (Fin 3 → ℤ)), 0 < w k :=
    .of_forall fun k => Real.rpow_pos_of_pos (by linarith [freqSq_nonneg k]) θ
  have hm : AEMeasurable w (Measure.count : Measure (Fin 3 → ℤ)) := (measurable_of_countable w).aemeasurable
  let W := TauCeti.weightL2Isometry (E := SpectatorL2 n (n+2) q) ℂ Measure.count w hw hm
  exact W.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (spectralToCountL2.toContinuousLinearMap.comp (V.comp U))

abbrev InnerHs (n q : ℕ) (θ : ℝ) : Type := PeriodicHs θ (SpectatorL2 n (n+2) q)
instance (n q : ℕ) (θ : ℝ) : NormedAddCommGroup (InnerHs n q θ) := Lp.instNormedAddCommGroup
instance (n q : ℕ) (θ : ℝ) : NormedSpace ℂ (InnerHs n q θ) := Lp.instNormedSpace
abbrev MixedHsLp (n q : ℕ) (θ : ℝ) (r : ℝ≥0∞) : Type := Lp (InnerHs n q θ) r lebesgueTorus3
instance (n q : ℕ) (θ : ℝ) (r : ℝ≥0∞) [Fact (1≤r)] : NormedAddCommGroup (MixedHsLp n q θ r) := Lp.instNormedAddCommGroup
instance (n q : ℕ) (θ : ℝ) (r : ℝ≥0∞) [Fact (1≤r)] : NormedSpace ℂ (MixedHsLp n q θ r) := Lp.instNormedSpace

def liftInteriorHs (n q : ℕ) (j : Fin (n+1)) (θ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ↥(Lp (SliceL2 (n+1) q) p lebesgueTorus3) →L[ℂ] MixedHsLp n q θ p :=
  (interiorHsMap n q j θ).compLpL p lebesgueTorus3

def interiorMixedOperator (n q : ℕ) (j : Fin (n+1)) {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : H1Torus3N (n+2) q →L[ℂ] Lp (SliceL2 (n+1) q) p lebesgueTorus3) :
    H2Torus3N (n+2) q →L[ℂ] MixedHsLp n q θ p :=
  (liftInteriorHs n q j θ p).comp (T.comp (interiorBesselH1 j.succ h₀ h₁))

theorem interiorMixedOperator_compact (n q : ℕ) (j : Fin (n+1)) {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : H1Torus3N (n+2) q →L[ℂ] Lp (SliceL2 (n+1) q) p lebesgueTorus3)
    (hT : IsCompactOperator T) : IsCompactOperator (interiorMixedOperator n q j h₀ h₁ T) :=
  (hT.comp_clm (interiorBesselH1 (q := q) j.succ h₀ h₁)).clm_comp (liftInteriorHs n q j θ p)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1800000 in
/-- Apply the Bessel multiplier in spectator slot `j`, then reconstruct that slot in
its weighted Sobolev space with the other spectator variables in physical L². -/
def embedding_H2_LqHthetaL2 (n q : ℕ) (j : Fin (n+1)) {r θ : ℝ}
    (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by linarith)⟩
    H2Torus3N (n+2) q →L[ℂ]
      MixedHsLp n q θ (ENNReal.ofReal r) := by
  letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by linarith)⟩
  exact interiorMixedOperator n q j hθ₀ hθ₁ (embedding_H1_LqL2 (n+1) q hr2 hr6)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1800000 in
theorem isCompactOperator_H2_to_LqHthetaL2 (n q : ℕ) (j : Fin (n+1)) {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p < 3) :
    let r := 6*p/(6-p)
    let θ := 3/(2*p)
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)⟩
    IsCompactOperator (M₁ := H2Torus3N (n+2) q) (M₂ := MixedHsLp n q θ (ENNReal.ofReal r)) (embedding_H2_LqHthetaL2 n q j (r := r) (θ := θ)
      (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)
      (by dsimp [r]; apply (div_le_iff₀ (by linarith)).mpr; linarith)
      (by dsimp [θ]; positivity)
      (by dsimp [θ]; apply (div_le_one (by linarith)).mpr; linarith)) := by
  let r := 6*p/(6-p)
  let θ := 3/(2*p)
  let : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal_exp (by dsimp [r]; apply (le_div_iff₀ (by linarith)).mpr; linarith)⟩
  have hθ₀ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  apply interiorMixedOperator_compact
  exact isCompactOperator_H1_to_LqL2 (n+1) q hp2 hp3

def countL2ToSpectral {A H : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] :
    Lp H 2 (Measure.count : Measure A) →ₗᵢ[ℂ] lp (fun _ : A => H) 2 where
  toFun f := ⟨⇑f, (memℓp_iff_eLpNorm_count_lt_top (p := 2) (by norm_num)).mpr (Lp.eLpNorm_lt_top f)⟩
  map_add' f g := Subtype.ext (funext (Measure.ae_count_iff.mp (Lp.coeFn_add f g)))
  map_smul' z f := Subtype.ext (funext (Measure.ae_count_iff.mp (Lp.coeFn_smul z f)))
  norm_map' f := by
    let c : lp (fun _ : A => H) 2 := ⟨⇑f, (memℓp_iff_eLpNorm_count_lt_top (p := 2) (by norm_num)).mpr (Lp.eLpNorm_lt_top f)⟩
    change ‖c‖ = ‖f‖
    rw [← toReal_eNorm c, ← lp.eLpNorm_count, Lp.norm_def]

def fractionalWeightIsometry (s : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    PeriodicHs s H ≃ₗᵢ[ℂ] Lp H 2 (Measure.count : Measure (Fin 3 → ℤ)) :=
  TauCeti.weightL2Isometry ℂ Measure.count (fun k => (1 + freqSq k)^s)
    (.of_forall fun k => Real.rpow_pos_of_pos (by linarith [freqSq_nonneg k]) s)
    (measurable_of_countable _).aemeasurable

def periodicHsWeightedFourier (s : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    PeriodicHs s H →ₗᵢ[ℂ] FourierL2 H :=
  countL2ToSpectral.comp (fractionalWeightIsometry s H).toLinearIsometry

theorem periodicHsWeightedFourier_apply {s : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : PeriodicHs s H) (k : Fin 3 → ℤ) :
    periodicHsWeightedFourier s H u k = ((Real.sqrt ((1+freqSq k)^s) : ℝ) : ℂ) • u k := by
  change fractionalWeightIsometry s H u k = _
  rw [Complex.coe_smul]
  unfold fractionalWeightIsometry
  exact Measure.ae_count_iff.mp (TauCeti.coeFn_weightL2Isometry ℂ Measure.count
    (fun k => (1+freqSq k)^s) _ _ u) k
def singleSymbolWave {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (d : (Fin 3 → ℤ) → ℂ) (hd : ∀ k, ‖d k‖ ≤ 1) :
    PeriodicHs 1 H →L[ℂ] Lp H 2 lebesgueTorus3 := by
  let D := lp.mapCLM 2 (fun k => d k • ContinuousLinearMap.id ℂ H) zero_le_one
    (fun k => (norm_smul (d k) _).le.trans <| (mul_le_mul_of_nonneg_right (hd k) (norm_nonneg _)).trans
      (by simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))))
  exact (((lebesgueToHaarSingle H).trans (parsevalEquivTorus3 H)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (D.comp (periodicHsWeightedFourier 1 H).toContinuousLinearMap)

theorem singleSymbolWave_coeff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (d : (Fin 3 → ℤ) → ℂ) (hd : ∀ k, ‖d k‖ ≤ 1) (u : PeriodicHs 1 H) (k : Fin 3 → ℤ) :
    normalizedFourierCoeff H k (singleSymbolWave d hd u) = d k • periodicHsWeightedFourier 1 H u k := by
  let E := (lebesgueToHaarSingle H).trans (parsevalEquivTorus3 H)
  change (E (E.symm _)) k = _
  rw [E.apply_symm_apply]
  rfl

def periodicHsOneToH1 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    PeriodicHs 1 H →L[ℂ] PeriodicH1 H := by
  let d := fun k => (((singleBesselWeight k)⁻¹ : ℝ) : ℂ)
  let e := fun (i : Fin 3) (k : Fin 3 → ℤ) => (Complex.I * (k i : ℂ)) * d k
  have hd (k) : ‖d k‖ ≤ 1 := by
    have h := singleBesselWeight_ge_one k
    simpa only [d, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
      using inv_le_one_of_one_le₀ h
  have he (i k) : ‖e i k‖ ≤ 1 := by
    have hpos := zero_lt_one.trans_le (singleBesselWeight_ge_one k)
    simp only [e, d, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_mul_inv, div_le_one hpos]
    apply (Real.le_sqrt (abs_nonneg _) (by linarith [freqSq_nonneg k])).mpr
    rw [sq_abs]
    exact (Finset.single_le_sum (fun b _ => sq_nonneg ((k b : ℤ) : ℝ)) (Finset.mem_univ i)).trans
      (by unfold freqSq; linarith)
  let v := singleSymbolWave (H := H) d hd
  let g := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Lp H 2 lebesgueTorus3)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => singleSymbolWave (H := H) (e i) (he i))
  let T := (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp (v.prod g)
  refine T.codRestrict _ fun u => ?_
  change T u ∈ firstDerivativeGraph (normalizedFourierCoeff H) (fun k (i : Fin 3) => (Complex.I * (k i : ℂ)) • normalizedFourierCoeff H k)
  simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf]
  intro k i
  apply sub_eq_zero.mpr
  change normalizedFourierCoeff H k (singleSymbolWave (e i) (he i) u) =
    (Complex.I * (k i : ℂ)) • normalizedFourierCoeff H k (singleSymbolWave d hd u)
  rw [singleSymbolWave_coeff, singleSymbolWave_coeff, ← mul_smul]

def periodicHsOneToL6 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    PeriodicHs 1 H →L[ℂ] Lp H 6 lebesgueTorus3 :=
  (liftSix (PeriodicH1.toL2 (H := H)) (ENNReal.mul_lt_top (by norm_num) periodicSobolevL6Constant_lt_top)
    (fun v => (sobolev_periodic_H1_L6 v).2)).comp (periodicHsOneToH1 H)

abbrev PairL6 (n q : ℕ) : Type := ↥(Lp (↥(Lp (SpectatorL2 n (n+2) q) 6 lebesgueTorus3)) 6 lebesgueTorus3)
instance (n q : ℕ) : NormedAddCommGroup (PairL6 n q) := Lp.instNormedAddCommGroup
instance (n q : ℕ) : NormedSpace ℂ (PairL6 n q) := Lp.instNormedSpace

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The two selected coordinates have exponent six. The remaining particles and all
spin labels form the inner physical L² space. -/
def embedding_H2_L6_pair (n q : ℕ) :
    H2Torus3N (n+2) q →L[ℂ] PairL6 n q := by
  let A : H2Torus3N (n+2) q →L[ℂ] Lp (SliceL2 (n+1) q) 6 lebesgueTorus3 := (firstParticleL6 (n+1) q).comp (interiorBesselH1 (Fin.succ (0 : Fin (n+1))) (θ := 1) zero_le_one le_rfl)
  let B : SliceL2 (n+1) q →L[ℂ] ↥(Lp (SpectatorL2 n (n+2) q) 6 lebesgueTorus3) := (periodicHsOneToL6 (SpectatorL2 n (n+2) q)).comp (interiorHsMap n q 0 1)
  exact (B.compLpL 6 lebesgueTorus3).comp A

def frequencyBox (j : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j)

theorem frequencyBox_mono : Monotone frequencyBox := by
  intro j m hj
  apply Fintype.piFinset_subset
  intro _
  have h : (2:ℤ)^j ≤ 2^m := pow_le_pow_right₀ (by norm_num) hj
  exact Finset.Icc_subset_Icc (neg_le_neg h) h

theorem frequencyBox_card (j : ℕ) :
    ((frequencyBox j).card : ℝ) ≤ 27 * ((2:ℝ)^j)^3 := by
  simp only [frequencyBox, Fintype.card_piFinset_const, Int.card_Icc, sub_neg_eq_add, Nat.cast_pow]
  have h : (0:ℤ) ≤ 2^j + 1 + 2^j := by positivity
  have he : (((2^j+1+2^j : ℤ).toNat : ℕ) : ℝ) = (2:ℝ)^j+1+2^j := by
    exact_mod_cast Int.toNat_of_nonneg h
  rw [he]
  have h1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  calc _ ≤ (3*(2:ℝ)^j)^3 := by gcongr; linarith
       _ = _ := by ring

theorem freqSq_ge_of_not_mem_box {j : ℕ} {k : Fin 3 → ℤ} (hk : k ∉ frequencyBox j) :
    ((2:ℝ)^j)^2 ≤ freqSq k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ∉ Finset.Icc (-(2^j : ℤ)) (2^j) := by simpa [frequencyBox] using hk
  have h : (2:ℤ)^j ≤ |k i| := by
    by_contra! hh
    exact hi (Finset.mem_Icc.mpr (abs_le.mp hh.le))
  have hr : (2:ℝ)^j ≤ |(k i : ℝ)| := by exact_mod_cast h
  exact ((sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hr).trans
    ((sq_abs _).le.trans (Finset.single_le_sum (fun b _ => sq_nonneg ((k b : ℤ) : ℝ)) (Finset.mem_univ i)))

def fractionalGrowth (s : ℝ) : ℝ := (2:ℝ)^(3-2*s)

theorem fractionalGrowth_gt_one {s : ℝ} (hs : s < 3/2) : 1 < fractionalGrowth s :=
  Real.one_lt_rpow (by norm_num) (by linarith)

theorem inverseWeight_box_step {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    ∑ k ∈ frequencyBox (j+1) \ frequencyBox j, (1+freqSq k)^(-s) ≤
      216 * fractionalGrowth s ^ j := by
  let S := frequencyBox (j+1) \ frequencyBox j
  have hcard : (S.card : ℝ) ≤ 27 * ((2:ℝ)^(j+1))^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans (frequencyBox_card (j+1))
  have hm (k) (hk : k ∈ S) : (1+freqSq k)^(-s) ≤ (((2:ℝ)^j)^2)^(-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      ((freqSq_ge_of_not_mem_box (Finset.mem_sdiff.mp hk).2).trans (by linarith)) (neg_nonpos.mpr hs)
  calc _ ≤ ∑ _k ∈ S, (((2:ℝ)^j)^2)^(-s) := Finset.sum_le_sum hm
       _ ≤ (27 * ((2:ℝ)^(j+1))^3) * (((2:ℝ)^j)^2)^(-s) := by
         rw [Finset.sum_const, nsmul_eq_mul]; gcongr
       _ = 216 * fractionalGrowth s ^ j := by
         rw [pow_succ (2:ℝ) j, mul_pow, ← Real.rpow_natCast_mul (by positivity) 2,
            ← Real.rpow_natCast_mul (by norm_num) j, fractionalGrowth,
            ← Real.rpow_mul_natCast (by norm_num) (3-2*s) j]
         have h3 : ((2:ℝ)^j)^3 = (2:ℝ)^((j:ℝ)*3) := by
           rw [Real.rpow_natCast_mul (by norm_num) j]; norm_num
         rw [h3]
         have hpow : (2:ℝ)^((j:ℝ)*3) * 2^((j:ℝ)*((2:ℕ)*(-s))) = (2:ℝ)^((3-2*s)*j) := by
           rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
         linear_combination 216*hpow

def fractionalBoxConstant (s : ℝ) : ℝ := 27 + 216 / (fractionalGrowth s - 1)

theorem inverseWeight_box_sum {s : ℝ} (hs : 0 ≤ s) (hs' : s < 3/2) (j : ℕ) :
    ∑ k ∈ frequencyBox j, (1+freqSq k)^(-s) ≤ fractionalBoxConstant s * fractionalGrowth s^j := by
  have hA := fractionalGrowth_gt_one hs'
  have hC : 216 ≤ fractionalBoxConstant s * (fractionalGrowth s - 1) := by
    rw [fractionalBoxConstant, add_mul, div_mul_cancel₀ _ (by linarith)]
    linarith
  induction j with
  | zero =>
    have hw (k : Fin 3 → ℤ) : (1+freqSq k)^(-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [freqSq_nonneg k]) (neg_nonpos.mpr hs)
    have h := Finset.sum_le_sum (s := frequencyBox 0) (fun k _ => hw k)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, pow_zero] at h ⊢
    exact h.trans ((by simpa using frequencyBox_card 0 : ((frequencyBox 0).card : ℝ) ≤ 27).trans
      (le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_nonneg.mpr hA.le))))
  | succ j ih =>
    have h := inverseWeight_box_step hs j
    have hj := Finset.sum_sdiff (f := fun k => (1+freqSq k)^(-s)) (frequencyBox_mono j.le_succ)
    have hm := mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans hA.le) j)
    rw [pow_succ]
    nlinarith

section FractionalPolynomials

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def polynomialEnergy (s : ℝ) (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) :=
  ∑ k ∈ S, (1+freqSq k)^s * ‖c k‖^2

theorem norm_low_polynomial {s : ℝ} (hs : 0 ≤ s) (hs' : s < 3/2)
    (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) (hE : polynomialEnergy s S c ≤ 1)
    (j : ℕ) (x : Torus3) :
    ‖periodicPoly (S ∩ frequencyBox j) c x‖ ≤ Real.sqrt (fractionalBoxConstant s) * (Real.sqrt (fractionalGrowth s))^j := by
  classical
  let T := S ∩ frequencyBox j
  let w := fun k => (1 + freqSq k)^(s/2)
  have hw (k) : 0 < w k := Real.rpow_pos_of_pos (by linarith [freqSq_nonneg k]) _
  have hw2 (k) : (w k)^2 = (1+freqSq k)^s := by
    dsimp only [w]
    rw [← Real.rpow_mul_natCast (by linarith [freqSq_nonneg k])]
    congr 1
    push_cast
    ring
  have hiw (k) : (w k)⁻¹ ^2 = (1+freqSq k)^(-s) := by
    rw [inv_pow, hw2, Real.rpow_neg (by linarith [freqSq_nonneg k])]
  have he : ∑ k ∈ T, (w k * ‖c k‖)^2 ≤ 1 := by
    simp only [mul_pow, hw2]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      (fun k _ _ => mul_nonneg (Real.rpow_nonneg (by linarith [freqSq_nonneg k]) _) (sq_nonneg _))).trans hE
  have hi : ∑ k ∈ T, (w k)⁻¹ ^2 ≤ fractionalBoxConstant s * fractionalGrowth s^j := by
    simp only [hiw]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun k _ _ => Real.rpow_nonneg (by linarith [freqSq_nonneg k]) _)).trans (inverseWeight_box_sum hs hs' j)
  have h := Real.sum_mul_le_sqrt_mul_sqrt T (fun k => (w k)⁻¹) (fun k => w k * ‖c k‖)
  simp only [← mul_assoc, inv_mul_cancel₀ (hw _).ne', one_mul] at h
  have hC : 0 ≤ fractionalBoxConstant s := by
    unfold fractionalBoxConstant
    have := fractionalGrowth_gt_one hs'
    positivity
  calc ‖periodicPoly T c x‖ ≤ ∑ k ∈ T, ‖c k‖ := by
         rw [periodicPoly_apply]
         simpa only [norm_smul, norm_char3, one_mul] using norm_sum_le T (fun k => char3 k x • c k)
       _ ≤ _ := h.trans <| by
         have hG := (zero_lt_one.trans (fractionalGrowth_gt_one hs')).le
         have hpow : (Real.sqrt (fractionalGrowth s))^j = Real.sqrt (fractionalGrowth s^j) := by
           rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hG, mul_comm (1/2:ℝ), Real.rpow_natCast_mul hG]
         rw [hpow, ← Real.sqrt_mul hC]
         calc _ ≤ Real.sqrt (fractionalBoxConstant s * fractionalGrowth s^j) * Real.sqrt 1 := by gcongr
              _ = _ := by simp

theorem frequencyBox_exhausts (S : Finset (Fin 3 → ℤ)) : ∃ J, S ⊆ frequencyBox J := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert k S hk ih =>
    obtain ⟨j,hj⟩ := ih
    let m := Finset.univ.sup (fun i => (k i).natAbs)
    obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt m (by norm_num : 1 < (2:ℕ))
    have hl' : k ∈ frequencyBox l := Fintype.mem_piFinset.mpr fun i => by
      have hi : (k i).natAbs ≤ 2^l := (Finset.le_sup (f := fun b => (k b).natAbs) (Finset.mem_univ i) : (k i).natAbs ≤ m).trans hl.le
      have ha : |k i| ≤ (2:ℤ)^l := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi
      exact Finset.mem_Icc.mpr (abs_le.mp ha)
    exact ⟨max l j, Finset.insert_subset (frequencyBox_mono (le_max_left _ _) hl')
      (hj.trans (frequencyBox_mono (le_max_right _ _)))⟩

end FractionalPolynomials

theorem dyadic_pointwise_bound {a M t q : ℝ} (ha : 1 < a) (hM : 0 < M)
    (ht : 0 ≤ t) (hq : 2 < q) (J : ℕ) (z : ℕ → ℝ) (_hz : ∀ j, 0 ≤ z j)
    (hlow : ∀ j, t ≤ M/2 * a^j + z j) (hend : ∀ j, J ≤ j → z j = 0) :
    t^q ≤ M^q + 4*(M*a)^(q-2) * ∑ j ∈ Finset.range J, (a^(q-2))^j * z j ^ 2 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hC : 0 ≤ 4*(M*a)^(q-2) := by positivity
  have hsum : 0 ≤ ∑ j ∈ Finset.range J, (a^(q-2))^j * z j^2 := Finset.sum_nonneg fun j _ => by positivity
  by_cases h : t < M
  · exact (Real.rpow_le_rpow ht h.le (by linarith)).trans (le_add_of_nonneg_right (mul_nonneg hC hsum))
  · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hM).mpr (le_of_not_gt h)) ha
    have hL : a^j*M ≤ t := (le_div_iff₀ hM).mp hj
    have hU : t < M*a^(j+1) := by simpa only [mul_comm M] using (div_lt_iff₀ hM).mp hj'
    have ht0 : 0 < t := hM.trans_le (le_of_not_gt h)
    have hd : t ≤ 2*z j := by nlinarith [hlow j]
    have hjJ : j < J := by
      by_contra! hjJ
      rw [hend j hjJ] at hd
      linarith
    have h1 : t^(q-2) ≤ (M*a)^(q-2) * (a^(q-2))^j := by
      have hprod : M*a^(j+1) = (M*a)*a^j := by rw [pow_succ]; ring
      rw [← Real.rpow_mul_natCast ha0.le, mul_comm (q-2) (j:ℝ), Real.rpow_natCast_mul ha0.le,
        ← Real.mul_rpow (mul_pos hM ha0).le (pow_nonneg ha0.le _), ← hprod]
      exact Real.rpow_le_rpow ht hU.le (by linarith)
    have h2 := (sq_le_sq₀ ht (by linarith [_hz j])).mpr hd
    have hzj : (a^(q-2))^j * z j^2 ≤ ∑ i ∈ Finset.range J, (a^(q-2))^i * z i^2 :=
      Finset.single_le_sum (f := fun i => (a^(q-2))^i * z i^2) (fun i _ => by positivity) (Finset.mem_range.mpr hjJ)
    have he : t^q = t^(q-2)*t^2 := by
      rw [← Real.rpow_two t, ← Real.rpow_add ht0]; ring_nf
    rw [he]
    refine le_trans (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) ?_
    nlinarith [mul_le_mul_of_nonneg_left hzj hC, Real.rpow_nonneg hM.le q]

theorem spectral_dyadic_tail_sum {s : ℝ} (hs : 0 < s) (J : ℕ) (k : Fin 3 → ℤ) :
    let B := (2:ℝ)^(2*s)
    ∑ j ∈ (Finset.range J).filter (fun j => k ∉ frequencyBox j), B^j ≤ B/(B-1) * (1+freqSq k)^s := by
  classical
  let B := (2:ℝ)^(2*s)
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (by linarith)
  have hB0 : 0 < B := zero_lt_one.trans hB
  let T := (Finset.range J).filter (fun j => k ∉ frequencyBox j)
  change ∑ j ∈ T, B^j ≤ _
  by_cases hT : T.Nonempty
  · let m := T.max' hT
    have hm : k ∉ frequencyBox m := (Finset.mem_filter.mp (T.max'_mem hT)).2
    have hsub : T ⊆ Finset.range (m+1) := fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (T.le_max' _ hj))
    have hpow : B^m ≤ (1+freqSq k)^s := by
      have h1 : B^m = (((2:ℝ)^m)^2)^s := by
        rw [← Real.rpow_natCast_mul (by positivity) 2, ← Real.rpow_natCast_mul (by norm_num) m]
        dsimp only [B]
        rw [← Real.rpow_mul_natCast (by norm_num)]
        push_cast
        congr 1
        ring
      rw [h1]
      exact Real.rpow_le_rpow (sq_nonneg _) ((freqSq_ge_of_not_mem_box hm).trans (by linarith)) hs.le
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hB0.le j)).trans ?_
    rw [geom_sum_eq hB.ne', pow_succ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sub_pos.mpr hB)]
    nlinarith [mul_le_mul_of_nonneg_left hpow hB0.le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]
    exact mul_nonneg (div_nonneg hB0.le (sub_nonneg.mpr hB.le)) (Real.rpow_nonneg (by linarith [freqSq_nonneg k]) _)

theorem spectral_dyadic_energy_sum {s : ℝ} (hs : 0 < s) (J : ℕ) (S : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℝ) :
    let B := (2:ℝ)^(2*s)
    ∑ j ∈ Finset.range J, B ^ j * ∑ k ∈ S \ frequencyBox j, c k^2 ≤
      B/(B-1) * ∑ k ∈ S, (1+freqSq k)^s * c k^2 := by
  classical
  let B := (2:ℝ)^(2*s)
  have h (j) : ∑ k ∈ S \ frequencyBox j, c k^2 = ∑ k ∈ S, if k ∉ frequencyBox j then c k^2 else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext
    simp
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  have hb := mul_le_mul_of_nonneg_right (spectral_dyadic_tail_sum hs J k) (sq_nonneg (c k))
  change (∑ j ∈ (Finset.range J).filter (fun j => k ∉ frequencyBox j), B^j) * (c k)^2 ≤ _ at hb
  rw [Finset.sum_mul, Finset.sum_filter] at hb
  simpa only [mul_ite, mul_zero, mul_assoc] using hb

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem periodicPoly_integral_sq (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) :
    ∫ x, ‖periodicPoly S c x‖^2 ∂haarTorus3 = ∑ k ∈ S, ‖c k‖^2 := by
  classical
  let v := ∑ k ∈ S, smulCharLp k (c k)
  have hv : ⇑v =ᵐ[haarTorus3] ⇑(periodicPoly S c) := by
    refine (Lp.coeFn_finsetSum S (fun k => smulCharLp k (c k))).trans ?_
    filter_upwards [ae_all_iff.mpr (fun k => coeFn_smulCharLp k (c k))] with x hx
    simp only [periodicPoly_apply, Finset.sum_apply, hx]
  have hin : ⟪v,v⟫_ℂ = ((∑ k ∈ S, ‖c k‖^2 : ℝ) : ℂ) := by
    dsimp only [v]
    rw [sum_inner, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [inner_sum]
    simp [inner_smulCharLp_smulCharLp, hk, inner_self_eq_norm_sq_to_K]
  have h := L2.inner_def (𝕜 := ℂ) v v
  rw [hin] at h
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  have : (∫ x, ‖v x‖^2 ∂haarTorus3) = ∑ k ∈ S, ‖c k‖^2 := Complex.ofReal_injective h.symm
  refine (integral_congr_ae ?_).trans this
  filter_upwards [hv] with x hx using by rw [hx]
end

def fractionalAmplitude (s : ℝ) : ℝ := 2*Real.sqrt (fractionalBoxConstant s)
def fractionalPolynomialBound (s q : ℝ) : ℝ :=
  fractionalAmplitude s ^ q + 4 * (fractionalAmplitude s * Real.sqrt (fractionalGrowth s))^(q-2) *
    ((2:ℝ)^(2*s)/((2:ℝ)^(2*s)-1))

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem fractional_poly_integral {s q : ℝ} (hs : 0 < s) (hs' : s < 3/2) (hq : 2 < q)
    (hexp : (3-2*s)*q = 6) (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H)
    (hE : polynomialEnergy s S c ≤ 1) :
    ∫ x, ‖periodicPoly S c x‖^q ∂haarTorus3 ≤ fractionalPolynomialBound s q := by
  classical
  obtain ⟨J,hJ⟩ := frequencyBox_exhausts S
  let M := fractionalAmplitude s
  let a := Real.sqrt (fractionalGrowth s)
  let B := (2:ℝ)^(2*s)
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (by linarith)
  have hA := fractionalGrowth_gt_one hs'
  have ha : 1 < a := (Real.lt_sqrt zero_le_one).mpr (by simpa using hA)
  have hM : 0 < M := by
    dsimp [M, fractionalAmplitude, fractionalBoxConstant]
    positivity
  have hpow : a^(q-2) = B := by
    rw [show a = ((2:ℝ)^(3-2*s))^(1/2:ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by norm_num)]
    congr 1
    nlinarith
  let F (j : ℕ) := periodicPoly (S \ frequencyBox j) c
  let D := 4*(M*a)^(q-2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi (j) : Integrable (fun x => B^j * ‖F j x‖^2) haarTorus3 :=
    (continuous_const.mul ((F j).continuous.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiq : Integrable (fun x => ‖periodicPoly S c x‖^q) haarTorus3 :=
    (((periodicPoly S c).continuous.norm.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hpoint (x : Torus3) : ‖periodicPoly S c x‖^q ≤ M^q + D * ∑ j ∈ Finset.range J, B^j * ‖F j x‖^2 := by
    rw [← hpow]
    apply dyadic_pointwise_bound ha hM (norm_nonneg _) hq J (fun j => ‖F j x‖) (fun j => norm_nonneg _)
    · intro j
      have hspl : periodicPoly S c x = periodicPoly (S ∩ frequencyBox j) c x + F j x := by
        simp only [F, periodicPoly_apply]
        exact (Finset.sum_inter_add_sum_sdiff _ _ _).symm
      rw [hspl]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      simpa only [M, fractionalAmplitude, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), a] using
        norm_low_polynomial hs.le hs' S c hE j x
    · intro j hj
      have hem := Finset.sdiff_eq_empty_iff_subset.mpr (hJ.trans (frequencyBox_mono hj))
      simp [F, hem, periodicPoly_apply]
  have h := integral_mono hiq ((integrable_const _).add ((integrable_finsetSum _ (fun j _ => hi j)).const_mul D)) hpoint
  change (∫ x, ‖periodicPoly S c x‖^q ∂haarTorus3) ≤ ∫ x, M^q+D*(∑ j ∈ Finset.range J, B^j * ‖F j x‖^2) ∂haarTorus3 at h
  simp only [integral_add (integrable_const _) ((integrable_finsetSum _ (fun j _ => hi j)).const_mul D),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_finsetSum _ (fun j _ => hi j)] at h
  simp only [F, periodicPoly_integral_sq] at h
  have he := spectral_dyadic_energy_sum hs J S (fun k => ‖c k‖)
  have hBpos : 0 ≤ B/(B-1) := div_nonneg (zero_le_one.trans hB.le) (sub_nonneg.mpr hB.le)
  have hb := he.trans (mul_le_mul_of_nonneg_left hE hBpos)
  rw [mul_one] at hb
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hD))

end

section FractionalEmbedding
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem fractionalFourierCoeff {s : ℝ} (hs : 0 ≤ s) (u : PeriodicHs s H) (k : Fin 3 → ℤ) :
    fourierCoeff3 (lebesgueToHaarSingle H (PeriodicHs.toL2 hs u)) k = u k := by
  rw [← parsevalEquivTorus3_apply]
  let P := parsevalEquivTorus3 H
  let U := lebesgueToHaarSingle H
  change (P (U (U.symm (P.symm (PeriodicHs.toFourierL2 hs u))))) k = _
  rw [U.apply_symm_apply, P.apply_symm_apply]
  rfl

omit [CompleteSpace H] in
theorem polynomialEnergy_le_norm_sq {s : ℝ} (u : PeriodicHs s H) (S : Finset (Fin 3 → ℤ)) :
    polynomialEnergy s S (⇑u) ≤ ‖u‖^2 := by
  let f := periodicHsWeightedFourier s H u
  have h : HasSum (fun k => ‖f k‖^2) (‖u‖^2) := by
    simpa only [f, ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometry.norm_map] using
      lp.hasSum_norm (p := 2) (by norm_num) f
  have he (k : Fin 3 → ℤ) : ‖f k‖^2 = (1+freqSq k)^s * ‖u k‖^2 := by
    dsimp only [f]
    rw [periodicHsWeightedFourier_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt (Real.rpow_nonneg (by linarith [freqSq_nonneg k]) s)]
  exact (Finset.sum_congr rfl (fun k _ => (he k).symm)).le.trans ((h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq)

def fractionalSobolevConstant (s q : ℝ) : ℝ≥0∞ :=
  ‖(Real.sqrt torusVol)⁻¹‖ₑ * (ENNReal.ofReal torusVol ^ ((1:ℝ)/q) *
    ENNReal.ofReal ((fractionalPolynomialBound s q)^(1/q)))

theorem fractionalSobolevConstant_lt_top (s : ℝ) {q : ℝ} (_hq : 0 < q) : fractionalSobolevConstant s q < ⊤ := by
  unfold fractionalSobolevConstant
  finiteness

open Filter Topology in
theorem fractionalSobolev_unit {s q : ℝ} (hs : 0 < s) (hs' : s < 3/2) (hq : 2 < q)
    (hexp : (3-2*s)*q=6) (u : PeriodicHs s H) (hu : ‖u‖ = 1) :
    eLpNorm (PeriodicHs.toL2 hs.le u) (ENNReal.ofReal q) lebesgueTorus3 ≤ fractionalSobolevConstant s q := by
  let v := PeriodicHs.toL2 hs.le u
  let z := lebesgueToHaarSingle H v
  let P := fun S => periodicPoly S (fourierCoeff3 z)
  let B := ENNReal.ofReal ((fractionalPolynomialBound s q)^(1/q))
  have qpos : 0 < q := by linarith
  have hS (S : Finset (Fin 3 → ℤ)) : eLpNorm (P S) (ENNReal.ofReal q) haarTorus3 ≤ B := by
    have hE : polynomialEnergy s S (fourierCoeff3 z) ≤ 1 := by
      rw [show fourierCoeff3 z = ⇑u from funext (fractionalFourierCoeff hs.le u)]
      simpa only [hu, one_pow] using polynomialEnergy_le_norm_sq u S
    have h := fractional_poly_integral hs hs' hq hexp S _ hE
    have hm := (P S).continuous.memLp_of_hasCompactSupport (μ := haarTorus3)
      (p := ENNReal.ofReal q) (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_lpNorm hm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr qpos).ne'
      ENNReal.ofReal_ne_top (P S).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal qpos.le]
    apply ENNReal.ofReal_le_ofReal
    rw [one_div]
    exact Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) h (inv_nonneg.mpr qpos.le)
  have ht := tendstoInMeasure_of_tendsto_Lp (tendsto_trigProj z)
  obtain ⟨ns, _, hns⟩ := ht.exists_seq_tendsto_ae'
  have he (n : ℕ) : ⇑(trigProj (ns n) z) =ᵐ[haarTorus3] P (ns n) := by
    rw [← periodicPoly_toLp_haar]
    exact ContinuousMap.coeFn_toLp ..
  have hlim : ∀ᵐ x ∂haarTorus3, Tendsto (fun n => P (ns n) x) atTop (𝓝 (z x)) := by
    filter_upwards [hns, ae_all_iff.mpr he] with x hx hh
    exact hx.congr hh
  have hhaar := Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (.of_forall fun n => hS (ns n))
    (fun n => (P (ns n)).continuous.aestronglyMeasurable) (Lp.aestronglyMeasurable z) hlim
  have hz : ⇑v =ᵐ[lebesgueTorus3] (Real.sqrt torusVol)⁻¹ • ⇑z := by
    apply Measure.ae_smul_measure (μ := haarTorus3)
    filter_upwards [lebesgueToHaarSingle_ae v] with x hx
    change v x = (Real.sqrt torusVol)⁻¹ • (lebesgueToHaarSingle H v) x
    rw [hx, inv_smul_smul₀ (Real.sqrt_pos.mpr torusVol_pos).ne']
  change eLpNorm v _ _ ≤ _
  rw [eLpNorm_congr_ae hz, eLpNorm_const_smul, lebesgueTorus3, eLpNorm_smul_measure_of_ne_zero
    (ENNReal.ofReal_pos.mpr torusVol_pos).ne', ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal qpos.le, smul_eq_mul]
  exact mul_le_mul_right (mul_le_mul_right hhaar _) _

/-- Critical fractional Sobolev embedding on the physical torus for a Hilbert-valued wave.
The relation `(3 - 2*s)*q = 6` is the three-dimensional critical exponent. -/
theorem sobolev_periodic_Hs_Lq {s q : ℝ} (hs : 0 < s) (hs' : s < 3/2) (hq : 2 < q)
    (hexp : (3-2*s)*q=6) (u : PeriodicHs s H) :
    MemLp (⇑(PeriodicHs.toL2 hs.le u)) (ENNReal.ofReal q) lebesgueTorus3 ∧
      eLpNorm (PeriodicHs.toL2 hs.le u) (ENNReal.ofReal q) lebesgueTorus3 ≤ fractionalSobolevConstant s q * ‖u‖ₑ := by
  suffices hb : eLpNorm (PeriodicHs.toL2 hs.le u) (ENNReal.ofReal q) lebesgueTorus3 ≤ fractionalSobolevConstant s q * ‖u‖ₑ from
    ⟨hb.trans_lt (ENNReal.mul_lt_top (fractionalSobolevConstant_lt_top s (by linarith)) (by finiteness)), hb⟩
  by_cases hu : u = 0
  · subst u
    simp only [map_zero, eNorm_zero, mul_zero]
    exact (eLpNorm_congr_ae (Lp.coeFn_zero H 2 lebesgueTorus3)).le.trans (by simp)
  let c : ℂ := ↑‖u‖
  let f := c⁻¹ • u
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have hf : ‖f‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hu
  have hb := fractionalSobolev_unit hs hs' hq hexp f hf
  have huf : u = c • f := (smul_inv_smul₀ hc u).symm
  calc _ = ‖c‖ₑ * eLpNorm (PeriodicHs.toL2 hs.le f) (ENNReal.ofReal q) lebesgueTorus3 := by
         conv_lhs => rw [huf, map_smul, eLpNorm_congr_ae (Lp.coeFn_smul c _), eLpNorm_const_smul]
       _ ≤ _ := by
         rw [mul_comm (fractionalSobolevConstant s q)]
         have hc' : ‖c‖ₑ = ‖u‖ₑ := by
           rw [← ofReal_norm, ← ofReal_norm u, Complex.norm_real, Real.norm_eq_abs, abs_norm]
         rw [hc']
         exact mul_le_mul_right hb _

end FractionalEmbedding

def characterN {N : ℕ} (k : TorusMode N) (X : Torus3N N) : ℂ := ∏ j, char3 (k j) (X j)

theorem continuous_characterN {N : ℕ} (k : TorusMode N) : Continuous (characterN k) := by
  unfold characterN
  exact continuous_finsetProd _ fun j _ => (continuous_char3 _).comp (continuous_apply j)

theorem basisCharacterN_ae {N : ℕ} (k : TorusMode N) :
    ⇑(TauCeti.piHilbertBasis (fun _ : Fin N => char3HilbertBasis) k) =ᵐ[haarTorus3N N] characterN k := by
  refine (TauCeti.coeFn_piHilbertBasis (fun _ : Fin N => char3HilbertBasis) k).trans ?_
  have h (j : Fin N) : ∀ᵐ X ∂haarTorus3N N, char3HilbertBasis (k j) (X j) = char3 (k j) (X j) := by
    have he : char3HilbertBasis (k j) = char3Lp (k j) := by simp [char3HilbertBasis]
    rw [he]
    exact (measurePreserving_eval (fun _ : Fin N => haarTorus3) j).quasiMeasurePreserving.ae (coeFn_char3Lp _)
  filter_upwards [ae_all_iff.mpr h] with X hX
  exact Finset.prod_congr rfl fun j _ => hX j

theorem haarSpinFourier_single_ae {N M q : ℕ} (k : TorusMode N) (v : SpinSpace M q) :
    ⇑((haarSpinFourier N M q).symm (lp.single 2 k v)) =ᵐ[haarTorus3N N]
      fun X => characterN k X • v := by
  classical
  let σ := Fin M → Fin q
  let B : HilbertBasis (TorusMode N) ℂ (Lp ℂ 2 (haarTorus3N N)) := TauCeti.piHilbertBasis (fun _ : Fin N => char3HilbertBasis)
  let W := Lp.piLpEquiv 2 ℂ (fun _ : σ => ℂ) (haarTorus3N N)
  let z := (haarSpinFourier N M q).symm (lp.single 2 k v)
  have hw (a : σ) : W z a = (v a) • B k := by
    apply B.repr.injective
    have h := (haarSpinFourier N M q).apply_symm_apply (lp.single 2 k v)
    have hh (l : TorusMode N) := congrArg (fun f : lp (fun _ : TorusMode N => SpinSpace M q) 2 => f l a) h
    apply Subtype.ext
    funext l
    rw [map_smul, B.repr_self]
    change B.repr (W z a) l = v a * (lp.single 2 k (1 : ℂ) : lp (fun _ : TorusMode N => ℂ) 2) l
    specialize hh l
    change ((haarSpinFourier N M q z) l) a = ((lp.single 2 k v : lp (fun _ : TorusMode N => SpinSpace M q) 2) l) a at hh
    unfold haarSpinFourier at hh
    simp only [LinearIsometryEquiv.trans_apply, lp.piLpEquiv_symm_apply] at hh
    change B.repr (W z a) l = ((lp.single 2 k v : lp (fun _ : TorusMode N => SpinSpace M q) 2) l) a at hh
    rw [hh]
    by_cases hl : k = l
    · subst l; simp
    · simp [Pi.single_eq_of_ne (Ne.symm hl)]
  have hz (a : σ) : ∀ᵐ X ∂haarTorus3N N, z X a = characterN k X * v a := by
    have h := Lp.coeFn_piLpEquiv_apply (p := 2) (𝕜 := ℂ) (μ := haarTorus3N N) (E := fun _ : σ => ℂ) z a
    change ⇑(W z a) =ᵐ[haarTorus3N N] (fun X => z X a) at h
    rw [hw] at h
    filter_upwards [h, Lp.coeFn_smul (v a) (B k), basisCharacterN_ae k] with X hx hs hc
    refine hx.symm.trans (hs.trans ?_)
    change v a * B k X = _
    rw [show B k X = characterN k X from hc, mul_comm]
  filter_upwards [ae_all_iff.mpr hz] with X hX
  exact PiLp.ext fun a => hX a

theorem parsevalN_single_ae {N q : ℕ} (k : TorusMode N) (v : SpinSpace N q) :
    ⇑((parsevalEquivTorus3N N q).symm (lp.single 2 k v)) =ᵐ[haarTorus3N N]
      fun X => characterN k X • v :=
  haarSpinFourier_single_ae k v

def manyPoly {N q : ℕ} (S : Finset (TorusMode N)) (c : TorusMode N → SpinSpace N q)
    (X : Torus3N N) : SpinSpace N q := ∑ k ∈ S, characterN k X • c k

theorem continuous_manyPoly {N q : ℕ} (S : Finset (TorusMode N)) (c : TorusMode N → SpinSpace N q) :
    Continuous (manyPoly S c) := continuous_finsetSum _ (fun k _ => (continuous_characterN k).smul continuous_const)

open Filter Topology in
theorem manyPoly_approx_ae_along {ι : Type*} {l : Filter ι} [NeBot l] [IsCountablyGenerated l] {N q : ℕ} (u : Lp (SpinSpace N q) 2 (haarTorus3N N)) :
    ∀ (sets : ι → Finset (TorusMode N)), Tendsto sets l atTop → ∃ ns : ℕ → ι, ∀ᵐ X ∂haarTorus3N N,
      Tendsto (fun t => manyPoly (sets (ns t)) (parsevalEquivTorus3N N q u) X) atTop (𝓝 (u X)) := by
  intro sets hsets
  let E := parsevalEquivTorus3N N q
  let c := E u
  let v := fun k => E.symm (lp.single 2 k (c k))
  have hsum := E.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (lp.hasSum_single (by norm_num) c)
  change HasSum v (E.symm (E u)) at hsum
  rw [E.symm_apply_apply] at hsum
  have ht := tendstoInMeasure_of_tendsto_Lp (hsum.comp hsets)
  obtain ⟨ns, _, hns⟩ := ht.exists_seq_tendsto_ae'
  refine ⟨ns, ?_⟩
  have h (t : ℕ) : ⇑(∑ k ∈ sets (ns t), v k) =ᵐ[haarTorus3N N] manyPoly (sets (ns t)) c := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr fun k => parsevalN_single_ae k (c k)] with X hX
    simp only [Finset.sum_apply, manyPoly]
    exact Finset.sum_congr rfl fun k _ => hX k
  filter_upwards [hns, ae_all_iff.mpr h] with X hx hX using hx.congr hX
open Filter Topology in
theorem manyPoly_approx_ae {N q : ℕ} (u : Lp (SpinSpace N q) 2 (haarTorus3N N)) :
    ∃ ns : ℕ → Finset (TorusMode N), ∀ᵐ X ∂haarTorus3N N,
      Tendsto (fun t => manyPoly (ns t) (parsevalEquivTorus3N N q u) X) atTop (𝓝 (u X)) :=
  manyPoly_approx_ae_along u id tendsto_id

theorem HasPeriodicHardyBound.mul_memLp {w : Torus3 → ℝ} (hw : HasPeriodicHardyBound w)
    (u : PeriodicH1 ℂ) : MemLp (fun x => (w x : ℂ) * u.toL2 x) 2 lebesgueTorus3 := by
  obtain ⟨hw, _, m, _, _, _, hu⟩ := hw
  have hs := (hu u).1
  let f := fun x => (((w x-m : ℝ) : ℂ)) * u.toL2 x
  have hm : AEStronglyMeasurable f lebesgueTorus3 :=
    (Complex.continuous_ofReal.measurable.comp (hw.sub measurable_const)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u.toL2)
  have hf : MemLp f 2 lebesgueTorus3 := (memLp_two_iff_integrable_sq_norm hm).mpr (by
    simpa only [f, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hs)
  have hconst := (Lp.memLp u.toL2).const_smul (m:ℂ)
  refine (hf.add hconst).ae_eq (.of_forall fun x => ?_)
  change (((w x-m : ℝ) : ℂ)) * u.toL2 x + (m:ℂ) * u.toL2 x = _
  push_cast
  ring

theorem sobolev_periodic_Hs_Lq_of_p {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {p : ℝ} (hp2 : 2 < p) (_hp3 : p < 3)
    (u : PeriodicHs (3/(2*p)) H) :
    let s := 3/(2*p)
    let q := 2*p/(p-1)
    let hs : 0 ≤ s := by dsimp [s]; positivity
    MemLp (⇑(PeriodicHs.toL2 hs u)) (ENNReal.ofReal q) lebesgueTorus3 ∧
      eLpNorm (PeriodicHs.toL2 hs u) (ENNReal.ofReal q) lebesgueTorus3 ≤ fractionalSobolevConstant s q * ‖u‖ₑ := by
  apply sobolev_periodic_Hs_Lq
  · positivity
  · apply (div_lt_iff₀ (by linarith)).mpr
    linarith
  · apply (lt_div_iff₀ (by linarith)).mpr
    linarith
  · have hp : p ≠ 0 := by linarith
    have hp' : p-1 ≠ 0 := by linarith
    field_simp [hp, hp']
    ring

/-- On the complement of the full Fourier ball, a loss of `d-a-b` derivatives
controls the two selected particle weights uniformly in the other momenta. -/
theorem weighted_fourier_tail {N : ℕ} (i j : Fin N) (R a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a+b ≤ d) (F : TorusMode N → ℝ) (hF : ∀ K, 0 ≤ F K) {M : ℝ}
    (hM : HasSum (fun K => (1+torusFreqSq K)^d * F K) M) :
    ∑' K, (if R^2 < torusFreqSq K then (1+freqSq (K i))^a * (1+freqSq (K j))^b * F K else 0) ≤
      (1+R^2)^(a+b-d) * M := by
  let C := (1+R^2)^(a+b-d)
  have hG : HasSum (fun K => C * ((1+torusFreqSq K)^d * F K)) (C*M) := hM.mul_left C
  let G := fun K => if R^2 < torusFreqSq K then (1+freqSq (K i))^a * (1+freqSq (K j))^b * F K else 0
  have hpos (K) : 0 ≤ G K := by
    dsimp only [G]
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [freqSq_nonneg (K i)]) _)
        (Real.rpow_nonneg (by linarith [freqSq_nonneg (K j)]) _)) (hF K)
  have hle (K) : G K ≤ C * ((1+torusFreqSq K)^d * F K) := by
    dsimp only [G]
    have hB : 0 < 1+torusFreqSq K := by linarith [torusFreqSq_nonneg K]
    have hsub (t : Fin N) : 1+freqSq (K t) ≤ 1+torusFreqSq K := by
      exact add_le_add le_rfl (Finset.single_le_sum (fun x _ => freqSq_nonneg (K x)) (Finset.mem_univ t))
    split_ifs with h
    · rw [← mul_assoc C]
      apply mul_le_mul_of_nonneg_right _ (hF K)
      have h₁ := Real.rpow_le_rpow (by linarith [freqSq_nonneg (K i)]) (hsub i) ha
      have h₂ := Real.rpow_le_rpow (by linarith [freqSq_nonneg (K j)]) (hsub j) hb
      refine (mul_le_mul h₁ h₂ (Real.rpow_nonneg (by linarith [freqSq_nonneg (K j)]) b) (Real.rpow_nonneg hB.le a)).trans ?_
      rw [← Real.rpow_add hB]
      have he : a+b = (a+b-d)+d := by ring
      rw [he, Real.rpow_add hB]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+R^2)
        (by linarith) (by linarith)) (Real.rpow_nonneg hB.le _)
    · exact mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+R^2) _) (mul_nonneg (Real.rpow_nonneg hB.le _) (hF K))

  exact ((hG.summable.of_nonneg_of_le hpos hle).tsum_le_tsum hle hG.summable).trans_eq hG.tsum_eq

theorem H2Torus3N.mixed_fourier_tail {n q : ℕ} (u : H2Torus3N (n+2) q) (j : Fin (n+1))
    {p : ℝ} (hp2 : 2 ≤ p) (_hp3 : p < 3) (R : ℝ) :
    ∑' K : TorusMode (n+2), (if R^2 < torusFreqSq K then
      (1+freqSq (K 0))^(2-3/p) * (1+freqSq (K j.succ))^(3/(2*p)) *
        ‖physicalFourierCoeff K (H2Torus3N.toL2 (N := n+2) (q := q) u)‖^2 else 0) ≤
      (1+R^2)^(-3/(2*p)) * ‖u‖^2 := by
  have hp : 0 < p := by linarith
  have ha : 0 ≤ 2-3/p := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hb : 0 ≤ 3/(2*p) := by positivity
  have he : (2-3/p)+(3/(2*p))-2 = -3/(2*p) := by field_simp; ring
  have hd : (2-3/p)+(3/(2*p)) ≤ 2 := sub_nonpos.mp (he.le.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have h := weighted_fourier_tail (0 : Fin (n+2)) j.succ R (2-3/p) (3/(2*p)) 2 ha hb hd
    (fun K => ‖physicalFourierCoeff K (H2Torus3N.toL2 (N := n+2) (q := q) u)‖^2) (fun _ => sq_nonneg _)
    (by simpa only [Real.rpow_two] using H2Torus3N.hasSum_norm u)
  simpa only [he] using h

theorem H1Torus3N.mixed_fourier_tail {n q : ℕ} (u : H1Torus3N (n+1) q) {p : ℝ}
    (hp2 : 2 ≤ p) (hp3 : p < 3) (R : ℝ) :
    ∑' K : TorusMode (n+1), (if R^2 < torusFreqSq K then (1+freqSq (K 0))^(2-3/p) *
      ‖physicalFourierCoeff K (H1Torus3N.toL2 (N := n+1) (q := q) u)‖^2 else 0) ≤
      (1+R^2)^(1-3/p) * ‖u‖^2 := by
  have hp : 0 < p := by linarith
  have ha : 0 ≤ 2-3/p := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hd : 2-3/p+0 ≤ 1 := by linarith [(one_le_div hp).mpr hp3.le]
  have h := weighted_fourier_tail (0 : Fin (n+1)) 0 R (2-3/p) 0 1 ha le_rfl hd
    (fun K => ‖physicalFourierCoeff K (H1Torus3N.toL2 (N := n+1) (q := q) u)‖^2) (fun _ => sq_nonneg _)
    (by simpa only [Real.rpow_one] using H1Torus3N.hasSum_norm u)
  simpa only [Real.rpow_zero, mul_one, add_zero, show 2-3/p-1 = 1-3/p by ring] using h

def pairModeEquiv (n : ℕ) : ((Fin 3 → ℤ) × ((Fin 3 → ℤ) × TorusMode n)) ≃ TorusMode (n+2) :=
  ((Equiv.refl _).prodCongr splitMode).trans splitMode

def pairPosition (n : ℕ) (xy : Torus3 × Torus3) (Y : Torus3N n) : Torus3N (n+2) :=
  Fin.cons xy.1 (Fin.cons xy.2 Y)

theorem pairPosition_eq_split (n : ℕ) (xy : Torus3 × Torus3) (Y : Torus3N n) :
    (torusSplitPair (n := n) 0 1 (Ne.symm Fin.zero_ne_one)).symm (xy,Y) = pairPosition n xy Y := by
  have hi : (finSuccAboveEquiv (0 : Fin (n+2))).symm ⟨1, Ne.symm Fin.zero_ne_one⟩ = 0 := by
    apply (finSuccAboveEquiv (0 : Fin (n+2))).injective
    rw [Equiv.apply_symm_apply]
    rfl
  unfold torusSplitPair
  rw [hi]
  change Fin.insertNth (α := fun _ : Fin (n+2) => Torus3) 0 xy.1 (Fin.insertNth (α := fun _ : Fin (n+1) => Torus3) 0 xy.2 Y) = _
  simp only [Fin.insertNth_zero', pairPosition]

theorem characterN_pairMode {n : ℕ} (a b : Fin 3 → ℤ) (k : TorusMode n)
    (xy : Torus3 × Torus3) (Y : Torus3N n) :
    characterN (pairModeEquiv n (a,b,k)) (pairPosition n xy Y) =
      char3 a xy.1 * (char3 b xy.2 * characterN k Y) := by
  have e : pairModeEquiv n (a,b,k) = Fin.cons a (Fin.cons b k) := by
    simp [pairModeEquiv, splitMode, Fin.insertNthEquiv]
  simp [characterN, e, pairPosition, Fin.prod_univ_succ]

def polySixConstant : ℝ := max 1 (fractionalPolynomialBound 1 6)

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem periodicPoly_integral_six (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → H) :
    ∫ x, ‖periodicPoly S c x‖^6 ∂haarTorus3 ≤ polySixConstant * (max 1 (polynomialEnergy 1 S c))^3 := by
  let E := polynomialEnergy 1 S c
  let m := Real.sqrt (max 1 E)
  have hm : 0 < m := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hm2 : m^2 = max 1 E := Real.sq_sqrt (by positivity)
  let d := fun k => (((m⁻¹ : ℝ) : ℂ) • c k)
  have hE : polynomialEnergy 1 S d ≤ 1 := by
    simp only [polynomialEnergy, d, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hm.le), mul_pow, inv_pow]
    simp_rw [mul_left_comm _ ((m^2)⁻¹), ← Finset.mul_sum]
    rw [← div_eq_inv_mul, div_le_one (pow_pos hm 2), hm2]
    exact le_max_right 1 E
  have hd := fractional_poly_integral (by norm_num : (0:ℝ)<1) (by norm_num) (q := 6) (by norm_num) (by norm_num) S d hE
  norm_num only [Real.rpow_ofNat] at hd
  have hfun (x) : periodicPoly S c x = (m:ℂ) • periodicPoly S d x := by
    simp only [periodicPoly_apply, Finset.smul_sum, d]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_comm (m:ℂ) (char3 k x), smul_smul (m:ℂ) _, ← Complex.ofReal_mul, mul_inv_cancel₀ hm.ne', Complex.ofReal_one, one_smul]
  simp_rw [hfun, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, mul_pow, integral_const_mul]
  have hp : m^6 = (max 1 E)^3 := by rw [← hm2]; ring
  rw [hp, mul_comm]
  exact mul_le_mul_of_nonneg_right (hd.trans (le_max_right _ _)) (by positivity)

def polyRows {J : Type*} [DecidableEq J] (B : Finset J) (w : J → ℝ)
    (c : J → H) : lp (fun _ : J => H) 2 := ∑ j ∈ B, lp.single 2 j ((w j : ℂ) • c j)

theorem polyRows_apply {J : Type*} [DecidableEq J] (B : Finset J) (w : J → ℝ)
    (c : J → H) (j : J) : polyRows B w c j = if j ∈ B then (w j : ℂ) • c j else 0 := by
  simp only [polyRows, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]

theorem polyRows_norm_sq {J : Type*} [DecidableEq J] (B : Finset J) (w : J → ℝ) (c : J → H) :
    ‖polyRows B w c‖^2 = ∑ j ∈ B, (w j)^2 * ‖c j‖^2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (polyRows B w c)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h, tsum_eq_sum (s := B) (fun j hj => by simp [polyRows_apply, hj])]
  exact Finset.sum_congr rfl fun j hj => by
    rw [polyRows_apply, ite_eq_left hj, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

def biPoly (A B : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → (Fin 3 → ℤ) → H) (xy : Torus3 × Torus3) : H :=
  periodicPoly B (fun b => periodicPoly A (fun a => c a b) xy.1) xy.2

theorem continuous_biPoly (A B : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → (Fin 3 → ℤ) → H) : Continuous (biPoly A B c) := by
  unfold biPoly
  simp_rw [periodicPoly_apply]
  exact continuous_finsetSum _ fun b _ => ((continuous_char3 b).comp continuous_snd).smul
    (continuous_finsetSum _ fun a _ => ((continuous_char3 a).comp continuous_fst).smul continuous_const)

theorem biPoly_integral_six (A B : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → (Fin 3 → ℤ) → H)
    (hE : ∑ a ∈ A, ∑ b ∈ B, (1+freqSq a)*(1+freqSq b)*‖c a b‖^2 ≤ 1) :
    ∫ xy, ‖biPoly A B c xy‖^6 ∂(haarTorus3.prod haarTorus3) ≤ polySixConstant*(1+polySixConstant) := by
  classical
  let w := fun b => Real.sqrt (1+freqSq b)
  have hw b : w b^2 = 1+freqSq b := Real.sq_sqrt (by linarith [freqSq_nonneg b])
  let d := fun a => polyRows B w (c a)
  have he : polynomialEnergy 1 A d ≤ 1 := by
    unfold polynomialEnergy
    simp only [d, polyRows_norm_sq, hw, Real.rpow_one, Finset.mul_sum, mul_assoc] at hE ⊢
    exact hE
  have hex (x : Torus3) : polynomialEnergy 1 B (fun b => periodicPoly A (fun a => c a b) x) =
      ‖periodicPoly A d x‖^2 := by
    have eq : periodicPoly A d x = polyRows B w (fun b => periodicPoly A (fun a => c a b) x) := by
      apply Subtype.ext
      funext b
      by_cases hb : b ∈ B
      · simp only [periodicPoly_apply, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
          d, polyRows_apply, ite_eq_left hb, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
      · simp only [periodicPoly_apply, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
          d, polyRows_apply, ite_eq_right_iff.mpr (fun h => (hb h).elim), smul_zero, Finset.sum_const_zero]
    rw [eq, polyRows_norm_sq]
    simp [polynomialEnergy, hw]
  have hC : 0 ≤ polySixConstant := zero_le_one.trans (le_max_left _ _)
  have hint (x : Torus3) : (∫ y, ‖biPoly A B c (x,y)‖^6 ∂haarTorus3) ≤
      polySixConstant * (1 + ‖periodicPoly A d x‖^6) := by
    have h := periodicPoly_integral_six B (fun b => periodicPoly A (fun a => c a b) x)
    rw [hex] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rcases le_total 1 (‖periodicPoly A d x‖^2) with hr|hr
    · rw [max_eq_right hr]; nlinarith [sq_nonneg (‖periodicPoly A d x‖ ^ 3)]
    · rw [max_eq_left hr, one_pow]; exact le_add_of_nonneg_right (by positivity)
  have hInt : Integrable (fun xy => ‖biPoly A B c xy‖^6) (haarTorus3.prod haarTorus3) := ((continuous_biPoly A B c).norm.pow 6).integrable_of_hasCompactSupport
    (μ := haarTorus3.prod haarTorus3) (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hInt]
  have hI : Integrable (fun x => ‖periodicPoly A d x‖^6) haarTorus3 := (((periodicPoly A d).continuous.norm.pow 6).integrable_of_hasCompactSupport
    (μ := haarTorus3) (HasCompactSupport.of_compactSpace _))
  have h := integral_mono hInt.integral_prod_left (((integrable_const 1).add hI).const_mul polySixConstant) hint
  change _ ≤ ∫ x, polySixConstant*(1+‖periodicPoly A d x‖^6) ∂haarTorus3 at h
  rw [integral_const_mul, integral_add (integrable_const 1) hI, integral_const, probReal_univ, one_smul] at h
  have hab := periodicPoly_integral_six A d
  rw [max_eq_left he, one_pow, mul_one] at hab
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hab) hC)

end

def spectatorBox (n t : ℕ) : Finset (TorusMode n) :=
  Fintype.piFinset fun _ : Fin n => frequencyBox t

def pairBox (n t : ℕ) : Finset (TorusMode (n+2)) :=
  ((frequencyBox t) ×ˢ ((frequencyBox t) ×ˢ (spectatorBox n t))).map (pairModeEquiv n).toEmbedding

theorem pairBox_sum {V : Type*} [AddCommMonoid V] (n t : ℕ) (f : TorusMode (n+2) → V) :
    ∑ k ∈ pairBox n t, f k = ∑ a ∈ frequencyBox t, ∑ b ∈ frequencyBox t, ∑ k ∈ spectatorBox n t,
      f (pairModeEquiv n (a,b,k)) := by
  simp [pairBox, Finset.sum_product]

open Filter in
theorem tendsto_pairBox (n : ℕ) : Tendsto (pairBox n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro S
  let f := (pairModeEquiv n).symm
  let U := S.biUnion fun k => insert (f k).1 (insert (f k).2.1 (Finset.univ.image (f k).2.2))
  obtain ⟨R,hR⟩ := frequencyBox_exhausts U
  filter_upwards [eventually_ge_atTop R] with t ht
  intro k hk
  apply Finset.mem_map.mpr
  refine ⟨f k, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, (pairModeEquiv n).apply_symm_apply _⟩
  · exact frequencyBox_mono ht (hR (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_self ..⟩))
  · exact frequencyBox_mono ht (hR (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩))
  · apply Fintype.mem_piFinset.mpr
    intro i
    apply frequencyBox_mono ht
    exact hR (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩)

open Filter Topology in
theorem manyPoly_pairBox_approx_ae {n q : ℕ} (u : Lp (SpinSpace (n+2) q) 2 (haarTorus3N (n+2))) :
    ∃ ns : ℕ → ℕ, ∀ᵐ X ∂haarTorus3N (n+2),
      Tendsto (fun t => manyPoly (pairBox n (ns t)) (parsevalEquivTorus3N (n+2) q u) X) atTop (𝓝 (u X)) := by
  exact manyPoly_approx_ae_along u (pairBox n) (tendsto_pairBox n)

def spectatorPolynomial {n M q : ℕ} (S : Finset (TorusMode n)) (c : TorusMode n → SpinSpace M q) :
    Lp (SpinSpace M q) 2 (haarTorus3N n) := (haarSpinFourier n M q).symm (polyRows S (fun _ => 1) c)

theorem spectatorPolynomial_norm {n M q : ℕ} (S : Finset (TorusMode n)) (c : TorusMode n → SpinSpace M q) :
    ‖spectatorPolynomial S c‖^2 = ∑ k ∈ S, ‖c k‖^2 := by
  simp only [spectatorPolynomial, LinearIsometryEquiv.norm_map, polyRows_norm_sq, one_pow, one_mul]

theorem spectatorPolynomial_ae {n M q : ℕ} (S : Finset (TorusMode n)) (c : TorusMode n → SpinSpace M q) :
    ⇑(spectatorPolynomial S c) =ᵐ[haarTorus3N n] fun Y => ∑ k ∈ S, characterN k Y • c k := by
  classical
  simp only [spectatorPolynomial, polyRows, Complex.ofReal_one, one_smul, map_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun k => haarSpinFourier_single_ae k (c k)] with Y hy
  simp only [Finset.sum_apply, hy]

theorem periodicPoly_Lp_ae {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : Finset (Fin 3 → ℤ))
    (v : (Fin 3 → ℤ) → Lp H 2 μ) (x : Torus3) :
    ⇑(periodicPoly A v x) =ᵐ[μ] fun Y => periodicPoly A (fun a => v a Y) x := by
  simp only [periodicPoly_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun a => Lp.coeFn_smul (char3 a x) (v a)] with Y hy
  simp only [Finset.sum_apply, hy, Pi.smul_apply]

def pairPolynomialCoeffs {n q : ℕ} (t : ℕ) (c : TorusMode (n+2) → SpinSpace (n+2) q)
    (a b : Fin 3 → ℤ) : Lp (SpinSpace (n+2) q) 2 (haarTorus3N n) :=
  spectatorPolynomial (spectatorBox n t) (fun k => c (pairModeEquiv n (a,b,k)))

theorem pairPolynomial_slice_ae {n q : ℕ} (t : ℕ) (c : TorusMode (n+2) → SpinSpace (n+2) q)
    (xy : Torus3 × Torus3) :
    ⇑(biPoly (frequencyBox t) (frequencyBox t) (pairPolynomialCoeffs t c) xy) =ᵐ[haarTorus3N n]
      (fun Y => manyPoly (pairBox n t) c (pairPosition n xy Y)) := by
  let Q := frequencyBox t
  let C := pairPolynomialCoeffs t c
  have ho := periodicPoly_Lp_ae Q (fun b => periodicPoly Q (fun a => C a b) xy.1) xy.2
  have hi (b : Fin 3 → ℤ) := periodicPoly_Lp_ae Q (fun a => C a b) xy.1
  have hs (a b : Fin 3 → ℤ) := spectatorPolynomial_ae (spectatorBox n t) (fun k => c (pairModeEquiv n (a,b,k)))
  filter_upwards [ho, ae_all_iff.mpr hi, ae_all_iff.mpr fun a => ae_all_iff.mpr (hs a)] with Y h1 h2 h3
  change periodicPoly Q (fun b => periodicPoly Q (fun a => C a b) xy.1) xy.2 Y = _
  rw [h1]
  simp_rw [h2]
  simp only [manyPoly, pairBox_sum, periodicPoly_apply, characterN_pairMode]
  change ∑ b ∈ Q, char3 b xy.2 • ∑ a ∈ Q, char3 a xy.1 • C a b Y =
    ∑ a ∈ Q, ∑ b ∈ Q, ∑ k ∈ spectatorBox n t, _ • _
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change char3 b xy.2 • char3 a xy.1 • spectatorPolynomial _ _ Y = _
  rw [h3 a b]
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm]

theorem pairPolynomial_slice_sq {n q : ℕ} (t : ℕ) (c : TorusMode (n+2) → SpinSpace (n+2) q) (xy : Torus3 × Torus3) :
    ∫ Y, ‖manyPoly (pairBox n t) c (pairPosition n xy Y)‖^2 ∂haarTorus3N n =
      ‖biPoly (frequencyBox t) (frequencyBox t) (pairPolynomialCoeffs t c) xy‖^2 := by
  let v := biPoly (frequencyBox t) (frequencyBox t) (pairPolynomialCoeffs t c) xy
  have h := L2.inner_def (𝕜 := ℂ) v v
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  have hn : (∫ Y, ‖v Y‖^2 ∂haarTorus3N n) = ‖v‖^2 := Complex.ofReal_injective h.symm
  refine (integral_congr_ae ?_).trans hn
  filter_upwards [pairPolynomial_slice_ae t c xy] with Y hY using by rw [← hY]

theorem pairPolynomial_energy_le {n q : ℕ} (t : ℕ) (c : TorusMode (n+2) → SpinSpace (n+2) q) :
    ∑ a ∈ frequencyBox t, ∑ b ∈ frequencyBox t,
      (1+freqSq a)*(1+freqSq b)*‖pairPolynomialCoeffs t c a b‖^2 ≤
      ∑ K ∈ pairBox n t, (1+torusFreqSq K)^2 * ‖c K‖^2 := by
  simp only [pairPolynomialCoeffs, spectatorPolynomial_norm, Finset.mul_sum, pairBox_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change _ ≤ (1+torusFreqSq (splitMode (a,splitMode (b,k))))^2
  rw [splitMode_freqSq, splitMode_freqSq]
  have ha := freqSq_nonneg a
  have hb := freqSq_nonneg b
  have hk := torusFreqSq_nonneg k
  nlinarith [mul_nonneg ha hb, mul_nonneg (add_nonneg ha hb) hk, sq_nonneg (freqSq a + freqSq b), sq_nonneg (torusFreqSq k)]

theorem measurePreserving_pairPosition (n : ℕ) : MeasurePreserving (Function.uncurry (pairPosition n))
    ((haarTorus3.prod haarTorus3).prod (haarTorus3N n)) (haarTorus3N (n+2)) := by
  let i : Fin (n+2) := 0
  let j : Fin (n+2) := 1
  have hj : j ≠ i := Ne.symm Fin.zero_ne_one
  have h : MeasurePreserving (torusSplitPair i j hj) (haarTorus3N (n+2))
      ((haarTorus3.prod haarTorus3).prod (haarTorus3N n)) :=
    (measurePreserving_prodAssoc _ _ _).symm.comp
      (((MeasurePreserving.id haarTorus3).prod
        (measurePreserving_torusSplit_haar ((finSuccAboveEquiv i).symm ⟨j,hj⟩))).comp
        (measurePreserving_torusSplit_haar i))
  exact (show Function.uncurry (pairPosition n) = (torusSplitPair i j hj).symm from
    funext fun p => (pairPosition_eq_split n p.1 p.2).symm) ▸ h.symm

def haarPairMarginal {n q : ℕ} (u : Lp (SpinSpace (n+2) q) 2 (haarTorus3N (n+2)))
    (xy : Torus3 × Torus3) : ℝ := ∫ Y, ‖u (pairPosition n xy Y)‖^2 ∂haarTorus3N n

theorem haarPairMarginal_integrable {n q : ℕ} (u : Lp (SpinSpace (n+2) q) 2 (haarTorus3N (n+2))) :
    Integrable (fun p : (Torus3 × Torus3) × Torus3N n => ‖u (pairPosition n p.1 p.2)‖^2)
      ((haarTorus3.prod haarTorus3).prod (haarTorus3N n)) :=
  (measurePreserving_pairPosition n).integrable_comp_of_integrable ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))

open Filter Topology in
theorem cubic_slice_fatou {α β H : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup H]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] (u : α × β → H) (f : ℕ → α × β → H)
    (hI : Integrable (fun p => ‖u p‖^2) (μ.prod ν))
    (hlim : ∀ᵐ p ∂μ.prod ν, Tendsto (fun m => f m p) atTop (𝓝 (u p)))
    (hm : ∀ m, Measurable (fun p => ‖f m p‖ₑ^2))
    {C : ℝ≥0∞} (hb : ∀ m, (∫⁻ x, (∫⁻ y, ‖f m (x,y)‖ₑ^2 ∂ν)^3 ∂μ) ≤ C) :
    (∫⁻ x, ‖(∫ y, ‖u (x,y)‖^2 ∂ν)‖ₑ^3 ∂μ) ≤ C := by
  let g (m : ℕ) x := ∫⁻ y, ‖f m (x,y)‖ₑ^2 ∂ν
  have hx : ∀ᵐ x ∂μ, ‖(∫ y, ‖u (x,y)‖^2 ∂ν)‖ₑ ≤ liminf (fun m => g m x) atTop := by
    filter_upwards [Measure.ae_ae_of_ae_prod hlim, hI.prod_right_ae] with x h1 h2
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine (lintegral_congr_ae ?_).le.trans (lintegral_liminf_le (fun m => (hm m).comp (measurable_const.prodMk measurable_id)))
    filter_upwards [h1] with y hy
    have hy' := (ENNReal.continuous_ofReal.tendsto _).comp (hy.norm.pow 2)
    simpa only [Function.comp_def, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hy'.liminf_eq.symm
  have hh : ∀ᵐ x ∂μ, ‖(∫ y, ‖u (x,y)‖^2 ∂ν)‖ₑ^3 ≤ liminf (fun m => (g m x)^3) atTop := by
    filter_upwards [hx] with x h
    apply (pow_le_pow_left' h 3).trans
    have ht := (OrderIso.liminf_apply (ENNReal.orderIsoRpow 3 (by norm_num)) (f := atTop) (u := fun m => g m x)
      (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault))
    simpa [ENNReal.orderIsoRpow] using ht.le
  refine (lintegral_mono_ae hh).trans ((lintegral_liminf_le (fun m => ((hm m).lintegral_prod_right').pow_const 3)).trans ?_)
  exact liminf_le_of_frequently_le' (.of_forall hb)

theorem lintegral_eNorm_pow_eq {α H : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup H]
    (f : α → H) (p : ℕ) (hi : Integrable (fun x => ‖f x‖^p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖^p ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => pow_nonneg (norm_nonneg _) _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

def pairHaarBound : ℝ≥0∞ := ENNReal.ofReal (polySixConstant * (1+polySixConstant)) ^ (1/3 : ℝ)

theorem haarPairMarginal_unit {n q : ℕ} (z : Lp (SpinSpace (n+2) q) 2 (haarTorus3N (n+2)))
    (hE : ∀ t, ∑ K ∈ pairBox n t, (1+torusFreqSq K)^2 * ‖parsevalEquivTorus3N (n+2) q z K‖^2 ≤ 1) :
    eLpNorm (haarPairMarginal z) 3 (haarTorus3.prod haarTorus3) ≤ pairHaarBound := by
  let c := parsevalEquivTorus3N (n+2) q z
  obtain ⟨ns, hlim⟩ := manyPoly_pairBox_approx_ae z
  let F (m : ℕ) := manyPoly (pairBox n (ns m)) c
  let pos := Function.uncurry (pairPosition n)
  have hp : Continuous pos := Continuous.finCons (A := fun _ : Fin (n+2) => Torus3) continuous_fst.fst
    (Continuous.finCons (A := fun _ : Fin (n+1) => Torus3) continuous_fst.snd continuous_snd)
  have hf (m) : Continuous (F m ∘ pos) := (continuous_manyPoly _ _).comp hp
  have hX := (measurePreserving_pairPosition n).quasiMeasurePreserving.ae hlim
  have hb (m) : (∫⁻ x, (∫⁻ y, ‖F m (pos (x,y))‖ₑ^2 ∂haarTorus3N n)^3 ∂(haarTorus3.prod haarTorus3)) ≤
      ENNReal.ofReal (polySixConstant*(1+polySixConstant)) := by
    let G := biPoly (frequencyBox (ns m)) (frequencyBox (ns m)) (pairPolynomialCoeffs (ns m) c)
    have hg : Continuous G := continuous_biPoly ..
    have he (x) : (∫⁻ y, ‖F m (pos (x,y))‖ₑ^2 ∂haarTorus3N n) = ‖G x‖ₑ^2 := by
      have hy : Continuous (fun y => F m (pos (x,y))) := (hf m).comp (continuous_const.prodMk continuous_id)
      rw [lintegral_eNorm_pow_eq _ _ ((hy.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        show (∫ y, ‖F m (pos (x,y))‖^2 ∂haarTorus3N n) = ‖G x‖^2 from pairPolynomial_slice_sq ..,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [he, ← pow_mul]
    rw [lintegral_eNorm_pow_eq G 6 ((hg.norm.pow 6).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact ENNReal.ofReal_le_ofReal (biPoly_integral_six _ _ _ ((pairPolynomial_energy_le _ _).trans (hE _)))
  have h := cubic_slice_fatou (fun p => z (pos p)) (fun m p => F m (pos p)) (haarPairMarginal_integrable z) hX
    (fun m => (hf m).eNorm.measurable.pow_const _) hb
  have hm : AEStronglyMeasurable (haarPairMarginal z) (haarTorus3.prod haarTorus3) :=
    (haarPairMarginal_integrable z).integral_prod_left.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm, ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_ofNat]
  exact ENNReal.rpow_le_rpow h (by norm_num)

theorem lebesgueToHaarL2Equiv_ae {N q : ℕ} (u : L2Torus3N N q) :
    ⇑(lebesgueToHaarL2Equiv N q u) =ᵐ[haarTorus3N N] fun X => Real.sqrt (torusVol^N) • u X := by
  have h : lebesgueTorus3N N = (haarTorus3N N).withDensity (fun _ => ENNReal.ofReal (torusVol^N)) := by
    rw [lebesgueTorus3N_eq_smul_haarTorus3N, withDensity_const, ENNReal.ofReal_pow torusVol_pos.le]
  have he : lebesgueToHaarL2Equiv N q = physicalHaarTransport (H := SpinSpace N q) (haarTorus3N N) (torusVol^N)
      (pow_pos torusVol_pos N) (lebesgueTorus3N N) h := by rfl
  rw [he]
  exact physicalHaarTransport_ae ..

def physicalPairMarginal {n q : ℕ} (v : L2Torus3N (n+2) q) (xy : Torus3 × Torus3) : ℝ :=
  ∫ Y, ‖v (pairPosition n xy Y)‖^2 ∂lebesgueTorus3N n

def pairMarginalScale (n : ℕ) : ℝ :=
  torusVol^n * (Real.sqrt (torusVol^(n+2)))⁻¹ ^ 2

theorem periodicPairDensity_eq_scaled_marginal {n q : ℕ} (ψ : L2AsTorus (n+2) q) :
    periodicPairDensity ψ = ((((n+2 : ℕ) : ℝ) * ((n+1 : ℕ) : ℝ)) • physicalPairMarginal ψ.toL2) := by
  funext xy
  simp only [periodicPairDensity, physicalPairMarginal, pairPosition_eq_split, Pi.smul_apply, smul_eq_mul]

theorem physicalPairMarginal_haar {n q : ℕ} (v : L2Torus3N (n+2) q) :
    physicalPairMarginal v =ᵐ[haarTorus3.prod haarTorus3]
      pairMarginalScale n • haarPairMarginal (lebesgueToHaarL2Equiv (n+2) q v) := by
  let u := v
  let z := lebesgueToHaarL2Equiv (n+2) q u
  let W := Real.sqrt (torusVol^(n+2))
  have hw : 0 < W := Real.sqrt_pos.mpr (pow_pos torusVol_pos _)
  have hae : ∀ᵐ p ∂(haarTorus3.prod haarTorus3).prod (haarTorus3N n),
      z (pairPosition n p.1 p.2) = W • u (pairPosition n p.1 p.2) :=
    (measurePreserving_pairPosition n).quasiMeasurePreserving.ae (lebesgueToHaarL2Equiv_ae u)
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with xy hx
  have he : (∫ Y, ‖u (pairPosition n xy Y)‖^2 ∂haarTorus3N n) = W⁻¹^2 * haarPairMarginal z xy := by
    rw [haarPairMarginal, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hx] with Y hY
    rw [hY, norm_smul, Real.norm_eq_abs, abs_of_pos hw, mul_pow, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_pos hw 2).ne', one_mul]
  change (∫ Y, ‖u (pairPosition n xy Y)‖^2 ∂lebesgueTorus3N n) =
    pairMarginalScale n * haarPairMarginal z xy
  rw [lebesgueTorus3N_eq_smul_haarTorus3N, integral_smul_measure,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal torusVol_pos.le, smul_eq_mul, he]
  dsimp [pairMarginalScale, W]
  ring

theorem haarPairMarginal_smul {n q : ℕ} (c : ℂ) (z : Lp (SpinSpace (n+2) q) 2 (haarTorus3N (n+2))) :
    haarPairMarginal (c • z) =ᵐ[haarTorus3.prod haarTorus3] (‖c‖^2) • haarPairMarginal z := by
  have h := (measurePreserving_pairPosition n).quasiMeasurePreserving.ae (Lp.coeFn_smul c z)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  change _ = ‖c‖^2 * (∫ y, ‖z (pairPosition n x y)‖^2 ∂haarTorus3N n)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  change ‖(c • z) (pairPosition n x y)‖^2 = _
  change (c • z) (pairPosition n x y) = c • z (pairPosition n x y) at hy
  rw [hy, norm_smul, mul_pow]

def h2HaarWave {N q : ℕ} :
    H2Torus3N N q →L[ℂ] Lp (SpinSpace N q) 2 (haarTorus3N N) :=
  (lebesgueToHaarL2Equiv N q).toContinuousLinearEquiv.toContinuousLinearMap.comp H2Torus3N.toL2

theorem haarPairMarginal_H2_unit {n q : ℕ} (u : H2Torus3N (n+2) q) (hu : ‖u‖=1) :
    eLpNorm (haarPairMarginal (h2HaarWave (N := n+2) (q := q) u)) 3 (haarTorus3.prod haarTorus3) ≤ pairHaarBound := by
  apply haarPairMarginal_unit
  intro t
  have h := H2Torus3N.hasSum_norm (N := n+2) (q := q) u
  have hh := (h.summable.sum_le_tsum (pairBox n t) (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq h.tsum_eq
  change ∑ K ∈ pairBox n t, (1+torusFreqSq K)^2 * ‖physicalFourierCoeff K (H2Torus3N.toL2 (N := n+2) (q := q) u)‖^2 ≤ 1
  simpa only [hu, one_pow] using hh

private theorem haarPairMarginal_of_unit {n q : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (U : X →L[ℂ] Lp (SpinSpace (n+2) q) 2 (haarTorus3N (n+2)))
    (hb : ∀ x, ‖x‖=1 → eLpNorm (haarPairMarginal (U x)) 3 (haarTorus3.prod haarTorus3) ≤ pairHaarBound)
    (u : X) : eLpNorm (haarPairMarginal (U u)) 3 (haarTorus3.prod haarTorus3) ≤ pairHaarBound * ‖u‖ₑ^2 := by
  by_cases h : u = 0
  · subst u
    have he : haarPairMarginal (0 : Lp (SpinSpace (n+2) q) 2 (haarTorus3N (n+2))) =ᵐ[haarTorus3.prod haarTorus3] 0 := by
      have h₀ := haarPairMarginal_smul (n := n) (q := q) (0:ℂ) 0
      simpa only [zero_smul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using h₀
    rw [U.map_zero, eLpNorm_congr_ae he, eLpNorm_zero]
    exact bot_le
  let d : ℂ := ↑‖u‖
  let f := d⁻¹ • u
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  have hf : ‖f‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) h
  have hu : u = d • f := (smul_inv_smul₀ hd u).symm
  conv_lhs => rw [hu, map_smul, eLpNorm_congr_ae (haarPairMarginal_smul d (U f)), eLpNorm_const_smul]
  have hdn : ‖(‖d‖^2 : ℝ)‖ₑ = ‖u‖ₑ^2 := by
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [d, Complex.norm_real, Real.norm_eq_abs, abs_norm, ofReal_norm]
  rw [hdn, mul_comm pairHaarBound]
  exact mul_le_mul_right (hb f hf) _

theorem haarPairMarginal_H2 {n q : ℕ} (u : H2Torus3N (n+2) q) :
    eLpNorm (haarPairMarginal (h2HaarWave (N := n+2) (q := q) u)) 3 (haarTorus3.prod haarTorus3) ≤ pairHaarBound * ‖u‖ₑ^2 :=
  haarPairMarginal_of_unit (h2HaarWave (N := n+2) (q := q)) (fun x => haarPairMarginal_H2_unit x) u

def physicalPairMarginalBound (n : ℕ) : ℝ≥0∞ :=
  ((ENNReal.ofReal torusVol)^2)^(1/3:ℝ) * (‖pairMarginalScale n‖ₑ * pairHaarBound)

private theorem physicalPair_eLpNorm_scale {f g : Torus3 × Torus3 → ℝ} {a : ℝ}
    (h : f =ᵐ[haarTorus3.prod haarTorus3] a • g) :
    eLpNorm f 3 (lebesgueTorus3.prod lebesgueTorus3) =
      (((ENNReal.ofReal torusVol)^2)^(1/3:ℝ) * ‖a‖ₑ) * eLpNorm g 3 (haarTorus3.prod haarTorus3) := by
  have hm : lebesgueTorus3.prod lebesgueTorus3 = ((ENNReal.ofReal torusVol)^2) • (haarTorus3.prod haarTorus3) := by
    rw [lebesgueTorus3, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_two]
  rw [hm, eLpNorm_smul_measure_of_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr torusVol_pos).ne'),
    eLpNorm_congr_ae h, eLpNorm_const_smul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, mul_assoc]

theorem physicalPairMarginal_H2 {n q : ℕ} (u : H2Torus3N (n+2) q) :
    eLpNorm (physicalPairMarginal (H2Torus3N.toL2 (N := n+2) (q := q) u)) 3 (lebesgueTorus3.prod lebesgueTorus3) ≤
      physicalPairMarginalBound n * ‖u‖ₑ^2 := by
  rw [physicalPair_eLpNorm_scale (physicalPairMarginal_haar (H2Torus3N.toL2 (N := n+2) (q := q) u))]
  calc _ ≤ (((ENNReal.ofReal torusVol)^2)^(1/3:ℝ) * ‖pairMarginalScale n‖ₑ) * (pairHaarBound * ‖u‖ₑ^2) :=
         mul_le_mul_right (haarPairMarginal_H2 u) _
       _ = _ := by unfold physicalPairMarginalBound; ac_rfl

/-- Product-measure form of the two-particle mixed estimate, using the actual
wavefunction representative and integrating out the spectators. -/
theorem embedding_H2_L6_pair_bound {n q : ℕ} (u : H2Torus3N (n+2) q) :
    eLpNorm (fun xy => Real.sqrt (physicalPairMarginal (H2Torus3N.toL2 (N := n+2) (q := q) u) xy))
      6 (lebesgueTorus3.prod lebesgueTorus3) ≤ (physicalPairMarginalBound n)^(1/2:ℝ) * ‖u‖ₑ := by
  let v := H2Torus3N.toL2 (N := n+2) (q := q) u
  let f := physicalPairMarginal v
  have hf (xy) : 0 ≤ f xy := integral_nonneg fun _ => sq_nonneg _
  have hb := physicalPairMarginal_H2 u
  have hfinite : physicalPairMarginalBound n * ‖u‖ₑ^2 < ⊤ := by
    unfold physicalPairMarginalBound pairHaarBound
    finiteness
  have hm : AEStronglyMeasurable f (lebesgueTorus3.prod lebesgueTorus3) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hb.trans_lt hfinite).ne
  change eLpNorm (fun xy => Real.sqrt (f xy)) 6 _ ≤ _
  have he (xy) : Real.sqrt (f xy) = ‖f xy‖^(1/2:ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf xy), Real.sqrt_eq_rpow]
  simp_rw [he]
  rw [eLpNorm_norm_rpow f hm (by norm_num : (0:ℝ)<1/2)]
  have hr : (6:ℝ≥0∞) * ENNReal.ofReal (1/2) = 3 := by
    calc _ = ENNReal.ofReal ((6:ℝ)*(1/2)) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
         _ = 3 := by norm_num
  rw [hr]
  refine (ENNReal.rpow_le_rpow hb (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
  norm_num
def periodicPairDensityBound : ℕ → ℝ≥0∞
  | 0 | 1 => 0
  | n+2 => ‖(((n+2 : ℕ) : ℝ) * ((n+1 : ℕ) : ℝ))‖ₑ * physicalPairMarginalBound n

theorem periodicPairDensityBound_lt_top (N : ℕ) : periodicPairDensityBound N < ⊤ := by
  match N with
  | 0 | 1 => exact ENNReal.zero_lt_top
  | n+2 =>
    dsimp [periodicPairDensityBound, physicalPairMarginalBound, pairHaarBound]
    finiteness

theorem H2AsTorus.toL2_toL2As {N q : ℕ} (u : H2AsTorus N q) :
    L2AsTorus.toL2 (N := N) (q := q) (H2AsTorus.toL2As (N := N) (q := q) u) =
      H2Torus3N.toL2 (N := N) (q := q) u.val := rfl

theorem H2AsTorus.eNorm_val {N q : ℕ} (u : H2AsTorus N q) : ‖u.val‖ₑ = ‖u‖ₑ := rfl

private def PairDensityBoundStatement (q N : ℕ) : Prop :=
  ∀ u : H2AsTorus N q, eLpNorm (periodicPairDensity (N := N) (q := q) (H2AsTorus.toL2As (N := N) (q := q) u)) 3
    (lebesgueTorus3.prod lebesgueTorus3) ≤ periodicPairDensityBound N * ‖u‖ₑ^2

set_option maxHeartbeats 1100000 in
private theorem periodicPairDensity_bound_succ {n q : ℕ} : PairDensityBoundStatement q (n+2) := by
  intro u
  let ψ := H2AsTorus.toL2As (N := n+2) (q := q) u
  let A := physicalPairMarginal (n := n) (q := q) (H2Torus3N.toL2 (N := n+2) (q := q) u.val)
  let d : ℝ := ((n+2 : ℕ) : ℝ) * ((n+1 : ℕ) : ℝ)
  have hh := periodicPairDensity_eq_scaled_marginal (n := n) (q := q) ψ
  have hψ : L2AsTorus.toL2 (N := n+2) (q := q) ψ = H2Torus3N.toL2 (N := n+2) (q := q) u.val := H2AsTorus.toL2_toL2As (N := n+2) (q := q) u
  have hopen : periodicPairDensity (N := n+2) (q := q) ψ = d • A :=
    hh.trans (congrArg (fun z : L2Torus3N (n+2) q => d • physicalPairMarginal (n := n) (q := q) z) hψ)
  have hnorm := H2AsTorus.eNorm_val (N := n+2) (q := q) u
  have h := (physicalPairMarginal_H2 (n := n) (q := q) u.val).trans_eq
    (congrArg (fun r : ℝ≥0∞ => physicalPairMarginalBound n * r^2) hnorm)
  let μ := lebesgueTorus3.prod lebesgueTorus3
  change eLpNorm (periodicPairDensity (N := n+2) (q := q) ψ) 3 μ ≤ (‖d‖ₑ * physicalPairMarginalBound n) * ‖u‖ₑ^2
  calc _ = eLpNorm (d • A) 3 μ := congrArg (fun f : Torus3 × Torus3 → ℝ => eLpNorm f 3 μ) hopen
       _ = ‖d‖ₑ * eLpNorm A 3 μ := eLpNorm_const_smul ..
       _ ≤ ‖d‖ₑ * (physicalPairMarginalBound n * ‖u‖ₑ^2) := mul_le_mul_right h _
       _ = _ := (mul_assoc _ _ _).symm

private theorem periodicPairDensity_bound (q : ℕ) : ∀ N, PairDensityBoundStatement q N
  | 0 | 1 => fun _ => (eLpNorm_zero (p := 3) (μ := lebesgueTorus3.prod lebesgueTorus3) (ε := ℝ)).le.trans bot_le
  | n+2 => periodicPairDensity_bound_succ (n := n) (q := q)

/-- The physical pair marginal of every order-two state lies in L³, with a
quadratic norm bound; the vacuum and one-particle marginals vanish. -/
theorem periodicPairDensity_memLp3 {N q : ℕ} (u : H2AsTorus N q) :
    MemLp (periodicPairDensity (N := N) (q := q) (H2AsTorus.toL2As (N := N) (q := q) u)) 3 (lebesgueTorus3.prod lebesgueTorus3) ∧
    eLpNorm (periodicPairDensity (N := N) (q := q) (H2AsTorus.toL2As (N := N) (q := q) u)) 3 (lebesgueTorus3.prod lebesgueTorus3) ≤
      periodicPairDensityBound N * ‖u‖ₑ^2 :=
  let h := periodicPairDensity_bound q N u
  ⟨h.trans_lt (ENNReal.mul_lt_top (periodicPairDensityBound_lt_top N) (ENNReal.pow_lt_top eNorm_lt_top)), h⟩

theorem inverseWeight_box_tail_sum (j t : ℕ) :
    ∑ k ∈ frequencyBox (j+t) \ frequencyBox j, (1+freqSq k)^(-2:ℝ) ≤
      216 * (1/2 : ℝ)^j * (∑ m ∈ Finset.range t, (1/2 : ℝ)^m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := inverseWeight_box_step (s := 2) (by norm_num) (j+t)
    have hg : fractionalGrowth 2 = 1/2 := by norm_num [fractionalGrowth, Real.rpow_neg_one]
    rw [hg, pow_add] at h
    have hj : frequencyBox j ⊆ frequencyBox (j+t) := frequencyBox_mono (by omega)
    have ht : frequencyBox (j+t) ⊆ frequencyBox (j+t+1) := frequencyBox_mono (by omega)
    let f := fun k => (1+freqSq k)^(-2:ℝ)
    have a := Finset.sum_sdiff (f := f) hj
    have b := Finset.sum_sdiff (f := f) ht
    have c := Finset.sum_sdiff (f := f) (hj.trans ht)
    rw [Finset.sum_range_succ]
    dsimp only [f] at a b c
    change ∑ k ∈ frequencyBox (j+t+1) \ frequencyBox j, _ ≤ _
    nlinarith

theorem inverseWeight_box_tail (j : ℕ) :
    ∑' k : {k : Fin 3 → ℤ // k ∉ frequencyBox j}, ((1+freqSq k)⁻¹)^2 ≤ 432 * (1/2:ℝ)^j := by
  classical
  have hs := summable_inverse_freqSq_sq.subtype (· ∉ frequencyBox j)
  apply hs.tsum_le_of_sum_le
  intro S
  let T := S.map (Function.Embedding.subtype _)
  obtain ⟨m,hm⟩ := frequencyBox_exhausts T
  have hT : T ⊆ frequencyBox (j+m) \ frequencyBox j := by
    intro k hk
    refine Finset.mem_sdiff.mpr ⟨frequencyBox_mono (by omega : m ≤ j+m) (hm hk), ?_⟩
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hk
    exact v.property
  have he (k) : (1+freqSq k)^(-2:ℝ) = ((1+freqSq k)⁻¹)^2 := by
    rw [Real.rpow_neg (by linarith [freqSq_nonneg k]), Real.rpow_two, inv_pow]
  have hgeom : ∑ i ∈ Finset.range m, (1/2:ℝ)^i ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    norm_num
    linarith [pow_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹) m]
  calc ∑ v ∈ S, _ = ∑ k ∈ T, ((1+freqSq k)⁻¹)^2 := by rw [Finset.sum_map]; rfl
       _ ≤ ∑ k ∈ frequencyBox (j+m) \ frequencyBox j, ((1+freqSq k)⁻¹)^2 :=
         Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)
       _ ≤ 216 * (1/2:ℝ)^j * ∑ i ∈ Finset.range m, (1/2:ℝ)^i := by
         simpa only [he] using inverseWeight_box_tail_sum j m
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 216*(1/2:ℝ)^j by positivity)]

/-- The outer Fourier cutoff at wavenumber `2^j` has uniform slice error
bounded by a constant times `(2^j)^(-1/2)` on the H² unit ball. -/
theorem H2Torus3N.slice_dyadic_tail {n q : ℕ} (u : H2Torus3N (n+1) q) (j : ℕ) :
    ∑' l : {l : Fin 3 → ℤ // l ∉ frequencyBox j}, ‖modeRow (H2Torus3N.toL2 (N := n+1) (q := q) u) l‖ ≤
      Real.sqrt (432 * (1/2:ℝ)^j) * ‖u‖ :=
  (H2Torus3N.tsum_modeRow_compl_le u (frequencyBox j)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (inverseWeight_box_tail j)) (norm_nonneg u))

end FormalChemPDE.Periodic
