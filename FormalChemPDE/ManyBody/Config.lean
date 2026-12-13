/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Particle coordinates, Lebesgue volume, and spin-valued wavefunctions -/

public section

noncomputable section

open MeasureTheory Set

namespace FormalChemPDE

abbrev Pos3 := EuclideanSpace ℝ (Fin 3)

abbrev Config (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin 3)

abbrev SpinSpace (N q : ℕ) := EuclideanSpace ℂ (Fin N → Fin q)

abbrev L2ManyBody (N q : ℕ) := Lp (SpinSpace N q) 2 (volume : Measure (Config N))

def particlePos {N : ℕ} (i : Fin N) : Config N →L[ℝ] Pos3 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun b : Fin 3 => PiLp.proj 2 _ (i, b))

@[simp] theorem particlePos_apply {N : ℕ} (i : Fin N) (X : Config N) (b : Fin 3) :
    particlePos i X b = X (i, b) := by rfl

namespace Config

private def blocks (n : ℕ) : Config n ≃ᵐ (Fin n → Fin 3 → ℝ) :=
  (MeasurableEquiv.toLp 2 _).symm.trans (MeasurableEquiv.curry _ _ _)

/-- Flattening nested coordinate arrays preserves product volume on rectangles. -/
private theorem blocks_preserving (n : ℕ) : MeasurePreserving (blocks n) := by
  let e := MeasurableEquiv.curry (Fin n) (Fin 3) ℝ
  have h : MeasurePreserving e.symm := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [e.symm.map_apply]
    change volume (Function.uncurry ⁻¹' univ.pi s) = _
    rw [← univ_prod_univ, uncurry_preimage_prod_pi, volume_pi_pi]
    simp_rw [volume_pi_pi, Fintype.prod_prod_type]
  exact h.symm.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)

/-- Extract particle `i` and retain the remaining particles in `Fin.succAbove` order. -/
def equivSplit {n : ℕ} (i : Fin (n + 1)) : Config (n + 1) ≃ᵐ Pos3 × Config n :=
  ((blocks (n + 1)).trans (MeasurableEquiv.piFinSuccAbove (fun _ => Fin 3 → ℝ) i)).trans
    ((MeasurableEquiv.toLp 2 _).prodCongr (blocks n).symm)

theorem volume_preserving_equivSplit {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (equivSplit i) volume (volume.prod volume) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).symm.prod
    (blocks_preserving n).symm).comp
    ((volume_preserving_piFinSuccAbove (fun _ => Fin 3 → ℝ) i).comp (blocks_preserving _))

@[simp] theorem equivSplit_fst {n : ℕ} (i : Fin (n + 1)) (X : Config (n + 1)) :
    (equivSplit i X).1 = particlePos i X := by rfl

@[simp] theorem equivSplit_snd_apply {n : ℕ} (i : Fin (n + 1)) (X : Config (n + 1))
    (j : Fin n) (b : Fin 3) : (equivSplit i X).2 (j, b) = X (i.succAbove j, b) := by rfl

/-- Integrating out the remaining particles respects almost-everywhere equality. -/
theorem ae_marginal_norm_sq_eq {n : ℕ} {E : Type*} [Norm E] (i : Fin (n+1))
    {f g : Config (n+1) → E} (h : f =ᵐ[volume] g) :
    ∀ᵐ x ∂volume, (∫ y, ‖f ((equivSplit i).symm (x,y))‖ ^ 2) =
      ∫ y, ‖g ((equivSplit i).symm (x,y))‖ ^ 2 := by
  filter_upwards [Measure.ae_ae_of_ae_prod ((volume_preserving_equivSplit i).symm.quasiMeasurePreserving.ae h)]
    with x hx using integral_congr_ae (hx.mono fun _ he => congrArg (fun v : E => ‖v‖ ^ 2) he)

end Config

theorem volume_particlePos_eq_const {N : ℕ} (i : Fin N) (c : Pos3) :
    volume {X : Config N | particlePos i X = c} = 0 := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    have hp := Config.volume_preserving_equivSplit i
    have h := hp.measure_preimage (s := {c} ×ˢ (univ : Set (Config n)))
      ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet
    simpa [Set.preimage, Measure.prod_prod] using h

theorem volume_particlePos_eq_particlePos {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    volume {X : Config N | particlePos i X = particlePos j X} = 0 := by
  let L := (particlePos i - particlePos j).toLinearMap
  have hker : (L.ker : Set (Config N)) = {X | particlePos i X = particlePos j X} := by
    ext X
    exact sub_eq_zero
  rw [← hker]
  apply Measure.addHaar_submodule
  intro ht
  have hmem : EuclideanSpace.single (i, (0 : Fin 3)) (1 : ℝ) ∈ L.ker := ht ▸ Submodule.mem_top
  rw [← SetLike.mem_coe, hker] at hmem
  have h := congrArg (fun x : Pos3 => x 0) hmem
  simp [EuclideanSpace.single, Ne.symm hij] at h

end FormalChemPDE
