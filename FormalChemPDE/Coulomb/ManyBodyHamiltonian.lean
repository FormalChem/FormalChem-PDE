/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.ManyBody.Antisymmetric
public import FormalChemPDE.ManyBody.SobolevL6
public import Mathlib.Data.Nat.Choose.Cast
public import FormalChemPDE.Coulomb.Hardy3D
public import FormalChemPDE.Coulomb.ClosedFormSelfAdjoint
import all FormalChemPDE.ManyBody.SobolevH1
import all FormalChemPDE.ManyBody.Antisymmetric

/-! # Continuous many-body Coulomb Hamiltonians on the antisymmetric subspace -/

public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace FormalChemPDE.Coulomb

variable {N q n M : ℕ}

private abbrev Form (N q : ℕ) := H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ

theorem h1As_norm_sq (u : H1As N q) :
    ‖u‖ ^ 2 = ‖H1As.toL2As u‖ ^ 2 + u.val.gradNormSq := u.val.norm_sq

private theorem grad_nonneg (u : H1As N q) : 0 ≤ u.val.gradNormSq :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def kineticForm (N q : ℕ) : H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  (1 / 2 : ℂ) • ∑ k : Fin N × Fin 3,
    let D := (SobolevH1.weakDeriv k).comp (H1As.toSobolevH1 (q := q))
    (ContinuousLinearMap.toSesqForm D).comp D

theorem kineticForm_apply (u v : H1As N q) :
    kineticForm N q u v = (1 / 2 : ℂ) * ∑ k : Fin N × Fin 3,
      ⟪SobolevH1.weakDeriv k u.val, SobolevH1.weakDeriv k v.val⟫_ℂ := by
  simp [kineticForm]

theorem kineticForm_symm (u v : H1As N q) :
    kineticForm N q v u = star (kineticForm N q u v) := by
  simp [kineticForm_apply, star_sum, inner_conj_symm]

theorem kineticForm_diag_re (u : H1As N q) :
    (kineticForm N q u u).re = (1 / 2 : ℝ) * u.val.gradNormSq := by
  simp [kineticForm_apply, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.re_sum,
    ← Complex.ofReal_pow, SobolevH1.gradNormSq]

private abbrev value (u : H1As N q) := H1As.toL2 u

private abbrev densityTerm (w : Config N → ℝ) (u : H1As N q) (X : Config N) :=
  w X * ‖value u X‖ ^ 2

private abbrev mixedTerm (w : Config N → ℝ) (u v : H1As N q) (X : Config N) :=
  (w X : ℂ) * ⟪value u X, value v X⟫_ℂ

private theorem mixed_le (w : Config N → ℝ) (u v : H1As N q) (X : Config N) :
    ‖mixedTerm w u v X‖ ≤ densityTerm (fun x => |w x|) u X +
      densityTerm (fun x => |w x|) v X := by
  simp only [mixedTerm, densityTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_inner_le_norm ..).trans ?_
  nlinarith [sq_nonneg (‖value u X‖ - ‖value v X‖), sq_nonneg ‖value u X‖, sq_nonneg ‖value v X‖]

private theorem mixed_integrable {w : Config N → ℝ} (hw : Measurable w)
    (hi : ∀ u : H1As N q, Integrable (densityTerm (fun x => |w x|) u)) (u v : H1As N q) :
    Integrable (mixedTerm w u v) := by
  apply ((hi u).add (hi v)).mono'
    ((Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (value u)).inner (Lp.aestronglyMeasurable (value v))))
  exact .of_forall (mixed_le w u v)

private theorem integral_symm (w : Config N → ℝ) (u v : H1As N q) :
    (∫ X, mixedTerm w v u X) = star (∫ X, mixedTerm w u v X) := by
  rw [Complex.star_def, ← integral_conj]
  simp only [mixedTerm, map_mul, Complex.conj_ofReal, inner_conj_symm]

private def weightedLinear (w : Config N → ℝ)
    (hi : ∀ u v : H1As N q, Integrable (mixedTerm w u v)) :
    H1As N q →ₗ⋆[ℂ] H1As N q →ₗ[ℂ] ℂ := by
  let F := fun u v : H1As N q => ∫ X, mixedTerm w u v X
  have hadd (u v z : H1As N q) : F u (v + z) = F u v + F u z := by
    change (∫ X, mixedTerm w u (v+z) X) = _
    rw [← integral_add (hi u v) (hi u z)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (value v) (value z)] with X hX
    simp only [mixedTerm, value, map_add, hX, Pi.add_apply, inner_add_right, mul_add]
  have hsmul (c : ℂ) (u v : H1As N q) : F u (c • v) = c * F u v := by
    change (∫ X, mixedTerm w u (c • v) X) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (value v)] with X hX
    simp only [mixedTerm, value, map_smul, hX, Pi.smul_apply, inner_smul_right]
    ring
  refine LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) F ?_ ?_ hadd hsmul
  · intro u v z
    calc F (u+v) z = star (F z (u+v)) := integral_symm ..
         _ = F u z + F v z := by rw [hadd, star_add, ← integral_symm w z u, ← integral_symm w z v]
  · intro c u v
    calc F (c • u) v = star (F v (c • u)) := integral_symm ..
         _ = (starRingEnd ℂ) c • F u v := by
           rw [hsmul, star_mul', ← integral_symm w v u]; rfl

set_option maxHeartbeats 800000 in
private def weightedForm (w : Config N → ℝ)
    (hi : ∀ u v : H1As N q, Integrable (mixedTerm w u v))
    (hd : ∀ u : H1As N q, Integrable (densityTerm (fun X => |w X|) u))
    {C : ℝ} (hb : ∀ u : H1As N q, (∫ X, densityTerm (fun X => |w X|) u X) ≤ C * ‖u‖^2) :
    Form N q := by
  let B := weightedLinear w hi
  apply B.mkContinuous₂ (2 * C)
  intro u v
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  let a : ℂ := (‖u‖⁻¹ : ℝ)
  let b : ℂ := (‖v‖⁻¹ : ℝ)
  have hunit (y z : H1As N q) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) : ‖B y z‖ ≤ 2*C := by
    calc ‖B y z‖ ≤ ∫ X, ‖mixedTerm w y z X‖ := norm_integral_le_integral_norm _
         _ ≤ _ := integral_mono (hi y z).norm ((hd y).add (hd z)) (mixed_le w y z)
         _ = _ := integral_add (hd y) (hd z)
         _ ≤ 2*C := by simpa only [hy, hz, one_pow, mul_one, two_mul] using add_le_add (hb y) (hb z)
  have h := hunit (a • u) (b • v) (by simp [a, norm_smul, hu]) (by simp [b, norm_smul, hv])
  simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, norm_smul, RCLike.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, a, b] at h
  have hup := norm_pos_iff.mpr hu
  have hvp := norm_pos_iff.mpr hv
  field_simp [hup.ne', hvp.ne'] at h
  linarith


private theorem weightedForm_apply (w : Config N → ℝ) (hi hd) {C : ℝ} (hb) (u v : H1As N q) :
    weightedForm w hi hd (C := C) hb u v = ∫ X, mixedTerm w u v X := by rfl

private theorem integral_diag (w : Config N → ℝ) (u : H1As N q) :
    (∫ X, mixedTerm w u u X) = ((∫ X, densityTerm w u X : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact .of_forall fun X => by
    simp [mixedTerm, densityTerm, inner_self_eq_norm_sq_to_K]

private abbrev pairWeight (i j : Fin N) (X : Config N) := ‖particlePos i X - particlePos j X‖⁻¹

private theorem particleGrad_le (u : H1As N q) (i : Fin N) :
    u.val.particleGradNormSq i ≤ u.val.gradNormSq := by
  rw [SobolevH1.gradNormSq_eq_sum_particleGradNormSq]
  apply Finset.single_le_sum (f := fun j => u.val.particleGradNormSq j) _ (Finset.mem_univ i)
  exact fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private def pairForm (i j : Fin N) : Form N q :=
  if h : i = j then 0 else
    weightedForm (pairWeight i j)
      (fun u v => by
        change Integrable (fun X => (↑(‖particlePos i X - particlePos j X‖⁻¹) : ℂ) * ⟪u.val.toL2 X, v.val.toL2 X⟫_ℂ)
        simpa only [Complex.real_smul] using coulomb_pair_inner_integrable u.val v.val h)
      (fun u => by
        change Integrable (fun X => |‖particlePos i X - particlePos j X‖⁻¹| * ‖u.val.toL2 X‖^2)
        simpa only [abs_inv, abs_norm] using coulomb_pair_integrable u.val h)
      (C := 1) (fun u => by
        simp only [densityTerm, pairWeight, abs_inv, abs_norm, value, H1As.toL2_apply, one_mul]
        have hpair := coulomb_pair_eps_bound u.val h (ε := 1) zero_lt_one
        rw [h1As_norm_sq]
        change _ ≤ ‖SobolevH1.toL2 u.val‖ ^ 2 + _
        simp only [inv_one, one_mul] at hpair
        linarith [particleGrad_le u i, particleGrad_le u j])

private theorem pairForm_apply (i j : Fin N) (u v : H1As N q) :
    pairForm i j u v = ∫ X, mixedTerm (pairWeight i j) u v X := by
  by_cases h : i = j
  · subst j
    simp [pairForm, mixedTerm, pairWeight]
  · simp only [pairForm, dite_eq_right h, weightedForm_apply]

def repulsionForm (N q : ℕ) : H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, pairForm i j

theorem repulsionForm_apply (u v : H1As N q) :
    repulsionForm N q u v = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, (↑(‖particlePos i X - particlePos j X‖⁻¹) : ℂ) *
        ⟪u.val.toL2 X, v.val.toL2 X⟫_ℂ := by
  simp [repulsionForm, pairForm_apply, mixedTerm, pairWeight, value]

theorem repulsionForm_symm (u v : H1As N q) :
    repulsionForm N q v u = star (repulsionForm N q u v) := by
  simp only [repulsionForm, sum_apply, pairForm_apply, star_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => integral_symm _ u v

theorem repulsionForm_diag_re (u : H1As N q) :
    (repulsionForm N q u u).re = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      ∫ X, ‖particlePos i X - particlePos j X‖⁻¹ * ‖u.val.toL2 X‖^2 := by
  simp only [repulsionForm, sum_apply, pairForm_apply, integral_diag, Complex.re_sum,
    Complex.ofReal_re, densityTerm, pairWeight, value, H1As.toL2_apply]

theorem repulsionForm_diag_re_nonneg (u : H1As N q) : 0 ≤ (repulsionForm N q u u).re := by
  rw [repulsionForm_diag_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

theorem repulsionForm_diag_re_le_sharp (u : H1As N q) :
    (repulsionForm N q u u).re ≤ (((N - 1 : ℕ) : ℝ) / 2) * u.val.gradNormSq +
      (Nat.choose N 2 : ℝ) * ‖H1As.toL2As u‖ ^ 2 := by
  rw [repulsionForm_diag_re]
  exact coulomb_repulsion_form_bound_sharp u.val

theorem repulsionForm_diag_re_le (u : H1As N q) :
    (repulsionForm N q u u).re ≤ ((N - 1 : ℕ) : ℝ) * u.val.gradNormSq +
      (Nat.choose N 2 : ℝ) * ‖H1As.toL2As u‖ ^ 2 := by
  rw [repulsionForm_diag_re]
  exact coulomb_repulsion_form_bound u.val

private theorem form_norm_le (B : Form N q) (u v : H1As N q) :
    ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
  (B u |>.le_opNorm v).trans (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v))

/-- Infinitesimally form-bounded real one-body potentials. -/
structure FormBoundedPotential (N q : ℕ) where
  pot : Pos3 → ℝ
  measurable : Measurable pot
  integrable_inner : ∀ (u v : H1As N q) (j : Fin N), Integrable
    (fun X => (pot (particlePos j X) : ℂ) * ⟪u.val.toL2 X, v.val.toL2 X⟫_ℂ) volume
  integrable_norm_sq : ∀ (u : H1As N q) (j : Fin N), Integrable
    (fun X => |pot (particlePos j X)| * ‖u.val.toL2 X‖ ^ 2) volume
  infinitesimal_bound : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1As N q,
    (∑ j : Fin N, ∫ X, |pot (particlePos j X)| * ‖u.val.toL2 X‖ ^ 2) ≤
      η * u.val.gradNormSq + C * ‖H1As.toL2As u‖ ^ 2

/-- A single relative bound below the kinetic coefficient suffices for closedness. -/
structure FixedRelBoundPotential (N q : ℕ) where
  pot : Pos3 → ℝ
  integrable_inner : ∀ (u v : H1As N q) (j : Fin N), Integrable
    (fun X => (pot (particlePos j X) : ℂ) * ⟪H1As.toL2 u X, H1As.toL2 v X⟫_ℂ) volume
  integrable_norm_sq : ∀ (u : H1As N q) (j : Fin N), Integrable
    (fun X => |pot (particlePos j X)| * ‖H1As.toL2 u X‖ ^ 2) volume
  a : ℝ
  ha_nonneg : 0 ≤ a
  ha_lt : a < 1 / 2
  C : ℝ
  hC_nonneg : 0 ≤ C
  relBound : ∀ u : H1As N q,
    (∑ j : Fin N, ∫ X, |pot (particlePos j X)| * ‖H1As.toL2 u X‖ ^ 2) ≤
      a * u.val.gradNormSq + C * ‖H1As.toL2As u‖ ^ 2

def FormBoundedPotential.toFixedRelBound (v : FormBoundedPotential N q) {a : ℝ}
    (ha_pos : 0 < a) (ha_lt : a < 1 / 2) : FixedRelBoundPotential N q where
  pot := v.pot
  integrable_inner := v.integrable_inner
  integrable_norm_sq := v.integrable_norm_sq
  a := a
  ha_nonneg := ha_pos.le
  ha_lt := ha_lt
  C := (v.infinitesimal_bound a ha_pos).choose
  hC_nonneg := (v.infinitesimal_bound a ha_pos).choose_spec.1
  relBound := (v.infinitesimal_bound a ha_pos).choose_spec.2

private abbrev quarterBound (v : FormBoundedPotential N q) :=
  v.toFixedRelBound (a := 1/4) (by norm_num) (by norm_num)

namespace FormBoundedPotential

variable (v : FormBoundedPotential N q)

/-- The diagonal integral with absolute values controls the signed potential. -/
@[expose] def absMass (u : H1As N q) : ℝ :=
  ∑ j : Fin N, ∫ X, |v.pot (particlePos j X)| * ‖u.val.toL2 X‖ ^ 2

@[expose] def RelBound (η C : ℝ) : Prop := ∀ u : H1As N q,
  v.absMass u ≤ η * u.val.gradNormSq + C * ‖H1As.toL2As u‖ ^ 2

theorem integrable_signed (u : H1As N q) (j : Fin N) :
    Integrable (fun X => v.pot (particlePos j X) * ‖u.val.toL2 X‖ ^ 2) := by
  apply (v.integrable_norm_sq u j).mono'
    ((v.measurable.comp (particlePos j).measurable).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.val.toL2).norm.pow 2))
  exact .of_forall fun X => by simp [Real.norm_eq_abs]

end FormBoundedPotential

namespace FixedRelBoundPotential

variable (v : FixedRelBoundPotential N q)

private theorem coord_bound (j : Fin N) (u : H1As N q) :
    (∫ X, |v.pot (particlePos j X)| * ‖u.val.toL2 X‖^2) ≤ max v.a v.C * ‖u‖^2 := by
  apply (Finset.single_le_sum (f := fun i : Fin N => ∫ X, |v.pot (particlePos i X)| * ‖u.val.toL2 X‖^2)
    (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_univ j)).trans
  apply (v.relBound u).trans
  rw [h1As_norm_sq, mul_add, add_comm (max v.a v.C * ‖H1As.toL2As u‖^2)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (grad_nonneg u))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private def coordForm (j : Fin N) : Form N q :=
  weightedForm (fun X => v.pot (particlePos j X)) (fun u z => v.integrable_inner u z j)
    (fun u => v.integrable_norm_sq u j) (v.coord_bound j)

end FixedRelBoundPotential

def oneBodyFormOfFixedBound (v : FixedRelBoundPotential N q) : H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  ∑ j : Fin N, v.coordForm j

theorem oneBodyFormOfFixedBound_apply (v : FixedRelBoundPotential N q) (u z : H1As N q) :
    oneBodyFormOfFixedBound v u z = ∑ j : Fin N, ∫ X, (v.pot (particlePos j X) : ℂ) *
      ⟪u.val.toL2 X, z.val.toL2 X⟫_ℂ := by
  simp only [oneBodyFormOfFixedBound, sum_apply]
  rfl

theorem oneBodyFormOfFixedBound_symm (v : FixedRelBoundPotential N q) (u z : H1As N q) :
    oneBodyFormOfFixedBound v z u = star (oneBodyFormOfFixedBound v u z) := by
  simp only [oneBodyFormOfFixedBound, sum_apply, star_sum]
  exact Finset.sum_congr rfl fun j _ => integral_symm _ u z

theorem oneBodyFormOfFixedBound_diag_re (v : FixedRelBoundPotential N q) (u : H1As N q) :
    (oneBodyFormOfFixedBound v u u).re = ∑ j : Fin N, ∫ X, v.pot (particlePos j X) * ‖u.val.toL2 X‖^2 := by
  rw [oneBodyFormOfFixedBound_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (integral_diag (fun X => v.pot (particlePos j X)) u)

def oneBodyForm (v : FormBoundedPotential N q) : H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  oneBodyFormOfFixedBound (quarterBound v)

theorem oneBodyForm_apply (v : FormBoundedPotential N q) (u z : H1As N q) :
    oneBodyForm v u z = ∑ j : Fin N, ∫ X, (v.pot (particlePos j X) : ℂ) *
      ⟪u.val.toL2 X, z.val.toL2 X⟫_ℂ :=
  oneBodyFormOfFixedBound_apply (quarterBound v) u z

theorem oneBodyForm_symm (v : FormBoundedPotential N q) (u z : H1As N q) :
    oneBodyForm v z u = star (oneBodyForm v u z) :=
  oneBodyFormOfFixedBound_symm (quarterBound v) u z

theorem oneBodyForm_diag_re (v : FormBoundedPotential N q) (u : H1As N q) :
    (oneBodyForm v u u).re = ∑ j : Fin N, ∫ X, v.pot (particlePos j X) * ‖u.val.toL2 X‖^2 :=
  oneBodyFormOfFixedBound_diag_re (quarterBound v) u

theorem oneBodyForm_density_pairing (v : FormBoundedPotential (n+1) q) (u : H1As (n+1) q) :
    (oneBodyForm v u u).re = ∫ x, v.pot x * marginalDensityFun (H1As.toL2As u) x := by
  rw [oneBodyForm_diag_re]
  exact (oneBodyPotential_pairing_eq_density_integral (H1As.toL2As u) v.pot v.measurable
    (v.integrable_signed u)).2


namespace FormBoundedPotential

private theorem abs_integrable {w : Config N → ℝ} {u : H1As N q}
    (hi : Integrable (mixedTerm w u u)) : Integrable (densityTerm (fun X => |w X|) u) := by
  apply hi.norm.congr
  exact .of_forall fun X => by simp [mixedTerm, densityTerm, inner_self_eq_norm_sq_to_K]

private def ofMixed (p : Pos3 → ℝ) (hm : Measurable p)
    (hi : ∀ (u z : H1As N q) (j : Fin N), Integrable (mixedTerm (p ∘ particlePos j) u z))
    (hb : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1As N q,
      (∑ j : Fin N, ∫ X, |p (particlePos j X)| * ‖u.val.toL2 X‖ ^ 2) ≤
        η * u.val.gradNormSq + C * ‖H1As.toL2As u‖ ^ 2) : FormBoundedPotential N q where
  pot := p
  measurable := hm
  integrable_inner := hi
  integrable_norm_sq := fun u j => abs_integrable (hi u u j)
  infinitesimal_bound := hb

def ofPotentialSpaceV (n q : ℕ) (h : PotentialSpaceV) : FormBoundedPotential (n+1) q :=
  ofMixed h h.val.stronglyMeasurable.measurable
    (fun u z j => integrable_potential_inner h u.val z.val j) fun η hη => by
      obtain ⟨C, hC, hb⟩ := potential_L32_Linfty_infinitesimal_form_bound n q h hη
      exact ⟨C, hC, fun u => hb u.val⟩

@[simp] theorem ofPotentialSpaceV_pot (h : PotentialSpaceV) (x : Pos3) :
    (ofPotentialSpaceV n q h).pot x = h x := by rfl

/-- Pulling one-body potentials back along a particle coordinate preserves a.e. equality. -/
private theorem particle_quasi (j : Fin N) : QuasiMeasurePreserving (particlePos j) volume volume := by
  cases N with
  | zero => exact j.elim0
  | succ n =>
    simpa [Function.comp_def] using Measure.quasiMeasurePreserving_fst.comp
      (Config.volume_preserving_equivSplit j).quasiMeasurePreserving

private theorem bound_top_coord {d : Pos3 → ℝ} (hm : Measurable d) (hd : MemLp d ⊤ volume)
    (u : H1As N q) (j : Fin N) :
    Integrable (densityTerm (fun X => |d (particlePos j X)|) u) ∧
      (∫ X, |d (particlePos j X)| * ‖u.val.toL2 X‖^2) ≤ lpNorm d ⊤ volume * ‖H1As.toL2As u‖^2 := by
  have hdom := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (value u))).mp
    (Lp.memLp (value u))).const_mul (lpNorm d ⊤ volume)
  have hle : ∀ᵐ X ∂volume, |d (particlePos j X)| * ‖value u X‖^2 ≤
      lpNorm d ⊤ volume * ‖value u X‖^2 :=
    ((particle_quasi j).ae (ae_le_lpNorm_exponent_top hd)).mono fun X hx =>
      mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hi : Integrable (densityTerm (fun X => |d (particlePos j X)|) u) :=
    hdom.mono' ((hm.comp (particlePos j).measurable).norm.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (value u)).norm.pow 2)) (by simpa [densityTerm, Real.norm_eq_abs] using hle)
  refine ⟨hi, (integral_mono_ae hi hdom hle).trans_eq ?_⟩
  rw [integral_const_mul]
  congr 1
  change (∫ X, ‖value u X‖^2) = ‖value u‖^2
  rw [← real_inner_self_eq_norm_sq (value u), L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

def ofBounded (N q : ℕ) (d : Pos3 → ℝ) (hm : Measurable d) (hd : MemLp d ⊤ volume) :
    FormBoundedPotential N q :=
  ofMixed d hm (fun u z j => mixed_integrable (hm.comp (particlePos j).measurable)
    (fun y => (bound_top_coord hm hd y j).1) u z) fun η hη => by
      refine ⟨N * lpNorm d ⊤ volume, mul_nonneg (Nat.cast_nonneg _) lpNorm_nonneg, fun u => ?_⟩
      have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => (bound_top_coord hm hd u j).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at h
      linarith [mul_nonneg hη.le (grad_nonneg u)]

@[simp] theorem ofBounded_pot (N q : ℕ) (d : Pos3 → ℝ) (hm hd) :
    (ofBounded N q d hm hd).pot = d := by rfl

theorem ofBounded_relBound_zero (N q : ℕ) (d : Pos3 → ℝ) (hm : Measurable d) (hd : MemLp d ⊤ volume) :
    (ofBounded N q d hm hd).RelBound 0 (N * lpNorm d ⊤ volume) := by
  intro u
  simpa only [absMass, ofBounded_pot, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => (bound_top_coord hm hd u j).2)

def add (v w : FormBoundedPotential N q) : FormBoundedPotential N q := by
  let p := fun x => v.pot x + w.pot x
  have hi (u z : H1As N q) (j : Fin N) : Integrable (mixedTerm (p ∘ particlePos j) u z) := by
    apply ((v.integrable_inner u z j).add (w.integrable_inner u z j)).congr
    exact .of_forall fun X => by simp [p, mixedTerm, value, add_mul]
  refine ofMixed p (v.measurable.add w.measurable) hi fun η hη => ?_
  obtain ⟨A, hA, ha⟩ := v.infinitesimal_bound (η/2) (half_pos hη)
  obtain ⟨B, hB, hb⟩ := w.infinitesimal_bound (η/2) (half_pos hη)
  refine ⟨A+B, add_nonneg hA hB, fun u => ?_⟩
  have hj (j : Fin N) : (∫ X, |p (particlePos j X)| * ‖u.val.toL2 X‖^2) ≤
      (∫ X, |v.pot (particlePos j X)| * ‖u.val.toL2 X‖^2) +
      ∫ X, |w.pot (particlePos j X)| * ‖u.val.toL2 X‖^2 := by
    rw [← integral_add (v.integrable_norm_sq u j) (w.integrable_norm_sq u j)]
    apply integral_mono (abs_integrable (hi u u j)) ((v.integrable_norm_sq u j).add (w.integrable_norm_sq u j))
    intro X
    simp only [densityTerm, Function.comp_apply, value, H1As.toL2_apply, Pi.add_apply, p, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (sq_nonneg _)
  have H := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j
  rw [Finset.sum_add_distrib] at H
  linarith [ha u, hb u]

@[simp] theorem add_pot (v w : FormBoundedPotential N q) (x : Pos3) :
    (v.add w).pot x = v.pot x + w.pot x := by rfl

def smul (c : ℝ) (v : FormBoundedPotential N q) : FormBoundedPotential N q :=
  ofMixed (fun x => c * v.pot x) (measurable_const.mul v.measurable)
    (fun u z j => by
      apply ((v.integrable_inner u z j).const_mul (c : ℂ)).congr
      exact .of_forall fun X => by simp [mixedTerm, value, mul_assoc]) fun η hη => by
      by_cases hc : c = 0
      · subst c
        exact ⟨0, le_rfl, fun u => by simp [mul_nonneg hη.le (grad_nonneg u)]⟩
      have hp := abs_pos.mpr hc
      obtain ⟨C, hC, h⟩ := v.infinitesimal_bound (η / |c|) (div_pos hη hp)
      refine ⟨|c| * C, mul_nonneg hp.le hC, fun u => ?_⟩
      simp only [abs_mul, mul_assoc, integral_const_mul, ← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (h u) hp.le).trans_eq
      rw [mul_add, ← mul_assoc, show |c| * (η / |c|) = η by field_simp]

@[simp] theorem smul_pot (c : ℝ) (v : FormBoundedPotential N q) (x : Pos3) :
    (v.smul c).pot x = c * v.pot x := by rfl

/-- The pointwise multi-center potential, with Lean's totalized inverse at the nuclei. -/
@[expose] def nuclearPotential (Z : Fin M → ℝ) (R : Fin M → Pos3) (x : Pos3) : ℝ :=
  -(∑ a, Z a * ‖x - R a‖⁻¹)

private theorem nuclear_mixed (Z : Fin M → ℝ) (R : Fin M → Pos3) (u z : H1As N q) (j : Fin N) :
    Integrable (mixedTerm (nuclearPotential Z R ∘ particlePos j) u z) := by
  have hi (a : Fin M) := (coulomb_single_inner_integrable u.val z.val j (R a)).const_mul (Z a : ℂ)
  apply (integrable_finsetSum Finset.univ (fun a _ => hi a)).neg.congr
  exact .of_forall fun X => by
    simp [mixedTerm, nuclearPotential, Finset.sum_mul, mul_assoc, Complex.real_smul, value]

private theorem nuclear_abs_bound (Z : Fin M → ℝ) (R : Fin M → Pos3) (u : H1As N q) (j : Fin N) :
    (∫ X, |nuclearPotential Z R (particlePos j X)| * ‖u.val.toL2 X‖^2) ≤
      ∑ a, |Z a| * ∫ X, ‖particlePos j X - R a‖⁻¹ * ‖u.val.toL2 X‖^2 := by
  have hi (a : Fin M) := (coulomb_single_integrable u.val j (R a)).const_mul |Z a|
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun a _ => hi a)]
  apply integral_mono (abs_integrable (nuclear_mixed Z R u u j))
    (integrable_finsetSum Finset.univ (fun a _ => hi a))
  intro X
  simp only [densityTerm, Function.comp_apply, value, H1As.toL2_apply, nuclearPotential, abs_neg]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [abs_mul, abs_inv, abs_norm] using
    Finset.abs_sum_le_sum_abs (fun a => Z a * ‖particlePos j X - R a‖⁻¹) Finset.univ

def nuclearCoulomb (Z : Fin M → ℝ) (R : Fin M → Pos3) : FormBoundedPotential N q :=
  ofMixed (nuclearPotential Z R) (by unfold nuclearPotential; fun_prop) (nuclear_mixed Z R)
    fun η hη => ⟨N * (∑ a, |Z a|)^2 / η, by positivity, fun u =>
      (Finset.sum_le_sum (fun j _ => nuclear_abs_bound Z R u j)).trans (nuclear_attraction_eps_bound u.val Z R hη)⟩

@[simp] theorem nuclearCoulomb_pot (Z : Fin M → ℝ) (R : Fin M → Pos3) (x : Pos3) :
    (nuclearCoulomb (N := N) (q := q) Z R).pot x = -(∑ a, Z a * ‖x-R a‖⁻¹) := by rfl

theorem nuclearCoulomb_relBound (Z : Fin M → ℝ) (R : Fin M → Pos3) {η : ℝ} (hη : 0 < η) :
    (nuclearCoulomb (N := N) (q := q) Z R).RelBound η (N * (∑ a, |Z a|)^2 / η) :=
  fun u => (Finset.sum_le_sum (fun j _ => nuclear_abs_bound Z R u j)).trans
    (nuclear_attraction_eps_bound u.val Z R hη)

theorem nuclearCoulomb_quarter_bound (Z : Fin M → ℝ) (R : Fin M → Pos3) :
    (nuclearCoulomb (N := N) (q := q) Z R).RelBound (1/4) (4 * N * (∑ a, |Z a|)^2) :=
  fun u => (Finset.sum_le_sum (fun j _ => nuclear_abs_bound Z R u j)).trans
    (nuclear_attraction_quarter_bound u.val Z R)

end FormBoundedPotential


/-- The sharp diagonal repulsion estimate also controls mixed matrix elements. -/
theorem repulsionForm_cauchy_schwarz (u z : H1As N q) :
    ‖repulsionForm N q u z‖ ^ 2 ≤ (repulsionForm N q u u).re * (repulsionForm N q z z).re := by
  let B := repulsionForm N q
  let core : PreInnerProductSpace.Core ℂ (H1As N q) := {
    inner := fun u z => B u z
    conj_inner_symm := fun u z => (repulsionForm_symm z u).symm
    re_inner_nonneg := repulsionForm_diag_re_nonneg
    add_left := fun u z t => by simp
    smul_left := fun u z r => by simp }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (H1As N q) _ _ _ core u z
  change ‖B u z‖ * ‖B z u‖ ≤ (B u u).re * (B z z).re at h
  simpa only [B, repulsionForm_symm u z, norm_star, sq] using h

theorem repulsionForm_norm_le (u z : H1As N q) :
    ‖repulsionForm N q u z‖ ≤ max (((N - 1 : ℕ) : ℝ) / 2) (Nat.choose N 2 : ℝ) * ‖u‖ * ‖z‖ := by
  let K := max (((N - 1 : ℕ) : ℝ) / 2) (Nat.choose N 2 : ℝ)
  have hk : 0 ≤ K := le_trans (by positivity : (0:ℝ) ≤ (Nat.choose N 2 : ℝ)) (le_max_right _ _)
  have hd (x : H1As N q) : (repulsionForm N q x x).re ≤ K * ‖x‖^2 := by
    apply (repulsionForm_diag_re_le_sharp x).trans
    rw [h1As_norm_sq, add_comm (‖H1As.toL2As x‖^2), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (grad_nonneg x))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hk (norm_nonneg _)) (norm_nonneg _))).mp
  apply (repulsionForm_cauchy_schwarz u z).trans
  apply (mul_le_mul (hd u) (hd z) (repulsionForm_diag_re_nonneg z) (mul_nonneg hk (sq_nonneg _))).trans_eq
  ring

theorem oneBodyFormOfFixedBound_abs_diag_re_le (v : FixedRelBoundPotential N q) (u : H1As N q) :
    |(oneBodyFormOfFixedBound v u u).re| ≤ ∑ j : Fin N, ∫ X, |v.pot (particlePos j X)| * ‖H1As.toL2 u X‖^2 := by
  rw [oneBodyFormOfFixedBound_diag_re]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  apply (abs_integral_le_integral_abs (μ := volume)
    (f := fun X => v.pot (particlePos j X) * ‖u.val.toL2 X‖^2)).trans_eq
  apply integral_congr_ae
  have habs (a r : ℝ) : |a * r^2| = |a| * r^2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact .of_forall fun X => habs (v.pot (particlePos j X)) ‖u.val.toL2 X‖

set_option maxHeartbeats 1000000

@[expose] def manyBodyFormOfFixedBound (v : FixedRelBoundPotential N q) (lam : ℝ) :
    H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  kineticForm N q + oneBodyFormOfFixedBound v + (lam : ℂ) • repulsionForm N q

theorem manyBodyFormOfFixedBound_apply (v : FixedRelBoundPotential N q) (lam : ℝ) (u z : H1As N q) :
    manyBodyFormOfFixedBound v lam u z = kineticForm N q u z + oneBodyFormOfFixedBound v u z +
      (lam : ℂ) * repulsionForm N q u z := by
  rfl

theorem manyBodyFormOfFixedBound_symm (v : FixedRelBoundPotential N q) (lam : ℝ) (u z : H1As N q) :
    manyBodyFormOfFixedBound v lam z u = star (manyBodyFormOfFixedBound v lam u z) := by
  simp only [manyBodyFormOfFixedBound_apply, kineticForm_symm u z, oneBodyFormOfFixedBound_symm v u z,
    repulsionForm_symm u z]
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal]

theorem manyBodyFormOfFixedBound_diag_re (v : FixedRelBoundPotential N q) (lam : ℝ) (u : H1As N q) :
    (manyBodyFormOfFixedBound v lam u u).re = (1/2 : ℝ) * u.val.gradNormSq +
      (oneBodyFormOfFixedBound v u u).re + lam * (repulsionForm N q u u).re := by
  simp [manyBodyFormOfFixedBound_apply, kineticForm_diag_re]

private theorem fixed_lower_of_bound (v : FixedRelBoundPotential N q) {lam η C : ℝ}
    (hlam : 0 ≤ lam) (u : H1As N q)
    (hb : |(oneBodyFormOfFixedBound v u u).re| ≤ η * u.val.gradNormSq + C * ‖H1As.toL2As u‖^2) :
    (1/2 - η) * u.val.gradNormSq - C * ‖H1As.toL2As u‖^2 ≤ (manyBodyFormOfFixedBound v lam u u).re := by
  rw [manyBodyFormOfFixedBound_diag_re]
  linarith [(abs_le.mp hb).1,
    mul_nonneg hlam (repulsionForm_diag_re_nonneg u)]

theorem manyBodyFormOfFixedBound_lower (v : FixedRelBoundPotential N q) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : H1As N q) :
    (1/2 - v.a) * u.val.gradNormSq - v.C * ‖H1As.toL2As u‖^2 ≤ (manyBodyFormOfFixedBound v lam u u).re :=
  fixed_lower_of_bound v hlam u ((oneBodyFormOfFixedBound_abs_diag_re_le v u).trans (v.relBound u))

private theorem fixed_upper_of_bound (v : FixedRelBoundPotential N q) {lam η C : ℝ}
    (hlam : 0 ≤ lam) (u : H1As N q)
    (hb : |(oneBodyFormOfFixedBound v u u).re| ≤ η * u.val.gradNormSq + C * ‖H1As.toL2As u‖^2) :
    (manyBodyFormOfFixedBound v lam u u).re ≤
      (1/2 + η + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
      (C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2 := by
  rw [manyBodyFormOfFixedBound_diag_re]
  linarith [(abs_le.mp hb).2,
    mul_le_mul_of_nonneg_left (repulsionForm_diag_re_le_sharp u) hlam]

theorem manyBodyFormOfFixedBound_upper (v : FixedRelBoundPotential N q) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : H1As N q) :
    (manyBodyFormOfFixedBound v lam u u).re ≤
      (1/2 + v.a + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
      (v.C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2 :=
  fixed_upper_of_bound v hlam u ((oneBodyFormOfFixedBound_abs_diag_re_le v u).trans (v.relBound u))

theorem oneBodyForm_abs_diag_re_le (v : FormBoundedPotential N q) (u : H1As N q) :
    |(oneBodyForm v u u).re| ≤ v.absMass u :=
  oneBodyFormOfFixedBound_abs_diag_re_le (quarterBound v) u

@[expose] def manyBodyForm (v : FormBoundedPotential N q) (lam : ℝ) :
    H1As N q →L⋆[ℂ] H1As N q →L[ℂ] ℂ :=
  kineticForm N q + oneBodyForm v + (lam : ℂ) • repulsionForm N q

abbrev manyBodyCoulombForm (v : FormBoundedPotential N q) (lam : ℝ) := manyBodyForm v lam

theorem manyBodyForm_apply (v : FormBoundedPotential N q) (lam : ℝ) (u z : H1As N q) :
    manyBodyForm v lam u z = kineticForm N q u z + oneBodyForm v u z + (lam : ℂ) * repulsionForm N q u z :=
  manyBodyFormOfFixedBound_apply (quarterBound v) lam u z

theorem manyBodyForm_symm (v : FormBoundedPotential N q) (lam : ℝ) (u z : H1As N q) :
    manyBodyForm v lam z u = star (manyBodyForm v lam u z) :=
  manyBodyFormOfFixedBound_symm (quarterBound v) lam u z

theorem manyBodyForm_diag_re (v : FormBoundedPotential N q) (lam : ℝ) (u : H1As N q) :
    (manyBodyForm v lam u u).re = (1/2 : ℝ) * u.val.gradNormSq +
      (oneBodyForm v u u).re + lam * (repulsionForm N q u u).re :=
  manyBodyFormOfFixedBound_diag_re (quarterBound v) lam u

theorem manyBodyForm_lower_of_bound (v : FormBoundedPotential N q) {lam η C : ℝ}
    (hlam : 0 ≤ lam) (hb : v.RelBound η C) (u : H1As N q) :
    (1/2 - η) * u.val.gradNormSq - C * ‖H1As.toL2As u‖^2 ≤ (manyBodyForm v lam u u).re :=
  fixed_lower_of_bound (quarterBound v) hlam u ((oneBodyForm_abs_diag_re_le v u).trans (hb u))

theorem manyBodyForm_upper_of_bound (v : FormBoundedPotential N q) {lam η C : ℝ}
    (hlam : 0 ≤ lam) (hb : v.RelBound η C) (u : H1As N q) :
    (manyBodyForm v lam u u).re ≤
      (1/2 + η + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
      (C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2 :=
  fixed_upper_of_bound (quarterBound v) hlam u ((oneBodyForm_abs_diag_re_le v u).trans (hb u))

theorem manyBodyForm_bounds (v : FormBoundedPotential N q) {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1As N q,
      (1/2 - η) * u.val.gradNormSq - C * ‖H1As.toL2As u‖^2 ≤ (manyBodyForm v lam u u).re ∧
      (manyBodyForm v lam u u).re ≤
        (1/2 + η + lam * (((N - 1 : ℕ) : ℝ) / 2)) * u.val.gradNormSq +
        (C + lam * (Nat.choose N 2 : ℝ)) * ‖H1As.toL2As u‖^2 := by
  obtain ⟨C, hC, hb⟩ := v.infinitesimal_bound η hη
  exact ⟨C, hC, fun u => ⟨manyBodyForm_lower_of_bound v (η := η) (C := C) hlam hb u,
    manyBodyForm_upper_of_bound v (η := η) (C := C) hlam hb u⟩⟩

theorem manyBodyForm_quarter_lower (v : FormBoundedPotential N q) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1As N q, (1/4 : ℝ) * u.val.gradNormSq -
      C * ‖H1As.toL2As u‖^2 ≤ (manyBodyForm v lam u u).re := by
  obtain ⟨C, hC, hb⟩ := v.infinitesimal_bound (1/4) (by norm_num)
  exact ⟨C, hC, fun u => by simpa only [show (1/2 - 1/4 : ℝ) = 1/4 by norm_num] using
    manyBodyForm_lower_of_bound v (η := 1/4) (C := C) hlam hb u⟩

theorem nuclearCoulombForm_quarter_lower (Z : Fin M → ℝ) (R : Fin M → Pos3)
    {lam : ℝ} (hlam : 0 ≤ lam) (u : H1As N q) :
    (1/4 : ℝ) * u.val.gradNormSq - (4 * N * (∑ a, |Z a|)^2) * ‖H1As.toL2As u‖^2 ≤
      (manyBodyForm (.nuclearCoulomb Z R) lam u u).re := by
  simpa only [show (1/2 - 1/4 : ℝ) = 1/4 by norm_num] using
    manyBodyForm_lower_of_bound _ hlam (FormBoundedPotential.nuclearCoulomb_quarter_bound Z R) u

/-- The unshifted Sobolev bound is independent of the chosen a.e. representative of the potential. -/
theorem potentialSpaceV_relBound_of_decomposition (h : PotentialSpaceV) {b d : Pos3 → ℝ}
    (hb : MemLp b (3/2) volume) (hd : MemLp d ⊤ volume) (he : ⇑h =ᵐ[volume] b + d) :
    (FormBoundedPotential.ofPotentialSpaceV n q h).RelBound
      (sobolevConst3D^2 * (eLpNorm b (3/2) volume).toReal) (((n+1 : ℕ) : ℝ) * (eLpNorm d ⊤ volume).toReal) := by
  intro u
  apply le_trans _ (potential_L32_Linfty_form_bound hb hd u.val)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [(FormBoundedPotential.particle_quasi j).ae he] with X hX
  exact congrArg (fun t : ℝ => |t| * ‖u.val.toL2 X‖^2) hX

private theorem shifted_upper_scalar {a d k p lam E g l V W : ℝ}
    (hlam : 0 ≤ lam) (hg : 0 ≤ g) (hl : 0 ≤ l) (hV : V ≤ a*g + d*l) (hW : W ≤ k*g + p*l) :
    1/2 * g + V + lam * W - E*l ≤ max (1/2 + a + lam*k) (d + lam*p + |E|) * (l+g) := by
  let A := 1/2 + a + lam*k
  let B := d + lam*p + |E|
  calc
    _ ≤ B*l + A*g := by
      dsimp [A, B]
      linarith only [hV, mul_le_mul_of_nonneg_left hW hlam, mul_le_mul_of_nonneg_right (neg_le_abs E) hl]
    _ ≤ max A B * l + max A B * g := add_le_add (mul_le_mul_of_nonneg_right (le_max_right ..) hl)
      (mul_le_mul_of_nonneg_right (le_max_left ..) hg)
    _ = _ := (mul_add ..).symm

/-- The exact shifted constant used in Theorem 4E(1), for every valid decomposition. -/
theorem manyBodyForm_shifted_le_Mk_4E1 (h : PotentialSpaceV) {b d : Pos3 → ℝ}
    (hb : MemLp b (3/2) volume) (hd : MemLp d ⊤ volume) (he : ⇑h =ᵐ[volume] b + d)
    {lam : ℝ} (hlam : 0 ≤ lam) (E : ℝ) (u : H1As (n+1) q) :
    (manyBodyForm (.ofPotentialSpaceV n q h) lam u u).re - E * ‖H1As.toL2As u‖^2 ≤
      Mk_4E1 n (eLpNorm b (3/2) volume).toReal (eLpNorm d ⊤ volume).toReal lam E * ‖u‖^2 := by
  let v := FormBoundedPotential.ofPotentialSpaceV n q h
  let a := sobolevConst3D^2 * (eLpNorm b (3/2) volume).toReal
  let D := ((n+1 : ℕ) : ℝ) * (eLpNorm d ⊤ volume).toReal
  have hrel : v.RelBound a D := potentialSpaceV_relBound_of_decomposition h hb hd he
  have hV : (oneBodyForm v u u).re ≤ a * u.val.gradNormSq + D * ‖H1As.toL2As u‖^2 :=
    (le_abs_self _).trans ((oneBodyForm_abs_diag_re_le v u).trans (hrel u))
  have hW : (repulsionForm (n+1) q u u).re ≤ (n : ℝ) * u.val.gradNormSq +
      (((n : ℝ)+1)*n/2) * ‖H1As.toL2As u‖^2 := by
    simpa only [Nat.add_sub_cancel, Nat.cast_choose_two, Nat.cast_add_one, add_sub_cancel_right]
      using repulsionForm_diag_re_le u
  rw [manyBodyForm_diag_re, h1As_norm_sq u]
  exact shifted_upper_scalar hlam (grad_nonneg u) (sq_nonneg _) hV hW

def manyBodyClosedFormOfFixedBound (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    ClosedSemiboundedForm (H1As N q) (L2As N q) where
  emb := H1As.toL2As
  emb_injective := H1As.toL2As_injective
  emb_dense := dense_H1As_in_L2As
  form := manyBodyFormOfFixedBound v lam
  form_symm := manyBodyFormOfFixedBound_symm v lam
  gamma := v.C + (1/2 - v.a)
  c_low := 1/2 - v.a
  hc_low := sub_pos.mpr v.ha_lt
  c_high := ‖manyBodyFormOfFixedBound v lam‖ + 1
  hc_high := by positivity
  coercive := fun u => by
    have h := manyBodyFormOfFixedBound_lower v hlam u
    rw [h1As_norm_sq]
    linarith
  bounded := fun u z => (form_norm_le _ u z).trans (by
    gcongr
    exact le_add_of_nonneg_right zero_le_one)

@[expose] def coulombHamiltonianOfFixedBound (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    L2As N q →ₗ.[ℂ] L2As N q := (manyBodyClosedFormOfFixedBound v lam hlam).associatedOp

theorem coulombHamiltonianOfFixedBound_isSelfAdjoint (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsSelfAdjoint (coulombHamiltonianOfFixedBound v lam hlam) :=
  (manyBodyClosedFormOfFixedBound v lam hlam).associatedOp_isSelfAdjoint

theorem coulombHamiltonianOfFixedBound_form_eq (v : FixedRelBoundPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (x : (coulombHamiltonianOfFixedBound v lam hlam).domain) (u : H1As N q) :
    ⟪coulombHamiltonianOfFixedBound v lam hlam x, H1As.toL2As u⟫_ℂ =
      manyBodyFormOfFixedBound v lam ((manyBodyClosedFormOfFixedBound v lam hlam).domainToV x) u :=
  (manyBodyClosedFormOfFixedBound v lam hlam).associatedOp_form_eq x u

def manyBodyClosedForm (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    ClosedSemiboundedForm (H1As N q) (L2As N q) :=
  manyBodyClosedFormOfFixedBound (quarterBound v) lam hlam

@[simp] theorem manyBodyClosedForm_emb (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    (manyBodyClosedForm v lam hlam).emb = H1As.toL2As := by rfl

@[simp] theorem manyBodyClosedForm_form (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    (manyBodyClosedForm v lam hlam).form = manyBodyForm v lam := by rfl

@[expose] def coulombHamiltonian (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    L2As N q →ₗ.[ℂ] L2As N q := (manyBodyClosedForm v lam hlam).associatedOp

/-- At relative bound one quarter the two constructions give the same operator. -/
theorem coulombHamiltonian_eq_ofFixedBound (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    coulombHamiltonian v lam hlam =
      coulombHamiltonianOfFixedBound (v.toFixedRelBound (a := 1/4) (by norm_num) (by norm_num)) lam hlam :=
  ClosedSemiboundedForm.associatedOp_eq_of_same_form
    (q₁ := manyBodyClosedForm v lam hlam)
    (q₂ := manyBodyClosedFormOfFixedBound (quarterBound v) lam hlam) rfl rfl

theorem coulombHamiltonian_isSelfAdjoint (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsSelfAdjoint (coulombHamiltonian v lam hlam) := (manyBodyClosedForm v lam hlam).associatedOp_isSelfAdjoint

theorem coulombHamiltonian_isClosed (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsClosed ((coulombHamiltonian v lam hlam).graph : Set (L2As N q × L2As N q)) :=
  (manyBodyClosedForm v lam hlam).associatedOp_isClosed

theorem coulombHamiltonian_dense_domain (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam) :
    Dense ((coulombHamiltonian v lam hlam).domain : Set (L2As N q)) :=
  (manyBodyClosedForm v lam hlam).associatedOp_dense_domain

theorem coulombHamiltonian_form_eq (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (x : (coulombHamiltonian v lam hlam).domain) (u : H1As N q) :
    ⟪coulombHamiltonian v lam hlam x, H1As.toL2As u⟫_ℂ =
      manyBodyForm v lam ((manyBodyClosedForm v lam hlam).domainToV x) u :=
  (manyBodyClosedForm v lam hlam).associatedOp_form_eq x u

theorem coulombHamiltonian_semibounded (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (x : (coulombHamiltonian v lam hlam).domain) :
    -(manyBodyClosedForm v lam hlam).gamma * ‖(x : L2As N q)‖^2 ≤
      (⟪(x : L2As N q), coulombHamiltonian v lam hlam x⟫_ℂ).re :=
  (manyBodyClosedForm v lam hlam).associatedOp_semibounded x

theorem nuclearCoulombHamiltonian_isSelfAdjoint (Z : Fin M → ℝ) (R : Fin M → Pos3)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    let H := coulombHamiltonian (FormBoundedPotential.nuclearCoulomb (N := N) (q := q) Z R) lam hlam
    IsSelfAdjoint H ∧ ∀ x : H.domain,
      -4 * N * (∑ a, |Z a|)^2 * ‖(x : L2As N q)‖^2 ≤ (⟪(x : L2As N q), H x⟫_ℂ).re := by
  dsimp only
  refine ⟨coulombHamiltonian_isSelfAdjoint _ _ _, fun x => ?_⟩
  let Q := manyBodyClosedForm (FormBoundedPotential.nuclearCoulomb (N := N) (q := q) Z R) lam hlam
  let u := Q.domainToV x
  have hx : H1As.toL2As u = (x : L2As N q) := Q.emb_domainToV x
  have he := Q.associatedOp_form_eq' x u
  change ⟪H1As.toL2As u, coulombHamiltonian _ lam hlam x⟫_ℂ = manyBodyForm _ lam u u at he
  rw [hx] at he
  rw [he, ← hx]
  linarith [nuclearCoulombForm_quarter_lower Z R hlam u, grad_nonneg u]

theorem potentialSpaceV_hamiltonian_isSelfAdjoint (n q : ℕ) (h : PotentialSpaceV)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    IsSelfAdjoint (coulombHamiltonian (.ofPotentialSpaceV n q h) lam hlam) :=
  coulombHamiltonian_isSelfAdjoint _ _ _

theorem groundState_weak_eigenvalue_equation (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (Ψ : H1As N q) (E : ℝ)
    (hmin : ∀ Φ : H1As N q, E * ‖H1As.toL2As Φ‖^2 ≤ (manyBodyForm v lam Φ Φ).re)
    (hΨ : (manyBodyForm v lam Ψ Ψ).re = E * ‖H1As.toL2As Ψ‖^2) (Φ : H1As N q) :
    manyBodyForm v lam Ψ Φ = (E : ℂ) * ⟪H1As.toL2As Ψ, H1As.toL2As Φ⟫_ℂ := by
  let Q := manyBodyClosedForm v lam hlam
  have h := Q.shifted_eq_of_minimizer Ψ E hmin hΨ Φ
  rw [Q.shifted_apply, add_mul] at h
  exact add_right_cancel h

theorem groundState_is_eigenstate (v : FormBoundedPotential N q) (lam : ℝ) (hlam : 0 ≤ lam)
    (Ψ : H1As N q) (E : ℝ)
    (hmin : ∀ Φ : H1As N q, E * ‖H1As.toL2As Φ‖^2 ≤ (manyBodyForm v lam Φ Φ).re)
    (hΨ : (manyBodyForm v lam Ψ Ψ).re = E * ‖H1As.toL2As Ψ‖^2) :
    H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain ∧
    ∀ h : H1As.toL2As Ψ ∈ (coulombHamiltonian v lam hlam).domain,
      coulombHamiltonian v lam hlam ⟨H1As.toL2As Ψ, h⟩ = (E : ℂ) • H1As.toL2As Ψ :=
  (manyBodyClosedForm v lam hlam).variational_minimizer_is_eigenstate Ψ E hmin hΨ

end FormalChemPDE.Coulomb
