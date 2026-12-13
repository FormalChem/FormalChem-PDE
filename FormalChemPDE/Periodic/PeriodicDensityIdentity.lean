/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.PeriodicSpectrum
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import all FormalChemPDE.Periodic.PeriodicManyBody
import all FormalChemPDE.Periodic.PeriodicSpectrum

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 32000

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ContDiff

def periodicSecondPartialReal (i j : Fin 3) (φ : Torus3 → ℝ) : Torus3 → ℝ :=
  periodicPartialReal j (periodicPartialReal i φ)

/-- Kinetic density in the first particle position, summed over particles and directions. -/
def densityKineticTerm {n q : ℕ} (Ψ : H2AsTorus (n+1) q) (x : Torus3) : ℝ :=
  ((n+1 : ℕ) : ℝ) * ∑ j : Fin (n+1), ∑ i : Fin 3,
    ‖firstParticleL6 n q (H2Torus3N.d1 (q := q) j i Ψ.val) x‖ ^ 2

/-- Interaction between pairs among the other particles, conditional on the first position. -/
def densitySpectatorTerm {n q : ℕ} (w : AdmissiblePairInteraction)
    (Ψ : H2AsTorus (n+1) q) (x : Torus3) : ℝ :=
  ((n+1 : ℕ) : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
    ∫ Y : Torus3N n, w.pot (Y i - Y j) *
      ‖H2Torus3N.toL2 (N := n+1) (q := q) Ψ.val ((torusSplit 0).symm (x,Y))‖^2 ∂lebesgueTorus3N n

/-- The five terms on the right of the distributional density equation (1.1). -/
def densityIdentityRHS (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (_hlam : 0 ≤ lam) (E : ℝ)
    (Ψ : H2AsTorus (n+1) q) (x : Torus3) : ℝ :=
  let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
  2 * (E - v.val x) * periodicDensity (n := n) (q := q) u x - densityKineticTerm (n := n) (q := q) Ψ x
    - 2 * (∫ y, v.val y * periodicPairDensity (N := n+1) (q := q) u (x,y) ∂lebesgueTorus3)
    - 2 * lam * (∫ y, w.pot (x-y) * periodicPairDensity (N := n+1) (q := q) u (x,y) ∂lebesgueTorus3)
    - 2 * lam * densitySpectatorTerm (n := n) (q := q) w Ψ x

/-- Real polarization in the two wavefunction arguments at fixed potential and energy. -/
def densityIdentityRHS_bilin (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ)
    (Ψ η : H2AsTorus (n+1) q) (x : Torus3) : ℝ :=
  (densityIdentityRHS n q hp2 hp3 v w lam hlam E (Ψ + η) x -
   densityIdentityRHS n q hp2 hp3 v w lam hlam E (Ψ - η) x) / 4

theorem densityIdentityRHS_one_particle (q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ)
    (Ψ : H2AsTorus (0+1) q) (x : Torus3) :
    densityIdentityRHS 0 q hp2 hp3 v w lam hlam E Ψ x =
      2 * (E - v.val x) * periodicDensity (n := 0) (q := q) (H2AsTorus.toL2As (N := 0+1) (q := q) Ψ) x -
      densityKineticTerm (n := 0) (q := q) Ψ x := by
  have hpair (y : Torus3) : periodicPairDensity (N := 0+1) (q := q)
      (H2AsTorus.toL2As (N := 0+1) (q := q) Ψ) (x,y) = 0 := rfl
  have hrest : densitySpectatorTerm (n := 0) (q := q) w Ψ x = 0 := by
    unfold densitySpectatorTerm
    rw [Finset.sum_of_isEmpty, mul_zero]
  simp only [densityIdentityRHS, hpair, hrest, mul_zero, integral_zero, sub_zero]

theorem densityKineticTerm_memLp3 {n q : ℕ} (Ψ : H2AsTorus (n+1) q) :
    MemLp (densityKineticTerm (n := n) (q := q) Ψ) 3 lebesgueTorus3 := by
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro j _
  apply memLp_finsetSum
  intro i _
  let g := firstParticleL6 n q (H2Torus3N.d1 (q := q) j i Ψ.val)
  have h := (Lp.memLp g).norm
  let : ENNReal.HolderTriple 6 6 3 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num [Real.holderTriple_iff]
  simpa only [pow_two] using h.fun_mul (r := 3) h

/-- Sectionwise Hölder for both the external potential and the translated pair interaction. -/
private theorem pairContraction_bound {K A : Torus3 × Torus3 → ℝ} {C : ℝ≥0∞}
    (hK : MemLp K 3 (lebesgueTorus3.prod lebesgueTorus3))
    (hA : AEStronglyMeasurable A (lebesgueTorus3.prod lebesgueTorus3))
    (hC : ∀ x, eLpNorm (fun y => A (x,y)) (3/2) lebesgueTorus3 ≤ C) :
    eLpNorm (fun x => ∫ y, A (x,y) * K (x,y) ∂lebesgueTorus3) 3 lebesgueTorus3 ≤
      C * eLpNorm K 3 (lebesgueTorus3.prod lebesgueTorus3) := by
  let : ENNReal.HolderTriple (3/2) 3 1 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num [Real.holderTriple_iff]
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hK.aestronglyMeasurable]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 3 (hA.mul hK.aestronglyMeasurable).integral_prod_right'
  filter_upwards [hA.prodMk_left, hK.aestronglyMeasurable.prodMk_left] with x hAx hKx
  let a := fun y => A (x,y)
  let k := fun y => K (x,y)
  change ‖∫ y, a y * k y ∂lebesgueTorus3‖ₑ ≤ C * eLpNorm k 3 lebesgueTorus3
  calc
    _ ≤ ∫⁻ y, ‖a y * k y‖ₑ ∂lebesgueTorus3 := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (a • k) 1 lebesgueTorus3 := (eLpNorm_one_eq_lintegral_eNorm (hAx.mul hKx)).symm
    _ ≤ _ := (eLpNorm_smul_le_mul_eLpNorm (p := 3/2) (q := 3) hAx hKx).trans
      (mul_le_mul_left (hC x) _)

set_option maxHeartbeats 450000 in
theorem densityExternalPairTerm_bound {n q : ℕ} {p : ℝ≥0∞}
    (v : Lp ℝ p lebesgueTorus3) (Ψ : H2AsTorus (n+1) q) :
    let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
    eLpNorm (fun x => ∫ y, v y * periodicPairDensity (N := n+1) (q := q) u (x,y) ∂lebesgueTorus3) 3 lebesgueTorus3 ≤
      eLpNorm v (3/2) lebesgueTorus3 * (periodicPairDensityBound (n+1) * ‖Ψ‖ₑ^2) := by
  intro u
  let K := periodicPairDensity (N := n+1) (q := q) u
  have hK : MemLp K 3 (lebesgueTorus3.prod lebesgueTorus3) := (periodicPairDensity_memLp3 (N := n+1) (q := q) Ψ).1
  have hB : eLpNorm K 3 (lebesgueTorus3.prod lebesgueTorus3) ≤ periodicPairDensityBound (n+1) * ‖Ψ‖ₑ^2 :=
    (periodicPairDensity_memLp3 (N := n+1) (q := q) Ψ).2
  exact (pairContraction_bound (K := K) (A := fun z => v z.2) hK (Lp.aestronglyMeasurable v).comp_snd
    (fun _ => le_rfl)).trans (mul_le_mul_right hB _)

set_option maxHeartbeats 450000 in
theorem densityInteractionPairTerm_bound {n q : ℕ}
    (w : AdmissiblePairInteraction) (Ψ : H2AsTorus (n+1) q) :
    let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
    eLpNorm (fun x => ∫ y, w.pot (x-y) * periodicPairDensity (N := n+1) (q := q) u (x,y) ∂lebesgueTorus3) 3 lebesgueTorus3 ≤
      eLpNorm w.pot (3/2) lebesgueTorus3 * (periodicPairDensityBound (n+1) * ‖Ψ‖ₑ^2) := by
  intro u
  let K := periodicPairDensity (N := n+1) (q := q) u
  have hK : MemLp K 3 (lebesgueTorus3.prod lebesgueTorus3) := (periodicPairDensity_memLp3 (N := n+1) (q := q) Ψ).1
  have hB : eLpNorm K 3 (lebesgueTorus3.prod lebesgueTorus3) ≤ periodicPairDensityBound (n+1) * ‖Ψ‖ₑ^2 :=
    (periodicPairDensity_memLp3 (N := n+1) (q := q) Ψ).2
  have hA : AEStronglyMeasurable (fun z : Torus3 × Torus3 => w.pot (z.1-z.2))
      (lebesgueTorus3.prod lebesgueTorus3) := (w.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  apply (pairContraction_bound (K := K) (A := fun z => w.pot (z.1-z.2)) hK hA _).trans
    (mul_le_mul_right hB _)
  intro x
  let : lebesgueTorus3CZ.IsNegInvariant := by rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
  let : lebesgueTorus3CZ.IsAddLeftInvariant := by rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
  exact (eLpNorm_comp_measurePreserving w.measurable.aestronglyMeasurable
    (Measure.measurePreserving_sub_left lebesgueTorus3CZ x)).le

private theorem firstMarginal_indicator_bound {n q : ℕ} (u : H2Torus3N (n+1) q)
    (s : Set Torus3) (hs : MeasurableSet s) :
    let v := H2Torus3N.toL2 (N := n+1) (q := q) u
    (∫ x in s, ∫ Y, ‖v ((torusSplit 0).symm (x,Y))‖^2 ∂lebesgueTorus3N n ∂lebesgueTorus3) ≤
      lebesgueTorus3.real s * (sliceEmbeddingConstant * ‖u‖)^2 := by
  classical
  intro v
  let μ := lebesgueTorus3
  let z := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)
  let f := fun X : Torus3N (n+1) => z (X 0) • v X
  obtain ⟨hf,hB⟩ := firstCoordinate_row_bound u z
  let F := hf.toLp f
  have hsq : (∫ X, ‖f X‖^2 ∂lebesgueTorus3N (n+1)) = ‖F‖^2 := by
    rw [← integral_sq_norm_complexLp2]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h => congrArg (fun t => ‖t‖^2) h.symm)
  have hi : Integrable (fun X => ‖f X‖^2) (lebesgueTorus3N (n+1)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  let e := torusSplit (n := n) 0
  have he := (measurePreserving_torusSplit (n := n) 0).symm
  have he0 (x : Torus3) (Y : Torus3N n) : e.symm (x,Y) 0 = x := by
    change Fin.insertNth (α := fun _ : Fin (n+1) => Torus3) 0 x Y 0 = x
    simp
  have heq (x : Torus3) : (∫ Y, ‖f (e.symm (x,Y))‖^2 ∂lebesgueTorus3N n) =
      ‖z x‖^2 * ∫ Y, ‖v (e.symm (x,Y))‖^2 ∂lebesgueTorus3N n := by
    simp only [f, norm_smul, mul_pow, he0, integral_const_mul]
  have hz : ‖z‖^2 = μ.real s := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (measureReal_nonneg)]
  have hnorm : ‖F‖ ≤ ‖z‖ * (sliceEmbeddingConstant * ‖u‖) := by
    rw [show ‖F‖ = (eLpNorm f 2 (lebesgueTorus3N (n+1))).toReal from Lp.norm_toLp f hf]
    exact hB.trans (mul_le_mul_of_nonneg_left u.summable_modeRow.2 (norm_nonneg _))
  calc
    _ = ∫ x, ‖z x‖^2 * ∫ Y, ‖v (e.symm (x,Y))‖^2 ∂lebesgueTorus3N n ∂μ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [show ⇑z =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) from indicatorConstLp_coeFn] with x hx
      by_cases h : x ∈ s <;> simp [hx, h, e]
    _ = ∫ X, ‖f X‖^2 ∂lebesgueTorus3N (n+1) := by
      simp_rw [← heq]
      exact (integral_prod _ (he.integrable_comp_of_integrable hi)).symm.trans
        (he.integral_comp' (fun X => ‖f X‖^2))
    _ = ‖F‖^2 := hsq
    _ ≤ (‖z‖ * (sliceEmbeddingConstant * ‖u‖))^2 := by gcongr
    _ = _ := by rw [mul_pow, hz]

theorem periodicDensity_ae_bound {n q : ℕ} (Ψ : H2AsTorus (n+1) q) :
    ∀ᵐ x ∂lebesgueTorus3, periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ) x ≤
      ((n+1 : ℕ) : ℝ) * (sliceEmbeddingConstant * ‖Ψ‖)^2 := by
  let v := H2AsTorus.toL2 (N := n+1) (q := q) Ψ
  let M (x : Torus3) := ∫ Y : Torus3N n, ‖v ((torusSplit 0).symm (x,Y))‖^2 ∂lebesgueTorus3N n
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hm : Integrable M lebesgueTorus3 :=
    ((measurePreserving_torusSplit (n := n) 0).symm.integrable_comp_of_integrable hi).integral_prod_left
  have h := ae_le_of_forall_setIntegral_le hm (integrable_const ((sliceEmbeddingConstant * ‖Ψ‖)^2))
    (fun s hs _ => by
      rw [setIntegral_const, smul_eq_mul]
      exact firstMarginal_indicator_bound Ψ.val s hs)
  filter_upwards [h] with x hx using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

theorem periodicDensity_Linfty_bound {n q : ℕ} (Ψ : H2AsTorus (n+1) q) :
    let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
    eLpNorm (periodicDensity (n := n) (q := q) u) ⊤ lebesgueTorus3 ≤
      ENNReal.ofReal (((n+1 : ℕ) : ℝ) * (sliceEmbeddingConstant * ‖Ψ‖)^2) := by
  intro u
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u.toL2)).mp (Lp.memLp u.toL2)
  have hm := ((measurePreserving_torusSplit (n := n) 0).symm.integrable_comp_of_integrable hi).integral_prod_left
  have hm' : AEStronglyMeasurable (periodicDensity (n := n) (q := q) u) lebesgueTorus3 :=
    (hm.const_mul ((n+1 : ℕ) : ℝ)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm']
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [periodicDensity_ae_bound (n := n) (q := q) Ψ] with x hx
  exact (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)))).le.trans hx

theorem densityEnergyTerm_bound {n q : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (v : Lp ℝ p lebesgueTorus3)
    (E : ℝ) (Ψ : H2AsTorus (n+1) q) :
    let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
    eLpNorm (fun x => 2 * (E-v x) * periodicDensity (n := n) (q := q) u x) p lebesgueTorus3 ≤
      ‖(2 : ℝ)‖ₑ * ((eLpNorm (fun _ : Torus3 => E) p lebesgueTorus3 + ‖v‖ₑ) *
        ENNReal.ofReal (((n+1 : ℕ) : ℝ) * (sliceEmbeddingConstant * ‖Ψ‖)^2)) := by
  intro u
  let ρ := periodicDensity (n := n) (q := q) u
  have hd := periodicDensity_Linfty_bound (n := n) (q := q) Ψ
  have hm : MemLp ρ ⊤ lebesgueTorus3 := hd.trans_lt ENNReal.ofReal_lt_top
  let a := fun x => E - v x
  have ha : eLpNorm a p lebesgueTorus3 ≤ eLpNorm (fun _ : Torus3 => E) p lebesgueTorus3 + ‖v‖ₑ := by
    rw [Lp.eNorm_def]
    exact eLpNorm_sub_le hp
  simp_rw [mul_assoc]
  change eLpNorm ((2 : ℝ) • (a • ρ)) p lebesgueTorus3 ≤ _
  rw [eLpNorm_const_smul]
  exact mul_le_mul_right ((eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top p hm.aestronglyMeasurable).trans
    (mul_le_mul' ha hd)) _

/-- The smooth periodic tests for the physical Laplacian on a scalar density. -/
def HasDensityLaplacian (ρ g : Torus3 → ℝ) : Prop :=
  ∀ φ : Torus3 → ℝ, ContDiff ℝ ∞ (φ ∘ torusLift) →
    ∫ x, (-(1/2 : ℝ) * ∑ i : Fin 3, periodicSecondPartialReal i i φ x) * ρ x ∂lebesgueTorus3 =
      ∫ x, φ x * g x ∂lebesgueTorus3

theorem HasDensityLaplacian.integral_zero {ρ g : Torus3 → ℝ} (h : HasDensityLaplacian ρ g) :
    ∫ x, g x ∂lebesgueTorus3 = 0 := by
  have he := h (fun _ => 1) contDiff_const
  simpa [periodicSecondPartialReal, periodicPartialReal, Function.comp_def] using he.symm

private theorem partial_modeTest (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℤ) (i : Fin 3) :
    periodicPartialReal i (coulombModeTest L k) =
      coulombModeTest (L ∘L ((ContinuousLinearMap.mul ℂ ℂ (-(Complex.I * k i))).restrictScalars ℝ)) k := by
  let φ := star (char3C k)
  have hφ : ContDiff ℝ ∞ (φ ∘ torusLift) := isSmoothPeriodic_star_char3 k
  funext x
  let t := fun i : Fin 3 => (x i).out
  change fderiv ℝ (L ∘ (φ ∘ torusLift)) t (Pi.single i 1) = L (_ * φ x)
  rw [fderiv_comp t L.differentiableAt (hφ.differentiable (by simp)).differentiableAt, L.fderiv]
  exact congrArg L (periodicPartial_star_char3 i k x)

private theorem laplacian_modeTest (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℤ) (x : Torus3) :
    -(1/2 : ℝ) * ∑ i, periodicSecondPartialReal i i (coulombModeTest L k) x =
      (freqSq k / 2) * coulombModeTest L k x := by
  let z := star (char3 k x)
  have hd (i : Fin 3) : periodicSecondPartialReal i i (coulombModeTest L k) x =
      -((k i : ℝ)^2) * L z := by
    unfold periodicSecondPartialReal
    rw [partial_modeTest, partial_modeTest]
    change L (-(Complex.I * k i) * (-(Complex.I * k i) * z)) = _
    rw [show -(Complex.I * k i) * (-(Complex.I * k i) * z) = -((k i : ℝ)^2) • z by
          rw [Complex.real_smul]; push_cast
          linear_combination ((k i : ℂ)^2 * z) * Complex.I_sq, map_smul, smul_eq_mul]
  simp_rw [hd]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  change -(1/2 : ℝ) * (-(freqSq k) * L z) = (freqSq k / 2) * L z
  ring

theorem HasDensityLaplacian.fourierMoment {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ρ g : Lp ℝ p lebesgueTorus3} (h : HasDensityLaplacian ρ g) (k : Fin 3 → ℤ) :
    physicalFourierMoment p k g = (freqSq k / 2) • physicalFourierMoment p k ρ := by
  have he (L : ℂ →L[ℝ] ℝ) : L (physicalFourierMoment p k g) =
      L ((freqSq k / 2) • physicalFourierMoment p k ρ) := by
    have ht := h (coulombModeTest L k) (L.contDiff.comp (isSmoothPeriodic_star_char3 k))
    simp_rw [laplacian_modeTest, mul_assoc] at ht
    rw [map_smul, smul_eq_mul, map_physicalFourierMoment, map_physicalFourierMoment,
      ← integral_const_mul]
    exact ht.symm
  exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)

private theorem poisson_reconstruction_of_moments {p : ℝ≥0∞} (hp : 1 < p) (ht : p ≠ ⊤)
    {ρ : Lp ℝ p lebesgueTorus3} {g : Lp0Torus3 p hp.le ht} (h : letI : Fact (1 ≤ p) := ⟨hp.le⟩
      ∀ k, physicalFourierMoment p k g.val = (freqSq k/2) • physicalFourierMoment p k ρ) :
    let u := (negHalfLaplacianCLE hp ht).symm g
    let c := (∫ x, ρ x ∂lebesgueTorus3) / torusVol
    (u.val + constW2p c).toLp = ρ := by
  intro u c
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let d := u.val.toLp + Lp.const p lebesgueTorus3 c - ρ
  change u.val.toLp + Lp.const p lebesgueTorus3 c = ρ
  apply sub_eq_zero.mp
  apply eq_zero_of_physicalFourierMoment hp ht
  intro k
  by_cases hk : k = 0
  · subst k
    rw [physicalFourierMoment, periodicComplexTest_apply]
    simp only [ContinuousMap.star_apply, char3C_apply, char3, Pi.zero_apply, fourier_zero,
      Finset.prod_const_one, star_one, one_mul, integral_complex_ofReal]
    rw [← integralTorus3CLM_apply p ht]
    change ((integralTorus3CLM p ht d : ℝ) : ℂ) = 0
    have hu : integralTorus3CLM p ht u.val.toLp = 0 := u.property
    simp only [d, map_sub, map_add, hu, zero_add, integralTorus3CLM_apply]
    rw [integral_congr_ae (Lp.coeFn_const p lebesgueTorus3 c)]
    simp only [Function.const_apply, integral_const, smul_eq_mul]
    rw [show lebesgueTorus3.real Set.univ = torusVol from lebesgueTorus3CZ_real_univ]
    norm_cast
    change torusVol * ((∫ x, ρ x ∂lebesgueTorus3) / torusVol) - _ = 0
    field_simp [torusVol_pos.ne']
    ring
  · have hc : physicalFourierMoment p k (Lp.const p lebesgueTorus3 c) = 0 := by
      have he (L : ℂ →L[ℝ] ℝ) : L (physicalFourierMoment p k (Lp.const p lebesgueTorus3 c)) = 0 := by
        rw [map_physicalFourierMoment]
        calc
          _ = ∫ x, coulombModeTest L k x * c ∂lebesgueTorus3 := integral_congr_ae
            ((Lp.coeFn_const p lebesgueTorus3 c).mono fun x hx => congrArg (_ * ·) hx)
          _ = 0 := by rw [integral_mul_const, integral_coulombModeTest_of_ne_zero L hk, zero_mul]
      exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)
    have hu := moment_negHalfLaplacian hp ht k u
    rw [show negHalfLaplacianCLE hp ht u = g from (negHalfLaplacianCLE hp ht).apply_symm_apply g,
      h k] at hu
    have hfreq : freqSq k ≠ 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
      exact (Finset.sum_pos' (fun j _ => sq_nonneg (k j : ℝ))
        ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (by exact_mod_cast hi)⟩).ne'
    rw [map_sub, map_add, hc, add_zero]
    exact sub_eq_zero.mpr (((smul_right_injective ℂ (div_ne_zero hfreq (by norm_num))) hu).symm)

/-- Recover the actual density by restoring its mass after applying the mean-zero inverse. -/
theorem HasDensityLaplacian.poisson_reconstruction {p : ℝ≥0∞} (hp : 1 < p) (ht : p ≠ ⊤)
    {ρ : Lp ℝ p lebesgueTorus3} {g : Lp0Torus3 p hp.le ht} (h : HasDensityLaplacian ρ g.val) :
    let u := (negHalfLaplacianCLE hp ht).symm g
    let c := (∫ x, ρ x ∂lebesgueTorus3) / torusVol
    (u.val + constW2p c).toLp = ρ :=
  by
    let : Fact (1 ≤ p) := ⟨hp.le⟩
    exact poisson_reconstruction_of_moments hp ht (ρ := ρ) (g := g) h.fourierMoment

private theorem grad_sq_integral {n q : ℕ} (d : H1Torus3N (n+1) q) :
    let U := H1Torus3N.toL2 (N := n+1) (q := q) d
    (∫ x, ‖firstParticleL6 n q d x‖^2 ∂lebesgueTorus3) = ‖U‖^2 := by
  intro U
  have h := firstParticleL6_ae (n := n) (q := q) d
  calc
    _ = ∫ x, ‖outerWave n q U x‖^2 ∂lebesgueTorus3 :=
      integral_congr_ae (h.mono fun _ hx => congrArg (fun a => ‖a‖^2) hx)
    _ = _ := (integral_sq_norm_complexLp2 _).trans (congrArg (· ^ 2) ((outerWave n q).norm_map U))

private theorem grad_sq_bound {n q : ℕ} (d : H1Torus3N (n+1) q) :
    eLpNorm (fun x => ‖firstParticleL6 n q d x‖^2) 3 lebesgueTorus3 ≤
      ((4 * periodicSobolevL6Constant) * ‖d‖ₑ)^2 := by
  let g := firstParticleL6 n q d
  have h := eLpNorm_norm_rpow (p := 3) (⇑g) (Lp.aestronglyMeasurable g) (by norm_num : (0 : ℝ) < 2)
  norm_num only [Real.rpow_two, ENNReal.ofReal_ofNat, ENNReal.rpow_two] at h
  rw [h, eLpNorm_congr_ae (firstParticleL6_ae (n := n) (q := q) d)]
  exact pow_le_pow_left' (outerWave_eLpNorm_six (n := n) (q := q) d) 2

private theorem eLpNorm_double_sum_sq {J I : Type*} [Fintype J] [Fintype I]
    (F : J → I → Torus3 → ℝ) (a : ℝ) (C : ℝ≥0∞)
    (h : ∀ j i, eLpNorm (F j i) 3 lebesgueTorus3 ≤ C) :
    eLpNorm (fun x => a * ∑ j, ∑ i, F j i x) 3 lebesgueTorus3 ≤
      ‖a‖ₑ * (Fintype.card J * (Fintype.card I * C)) := by
  have he : (fun x => a * ∑ j, ∑ i, F j i x) = a • ∑ j, ∑ i, F j i := by
    funext x; simp
  rw [he, eLpNorm_const_smul]
  apply mul_le_mul_right _ _
  apply (eLpNorm_sum_le (by norm_num)).trans
  calc
    _ ≤ ∑ _j : J, ∑ _i : I, C :=
      Finset.sum_le_sum fun j _ => (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => h j i)
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 1800000 in
theorem densityKineticTerm_bound {n q : ℕ} (Ψ : H2AsTorus (n+1) q) :
    eLpNorm (densityKineticTerm (n := n) (q := q) Ψ) 3 lebesgueTorus3 ≤
      ‖((n+1 : ℕ) : ℝ)‖ₑ * ((n+1 : ℕ) * (3 * ((4 * periodicSobolevL6Constant) * ‖Ψ‖ₑ)^2)) := by
  let d (j : Fin (n+1)) (i : Fin 3) := H2Torus3N.d1 (q := q) j i Ψ.val
  let F (j : Fin (n+1)) (i : Fin 3) (x : Torus3) := ‖firstParticleL6 n q (d j i) x‖^2
  have hd (j : Fin (n+1)) (i : Fin 3) : ‖d j i‖ₑ ≤ ‖Ψ‖ₑ :=
    (PiLp.eNorm_apply_le Ψ.val.val.snd (j,i)).trans (WithLp.eNorm_snd_le _ Ψ.val.val)
  have hb := eLpNorm_double_sum_sq F ((n+1 : ℕ) : ℝ) (((4 * periodicSobolevL6Constant) * ‖Ψ‖ₑ)^2)
    (fun j i => (grad_sq_bound (n := n) (q := q) (d j i)).trans (pow_le_pow_left' (mul_le_mul_right (hd j i) _) 2))
  unfold densityKineticTerm
  dsimp only [F,d] at hb
  simpa only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hb

private theorem integral_double_sum {I J : Type*} [Fintype I] [Fintype J]
    (F : I → J → Torus3 → ℝ) (G : I → J → ℝ) (a : ℝ)
    (hi : ∀ i j, Integrable (F i j) lebesgueTorus3)
    (he : ∀ i j, (∫ x, F i j x ∂lebesgueTorus3) = G i j) :
    (∫ x, a * ∑ i, ∑ j, F i j x ∂lebesgueTorus3) = a * ∑ i, ∑ j, G i j := by
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply congrArg (a * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => he i j

theorem densityKineticTerm_integral {n q : ℕ} (Ψ : H2AsTorus (n+1) q) :
    (∫ x, densityKineticTerm (n := n) (q := q) Ψ x ∂lebesgueTorus3) =
      ((n+1 : ℕ) : ℝ) * ∑ j : Fin (n+1), ∑ i : Fin 3,
        ‖H1Torus3N.toL2 (N := n+1) (q := q) (H2Torus3N.d1 (q := q) j i Ψ.val)‖^2 := by
  let d (j : Fin (n+1)) (i : Fin 3) := H2Torus3N.d1 (q := q) j i Ψ.val
  let F (j : Fin (n+1)) (i : Fin 3) (x : Torus3) := ‖firstParticleL6 n q (d j i) x‖^2
  let G (j : Fin (n+1)) (i : Fin 3) := ‖H1Torus3N.toL2 (N := n+1) (q := q) (d j i)‖^2
  apply integral_double_sum F G ((n+1 : ℕ) : ℝ) _ (fun j i => grad_sq_integral (n := n) (q := q) (d j i))
  intro j i
  let g := firstParticleL6 n q (d j i)
  exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp
    ((Lp.memLp g).mono_exponent (by norm_num))

private theorem pairTerms_memLp {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (v : Lp ℝ p lebesgueTorus3) (w : AdmissiblePairInteraction) (Ψ : H2AsTorus (n+1) q) :
    let K := periodicPairDensity (N := n+1) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
    MemLp (fun x => ∫ y, v y * K (x,y) ∂lebesgueTorus3) 3 lebesgueTorus3 ∧
    MemLp (fun x => ∫ y, w.pot (x-y) * K (x,y) ∂lebesgueTorus3) 3 lebesgueTorus3 := by
  intro K
  have hB := ENNReal.mul_lt_top (periodicPairDensityBound_lt_top (n+1))
    (ENNReal.pow_lt_top (a := ‖Ψ‖ₑ) eNorm_lt_top (n := 2))
  have hv := (Lp.memLp v).mono_exponent (show (3/2 : ℝ≥0∞) ≤ p by
    exact le_trans (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num) hp2)
  have hw := w.pot_memLp (r := 3/2) (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num)
    (by apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp; norm_num)
  exact ⟨(densityExternalPairTerm_bound (n := n) (q := q) v Ψ).trans_lt (ENNReal.mul_lt_top hv hB),
    (densityInteractionPairTerm_bound (n := n) (q := q) w Ψ).trans_lt (ENNReal.mul_lt_top hw hB)⟩

private theorem densityIdentityRHS_memLp_of_spectator {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (hS : MemLp (densitySpectatorTerm (n := n) (q := q) w Ψ) p lebesgueTorus3) :
    MemLp (densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ) p lebesgueTorus3 := by
  let ρ := periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
  have hρ : MemLp ρ ⊤ lebesgueTorus3 := (periodicDensity_Linfty_bound (n := n) (q := q) Ψ).trans_lt ENNReal.ofReal_lt_top
  have hv := ((memLp_const (μ := lebesgueTorus3) (p := p) E).sub (Lp.memLp v.val)).const_mul 2
  have hE : MemLp (fun x => 2*(E-v.val x)*ρ x) p lebesgueTorus3 := hv.fun_mul hρ
  have hK := (densityKineticTerm_memLp3 (n := n) (q := q) Ψ).mono_exponent hp3.le
  obtain ⟨hV,hW⟩ := pairTerms_memLp (n := n) (q := q) hp2 v.val w Ψ
  exact (((hE.sub hK).sub ((hV.mono_exponent hp3.le).const_mul 2)).sub
    ((hW.mono_exponent hp3.le).const_mul (2*lam))).sub (hS.const_mul (2*lam))

/-- For one or two particles there is no unordered pair among the spectators. -/
theorem densityIdentityRHS_memLp_of_le_two {n q : ℕ} (hn : n ≤ 1) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp3 : p < 3) (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q) :
    MemLp (densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ) p lebesgueTorus3 := by
  apply densityIdentityRHS_memLp_of_spectator (n := n) (q := q) hp2 hp3
  have he (i : Fin n) : Finset.Ioi i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hlt := Finset.mem_Ioi.mp hj
    omega
  unfold densitySpectatorTerm
  simp only [he, Finset.sum_empty, Finset.sum_const_zero, mul_zero]
  exact
    (memLp_const (μ := lebesgueTorus3) (p := p) (0 : ℝ))

private theorem inverseShearH2 {m q : ℕ} (i j : Fin m) (hij : i ≠ j) (u : H2Torus3N m q) :
    let e := torusPairShearEquiv i j hij
    let U := H2Torus3N.toL2 (N := m) (q := q) u
    ∃ v : H2Torus3N m q, ‖v‖ ≤ 3 * ‖u‖ ∧
      ⇑(H2Torus3N.toL2 (N := m) (q := q) v) =ᵐ[lebesgueTorus3N m] U ∘ e.symm := by
  intro e U
  have he : MeasurePreserving e (lebesgueTorus3N m) (lebesgueTorus3N m) :=
    measurePreserving_torusPairShear i j hij
  let V := Lp.compMeasurePreserving _ he.symm U
  let ρ := pairShearMode i j hij
  have hUV : Lp.compMeasurePreserving _ he V = U := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving V he).trans ?_
    filter_upwards [he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving U he.symm)] with X hx
    exact hx.trans (congrArg U (e.symm_apply_apply X))
  have hf (l : TorusMode m) : physicalFourierCoeff (ρ.symm l) V = physicalFourierCoeff l U := by
    have h := spinFourierCoeff_pairShear i j hij V (ρ.symm l)
    change physicalFourierCoeff (ρ (ρ.symm l)) (Lp.compMeasurePreserving _ he V) = _ at h
    rw [ρ.apply_symm_apply, hUV] at h
    exact h.symm
  obtain ⟨v,hv,hn⟩ := u.of_reindexed_fourier V ρ.symm (pairShearMode_inv_freqSq_le i j hij) hf
  exact ⟨v, hn, hv ▸ Lp.coeFn_compMeasurePreserving U he.symm⟩

private theorem split_zero_cons {m : ℕ} (x : Torus3) (Y : Torus3N m) :
    (torusSplit 0).symm (x,Y) = Fin.cons x Y := Fin.insertNth_zero' ..

set_option maxHeartbeats 1600000 in
private theorem spectator_pair_change {n q : ℕ} (u : H2Torus3N (n+2) q)
    (i j : Fin (n+1)) (hij : i ≠ j) :
    ∃ v : H2Torus3N (n+2) q, ‖v‖ ≤ 3 * ‖u‖ ∧ ∀ w : Torus3 → ℝ,
      (fun x => ∫ Y, w (Y i-Y j) *
        ‖H2Torus3N.toL2 (N := n+2) (q := q) u (Fin.cons x Y)‖^2 ∂lebesgueTorus3N (n+1)) =ᵐ[lebesgueTorus3]
      (fun x => ∫ Y, w (Y 0) *
        ‖H2Torus3N.toL2 (N := n+2) (q := q) v (Fin.cons x Y)‖^2 ∂lebesgueTorus3N (n+1)) := by
  classical
  let μ := lebesgueTorus3N (n+1)
  let ν := lebesgueTorus3N (n+2)
  let U := H2Torus3N.toL2 (N := n+2) (q := q) u
  let σ := Equiv.swap (0 : Fin (n+1)) i
  let τ := Equiv.swap (0 : Fin (n+1)).succ i.succ
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => Torus3) σ.symm
  let Q := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+2) => Torus3) τ.symm
  have hP : MeasurePreserving P μ μ := measurePreserving_piCongrLeft (fun _ => lebesgueTorus3) σ.symm
  have hQ : MeasurePreserving Q ν ν := measurePreserving_piCongrLeft (fun _ => lebesgueTorus3) τ.symm
  have p_apply (Y : Torus3N (n+1)) (l) : P Y l = Y (σ l) := by
    simpa only [P, σ.symm_apply_apply] using MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ => Torus3) σ.symm Y (σ l)
  have q_apply (X : Torus3N (n+2)) (l) : Q X l = X (τ l) := by
    simpa only [Q, τ.symm_apply_apply] using MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ => Torus3) τ.symm X (τ l)
  have qcons (x : Torus3) (Y : Torus3N (n+1)) : Q (Fin.cons x Y) = Fin.cons x (P Y) := by
    funext l
    refine Fin.cases ?_ (fun a => ?_) l
    · simp [q_apply, τ, Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero i)]
    · rw [q_apply, Fin.cons_succ, p_apply]
      by_cases h : a = 0
      · subst a; simp [τ, σ]
      · by_cases h' : a = i
        · subst a; simp [τ, σ]
        · have ha1 : a.succ ≠ (1 : Fin (n+2)) := (Fin.succ_injective _).ne h
          simp [τ, σ, Equiv.swap_apply_def, h, h', ha1]
  let e := torusPairShearEquiv i j hij
  let E := torusPairShearEquiv i.succ j.succ (Fin.succ_injective _ |>.ne hij)
  have he : MeasurePreserving e μ μ := measurePreserving_torusPairShear i j hij
  have es (x : Torus3) (Y : Torus3N (n+1)) : E.symm (Fin.cons x Y) = Fin.cons x (e.symm Y) := by
    funext l
    refine Fin.cases ?_ (fun a => ?_) l
    · simp [E, torusPairShearEquiv, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
    · by_cases h : a = i
      · subst a; simp [E,e,torusPairShearEquiv]
      · simp [E,e,torusPairShearEquiv,h]
  obtain ⟨v,hv,hV⟩ := inverseShearH2 (m := n+2) (q := q) i.succ j.succ (Fin.succ_injective _ |>.ne hij) u
  obtain ⟨z,hz,hn⟩ := permutedH2 (m := n+2) (q := q) τ v
  refine ⟨z, hn.trans_le hv, fun w => ?_⟩
  let Z := H2Torus3N.toL2 (N := n+2) (q := q) z
  have hz' : ∀ᵐ X ∂ν, ‖Z X‖ = ‖U (E.symm (Q X))‖ := by
    filter_upwards [torusPermL2_ae (m := n+2) (q := q) τ (H2Torus3N.toL2 (N := n+2) (q := q) v), hQ.quasiMeasurePreserving.ae hV] with X h₁ h₂
    change ‖H2Torus3N.toL2 (N := n+2) (q := q) z X‖ = _
    rw [hz, h₁, LinearIsometryEquiv.norm_map]
    exact congrArg norm h₂
  have hx := Measure.ae_ae_of_ae_prod ((measurePreserving_torusSplit (n := n+1) 0).symm.quasiMeasurePreserving.ae hz')
  filter_upwards [hx] with x h
  let T := P.trans e.symm
  have hT : MeasurePreserving T μ μ := he.symm.comp hP
  let f (Y : Torus3N (n+1)) := w (Y i-Y j) * ‖U (Fin.cons x Y)‖^2
  refine (hT.integral_comp' f).symm.trans (integral_congr_ae ?_)
  filter_upwards [h] with Y hY
  change ‖Z ((torusSplit 0).symm (x,Y))‖ = ‖U (E.symm (Q ((torusSplit 0).symm (x,Y))))‖ at hY
  rw [split_zero_cons, qcons, es] at hY
  change w ((e.symm (P Y)) i - (e.symm (P Y)) j) * ‖U (Fin.cons x (e.symm (P Y)))‖^2 =
    w (Y 0) * ‖Z (Fin.cons x Y)‖^2
  rw [hY]
  simp [e,torusPairShearEquiv,hij.symm,p_apply,σ]

private theorem spectator_zero_marginal {n q : ℕ} (w : AdmissiblePairInteraction) (v : H2Torus3N (n+2) q) :
    let V := H2Torus3N.toL2 (N := n+2) (q := q) v
    (fun x => ∫ Y : Torus3N (n+1), w.pot (Y 0) * ‖V (Fin.cons x Y)‖^2 ∂lebesgueTorus3N (n+1)) =ᵐ[lebesgueTorus3]
    (fun x => ∫ y, w.pot y * physicalPairMarginal (n := n) (q := q) V (x,y) ∂lebesgueTorus3) := by
  intro V
  let F (X : Torus3N (n+2)) := w.pot (X 1) * ‖V X‖^2
  have hw := w.pot_memLp one_le_two (by norm_num : (2:ℝ≥0∞)<3)
  have hw' : ⇑(complexPairL2 w) =ᵐ[lebesgueTorus3] fun r => (w.pot r : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hw.toLp w.pot),hw.coeFn_toLp] with r h1 h2
    exact h1.trans (congrArg Complex.ofReal h2)
  have hi : Integrable F (lebesgueTorus3N (n+2)) := by
    have h := ((physical_terms_integrable (m := n+2) (q := q) v V (complexPairL2 w) w.pot hw').1 1).re
    change Integrable (fun X => ((w.pot (X 1) : ℂ) * ⟪V X, V X⟫_ℂ).re) _ at h
    simpa only [F, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using h
  let e := torusSplit (n := n) 0
  have he := (measurePreserving_torusSplit (n := n) 0).symm
  have hf := ((measurePreserving_torusSplit (n := n+1) 0).symm.integrable_comp_of_integrable hi).prod_right_ae
  filter_upwards [hf] with x hx
  let f (Y : Torus3N (n+1)) := w.pot (Y 0) * ‖V (Fin.cons x Y)‖^2
  have hfx : Integrable f (lebesgueTorus3N (n+1)) := by
    simpa only [Function.comp_apply, F, split_zero_cons, Fin.cons_one, f] using hx
  calc
    _ = ∫ z, (f ∘ e.symm) z ∂(lebesgueTorus3.prod (lebesgueTorus3N n)) := (he.integral_comp' f).symm
    _ = _ := by
      rw [integral_prod _ (he.integrable_comp_of_integrable hfx)]
      simp only [Function.comp_apply, split_zero_cons, f, Fin.cons_zero, integral_const_mul,
        physicalPairMarginal, pairPosition]

private theorem spectator_integral_bound {n q : ℕ} (w : AdmissiblePairInteraction)
    (u : H2Torus3N (n+2) q) (i j : Fin (n+1)) (hij : i ≠ j) :
    eLpNorm (fun x => ∫ Y, w.pot (Y i - Y j) *
      ‖H2Torus3N.toL2 (N := n+2) (q := q) u (Fin.cons x Y)‖^2 ∂lebesgueTorus3N (n+1)) 3 lebesgueTorus3 ≤
      eLpNorm w.pot (3/2) lebesgueTorus3 * (physicalPairMarginalBound n * (3*‖u‖ₑ)^2) := by
  obtain ⟨v,hv,he⟩ := spectator_pair_change (n := n) (q := q) u i j hij
  let V := H2Torus3N.toL2 (N := n+2) (q := q) v
  let K := physicalPairMarginal (n := n) (q := q) V
  have hK : eLpNorm K 3 (lebesgueTorus3.prod lebesgueTorus3) ≤ physicalPairMarginalBound n * ‖v‖ₑ^2 :=
    physicalPairMarginal_H2 (n := n) (q := q) v
  have hB : physicalPairMarginalBound n < ⊤ := by unfold physicalPairMarginalBound pairHaarBound; finiteness
  have hKm := hK.trans_lt (ENNReal.mul_lt_top hB (ENNReal.pow_lt_top eNorm_lt_top))
  rw [eLpNorm_congr_ae ((he w.pot).trans (spectator_zero_marginal (n := n) (q := q) w v))]
  apply (pairContraction_bound (C := eLpNorm w.pot (3/2) lebesgueTorus3) (K := K) (A := fun z => w.pot z.2) hKm w.measurable.aestronglyMeasurable.comp_snd (fun _ => le_rfl)).trans
  apply mul_le_mul_right _ _
  apply hK.trans
  apply mul_le_mul_right _ _
  apply pow_le_pow_left'
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat, ofReal_norm] using ENNReal.ofReal_le_ofReal hv

private theorem spectator_component_memLp {n q : ℕ} (w : AdmissiblePairInteraction)
    (u : H2Torus3N (n+2) q) (i j : Fin (n+1)) (hij : i ≠ j) :
    MemLp (fun x => ∫ Y, w.pot (Y i-Y j) *
      ‖H2Torus3N.toL2 (N := n+2) (q := q) u (Fin.cons x Y)‖^2 ∂lebesgueTorus3N (n+1)) 3 lebesgueTorus3 := by
  have hw := w.pot_memLp (r := 3/2) (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num)
    (by apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp; norm_num)
  have hB : physicalPairMarginalBound n < ⊤ := by unfold physicalPairMarginalBound pairHaarBound; finiteness
  exact (spectator_integral_bound (n := n) (q := q) w u i j hij).trans_lt
    (ENNReal.mul_lt_top hw (ENNReal.mul_lt_top hB (ENNReal.pow_lt_top
      (ENNReal.mul_lt_top (by norm_num) (eNorm_lt_top (x := u))))))

theorem densitySpectatorTerm_memLp3 {n q : ℕ} (w : AdmissiblePairInteraction) (Ψ : H2AsTorus (n+1) q) :
    MemLp (densitySpectatorTerm (n := n) (q := q) w Ψ) 3 lebesgueTorus3 := by
  cases n with
  | zero =>
    unfold densitySpectatorTerm
    simp only [Finset.sum_of_isEmpty, mul_zero]
    exact memLp_const _
  | succ n =>
    apply MemLp.const_mul
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j hj
    simp only [split_zero_cons]
    have H := @spectator_component_memLp n q w
    simp only [Nat.add_succ, Nat.add_zero] at H
    simp only [Nat.succ_eq_add_one] at H
    exact H Ψ.val i j (Finset.mem_Ioi.mp hj).ne

theorem densityIdentityRHS_memLp (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q) :
    MemLp (densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ) p lebesgueTorus3 :=
  densityIdentityRHS_memLp_of_spectator hp2 hp3 v w lam hlam E Ψ ((densitySpectatorTerm_memLp3 (n := n) (q := q) w Ψ).mono_exponent hp3.le)

/-- The absolute energy factor in the first term of (1.1) is summable with the squared graph norm. -/
theorem CanonicalGibbsState.energy_H2_summable {n q : ℕ} {hq : 0 < q} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3} {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {β : ℝ} {hβ : 0 < β} {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) :
    Summable (fun a => Γ.weight a * |Γ.spec.eigval a| * ‖Γ.spec.eigvec a‖^2) := by
  obtain ⟨C,hC,hcount⟩ := count_eigenvalues_le_polynomial (n+1) q hp2 hp3 w lam hlam
  obtain ⟨K,hK,hvec⟩ := normalized_eigenvector_h2_bound (n+1) q hp2 hp3 w lam hlam
  have hs := Γ.spec.summable_boltzmann_moment hC.le (norm_nonneg v) (12*(n+1)) (hcount v Γ.spec) 17 hβ
  apply (hs.mul_left (K^2 / Γ.partition)).of_nonneg_of_le
  · intro a
    rw [Γ.weight_eq]
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le Γ.partition_pos.le) (abs_nonneg _)) (sq_nonneg _)
  · intro a
    let B := 1 + ‖v‖ + |Γ.spec.eigval a|
    obtain ⟨ha,he⟩ := Γ.spec.eigen_eq a
    have h₁ : ‖Γ.spec.eigvec a‖ ≤ K * B^8 := hvec v _ _ ha (Γ.spec.orthonormal.norm_eq_one a) he
    have h₂ : |Γ.spec.eigval a| ≤ B := by dsimp [B]; linarith [norm_nonneg v]
    have hZ := Γ.partition_pos
    have hB : 0 ≤ B := by dsimp [B]; positivity
    rw [Γ.weight_eq]
    change _ ≤ K^2 / Γ.partition * (B^17 * Real.exp _)
    calc
      _ ≤ (Real.exp (-β * Γ.spec.eigval a) / Γ.partition) * B * (K * B^8)^2 := by
        gcongr
      _ = _ := by ring

theorem PeriodicGroundStateEnsemble.H2_summable {n q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3} {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    Summable (fun a => Γ.weight a * ‖Γ.stateH2 a‖^2) := by
  obtain ⟨K,hK,hvec⟩ := normalized_eigenvector_h2_bound (n+1) q hp2 hp3 w lam hlam
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  have hw : Summable Γ.weight := by
    by_contra h
    exact zero_ne_one ((tsum_eq_zero_of_not_summable h).symm.trans Γ.weight_tsum)
  apply (hw.mul_right ((K*(1+‖v‖+|E|)^8)^2)).of_nonneg_of_le
  · exact fun a => mul_nonneg (Γ.weight_nonneg a) (sq_nonneg _)
  · intro a
    obtain ⟨ha,he⟩ := Γ.is_ground_eigen a
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hvec v _ _ ha (Γ.orthonormal.norm_eq_one a) he) 2) (Γ.weight_nonneg a)

theorem HasDensityLaplacian.congr_ae {ρ g ρ' g' : Torus3 → ℝ} (h : HasDensityLaplacian ρ g)
    (hρ : ρ =ᵐ[lebesgueTorus3] ρ') (hg : g =ᵐ[lebesgueTorus3] g') : HasDensityLaplacian ρ' g' := by
  intro φ hφ
  exact (integral_congr_ae (hρ.mono fun x hx => congrArg (_ * ·) hx.symm)).trans <|
    (h φ hφ).trans (integral_congr_ae (hg.mono fun x hx => congrArg (φ x * ·) hx))

/-- Absolute summation in the density and source spaces preserves the distributional equation. -/
theorem HasDensityLaplacian.tsum {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ g : ι → Lp ℝ p lebesgueTorus3) (hρ : Summable ρ) (hg : Summable g)
    (h : ∀ a, HasDensityLaplacian (ρ a) (g a)) :
    HasDensityLaplacian ⇑(∑' a, ρ a) ⇑(∑' a, g a) := by
  intro φ hφ
  let A : C(Torus3, ℝ) := ⟨fun x => -(1/2 : ℝ) * ∑ i, periodicSecondPartialReal i i φ x, continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_periodicPartialReal (contDiff_periodicPartialReal hφ i) i)⟩
  let T : C(Torus3, ℝ) := ⟨φ,continuous_of_contDiff_torusLift hφ⟩
  change (∫ x, A x * _ ∂lebesgueTorus3) = (∫ x, T x * _ ∂lebesgueTorus3)
  rw [← periodicTestCLM_apply p, ← periodicTestCLM_apply p,
    (periodicTestCLM p A).map_tsum hρ, (periodicTestCLM p T).map_tsum hg]
  apply tsum_congr
  intro a
  rw [periodicTestCLM_apply, periodicTestCLM_apply]
  exact h a φ hφ

theorem PeriodicW2p0.hasDensityLaplacian {p : ℝ≥0∞} {hp : 1 < p} {ht : p ≠ ⊤}
    (u : PeriodicW2p0 p hp ht) : HasDensityLaplacian u.val.toLp (negHalfLaplacianCLE hp ht u).val := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  intro φ hφ
  let T : C(Torus3, ℝ) := ⟨φ,continuous_of_contDiff_torusLift hφ⟩
  have h (i : Fin 3) : (∫ x, periodicSecondPartialReal i i φ x * u.val.toLp x ∂lebesgueTorus3) =
      periodicTestCLM p T (u.val.d2 i i) := by
    rw [periodicTestCLM_apply]
    have h₁ := u.val.hasDeriv1 i (periodicPartialReal i φ) (contDiff_periodicPartialReal hφ i)
    have h₂ := u.val.hasDeriv2 i i φ hφ
    simp only [smul_eq_mul] at h₁ h₂
    exact h₁.trans (by rw [h₂, neg_neg]; rfl)
  have hi (i : Fin 3) : Integrable (fun x => periodicSecondPartialReal i i φ x * u.val.toLp x) lebesgueTorus3 := by
    let D : C(Torus3,ℝ) := ⟨_, continuous_periodicPartialReal (contDiff_periodicPartialReal hφ i) i⟩
    exact ((Lp.memLp u.val.toLp).integrable hp.le).bdd_mul D.continuous.aestronglyMeasurable
      (.of_forall D.norm_coe_le_norm)
  change _ = ∫ x, T x * _ ∂lebesgueTorus3
  rw [← periodicTestCLM_apply, negHalfLaplacianCLE_apply, map_smul, map_sum, smul_eq_mul]
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => h i)

/-- Testing the position marginal against a bounded scalar function can be done before disintegration. -/
private theorem integral_first_marginal {n : ℕ} (B : Torus3 → ℝ) (F : Torus3N (n+1) → ℝ)
    (hi : Integrable (fun X => B (X 0) * F X) (lebesgueTorus3N (n+1))) :
    (∫ x, B x * ∫ Y, F (Fin.cons x Y) ∂lebesgueTorus3N n ∂lebesgueTorus3) =
      ∫ X, B (X 0) * F X ∂lebesgueTorus3N (n+1) := by
  let e := torusSplit (n := n) 0
  have he := (measurePreserving_torusSplit (n := n) 0).symm
  let f (X : Torus3N (n+1)) := B (X 0) * F X
  calc
    _ = ∫ x, ∫ Y, (f ∘ e.symm) (x,Y) ∂lebesgueTorus3N n ∂lebesgueTorus3 := by
      simp only [Function.comp_apply,e,split_zero_cons,f,Fin.cons_zero,integral_const_mul]
    _ = _ := (integral_prod _ (he.integrable_comp_of_integrable hi)).symm.trans (he.integral_comp' f)

private theorem integral_pair_marginal {n q : ℕ} (B : Torus3 × Torus3 → ℝ) (u : L2Torus3N (n+2) q)
    (hi : Integrable (fun X => B (X 0,X 1) * ‖u X‖^2) (lebesgueTorus3N (n+2))) :
    (∫ x, (∫ y, B (x,y) * physicalPairMarginal (n := n) (q := q) u (x,y) ∂lebesgueTorus3) ∂lebesgueTorus3) =
      ∫ X, B (X 0,X 1) * ‖u X‖^2 ∂lebesgueTorus3N (n+2) := by
  let e := torusSplitPair (n := n) 0 1 (Ne.symm Fin.zero_ne_one)
  let f (X : Torus3N (n+2)) := B (X 0,X 1) * ‖u X‖^2
  have he := (measurePreserving_torusSplitPair (n := n) 0 1 (Ne.symm Fin.zero_ne_one)).symm
  have h := he.integrable_comp_of_integrable hi
  have hxy (xy : Torus3 × Torus3) : (∫ Y, (f ∘ e.symm) (xy,Y) ∂lebesgueTorus3N n) =
      B xy * physicalPairMarginal (n := n) (q := q) u xy := by
    simp only [Function.comp_apply,e,pairPosition_eq_split,f,pairPosition,Fin.cons_zero,Fin.cons_one,Prod.mk.eta,
      physicalPairMarginal,integral_const_mul]
  calc
    _ = ∫ xy, ∫ Y, (f ∘ e.symm) (xy,Y) ∂lebesgueTorus3N n ∂(lebesgueTorus3.prod lebesgueTorus3) := by
      rw [integral_prod _ h.integral_prod_left]
      exact integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => (hxy (x,y)).symm))
    _ = _ := (integral_prod _ h).symm.trans (he.integral_comp' f)

private theorem integral_permuted_potential {m q : ℕ} (u : L2AsTorus m q)
    (π : Equiv.Perm (Fin m)) (F : Torus3N m → ℝ) :
    (∫ X, F (X ∘ π) * ‖u.toL2 X‖^2 ∂lebesgueTorus3N m) =
      ∫ X, F X * ‖u.toL2 X‖^2 ∂lebesgueTorus3N m := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Torus3) π.symm
  have he := measurePreserving_piCongrLeft (fun _ : Fin m => lebesgueTorus3) π.symm
  have eX (X : Torus3N m) : e X = X ∘ π := by
    funext l
    simpa only [e, Function.comp_apply, π.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Torus3) π.symm X (π l)
  have hp := torusPermL2_ae (m := m) (q := q) π u.toL2
  have hu := (mem_antisymmetric_iff (m := m) (q := q) u.toL2).mp u.property π
  rw [hu] at hp
  have hsign : ‖((π.sign : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (π.sign) with h|h <;> simp [h]
  calc
    _ = ∫ X, F (e X) * ‖u.toL2 (e X)‖^2 ∂lebesgueTorus3N m := by
      apply integral_congr_ae
      filter_upwards [hp, Lp.coeFn_smul ((π.sign : ℤ) : ℂ) u.toL2] with X hx hy
      have hn := congrArg norm (hy.symm.trans hx)
      simp only [Pi.smul_apply, norm_smul, hsign, one_mul, LinearIsometryEquiv.norm_map] at hn
      rw [← eX, hn]
    _ = _ := he.integral_comp e.measurableEmbedding (fun X => F X * ‖u.toL2 X‖^2)

set_option maxHeartbeats 1200000 in
private theorem eigen_energy_balance {m q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus m q)
    (hx : H2AsTorus.toL2As (N := m) (q := q) Ψ ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).domain)
    (he : periodicHamiltonian m q hp2 hp3 v w lam hlam ⟨_,hx⟩ =
      (E : ℂ) • H2AsTorus.toL2As (N := m) (q := q) Ψ) :
    let U := H2AsTorus.toL2 (N := m) (q := q) Ψ
    let D (j : Fin m) (b : Fin 3) := H1Torus3N.toL2 (N := m) (q := q) (H2Torus3N.d1 (q := q) j b Ψ.val)
    E * ‖U‖^2 = (1/2 : ℝ) * (∑ j, ∑ b, ‖D j b‖^2) +
      (∑ j : Fin m, ∫ X, v.val (X j) * ‖U X‖^2 ∂lebesgueTorus3N m) +
      lam * ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, ∫ X, w.pot (X i-X j) * ‖U X‖^2 ∂lebesgueTorus3N m := by
  intro U D
  let u := H2AsTorus.toH1As (N := m) (q := q) Ψ
  have hh := periodicHamiltonian_form_eq m q hp2 hp3 v w lam hlam u Ψ
  dsimp only at hh
  change ⟪H2AsTorus.toL2As (N := m) (q := q) Ψ, periodicHamiltonian m q hp2 hp3 v w lam hlam ⟨_,hx⟩⟫_ℂ = _ at hh
  rw [he, inner_smul_right] at hh
  have hv := ((Lp.memLp v.val).mono_exponent hp2).coeFn_toLp
  have hD (j : Fin m) (b : Fin 3) : H1AsTorus.d1 (q := q) j b u = D j b :=
    (H2Torus3N.d1_toL2 (q := q) Ψ.val (j,b)).symm
  have hf (j : Fin m) :
      (∫ X, ((toL2Lp v.val hp2) (X j) : ℂ) * ⟪U X,U X⟫_ℂ ∂lebesgueTorus3N m) =
      ((∫ X, v.val (X j) * ‖U X‖^2 ∂lebesgueTorus3N m : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    have h' : ⇑(toL2Lp v.val hp2) =ᵐ[lebesgueTorus3] ⇑v.val := hv
    filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin m => lebesgueTorus3) j).ae h'] with X hX
    simp only [hX, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
  have hg (i j : Fin m) :
      (∫ X, (w.pot (X i-X j) : ℂ) * ⟪U X,U X⟫_ℂ ∂lebesgueTorus3N m) =
      ((∫ X, w.pot (X i-X j) * ‖U X‖^2 ∂lebesgueTorus3N m : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
  change (E : ℂ) * ⟪U,U⟫_ℂ =
    (1/2 : ℂ) * (∑ j, ∑ b, ⟪H1AsTorus.d1 (q := q) j b u,H1AsTorus.d1 (q := q) j b u⟫_ℂ) +
      (∑ j, ∫ X, ((toL2Lp v.val hp2) (X j) : ℂ) * ⟪U X,U X⟫_ℂ ∂lebesgueTorus3N m) +
      (lam : ℂ) * ∑ i, ∑ j ∈ Finset.Ioi i, ∫ X, (w.pot (X i-X j) : ℂ) * ⟪U X,U X⟫_ℂ ∂lebesgueTorus3N m at hh
  simp_rw [hf, hg, hD, inner_self_eq_norm_sq_to_K] at hh
  apply Complex.ofReal_injective
  push_cast
  exact hh

private theorem densityIntegral_with {n q : ℕ} (u : L2AsTorus (n+1) q) (z : Torus3 → ℝ)
    (hi : Integrable (fun X : Torus3N (n+1) => z (X 0) * ‖u.toL2 X‖^2) (lebesgueTorus3N (n+1))) :
    (∫ x, z x * periodicDensity (n := n) (q := q) u x ∂lebesgueTorus3) =
      ((n+1 : ℕ) : ℝ) * ∫ X, z (X 0) * ‖u.toL2 X‖^2 ∂lebesgueTorus3N (n+1) := by
  rw [← integral_first_marginal z (fun X => ‖u.toL2 X‖^2) hi, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x => by unfold periodicDensity; simp only [split_zero_cons]; ring

private theorem pairDensityIntegral_with {n q : ℕ} (u : L2AsTorus (n+2) q) (B : Torus3 × Torus3 → ℝ)
    (hi : Integrable (fun X => B (X 0,X 1) * ‖u.toL2 X‖^2) (lebesgueTorus3N (n+2))) :
    (∫ x, (∫ y, B (x,y) * periodicPairDensity (N := n+2) (q := q) u (x,y) ∂lebesgueTorus3) ∂lebesgueTorus3) =
      (((n+2 : ℕ) : ℝ) * (n+1 : ℕ)) * ∫ X, B (X 0,X 1) * ‖u.toL2 X‖^2 ∂lebesgueTorus3N (n+2) := by
  rw [← integral_pair_marginal B u.toL2 hi, periodicPairDensity_eq_scaled_marginal (n := n) (q := q) u]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (B _)]
  rw [show (fun x => ∫ y, (((n+2 : ℕ) : ℝ) * (n+1 : ℕ)) * (B (x,y) * physicalPairMarginal u.toL2 (x,y)) ∂lebesgueTorus3) =
      fun x => (((n+2 : ℕ) : ℝ) * (n+1 : ℕ)) * ∫ y, B (x,y) * physicalPairMarginal u.toL2 (x,y) ∂lebesgueTorus3 from
      funext fun _ => integral_const_mul .., integral_const_mul]

private theorem spectatorTerm_integral {n q : ℕ} (w : AdmissiblePairInteraction) (Ψ : H2AsTorus (n+1) q)
    (hI : ∀ i j : Fin n, i < j → Integrable (fun X : Torus3N (n+1) =>
      w.pot (X i.succ-X j.succ) * ‖H2AsTorus.toL2 (N := n+1) (q := q) Ψ X‖^2) (lebesgueTorus3N (n+1))) :
    let U := H2AsTorus.toL2 (N := n+1) (q := q) Ψ
    (∫ x, densitySpectatorTerm (n := n) (q := q) w Ψ x ∂lebesgueTorus3) =
      ((n+1 : ℕ) : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ X, w.pot (X i.succ-X j.succ) * ‖U X‖^2 ∂lebesgueTorus3N (n+1) := by
  intro U
  let F (i j : Fin n) (X : Torus3N (n+1)) := w.pot (X i.succ-X j.succ) * ‖U X‖^2
  let M (i j : Fin n) (x : Torus3) := ∫ Y, F i j ((torusSplit 0).symm (x,Y)) ∂lebesgueTorus3N n
  have he := (measurePreserving_torusSplit (n := n) 0).symm
  have hm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : Integrable (M i j) lebesgueTorus3 :=
    (he.integrable_comp_of_integrable (hI i j (Finset.mem_Ioi.mp hj))).integral_prod_left
  have hM (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
      (∫ x, M i j x ∂lebesgueTorus3) = ∫ X, F i j X ∂lebesgueTorus3N (n+1) :=
    (integral_prod _ (he.integrable_comp_of_integrable (hI i j (Finset.mem_Ioi.mp hj)))).symm.trans
      (he.integral_comp' (F i j))
  have hterm (x : Torus3) : densitySpectatorTerm (n := n) (q := q) w Ψ x =
      ((n+1 : ℕ) : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, M i j x := by
    simp only [densitySpectatorTerm,M,F,split_zero_cons,Fin.cons_succ]; rfl
  simp_rw [hterm]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hm i))]
  apply congrArg (((n+1 : ℕ) : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (hm i)]
  exact Finset.sum_congr rfl (hM i)

private theorem pairDensityIntegral_sum {n q : ℕ} (u : L2AsTorus (n+1) q) (B : Torus3 × Torus3 → ℝ)
    (hi : ∀ j : Fin n, Integrable (fun X => B (X 0,X j.succ) * ‖u.toL2 X‖^2) (lebesgueTorus3N (n+1))) :
    (∫ x, (∫ y, B (x,y) * periodicPairDensity (N := n+1) (q := q) u (x,y) ∂lebesgueTorus3) ∂lebesgueTorus3) =
      ((n+1 : ℕ) : ℝ) * ∑ j : Fin n, ∫ X, B (X 0, X j.succ) * ‖u.toL2 X‖^2 ∂lebesgueTorus3N (n+1) := by
  cases n with
  | zero =>
    have hpair (x y : Torus3) : periodicPairDensity (N := 0+1) (q := q) u (x,y) = 0 := rfl
    simp only [hpair, mul_zero, integral_zero, Finset.sum_of_isEmpty]
  | succ n =>
    let f (j : Fin (n+1)) := ∫ X, B (X 0, X j.succ) * ‖u.toL2 X‖^2 ∂lebesgueTorus3N (n+2)
    have he (j : Fin (n+1)) : f j = f 0 := by
      let π := Equiv.swap (0 : Fin (n+1)).succ j.succ
      have h := integral_permuted_potential (m := n+2) (q := q) u π (fun X => B (X 0, X 1))
      have h₀ : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero _)) (Ne.symm (Fin.succ_ne_zero _))
      have h₁ : π 1 = j.succ := Equiv.swap_apply_left ..
      simpa only [f, Function.comp_apply, h₀, h₁, Fin.succ_zero_eq_one] using h
    rw [pairDensityIntegral_with (n := n) (q := q) u B (hi 0)]
    change _ = ((n+2 : ℕ) : ℝ) * ∑ j, f j
    simp_rw [he]
    simp [nsmul_eq_mul, mul_assoc,f]

private theorem strictPair_succ_split {n : ℕ} (G : Fin (n+1) → Fin (n+1) → ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, G i j) =
      (∑ j : Fin n, G 0 j.succ) + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, G i.succ j.succ := by
  classical
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [show Finset.Ioi (0 : Fin (n+1)) = Finset.univ.image Fin.succ by
      ext j; refine Fin.cases (by simp [Fin.succ_ne_zero]) (fun a => ?_) j; simp]
    rw [Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective n h)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Fin.finsetImage_succ_Ioi, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective n h)]

private theorem potential_normsq_integrable {m q : ℕ} (u : H2Torus3N m q)
    (z : Lp ℂ 2 lebesgueTorus3) (a : Torus3 → ℝ) (hz : ⇑z =ᵐ[lebesgueTorus3] fun x => (a x : ℂ)) :
    let U := H2Torus3N.toL2 (N := m) (q := q) u
    (∀ j, Integrable (fun X => a (X j) * ‖U X‖^2) (lebesgueTorus3N m)) ∧
      ∀ i j, i ≠ j → Integrable (fun X => a (X i - X j) * ‖U X‖^2) (lebesgueTorus3N m) := by
  intro U
  have h := physical_terms_integrable (m := m) (q := q) u U z a hz
  have realPart (F : Torus3N m → ℝ) (hF : Integrable (fun X => (F X : ℂ) * ⟪U X,U X⟫_ℂ) (lebesgueTorus3N m)) :
      Integrable (fun X => F X * ‖U X‖^2) (lebesgueTorus3N m) := by
    have hh := hF.re
    change Integrable (fun X => ((F X : ℂ) * ⟪U X,U X⟫_ℂ).re) _ at hh
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using hh
  exact ⟨fun j => realPart _ (h.1 j), fun i j hij => realPart _ (h.2 i j hij)⟩

private theorem integral_density_terms {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A K B W S : α → ℝ) (lam : ℝ) (hA : Integrable A μ) (hK : Integrable K μ)
    (hB : Integrable B μ) (hW : Integrable W μ) (hS : Integrable S μ) :
    (∫ x, 2 * A x - K x - 2 * B x - 2 * lam * W x - 2 * lam * S x ∂μ) =
      2 * (∫ x, A x ∂μ) - (∫ x, K x ∂μ) - 2 * (∫ x, B x ∂μ) -
        2 * lam * (∫ x, W x ∂μ) - 2 * lam * (∫ x, S x ∂μ) := by
  have h₁ := (hA.const_mul 2).sub hK
  have h₂ := h₁.sub (hB.const_mul 2)
  have h₃ := h₂.sub (hW.const_mul (2*lam))
  simp only [Pi.sub_def] at h₁ h₂ h₃
  rw [integral_sub h₃ (hS.const_mul (2*lam)), integral_sub h₂ (hW.const_mul (2*lam)), integral_sub h₁ (hB.const_mul 2),
    integral_sub (hA.const_mul 2) hK]
  simp only [integral_const_mul]

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2000000 in
theorem densityIdentityRHS_integral_zero {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (hx : H2AsTorus.toL2As (N := n+1) (q := q) Ψ ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain)
    (he : periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,hx⟩ =
      (E : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) Ψ) :
    (∫ x, densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ x ∂lebesgueTorus3) = 0 := by
  let U := H2AsTorus.toL2 (N := n+1) (q := q) Ψ
  let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
  let N : ℝ := (n+1 : ℕ)
  let μ := lebesgueTorus3N (n+1)
  let A (j : Fin (n+1)) := ∫ X, v.val (X j) * ‖U X‖^2 ∂μ
  let B (i j : Fin (n+1)) := ∫ X, w.pot (X i-X j) * ‖U X‖^2 ∂μ
  let D (j : Fin (n+1)) (i : Fin 3) := ‖H1Torus3N.toL2 (N := n+1) (q := q) (H2Torus3N.d1 (q := q) j i Ψ.val)‖^2
  let ρ := periodicDensity (n := n) (q := q) u
  let P := periodicPairDensity (N := n+1) (q := q) u
  let K := densityKineticTerm (n := n) (q := q) Ψ
  let S := densitySpectatorTerm (n := n) (q := q) w Ψ
  let f (x : Torus3) := ∫ y, v.val y * P (x,y) ∂lebesgueTorus3
  let g (x : Torus3) := ∫ y, w.pot (x-y) * P (x,y) ∂lebesgueTorus3
  have hv := ((Lp.memLp v.val).mono_exponent hp2).coeFn_toLp
  let zv := Complex.ofRealCLM.compLp (toL2Lp v.val hp2)
  have hzv : ⇑zv =ᵐ[lebesgueTorus3] fun x => (v.val x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (toL2Lp v.val hp2),hv] with x h₁ h₂
    exact h₁.trans (congrArg Complex.ofReal h₂)
  have hw := w.pot_memLp one_le_two (by norm_num : (2:ℝ≥0∞)<3)
  have hzw : ⇑(complexPairL2 w) =ᵐ[lebesgueTorus3] fun r => (w.pot r : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hw.toLp w.pot),hw.coeFn_toLp] with r h1 h2
    exact h1.trans (congrArg Complex.ofReal h2)
  have hVi := (potential_normsq_integrable (m := n+1) (q := q) Ψ.val zv v.val hzv).1
  have hWi := (potential_normsq_integrable (m := n+1) (q := q) Ψ.val (complexPairL2 w) w.pot hzw).2
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hV0 : Integrable (fun X : Torus3N (n+1) => v.val (X 0) * ‖U X‖^2) μ := hVi 0
  have hEV : Integrable (fun X : Torus3N (n+1) => (E - v.val (X 0)) * ‖U X‖^2) μ := by
    simpa only [sub_mul, Pi.sub_def] using (hsq.const_mul E).sub hV0
  have hA : (∫ x, (E-v.val x) * ρ x ∂lebesgueTorus3) = N * (E * ‖U‖^2 - A 0) := by
    rw [densityIntegral_with (n := n) (q := q) u (fun x => E-v.val x) hEV]
    change N * (∫ X, (E-v.val (X 0)) * ‖U X‖^2 ∂μ) = _
    simp_rw [sub_mul]
    rw [integral_sub (hsq.const_mul E) hV0, integral_const_mul, integral_sq_norm_complexLp2]
  have hF : (∫ x, f x ∂lebesgueTorus3) = N * ∑ j : Fin n, A j.succ :=
    pairDensityIntegral_sum (n := n) (q := q) u (fun z => v.val z.2) (fun j => hVi j.succ)
  have hG : (∫ x, g x ∂lebesgueTorus3) = N * ∑ j : Fin n, B 0 j.succ :=
    pairDensityIntegral_sum (n := n) (q := q) u (fun z => w.pot (z.1-z.2)) (fun j => hWi 0 j.succ (Ne.symm j.succ_ne_zero))
  have hS : (∫ x, S x ∂lebesgueTorus3) = N * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, B i.succ j.succ :=
    spectatorTerm_integral (n := n) (q := q) w Ψ (fun i j hij => hWi i.succ j.succ ((Fin.succ_injective _).ne hij.ne))
  have hK : (∫ x, K x ∂lebesgueTorus3) = N * ∑ j, ∑ i, D j i :=
    densityKineticTerm_integral (n := n) (q := q) Ψ
  have hρ : MemLp ρ ⊤ lebesgueTorus3 := (periodicDensity_Linfty_bound (n := n) (q := q) Ψ).trans_lt ENNReal.ofReal_lt_top
  have ha : Integrable (fun x => (E-v.val x)*ρ x) lebesgueTorus3 :=
    (((memLp_const (μ := lebesgueTorus3) (p := p) E).sub (Lp.memLp v.val)).fun_mul (r := p) hρ).integrable (one_le_two.trans hp2)
  obtain ⟨hf,hg⟩ := pairTerms_memLp (n := n) (q := q) hp2 v.val w Ψ
  have hz := integral_density_terms (fun x => (E-v.val x)*ρ x) K f g S lam ha
    ((densityKineticTerm_memLp3 (n := n) (q := q) Ψ).integrable (by norm_num))
    (hf.integrable (by norm_num)) (hg.integrable (by norm_num))
    ((densitySpectatorTerm_memLp3 (n := n) (q := q) w Ψ).integrable (by norm_num))
  rw [hA,hK,hF,hG,hS] at hz
  have hh := eigen_energy_balance (m := n+1) (q := q) hp2 hp3 v w lam hlam E Ψ hx he
  change E * ‖U‖^2 = (1/2 : ℝ) * (∑ j, ∑ i, D j i) + (∑ j, A j) + lam * (∑ i, ∑ j ∈ Finset.Ioi i, B i j) at hh
  rw [Fin.sum_univ_succ A, strictPair_succ_split B] at hh
  unfold densityIdentityRHS
  simp_rw [mul_assoc (2:ℝ) (E - _)]
  exact hz.trans (by linear_combination 2 * N * hh)

private def modeMultiplication {X H : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : C(X,ℂ)) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  ((ContinuousLinearMap.lsmul ℂ ℂ (E := H)).holderL μ ⊤ 2 2) (ContinuousMap.toLp ⊤ μ ℂ χ)

private theorem modeMultiplication_ae {X H : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : C(X,ℂ)) (u : Lp H 2 μ) :
    ⇑(modeMultiplication μ χ u) =ᵐ[μ] fun x => χ x • u x := by
  have h := (ContinuousLinearMap.lsmul ℂ ℂ (E := H)).coeFn_holder (r := 2)
    (ContinuousMap.toLp ⊤ μ ℂ χ) u
  filter_upwards [h, ContinuousMap.coeFn_toLp (p := ⊤) μ (𝕜 := ℂ) χ] with x hx hy
  exact hx.trans (congrArg (· • u x) hy)

private def manyCharacter {m : ℕ} (k : TorusMode m) : C(Torus3N m,ℂ) :=
  ⟨characterN k, continuous_characterN k⟩

local instance (m : ℕ) : BorelSpace (Torus3N m) := by
  change BorelSpace (Fin m → Torus3)
  exact Pi.borelSpace

private theorem physicalFourierCoeff_modeMul {m q : ℕ} (k l : TorusMode m) (u : L2Torus3N m q) :
    physicalFourierCoeff (l+k) (modeMultiplication (lebesgueTorus3N m) (manyCharacter k) u) =
      physicalFourierCoeff l u := by
  let M : L2Torus3N m q →L[ℂ] L2Torus3N m q := modeMultiplication (lebesgueTorus3N m) (manyCharacter k)
  let e : TorusMode m ≃ TorusMode m := Equiv.addRight k
  apply fourierCoeff_of_map_modes M e (ContinuousLinearMap.id ℂ _) _ u l
  intro a v
  apply Lp.ext
  filter_upwards [modeMultiplication_ae (lebesgueTorus3N m) (manyCharacter k) (spinFourierMode a v),
    spinFourierMode_ae a v, spinFourierMode_ae (a+k) v] with X hM h₁ h₂
  change M (spinFourierMode a v) X = spinFourierMode (a+k) v X
  rw [show M (spinFourierMode a v) X = characterN k X • spinFourierMode a v X from hM,h₁,h₂,
    characterN_add_mode, smul_comm (characterN k X) (_ : ℝ), smul_smul, mul_comm (characterN k X)]

private theorem outerFourierCoeff_modeMul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k l : Fin 3 → ℤ) (u : Lp H 2 lebesgueTorus3) :
    normalizedFourierCoeff H (l+k) (modeMultiplication lebesgueTorus3 (char3C k) u) =
      normalizedFourierCoeff H l u := by
  let M : Lp H 2 lebesgueTorus3 →L[ℂ] Lp H 2 lebesgueTorus3 := modeMultiplication lebesgueTorus3 (char3C k)
  change parsevalEquivTorus3 H (lebesgueToHaarSingle H (M u)) (l+k) =
    parsevalEquivTorus3 H (lebesgueToHaarSingle H u) l
  simp only [parsevalEquivTorus3_apply, fourierCoeff3]
  apply integral_congr_ae
  have hm := (show haarTorus3 ≤ lebesgueTorus3 from haarTorus3_le_lebesgueTorus3CZ).absolutelyContinuous.ae_le
  filter_upwards [lebesgueToHaarSingle_ae (M u), lebesgueToHaarSingle_ae u,
    hm (modeMultiplication_ae lebesgueTorus3 (char3C k) u)] with x hx hy hz
  have hχ := congrArg (fun f : C(Torus3,ℂ) => f x) (char3C_mul l k).symm
  change char3 (l+k) x = char3 l x * char3 k x at hχ
  rw [hx, hy, show M u x = char3 k x • u x from hz, hχ, map_mul, smul_comm (Real.sqrt torusVol), smul_smul]
  simp [mul_assoc, Complex.conj_mul', norm_char3]

private def firstMode {n : ℕ} (k : Fin 3 → ℤ) : TorusMode (n+1) := Fin.cons k 0

private theorem firstMode_char {n : ℕ} (k : Fin 3 → ℤ) (X : Torus3N (n+1)) :
    manyCharacter (firstMode k) X = char3 k (X 0) := by
  simp [manyCharacter,characterN,firstMode,Fin.prod_univ_succ,char3]

private theorem splitMode_add_first {n : ℕ} (l k : Fin 3 → ℤ) (r : TorusMode n) :
    splitMode (l+k,r) = splitMode (l,r) + firstMode k := by
  change Fin.insertNth (α := fun _ : Fin (n+1) => Fin 3 → ℤ) 0 (l+k) r = _
  simp only [splitMode, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero', firstMode]
  funext j
  exact Fin.cases (by simp) (fun a => by simp) j

private theorem modeMul_outerWave {n q : ℕ} (k : Fin 3 → ℤ) (u : L2Torus3N (n+1) q) :
    modeMultiplication lebesgueTorus3 (char3C k) (outerWave n q u) =
      outerWave n q (modeMultiplication (lebesgueTorus3N (n+1)) (manyCharacter (firstMode k)) u) := by
  let e := (lebesgueToHaarSingle (SliceL2 n q)).trans (parsevalEquivTorus3 _)
  apply e.injective
  apply Subtype.ext
  funext t
  obtain ⟨l,rfl⟩ := (Equiv.addRight k).surjective t
  change normalizedFourierCoeff _ (l+k) _ = normalizedFourierCoeff _ (l+k) _
  rw [outerFourierCoeff_modeMul, outerWave_fourier, outerWave_fourier]
  congr 1
  apply Subtype.ext
  funext r
  change physicalFourierCoeff (splitMode (l,r)) u = physicalFourierCoeff (splitMode (l+k,r)) _
  rw [splitMode_add_first, physicalFourierCoeff_modeMul]

private theorem modeMul_inner_eq_integral {X H : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : C(X,ℂ)) (u v : Lp H 2 μ) :
    ⟪modeMultiplication μ χ u,v⟫_ℂ = ∫ x, star (χ x) * ⟪u x,v x⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modeMultiplication_ae μ χ u] with x hx
  rw [hx, inner_smul_left]; rfl

private theorem grad_mode_integral {n q : ℕ} (k : Fin 3 → ℤ) (d : H1Torus3N (n+1) q) :
    let U := H1Torus3N.toL2 (N := n+1) (q := q) d
    (∫ x, star (char3 k x) * (‖firstParticleL6 n q d x‖^2 : ℝ) ∂lebesgueTorus3) =
      ⟪modeMultiplication (lebesgueTorus3N (n+1)) (manyCharacter (firstMode k)) U,U⟫_ℂ := by
  intro U
  rw [← (outerWave n q).inner_map_map, ← modeMul_outerWave (k := k), modeMul_inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [firstParticleL6_ae (n := n) (q := q) d] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

private theorem shifted_kinetic_form {m q : ℕ} (k : TorusMode m) (Ψ : H2Torus3N m q) :
    let U := H2Torus3N.toL2 (N := m) (q := q) Ψ
    let M : L2Torus3N m q →L[ℂ] L2Torus3N m q := modeMultiplication (lebesgueTorus3N m) (manyCharacter k)
    let T := spinKinetic m q ⟨U, (spinKinetic_mem_iff_H2 U).mpr ⟨Ψ,rfl⟩⟩
    let D (j : Fin m) (i : Fin 3) := H1Torus3N.d1 (q := q) j i (H2Torus3N.toH1 (N := m) (q := q) Ψ)
    ⟪M U,T⟫_ℂ + ⟪M T,U⟫_ℂ - ∑ j, ∑ i, ⟪M (D j i), D j i⟫_ℂ =
      ((torusFreqSq k / 2 : ℝ) : ℂ) * ⟪M U,U⟫_ℂ := by
  intro U M T D
  let P := physicalFourierCoeff (N := m) (q := q)
  have hc (l : TorusMode m) (x : L2Torus3N m q) : P l (M x) = P (l-k) x := by
    simpa only [sub_add_cancel] using physicalFourierCoeff_modeMul k (l-k) x
  have hsum (x y : L2Torus3N m q) : HasSum (fun l => ⟪P (l-k) x,P l y⟫_ℂ) ⟪M x,y⟫_ℂ := by
    let e := physicalFourierEquiv m q
    have h := lp.hasSum_inner (𝕜 := ℂ) (e (M x)) (e y)
    rw [e.inner_map_map] at h
    exact h.congr_fun fun l => congrArg (⟪·,P l y⟫_ℂ) (hc l x).symm
  have ht (l) : P l T = ((torusFreqSq l / 2 : ℝ) : ℂ) • P l U := spinKinetic_fourierCoeff _ l
  have hd (l j i) : P l (D j i) = (Complex.I * l j i) • P l U :=
    (H2Torus3N.toH1 (N := m) (q := q) Ψ).fourierCoeff_d1 (j,i) l
  have h := ((hsum U T).add (hsum T U)).sub
    (hasSum_sum fun j (_ : j ∈ Finset.univ) => hasSum_sum fun i (_ : i ∈ Finset.univ) => hsum (D j i) (D j i))
  apply h.unique
  apply ((hsum U U).mul_left ((torusFreqSq k / 2 : ℝ) : ℂ)).congr_fun
  intro l
  let Z := ⟪P (l-k) U, P l U⟫_ℂ
  have hder (j i) : ⟪P (l-k) (D j i), P l (D j i)⟫_ℂ =
      ((l j i : ℂ) * ((l j i : ℂ) - (k j i : ℂ))) * Z := by
    rw [hd,hd,inner_smul_left,inner_smul_right]
    simp only [map_mul, Complex.conj_I, map_intCast, Pi.sub_apply, Int.cast_sub, map_sub, Z]
    linear_combination -((l j i : ℂ) * ((l j i : ℂ)-(k j i : ℂ)) * ⟪P (l-k) U,P l U⟫_ℂ) * Complex.I_sq
  symm
  change _ = _ + _ - ∑ j, ∑ i, ⟪P (l-k) (D j i),P l (D j i)⟫_ℂ
  simp_rw [hder, ← Finset.sum_mul]
  rw [ht, ht, inner_smul_right, inner_smul_left]
  simp only [Complex.conj_ofReal, ← add_mul]
  dsimp only [Z]
  rw [← sub_mul]
  apply congrArg (· * Z)
  push_cast [torusFreqSq, freqSq]
  simp only [Pi.sub_apply, Int.cast_sub]
  rw [show (∑ j, ∑ i, (k j i : ℂ)^2) / 2 = ∑ j, ∑ i, (k j i : ℂ)^2 / 2 by simp_rw [Finset.sum_div]]
  simp_rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sum_Ioi_estimate {m : ℕ} (F : Fin m → Fin m → Torus3 → ℝ) (a : ℝ) (C : ℝ≥0∞)
    (h : ∀ i j, i < j → eLpNorm (F i j) 3 lebesgueTorus3 ≤ C) :
    eLpNorm (fun x => a * ∑ i, ∑ j ∈ Finset.Ioi i, F i j x) 3 lebesgueTorus3 ≤
      ‖a‖ₑ * ((m : ℝ≥0∞) * (m * C)) := by
  have he : (fun x => a * ∑ i, ∑ j ∈ Finset.Ioi i, F i j x) =
      a • ∑ i, ∑ j ∈ Finset.Ioi i, F i j := by funext x; simp
  rw [he, eLpNorm_const_smul]
  apply mul_le_mul_right _ _
  apply (eLpNorm_sum_le (by norm_num)).trans
  calc
    _ ≤ ∑ _i : Fin m, (m : ℝ≥0∞) * C := Finset.sum_le_sum fun i _ => by
      apply (eLpNorm_sum_le (by norm_num)).trans
      calc
        _ ≤ ∑ _j ∈ Finset.Ioi i, C := Finset.sum_le_sum fun j hj => h i j (Finset.mem_Ioi.mp hj)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_left _ _
          exact_mod_cast (Finset.card_le_univ (Finset.Ioi i)).trans_eq (Fintype.card_fin m)
    _ = _ := by simp [nsmul_eq_mul]

/-- Coefficient of the spectator interaction bound, including the number of possible pairs. -/
def densitySpectatorBound (n : ℕ) (w : AdmissiblePairInteraction) : ℝ≥0∞ :=
  ‖((n+1 : ℕ) : ℝ)‖ₑ * (n : ℝ≥0∞)^2 * eLpNorm w.pot (3/2) lebesgueTorus3 *
    physicalPairMarginalBound (n-1) * 9

local instance (m q : ℕ) : ENorm (H2Torus3N m q) := inferInstance

private def stateGraphSize (m q : ℕ) (Ψ : H2AsTorus m q) : ℝ≥0∞ := ‖Ψ‖ₑ

set_option synthInstance.maxHeartbeats 240000 in
private theorem spectatorSum_bound {n q : ℕ} (w : AdmissiblePairInteraction) (Ψ : H2AsTorus (n+2) q) :
    let u := Ψ.val
    let F (i j : Fin (n+1)) (x : Torus3) := ∫ Y, w.pot (Y i-Y j) *
      ‖H2Torus3N.toL2 (N := n+2) (q := q) u (Fin.cons x Y)‖^2 ∂lebesgueTorus3N (n+1)
    eLpNorm (fun x => ((n+2 : ℕ) : ℝ) * ∑ i, ∑ j ∈ Finset.Ioi i, F i j x) 3 lebesgueTorus3 ≤
      densitySpectatorBound (n+1) w * (stateGraphSize (n+2) q Ψ)^2 := by
  intro u F
  let C := eLpNorm w.pot (3/2) lebesgueTorus3 * (physicalPairMarginalBound n * (3*‖u‖ₑ)^2)
  have hs := sum_Ioi_estimate F ((n+2 : ℕ) : ℝ) C
    (fun i j hij => spectator_integral_bound (n := n) (q := q) w u i j hij.ne)
  apply hs.trans_eq
  dsimp only [C, densitySpectatorBound]
  have hnorm : stateGraphSize (n+2) q Ψ = ‖u‖ₑ := rfl
  rw [hnorm,Nat.add_sub_cancel, mul_pow]
  ring

theorem densitySpectatorTerm_bound {n q : ℕ} (w : AdmissiblePairInteraction) (Ψ : H2AsTorus (n+1) q) :
    eLpNorm (densitySpectatorTerm (n := n) (q := q) w Ψ) 3 lebesgueTorus3 ≤
      densitySpectatorBound n w * ‖Ψ‖ₑ^2 := by
  cases n with
  | zero =>
    unfold densitySpectatorTerm
    simp only [Finset.sum_of_isEmpty, mul_zero]
    exact (eLpNorm_zero (p := 3) (ε := ℝ) (μ := lebesgueTorus3)).le.trans (by positivity)
  | succ n =>
    unfold densitySpectatorTerm
    simp only [split_zero_cons]
    have H := @spectatorSum_bound n q w
    simp only [Nat.add_succ, Nat.add_zero] at H
    simp only [Nat.succ_eq_add_one] at H
    change _ ≤ densitySpectatorBound (n+1) w * (stateGraphSize ((n+1)+1) q Ψ)^2
    exact H Ψ

private theorem five_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (A K B W S : Torus3 → ℝ) (lam : ℝ) :
    eLpNorm (fun x => A x-K x-2*B x-2*lam*W x-2*lam*S x) p lebesgueTorus3 ≤
      eLpNorm A p lebesgueTorus3 + eLpNorm K p lebesgueTorus3 +
      ‖(2 : ℝ)‖ₑ * eLpNorm B p lebesgueTorus3 + ‖2*lam‖ₑ * eLpNorm W p lebesgueTorus3 +
      ‖2*lam‖ₑ * eLpNorm S p lebesgueTorus3 := by
  change eLpNorm (A-K-(2:ℝ) • B-(2*lam) • W-(2*lam) • S) p lebesgueTorus3 ≤ _
  simp_rw [← eLpNorm_const_smul]
  exact (eLpNorm_sub_le hp).trans (add_le_add_left ((eLpNorm_sub_le hp).trans
    (add_le_add_left ((eLpNorm_sub_le hp).trans (add_le_add_left (eLpNorm_sub_le hp) _)) _)) _)

set_option maxHeartbeats 2000000 in
/-- Termwise polynomial estimate with the finite-volume factors for decreasing the exponent. -/
theorem densityIdentityRHS_bound (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q) :
    let V := lebesgueTorus3 Set.univ
    let C := V ^ (1/p.toReal - 1/(3:ℝ))
    let N := ((n+1 : ℕ) : ℝ)
    let W := eLpNorm w.pot (3/2) lebesgueTorus3
    let A := ‖v.val‖ₑ * V ^ (1/(3/2:ℝ) - 1/p.toReal)
    eLpNorm (densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ) p lebesgueTorus3 ≤
      ‖(2:ℝ)‖ₑ * ((‖E‖ₑ * V ^ (1/p.toReal) + ‖v.val‖ₑ) *
        ENNReal.ofReal (N * (sliceEmbeddingConstant * ‖Ψ‖)^2)) +
      (‖N‖ₑ * ((n+1 : ℕ) * (3 * ((4*periodicSobolevL6Constant)*‖Ψ‖ₑ)^2))) * C +
      ‖(2:ℝ)‖ₑ * ((A * (periodicPairDensityBound (n+1) * ‖Ψ‖ₑ^2))*C) +
      ‖2*lam‖ₑ * ((W * (periodicPairDensityBound (n+1) * ‖Ψ‖ₑ^2))*C) +
      ‖2*lam‖ₑ * ((densitySpectatorBound n w * ‖Ψ‖ₑ^2)*C) := by
  intro V C N W A
  let ρ := periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
  let P := periodicPairDensity (N := n+1) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
  let K := densityKineticTerm (n := n) (q := q) Ψ
  let S := densitySpectatorTerm (n := n) (q := q) w Ψ
  let B (x : Torus3) := ∫ y, v.val y * P (x,y) ∂lebesgueTorus3
  let T (x : Torus3) := ∫ y, w.pot (x-y) * P (x,y) ∂lebesgueTorus3
  have hp := one_le_two.trans hp2
  have h₃₂ : (3/2 : ℝ≥0∞) ≤ p := le_trans (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num) hp2
  have hA : eLpNorm v.val (3/2) lebesgueTorus3 ≤ A := by
    simpa only [A,V,ENNReal.toReal_div,ENNReal.toReal_ofNat,Lp.eNorm_def] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ h₃₂ (Lp.aestronglyMeasurable v.val)
  have lower (F : Torus3 → ℝ) (h : MemLp F 3 lebesgueTorus3) {b : ℝ≥0∞}
      (hB : eLpNorm F 3 lebesgueTorus3 ≤ b) : eLpNorm F p lebesgueTorus3 ≤ b*C := by
    have h' := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp3.le h.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat] at h'
    exact h'.trans (mul_le_mul_left hB _)
  have hE := densityEnergyTerm_bound (n := n) (q := q) hp v.val E Ψ
  have hμ : lebesgueTorus3 ≠ 0 := by change lebesgueTorus3CZ ≠ 0; rw [← volume_eq_lebesgueTorus3CZ]; exact NeZero.ne _
  rw [eLpNorm_const E (zero_lt_one.trans_le hp).ne' hμ] at hE
  obtain ⟨hB,hT⟩ := pairTerms_memLp (n := n) (q := q) hp2 v.val w Ψ
  apply (five_eLpNorm hp (fun x => 2*(E-v.val x)*ρ x) K B T S lam).trans
  exact add_le_add (add_le_add (add_le_add (add_le_add hE
    (lower K (densityKineticTerm_memLp3 (n := n) (q := q) Ψ) (densityKineticTerm_bound (n := n) (q := q) Ψ)))
    (mul_le_mul_right (lower B hB ((densityExternalPairTerm_bound (n := n) (q := q) v.val Ψ).trans (mul_le_mul_left hA _))) _))
    (mul_le_mul_right (lower T hT (densityInteractionPairTerm_bound (n := n) (q := q) w Ψ)) _))
    (mul_le_mul_right (lower S (densitySpectatorTerm_memLp3 (n := n) (q := q) w Ψ) (densitySpectatorTerm_bound (n := n) (q := q) w Ψ)) _)

set_option maxHeartbeats 1600000 in
private theorem eigen_kinetic_ae {m q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus m q)
    (hx : H2AsTorus.toL2As (N := m) (q := q) Ψ ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).domain)
    (he : periodicHamiltonian m q hp2 hp3 v w lam hlam ⟨_,hx⟩ = (E : ℂ) • H2AsTorus.toL2As (N := m) (q := q) Ψ) :
    let U := H2AsTorus.toL2 (N := m) (q := q) Ψ
    let hU := (spinKinetic_mem_iff_H2 U).mpr ⟨Ψ.val,rfl⟩
    ∀ᵐ X ∂lebesgueTorus3N m, spinKinetic m q ⟨U,hU⟩ X = ((E - configurationPotential v.val w.pot lam X : ℝ) : ℂ) • U X := by
  intro U hU
  let S := (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
  let T := spinKinetic m q
  let Z (X : Torus3N m) : ℂ := configurationPotential v.val w.pot lam X
  let V := potentialMultiplication (E := SpinSpace m q) (lebesgueTorus3N m) Z
  have hg := (periodicHamiltonian m q hp2 hp3 v w lam hlam).mem_graph ⟨_,hx⟩
  rw [he] at hg
  change (_,_) ∈ (operatorPart S (T+V)).graph at hg
  rw [operatorPart_graph] at hg
  have ht : (U,(E : ℂ) • U) ∈ (T+V).graph := hg
  have ha := LinearPMap.mem_domain_of_mem_graph ht
  let d : V.domain := ⟨U,ha.2⟩
  have hs : (E : ℂ) • U = T ⟨U,hU⟩ + V d := (T+V).mem_graph_snd_inj ht ((T+V).mem_graph ⟨U,ha⟩) rfl
  have hv := potentialMultiplication_apply_ae (lebesgueTorus3N m) Z d
  have hp := Lp.coeFn_smul (E : ℂ) U
  rw [hs] at hp
  filter_upwards [hp,Lp.coeFn_add (T ⟨U,hU⟩) (V d),hv] with X h₁ h₂ h₃
  change V d X = Z X • U X at h₃
  change _ = (E : ℂ) • U X at h₁
  change (T ⟨U,hU⟩ + V d) X = T ⟨U,hU⟩ X + V d X at h₂
  rw [h₂,h₃] at h₁
  rw [Complex.ofReal_sub,sub_smul,← h₁]
  exact (add_sub_cancel_right ..).symm

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2000000 in
/-- The single-state source as an element of the mean-zero space, using the eigenvalue equation. -/
def eigenstateDensitySource {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (hEig : ∃ h : H2AsTorus.toL2As (N := n+1) (q := q) Ψ ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain,
      periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,h⟩ = (E : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) Ψ) :
    Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3) := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let F := densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ
  have hF := densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam E Ψ
  refine ⟨hF.toLp F, ?_⟩
  change integralTorus3CLM p (ne_top_of_lt hp3) _ = 0
  rw [integralTorus3CLM_apply,integral_congr_ae hF.coeFn_toLp]
  exact densityIdentityRHS_integral_zero hp2 hp3 v w lam hlam E Ψ hEig.choose hEig.choose_spec

def CanonicalGibbsState.densitySource {n q : ℕ} {hq : 0 < q} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3} {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {β : ℝ} {hβ : 0 < β} {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) :
    Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3) :=
  ∑' a, Γ.weight a • eigenstateDensitySource (n := n) (q := q) hp2 hp3 v w lam hlam
    (Γ.spec.eigval a) (Γ.spec.eigvec a) (Γ.spec.eigen_eq a)

def groundEnsembleDensityW2p {n q : ℕ} {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)} {w : AdmissiblePairInteraction}
    {lam : ℝ} {hlam : 0 ≤ lam} (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    PeriodicW2p p ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2) (ne_top_of_lt hp3) :=
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  let g := ∑' a, Γ.weight a • eigenstateDensitySource (n := n) (q := q) hp2 hp3 v w lam hlam E
    (Γ.stateH2 a) (Γ.is_ground_eigen a)
  ((negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp2) (ne_top_of_lt hp3)).symm g).val +
    constW2p (((n+1 : ℕ) : ℝ) / torusVol)

section CanonicalDensity

variable (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
  (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
  (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3))

def centeredGibbsDensityMap : PeriodicW2p0 p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3) :=
  (negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3)).symm
    (canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v).densitySource

def canonicalGibbsDensityW2p : PeriodicW2p p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3) :=
  (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).val +
    constW2p (((n+1 : ℕ) : ℝ) / torusVol)

theorem centeredGibbsDensityMap_negHalfLaplacian :
    negHalfLaplacianCLE ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3)
      (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v) =
      (canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v).densitySource :=
  (negHalfLaplacianCLE _ _).apply_symm_apply _

def canonicalGibbsDensityMap : PeriodicW2p p ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp2) (ne_top_of_lt hp3) :=
  (centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v).val +
    constW2p (((n+1 : ℕ) : ℝ) / torusVol)

theorem canonicalGibbsDensityMap_eq_W2p :
    canonicalGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v =
      canonicalGibbsDensityW2p n q hq hp2 hp3 w lam hlam β hβ v := rfl

theorem canonicalGibbsDensityW2p_negHalfLaplacian :
    -(1/2:ℝ) • ∑ i : Fin 3, (canonicalGibbsDensityW2p n q hq hp2 hp3 w lam hlam β hβ v).d2 i i =
      (canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v).densitySource.val := by
  let u := centeredGibbsDensityMap n q hq hp2 hp3 w lam hlam β hβ v
  let G := (canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v).densitySource
  have h : (negHalfLaplacianCLE (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3) u).val = G.val :=
    congrArg Subtype.val (centeredGibbsDensityMap_negHalfLaplacian n q hq hp2 hp3 w lam hlam β hβ v)
  rw [negHalfLaplacianCLE_apply] at h
  have hd (i : Fin 3) : (canonicalGibbsDensityW2p n q hq hp2 hp3 w lam hlam β hβ v).d2 i i = u.val.d2 i i := by
    change u.val.d2 i i + 0 = u.val.d2 i i
    exact add_zero _
  simpa only [hd] using h

end CanonicalDensity

private theorem weighted_spectator_integral {n q : ℕ} (φ : C(Torus3,ℝ)) (w : AdmissiblePairInteraction)
    (Ψ : H2AsTorus (n+1) q)
    (hI : ∀ i j : Fin n, i < j → Integrable (fun X : Torus3N (n+1) =>
      φ (X 0) * (w.pot (X i.succ-X j.succ) * ‖H2AsTorus.toL2 (N := n+1) (q := q) Ψ X‖^2)) (lebesgueTorus3N (n+1))) :
    let U := H2AsTorus.toL2 (N := n+1) (q := q) Ψ
    (∫ x, φ x * densitySpectatorTerm (n := n) (q := q) w Ψ x ∂lebesgueTorus3) =
      ((n+1 : ℕ) : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ∫ X, φ (X 0) * (w.pot (X i.succ-X j.succ) * ‖U X‖^2) ∂lebesgueTorus3N (n+1) := by
  intro U
  let F (i j : Fin n) (X : Torus3N (n+1)) := φ (X 0) * (w.pot (X i.succ-X j.succ) * ‖U X‖^2)
  let M (i j : Fin n) (x : Torus3) := ∫ Y, F i j ((torusSplit 0).symm (x,Y)) ∂lebesgueTorus3N n
  have he := (measurePreserving_torusSplit (n := n) 0).symm
  have hm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : Integrable (M i j) lebesgueTorus3 :=
    (he.integrable_comp_of_integrable (hI i j (Finset.mem_Ioi.mp hj))).integral_prod_left
  have hM (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
      (∫ x, M i j x ∂lebesgueTorus3) = ∫ X, F i j X ∂lebesgueTorus3N (n+1) :=
    (integral_prod _ (he.integrable_comp_of_integrable (hI i j (Finset.mem_Ioi.mp hj)))).symm.trans
      (he.integral_comp' (F i j))
  have hterm (x : Torus3) : φ x * densitySpectatorTerm (n := n) (q := q) w Ψ x =
      ((n+1 : ℕ) : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, M i j x := by
    simp only [densitySpectatorTerm,M,F,split_zero_cons,Fin.cons_succ,Fin.cons_zero,integral_const_mul,
      mul_left_comm (φ x),Finset.mul_sum]
    rfl
  simp_rw [hterm]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hm i))]
  apply congrArg (((n+1 : ℕ) : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (hm i)]
  exact Finset.sum_congr rfl (hM i)

private theorem configuration_integral {n q : ℕ} (φ : C(Torus3,ℝ)) (U : L2Torus3N (n+1) q)
    (E lam : ℝ) (v w : Torus3 → ℝ)
    (hi : ∀ i : Fin (n+1), Integrable (fun X => φ (X 0) * (v (X i) * ‖U X‖^2)) (lebesgueTorus3N (n+1)))
    (hj : ∀ i j : Fin (n+1), i < j → Integrable (fun X => φ (X 0) * (w (X i-X j) * ‖U X‖^2)) (lebesgueTorus3N (n+1)))
    (hE : Integrable (fun X => φ (X 0) * ‖U X‖^2) (lebesgueTorus3N (n+1))) :
    let μ := lebesgueTorus3N (n+1)
    let A (i : Fin (n+1)) := ∫ X, φ (X 0) * (v (X i) * ‖U X‖^2) ∂μ
    let B (i j : Fin (n+1)) := ∫ X, φ (X 0) * (w (X i-X j) * ‖U X‖^2) ∂μ
    (∫ X, φ (X 0) * ((E - configurationPotential v w lam X) * ‖U X‖^2) ∂μ) =
      E * (∫ X, φ (X 0) * ‖U X‖^2 ∂μ) - (A 0 + ∑ i : Fin n, A i.succ) -
      lam * ((∑ j : Fin n, B 0 j.succ) + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, B i.succ j.succ) := by
  intro μ A B
  let F (i : Fin (n+1)) (X : Torus3N (n+1)) := φ (X 0) * (v (X i) * ‖U X‖^2)
  let G (i j : Fin (n+1)) (X : Torus3N (n+1)) := φ (X 0) * (w (X i-X j) * ‖U X‖^2)
  have hp (X) : φ (X 0) * ((E - configurationPotential v w lam X) * ‖U X‖^2) =
      E * (φ (X 0) * ‖U X‖^2) - ∑ i, F i X - lam * ∑ i, ∑ j ∈ Finset.Ioi i, G i j X := by
    simp only [F,G,configurationPotential, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hi₀ := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hj₀ i := integrable_finsetSum (Finset.Ioi i) (fun j h => hj i j (Finset.mem_Ioi.mp h))
  have hj₁ := integrable_finsetSum Finset.univ (fun i _ => hj₀ i)
  simp_rw [hp]
  have hsub : Integrable (fun X => E*(φ (X 0)*‖U X‖^2) - ∑ i, F i X) μ := (hE.const_mul E).sub hi₀
  change Integrable (fun X => ∑ i, F i X) μ at hi₀
  change Integrable (fun X => ∑ i, ∑ j ∈ Finset.Ioi i, G i j X) μ at hj₁
  rw [integral_sub hsub (hj₁.const_mul lam), integral_sub (hE.const_mul E) hi₀,
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj₀ i)]
  simp_rw [fun i => integral_finsetSum (Finset.Ioi i) (fun j h => hj i j (Finset.mem_Ioi.mp h))]
  rw [← Fin.sum_univ_succ A, ← strictPair_succ_split B]

private theorem projected_density_rhs {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (φ : C(Torus3,ℝ)) :
    let U := H2AsTorus.toL2 (N := n+1) (q := q) Ψ
    (∫ x, φ x * densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ x ∂lebesgueTorus3) =
      2 * ((n+1 : ℕ) : ℝ) * (∫ X, φ (X 0) * ((E-configurationPotential v.val w.pot lam X)*‖U X‖^2) ∂lebesgueTorus3N (n+1)) -
      ∫ x, φ x * densityKineticTerm (n := n) (q := q) Ψ x ∂lebesgueTorus3 := by
  intro U
  let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
  let N : ℝ := (n+1 : ℕ)
  let μ := lebesgueTorus3N (n+1)
  let A (j : Fin (n+1)) := ∫ X, φ (X 0) * (v.val (X j) * ‖U X‖^2) ∂μ
  let B (i j : Fin (n+1)) := ∫ X, φ (X 0) * (w.pot (X i-X j) * ‖U X‖^2) ∂μ
  let ρ := periodicDensity (n := n) (q := q) u
  let P := periodicPairDensity (N := n+1) (q := q) u
  let K := densityKineticTerm (n := n) (q := q) Ψ
  let S := densitySpectatorTerm (n := n) (q := q) w Ψ
  let f (x : Torus3) := ∫ y, v.val y * P (x,y) ∂lebesgueTorus3
  let g (x : Torus3) := ∫ y, w.pot (x-y) * P (x,y) ∂lebesgueTorus3
  let zv := Complex.ofRealCLM.compLp (toL2Lp v.val hp2)
  have hzv : ⇑zv =ᵐ[lebesgueTorus3] fun x => (v.val x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (toL2Lp v.val hp2),((Lp.memLp v.val).mono_exponent hp2).coeFn_toLp] with x h₁ h₂
    exact h₁.trans (congrArg Complex.ofReal h₂)
  have hw := w.pot_memLp one_le_two (by norm_num : (2:ℝ≥0∞)<3)
  have hzw : ⇑(complexPairL2 w) =ᵐ[lebesgueTorus3] fun r => (w.pot r : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hw.toLp w.pot),hw.coeFn_toLp] with r h1 h2
    exact h1.trans (congrArg Complex.ofReal h2)
  have test (F : Torus3N (n+1) → ℝ) (h : Integrable F μ) : Integrable (fun X => φ (X 0)*F X) μ :=
    h.bdd_mul (φ.continuous.comp (continuous_apply 0)).aestronglyMeasurable (.of_forall fun X => φ.norm_coe_le_norm (X 0))
  have test' (F : Torus3 → ℝ) (h : Integrable F lebesgueTorus3) : Integrable (fun x => φ x * F x) lebesgueTorus3 :=
    h.bdd_mul φ.continuous.aestronglyMeasurable (.of_forall φ.norm_coe_le_norm)
  have hv' := (potential_normsq_integrable (m := n+1) (q := q) Ψ.val zv v.val hzv).1
  have hw' := (potential_normsq_integrable (m := n+1) (q := q) Ψ.val (complexPairL2 w) w.pot hzw).2
  have hi (j : Fin (n+1)) := test _ (hv' j)
  have hj (i j : Fin (n+1)) (hij : i < j) := test _ (hw' i j hij.ne)
  have hsq := test _ ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U))
  have hF : (∫ x, φ x*f x ∂lebesgueTorus3) = N * ∑ j : Fin n, A j.succ := by
    have hh := pairDensityIntegral_sum (n := n) (q := q) u (fun z => φ z.1 * v.val z.2)
      (fun j => by
        change Integrable (fun X => (φ (X 0)*v.val (X j.succ))*‖U X‖^2) μ
        simp only [mul_assoc]; exact hi j.succ)
    simp only [mul_assoc, integral_const_mul] at hh
    exact hh
  have hG : (∫ x, φ x*g x ∂lebesgueTorus3) = N * ∑ j : Fin n, B 0 j.succ := by
    have hh := pairDensityIntegral_sum (n := n) (q := q) u (fun z => φ z.1 * w.pot (z.1-z.2))
      (fun j => by
        change Integrable (fun X => (φ (X 0)*w.pot (X 0-X j.succ))*‖U X‖^2) μ
        simp only [mul_assoc]; exact hj 0 j.succ (Fin.succ_pos _))
    simp only [mul_assoc, integral_const_mul] at hh
    exact hh
  have hS : (∫ x, φ x*S x ∂lebesgueTorus3) = N * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, B i.succ j.succ :=
    weighted_spectator_integral (n := n) (q := q) φ w Ψ (fun i j hij => hj i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
  have hcfg := configuration_integral (n := n) (q := q) φ U E lam v.val w.pot hi hj hsq
  have hV0 : Integrable (fun X : Torus3N (n+1) => φ (X 0)*(v.val (X 0)*‖U X‖^2)) μ := hi 0
  have hA : (∫ x, φ x*((E-v.val x)*ρ x) ∂lebesgueTorus3) = N * (E * (∫ X, φ (X 0)*‖U X‖^2 ∂μ) - A 0) := by
    have heq (X : Torus3N (n+1)) : (φ (X 0) * (E-v.val (X 0))) * ‖U X‖^2 =
        E * (φ (X 0)*‖U X‖^2) - φ (X 0)*(v.val (X 0)*‖U X‖^2) := by ring
    have hEV : Integrable (fun X : Torus3N (n+1) => (φ (X 0) * (E-v.val (X 0)))*‖U X‖^2) μ := by
      simp_rw [heq]; exact (hsq.const_mul E).sub hV0
    simp_rw [← mul_assoc (φ _) (E-v.val _) (ρ _)]
    rw [densityIntegral_with (n := n) (q := q) u (fun x => φ x*(E-v.val x)) hEV]
    change N * (∫ X, (φ (X 0)*(E-v.val (X 0)))*‖U X‖^2 ∂μ) = _
    simp_rw [heq]; rw [integral_sub (hsq.const_mul E) hV0,integral_const_mul]
  have hρ : MemLp ρ ⊤ lebesgueTorus3 := (periodicDensity_Linfty_bound (n := n) (q := q) Ψ).trans_lt ENNReal.ofReal_lt_top
  have ha := test' _ ((((memLp_const (μ := lebesgueTorus3) (p := p) E).sub (Lp.memLp v.val)).fun_mul (r := p) hρ).integrable (one_le_two.trans hp2))
  obtain ⟨hf,hg⟩ := pairTerms_memLp (n := n) (q := q) hp2 v.val w Ψ
  have hz := integral_density_terms (fun x => φ x*((E-v.val x)*ρ x)) (fun x => φ x*K x)
    (fun x => φ x*f x) (fun x => φ x*g x) (fun x => φ x*S x) lam ha
    (test' K ((densityKineticTerm_memLp3 (n := n) (q := q) Ψ).integrable (by norm_num)))
    (test' f (hf.integrable (by norm_num))) (test' g (hg.integrable (by norm_num)))
    (test' S ((densitySpectatorTerm_memLp3 (n := n) (q := q) w Ψ).integrable (by norm_num)))
  rw [hA,hF,hG,hS] at hz
  change _ = 2 * N * _ - _
  rw [hcfg]
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (hz.trans (by dsimp only [A,B,μ]; ring))
  change φ x * (2*(E-v.val x)*ρ x - K x - 2*f x - 2*lam*g x - 2*lam*S x) = _
  ring

private theorem projected_mode_inner {X H : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : C(X,ℂ)) (L : ℂ →L[ℝ] ℝ) (u v : Lp H 2 μ) :
    L ⟪modeMultiplication μ χ u,v⟫_ℂ = ∫ x, L (star (χ x) * ⟪u x,v x⟫_ℂ) ∂μ := by
  rw [L2.inner_def, ← L.integral_comp_comm (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [modeMultiplication_ae μ χ u] with x hx
  rw [hx,inner_smul_left]; rfl

private theorem projected_scalar_energy {X H : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) [IsFiniteMeasure μ] (χ : C(X,ℂ)) (L : ℂ →L[ℝ] ℝ) (u v : Lp H 2 μ)
    (a : X → ℝ) (he : v =ᵐ[μ] fun x => (a x : ℂ) • u x) :
    L (⟪modeMultiplication μ χ u,v⟫_ℂ + ⟪modeMultiplication μ χ v,u⟫_ℂ) =
      2 * ∫ x, L (star (χ x)) * (a x * ‖u x‖^2) ∂μ := by
  rw [map_add,projected_mode_inner,projected_mode_inner,two_mul]
  apply congrArg₂ (· + ·) <;> apply integral_congr_ae <;> filter_upwards [he] with x hx <;> rw [hx]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    change L (_ * ((a x : ℂ) * (↑‖u x‖)^2)) = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm (star _), ← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]
  · rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K]
    change L (_ * ((a x : ℂ) * (↑‖u x‖)^2)) = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm (star _), ← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

set_option maxHeartbeats 1200000 in
private theorem projected_grad {n q : ℕ} (k : Fin 3 → ℤ) (L : ℂ →L[ℝ] ℝ) (d : H1Torus3N (n+1) q) :
    let U := H1Torus3N.toL2 (N := n+1) (q := q) d
    L ⟪modeMultiplication (lebesgueTorus3N (n+1)) (manyCharacter (firstMode k)) U,U⟫_ℂ =
      ∫ x, coulombModeTest L k x * ‖firstParticleL6 n q d x‖^2 ∂lebesgueTorus3 := by
  intro U
  rw [← (outerWave n q).inner_map_map, ← modeMul_outerWave (k := k), projected_mode_inner]
  apply integral_congr_ae
  filter_upwards [firstParticleL6_ae (n := n) (q := q) d] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K]
  change L (star (char3 k x) * (↑‖outerWave n q U x‖)^2) = L (star (char3 k x)) * ‖outerWave n q U x‖^2
  rw [← Complex.ofReal_pow,mul_comm (star _),← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

private theorem mode_density_self {m q : ℕ} (k : TorusMode m) (L : ℂ →L[ℝ] ℝ) (U : L2Torus3N m q) :
    L ⟪modeMultiplication (lebesgueTorus3N m) (manyCharacter k) U,U⟫_ℂ =
      ∫ X, L (star (characterN k X)) * ‖U X‖^2 ∂lebesgueTorus3N m := by
  rw [projected_mode_inner]
  apply integral_congr_ae
  filter_upwards with X
  rw [inner_self_eq_norm_sq_to_K]
  change L (star (characterN k X) * (↑‖U X‖)^2) = _
  rw [← Complex.ofReal_pow,mul_comm (star _),← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]

private theorem weighted_kinetic_eq_sum {n q : ℕ} (Ψ : H2AsTorus (n+1) q) (φ : C(Torus3,ℝ)) :
    let d (j : Fin (n+1)) (i : Fin 3) := H2Torus3N.d1 (q := q) j i Ψ.val
    (∫ x, φ x * densityKineticTerm (n := n) (q := q) Ψ x ∂lebesgueTorus3) =
      ((n+1 : ℕ) : ℝ) * ∑ j, ∑ i, ∫ x, φ x * ‖firstParticleL6 n q (d j i) x‖^2 ∂lebesgueTorus3 := by
  intro d
  let F (j : Fin (n+1)) (i : Fin 3) (x : Torus3) := φ x * ‖firstParticleL6 n q (d j i) x‖^2
  have hi (j i) : Integrable (F j i) lebesgueTorus3 := by
    let g := firstParticleL6 n q (d j i)
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp ((Lp.memLp g).mono_exponent (by norm_num))
    exact h.bdd_mul φ.continuous.aestronglyMeasurable (.of_forall φ.norm_coe_le_norm)
  unfold densityKineticTerm
  simp_rw [mul_left_comm (φ _) ((n+1 : ℕ) : ℝ), Finset.mul_sum _ _ (φ _)]
  exact integral_double_sum F (fun j i => ∫ x, F j i x ∂lebesgueTorus3) _ hi (fun _ _ => rfl)

private theorem projected_moment_result {N t A K M R ρ G : ℝ}
    (hr : R = 2*N*A-K) (hk : K = N*G) (hm : ρ = N*M) (h : 2*A-G = t*M) : R = t*ρ := by
  rw [hr,hk,hm]
  linear_combination N*h

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2000000 in
private theorem eigen_density_mode {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (hx : H2AsTorus.toL2As (N := n+1) (q := q) Ψ ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain)
    (he : periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,hx⟩ =
      (E : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) Ψ) (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℤ) :
    let φ := coulombModeTest L k
    (∫ x, φ x * densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ x ∂lebesgueTorus3) =
      (freqSq k / 2) * ∫ x, φ x * periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ) x ∂lebesgueTorus3 := by
  intro φ
  let U := H2AsTorus.toL2 (N := n+1) (q := q) Ψ
  let T := spinKinetic (n+1) q ⟨U,(spinKinetic_mem_iff_H2 U).mpr ⟨Ψ.val,rfl⟩⟩
  let d (j : Fin (n+1)) (i : Fin 3) := H2Torus3N.d1 (q := q) j i Ψ.val
  let D (j : Fin (n+1)) (i : Fin 3) := H1Torus3N.d1 (q := q) j i (H2Torus3N.toH1 (N := n+1) (q := q) Ψ.val)
  let μ := lebesgueTorus3N (n+1)
  let χ := manyCharacter (firstMode (n := n) k)
  let M : L2Torus3N (n+1) q →L[ℂ] L2Torus3N (n+1) q := modeMultiplication μ χ
  let V (X : Torus3N (n+1)) := E-configurationPotential v.val w.pot lam X
  have hT := eigen_kinetic_ae (m := n+1) (q := q) hp2 hp3 v w lam hlam E Ψ hx he
  have hχ (X : Torus3N (n+1)) : L (star (χ X)) = φ (X 0) :=
    congrArg (fun a : ℂ => L (star a)) (firstMode_char k X)
  have hpot := projected_scalar_energy μ χ L U T V hT
  simp_rw [hχ] at hpot
  have hmass := mode_density_self (firstMode (n := n) k) L U
  change L ⟪M U,U⟫_ℂ = ∫ X, L (star (χ X)) * ‖U X‖^2 ∂μ at hmass
  simp_rw [hχ] at hmass
  have hdim : torusFreqSq (firstMode (n := n) k) = freqSq k := by
    simp [torusFreqSq,firstMode,Fin.sum_univ_succ,freqSq]
  have hgrad (j : Fin (n+1)) (i : Fin 3) : L ⟪M (D j i),D j i⟫_ℂ =
      ∫ x, φ x * ‖firstParticleL6 n q (d j i) x‖^2 ∂lebesgueTorus3 := by
    have h := projected_grad (n := n) (q := q) k L (d j i)
    dsimp only at h
    rw [show H1Torus3N.toL2 (N := n+1) (q := q) (d j i) = D j i from Ψ.val.d1_toL2 (j,i)] at h
    exact h
  have hh := congrArg L (shifted_kinetic_form (firstMode (n := n) k) Ψ.val)
  change L ((⟪M U,T⟫_ℂ + ⟪M T,U⟫_ℂ) - ∑ j, ∑ i, ⟪M (D j i),D j i⟫_ℂ) =
    L (((torusFreqSq (firstMode (n := n) k)/2 : ℝ) : ℂ) * ⟪M U,U⟫_ℂ) at hh
  rw [← Complex.real_smul,map_smul, smul_eq_mul] at hh
  change L (⟪M U,T⟫_ℂ + ⟪M T,U⟫_ℂ) = 2 * ∫ X, φ (X 0) * (V X * ‖U X‖^2) ∂μ at hpot
  rw [map_sub,hpot] at hh
  simp only [map_sum,hgrad,hmass,hdim] at hh
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hm := densityIntegral_with (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ) φ
    (hsq.bdd_mul (φ.continuous.comp (continuous_apply 0)).aestronglyMeasurable (.of_forall fun X => φ.norm_coe_le_norm (X 0)))
  have hr := projected_density_rhs (n := n) (q := q) hp2 hp3 v w lam hlam E Ψ φ
  have hk := weighted_kinetic_eq_sum (n := n) (q := q) Ψ φ
  exact projected_moment_result hr hk hm hh


private theorem weak_add_constant {ρ g : Torus3 → ℝ} (h : HasDensityLaplacian ρ g)
    (hρ : Integrable ρ lebesgueTorus3) (c : ℝ) : HasDensityLaplacian (fun x => ρ x+c) g := by
  intro φ hφ
  let A (i : Fin 3) := periodicSecondPartialReal i i φ
  let B : C(Torus3,ℝ) := ⟨fun x => -(1/2 : ℝ)*∑ i, A i x,continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_periodicPartialReal (contDiff_periodicPartialReal hφ i) i)⟩
  have hi (i) : Integrable (A i) lebesgueTorus3 := (continuous_periodicPartialReal (contDiff_periodicPartialReal hφ i) i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ x, B x ∂lebesgueTorus3) = 0 := by
    change (∫ x, -(1/2 : ℝ)*(∑ i, A i x) ∂lebesgueTorus3) = 0
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
    simp only [A,periodicSecondPartialReal,fun i => integral_periodicPartialReal_eq_zero (contDiff_periodicPartialReal hφ i) i,
      Finset.sum_const_zero,mul_zero]
  change (∫ x, B x*(ρ x+c) ∂lebesgueTorus3) = _
  simp_rw [mul_add]
  rw [integral_add (hρ.bdd_mul B.continuous.aestronglyMeasurable (.of_forall B.norm_coe_le_norm))
    ((B.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const c),
    integral_mul_const,hz,zero_mul,add_zero]
  exact h φ hφ

private theorem densityLp_of_H2 {n q : ℕ} (p : ℝ≥0∞) (Ψ : H2AsTorus (n+1) q) :
    MemLp (periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)) p lebesgueTorus3 :=
  (show MemLp _ ⊤ lebesgueTorus3 from (periodicDensity_Linfty_bound (n := n) (q := q) Ψ).trans_lt ENNReal.ofReal_lt_top).mono_exponent le_top

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 240000 in
private theorem eigenstate_reconstruction {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (he : ∃ h : H2AsTorus.toL2As (N := n+1) (q := q) Ψ ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain,
      periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,h⟩ = (E : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) Ψ) :
    let hp1 : 1 < p := lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2
    let u := (negHalfLaplacianCLE hp1 (ne_top_of_lt hp3)).symm (eigenstateDensitySource (n := n) (q := q) hp2 hp3 v w lam hlam E Ψ he)
    let ρ := periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
    let c := (∫ x, ρ x ∂lebesgueTorus3)/torusVol
    ((u.val + constW2p c).toLp : Torus3 → ℝ) =ᵐ[lebesgueTorus3] ρ := by
  intro hp1 u ρ c
  let : Fact (1 ≤ p) := ⟨hp1.le⟩
  let R := (densityLp_of_H2 (n := n) (q := q) p Ψ).toLp ρ
  let G := eigenstateDensitySource (n := n) (q := q) hp2 hp3 v w lam hlam E Ψ he
  have hR : ⇑R =ᵐ[lebesgueTorus3] ρ := (densityLp_of_H2 (n := n) (q := q) p Ψ).coeFn_toLp
  have hG : ⇑G.val =ᵐ[lebesgueTorus3] densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ :=
    (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam E Ψ).coeFn_toLp
  have hm (k) : physicalFourierMoment p k G.val = (freqSq k/2) • physicalFourierMoment p k R := by
    have hz (L : ℂ →L[ℝ] ℝ) : L (physicalFourierMoment p k G.val) = L ((freqSq k/2) • physicalFourierMoment p k R) := by
      rw [map_smul,smul_eq_mul,map_physicalFourierMoment,map_physicalFourierMoment]
      have H := eigen_density_mode hp2 hp3 v w lam hlam E Ψ he.choose he.choose_spec L k
      have hρ := integral_congr_ae (hR.mono fun x hx => congrArg (coulombModeTest L k x * ·) hx)
      have hg := integral_congr_ae (hG.mono fun x hx => congrArg (coulombModeTest L k x * ·) hx)
      exact hg.trans (H.trans (congrArg (_ * ·) hρ.symm))
    exact Complex.ext (hz Complex.reCLM) (hz Complex.imCLM)
  have hr := poisson_reconstruction_of_moments hp1 (ne_top_of_lt hp3) (ρ := R) (g := G) hm
  dsimp only at hr
  rw [integral_congr_ae hR] at hr
  change ((u.val + constW2p c).toLp : Torus3 → ℝ) =ᵐ[lebesgueTorus3] ρ
  exact (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ p lebesgueTorus3 => (z : Torus3 → ℝ)) hr)).trans hR

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 240000 in
theorem distributional_density_identity_1_1 {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (he : ∃ h : H2AsTorus.toL2As (N := n+1) (q := q) Ψ ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain,
      periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,h⟩ = (E : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
    (φ : Torus3 → ℝ) (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    ∫ x, (-(1/2 : ℝ)*∑ i : Fin 3, periodicSecondPartialReal i i φ x) *
      periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ) x ∂lebesgueTorus3 =
      ∫ x, φ x * densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ x ∂lebesgueTorus3 := by
  let hp1 : 1 < p := lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞)<2) hp2
  let G := eigenstateDensitySource (n := n) (q := q) hp2 hp3 v w lam hlam E Ψ he
  let u := (negHalfLaplacianCLE hp1 (ne_top_of_lt hp3)).symm G
  let ρ := periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
  let c := (∫ x, ρ x ∂lebesgueTorus3)/torusVol
  have H := u.hasDensityLaplacian
  rw [show negHalfLaplacianCLE hp1 (ne_top_of_lt hp3) u = G from (negHalfLaplacianCLE _ _).apply_symm_apply _] at H
  have hc := weak_add_constant H ((Lp.memLp u.val.toLp).integrable hp1.le) c
  have hr := eigenstate_reconstruction hp2 hp3 v w lam hlam E Ψ he
  have hr' : (fun x => u.val.toLp x + c) =ᵐ[lebesgueTorus3] ρ := by
    filter_upwards [hr,Lp.coeFn_add u.val.toLp (Lp.const p lebesgueTorus3 c),Lp.coeFn_const p lebesgueTorus3 c] with x hx h₁ h₂
    change (u.val.toLp + Lp.const p lebesgueTorus3 c) x = ρ x at hx
    change (u.val.toLp + Lp.const p lebesgueTorus3 c) x = u.val.toLp x + _ at h₁
    rw [h₁,h₂] at hx
    exact hx
  exact (hc.congr_ae hr' (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam E Ψ).coeFn_toLp) φ hφ


private theorem factor_source_estimate (t b e v d r γ N Nr c a P m W S D : ℝ≥0∞) (hD : D = d*r^2) :
    t*((e*b+v)*D) + Nr*(N*(3*(γ*r)^2))*c + t*((a*(P*r^2))*c) +
      m*((W*(P*r^2))*c) + m*((S*r^2)*c) =
    (t*v*d + Nr*(N*(3*γ^2))*c + t*a*P*c + m*W*P*c + m*S*c + (t*b*d)*e)*r^2 := by
  rw [hD]; ring

set_option maxHeartbeats 1500000 in
private theorem densitySource_norm_bound {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ C₀ C₁ : ℝ, ∀ (E : ℝ) (Ψ : H2AsTorus (n+1) q),
      lpNorm (densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ) p lebesgueTorus3 ≤ (C₀+C₁*|E|)*‖Ψ‖^2 := by
  let V := lebesgueTorus3 Set.univ
  let b := V ^ (1/p.toReal)
  let c := V ^ (1/p.toReal - 1/(3:ℝ))
  let a := ‖v.val‖ₑ * V ^ (1/(3/2:ℝ) - 1/p.toReal)
  let N := ((n+1 : ℕ) : ℝ)
  let W := eLpNorm w.pot (3/2) lebesgueTorus3
  let d := ENNReal.ofReal N * ENNReal.ofReal (sliceEmbeddingConstant^2)
  let C₁ := ‖(2:ℝ)‖ₑ * b * d
  let C₀ := ‖(2:ℝ)‖ₑ * ‖v.val‖ₑ * d +
    ‖N‖ₑ * ((n+1 : ℕ) * (3 * (4*periodicSobolevL6Constant)^2))*c +
    ‖(2:ℝ)‖ₑ * a * periodicPairDensityBound (n+1)*c +
    ‖2*lam‖ₑ * W * periodicPairDensityBound (n+1)*c + ‖2*lam‖ₑ * densitySpectatorBound n w*c
  have hV : V ≠ 0 := by
    change lebesgueTorus3CZ Set.univ ≠ 0
    rw [← volume_eq_lebesgueTorus3CZ]
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _)
  have vr (t : ℝ) : V^t ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hV (measure_ne_top lebesgueTorus3 Set.univ)
  have hw : W ≠ ⊤ := (w.pot_memLp (r := 3/2)
    (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num)
    (by apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp; norm_num)).eLpNorm_lt_top.ne
  have hP := (periodicPairDensityBound_lt_top (n+1)).ne
  have hS : densitySpectatorBound n w ≠ ⊤ := by
    unfold densitySpectatorBound physicalPairMarginalBound pairHaarBound
    change _ * W * _ * _ ≠ ⊤; finiteness
  have h₀ : C₀ ≠ ⊤ := by
    dsimp only [C₀,d,a,c]
    finiteness [periodicSobolevL6Constant_lt_top, vr, hS, hP,hw]
  have h₁ : C₁ ≠ ⊤ := by dsimp only [C₁,b,d]; finiteness [vr]
  refine ⟨C₀.toReal,C₁.toReal, fun E Ψ => ?_⟩
  have h := densityIdentityRHS_bound n q hp2 hp3 v w lam hlam E Ψ
  have hden : ENNReal.ofReal (N * (sliceEmbeddingConstant * ‖Ψ‖)^2) = d * ‖Ψ‖ₑ^2 := by
    dsimp only [d]
    rw [ENNReal.ofReal_mul (show 0 ≤ N from Nat.cast_nonneg _), mul_pow,
      ENNReal.ofReal_mul (sq_nonneg sliceEmbeddingConstant), ENNReal.ofReal_pow (norm_nonneg Ψ), ofReal_norm]
    ring
  have h' : eLpNorm (densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ) p lebesgueTorus3 ≤
      (C₀+C₁*‖E‖ₑ)*‖Ψ‖ₑ^2 := by
    exact h.trans_eq (factor_source_estimate ‖(2:ℝ)‖ₑ b ‖E‖ₑ ‖v.val‖ₑ d ‖Ψ‖ₑ
      (4*periodicSobolevL6Constant) ((n+1:ℕ):ℝ≥0∞) ‖N‖ₑ c a (periodicPairDensityBound (n+1))
      ‖2*lam‖ₑ W (densitySpectatorBound n w) _ hden)
  have hf : (C₀+C₁*‖E‖ₑ)*‖Ψ‖ₑ^2 ≠ ⊤ := by finiteness
  simpa only [lpNorm,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_add h₀ (ENNReal.mul_ne_top h₁ eNorm_ne_top),
    toReal_eNorm,Real.norm_eq_abs] using ENNReal.toReal_mono hf h'

private theorem density_lpNorm_le {n q : ℕ} (p : ℝ≥0∞) (Ψ : H2AsTorus (n+1) q) :
    let ρ := periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
    let b := (lebesgueTorus3 Set.univ)^(1/p.toReal)
    lpNorm ρ p lebesgueTorus3 ≤ (((n+1 : ℕ) : ℝ)*sliceEmbeddingConstant^2*b.toReal)*‖Ψ‖^2 := by
  intro ρ b
  let d := ((n+1 : ℕ) : ℝ) * (sliceEmbeddingConstant * ‖Ψ‖)^2
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hb : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top lebesgueTorus3 Set.univ)
  have h₁ : eLpNorm ρ ⊤ lebesgueTorus3 ≤ ENNReal.ofReal d := periodicDensity_Linfty_bound (n := n) (q := q) Ψ
  have h₂ : eLpNorm ρ p lebesgueTorus3 ≤ eLpNorm ρ ⊤ lebesgueTorus3 * b := by
    simpa only [ENNReal.toReal_top,div_zero,sub_zero] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (q := ⊤) (p := p) le_top (densityLp_of_H2 (n := n) (q := q) p Ψ).aestronglyMeasurable
  have h₃ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) (h₂.trans (mul_le_mul_left h₁ b))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd] at h₃
  exact h₃.trans_eq (by dsimp only [d]; ring)

private theorem summable_scaled_norm {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (s f : ι → ℝ)
    (y : ι → Y) (C : ℝ) (hs : ∀ a, 0 ≤ s a) (hb : ∀ a, ‖y a‖ ≤ C*f a)
    (h : Summable (fun a => s a*f a)) : Summable (fun a => ‖s a • y a‖) := by
  apply (h.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro a
  rw [norm_smul, Real.norm_of_nonneg (hs a)]
  exact (mul_le_mul_of_nonneg_left (hb a) (hs a)).trans_eq (by ring)

private theorem density_norm_summable {ι : Type*} {n q : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (s : ι → ℝ) (ψ : ι → H2AsTorus (n+1) q) (hs : ∀ a, 0 ≤ s a)
    (h : Summable fun a => s a * ‖ψ a‖^2) :
    letI : Fact (1 ≤ p) := ⟨hp⟩
    Summable (fun a => ‖s a • (densityLp_of_H2 (n := n) (q := q) p (ψ a)).toLp _‖) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let y (a : ι) := (densityLp_of_H2 (n := n) (q := q) p (ψ a)).toLp _
  apply summable_scaled_norm s (fun a => ‖ψ a‖^2) y
    (((n+1 : ℕ) : ℝ)*sliceEmbeddingConstant^2*((lebesgueTorus3 Set.univ)^(1/p.toReal)).toReal) hs _ h
  intro a
  rw [show ‖y a‖ = lpNorm _ p lebesgueTorus3 from Lp.norm_toLp _ (densityLp_of_H2 (n := n) (q := q) p (ψ a))]
  exact density_lpNorm_le (n := n) (q := q) p (ψ a)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

private theorem ensemble_solution {ι : Type*} [Countable ι] {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (s E : ι → ℝ) (ψ : ι → H2AsTorus (n+1) q)
    (hs : ∀ a, 0 ≤ s a) (hmass : ∑' a, s a = 1)
    (hψ : ∀ a, ‖H2AsTorus.toL2As (N := n+1) (q := q) (ψ a)‖ = 1)
    (hH : Summable (fun a => s a * ‖ψ a‖^2)) (hE : Summable (fun a => s a * |E a| * ‖ψ a‖^2))
    (eig : ∀ a, ∃ h : H2AsTorus.toL2As (N := n+1) (q := q) (ψ a) ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain,
      periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,h⟩ = (E a : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) (ψ a)) :
    let hp : 1 < p := lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2
    let ρ := fun x => ∑' a, s a * periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) (ψ a)) x
    let F := fun x => ∑' a, s a * densityIdentityRHS n q hp2 hp3 v w lam hlam (E a) (ψ a) x
    let G := ∑' a, s a • eigenstateDensitySource hp2 hp3 v w lam hlam (E a) (ψ a) (eig a)
    let u := (negHalfLaplacianCLE hp (ne_top_of_lt hp3)).symm G
    HasDensityLaplacian ρ F ∧ ((u.val + constW2p (((n+1 : ℕ) : ℝ)/torusVol)).toLp : Torus3 → ℝ) =ᵐ[lebesgueTorus3] ρ := by
  intro hp ρ F G u
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let r (a : ι) := periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) (ψ a))
  let f (a : ι) := densityIdentityRHS n q hp2 hp3 v w lam hlam (E a) (ψ a)
  let R (a : ι) := s a • (densityLp_of_H2 (n := n) (q := q) p (ψ a)).toLp (r a)
  let g (a : ι) := eigenstateDensitySource (n := n) (q := q) hp2 hp3 v w lam hlam (E a) (ψ a) (eig a)
  let S (a : ι) := s a • (g a).val
  have hr (a) : ⇑(R a) =ᵐ[lebesgueTorus3] fun x => s a * r a x := by
    filter_upwards [Lp.coeFn_smul (s a) ((densityLp_of_H2 (n := n) (q := q) p (ψ a)).toLp (r a)),(densityLp_of_H2 (n := n) (q := q) p (ψ a)).coeFn_toLp] with x hx hy
    exact hx.trans (congrArg (s a * ·) hy)
  have hg (a) : ⇑(S a) =ᵐ[lebesgueTorus3] fun x => s a * f a x := by
    have hgf : ⇑(g a).val =ᵐ[lebesgueTorus3] f a := (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam (E a) (ψ a)).coeFn_toLp
    filter_upwards [Lp.coeFn_smul (s a) (g a).val, hgf] with x hx hy
    exact hx.trans (congrArg (s a * ·) hy)
  have hR : Summable (fun a => ‖R a‖) := density_norm_summable hp.le s ψ hs hH
  obtain ⟨C₀,C₁,hB⟩ := densitySource_norm_bound (n := n) (q := q) hp2 hp3 v w lam hlam
  have hS : Summable (fun a => ‖S a‖) := by
    apply ((hH.mul_left C₀).add (hE.mul_left C₁)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro a
    have hnorm : ‖(g a).val‖ = lpNorm (f a) p lebesgueTorus3 := Lp.norm_toLp _
      (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam (E a) (ψ a))
    change ‖s a • (g a).val‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (hs a),hnorm]
    exact (mul_le_mul_of_nonneg_left (hB (E a) (ψ a)) (hs a)).trans_eq (by ring)
  have hRg : ⇑(∑' a, R a) =ᵐ[lebesgueTorus3] ρ := by
    filter_upwards [Lp.coeFn_tsum (by simpa only [ofReal_norm] using hR.tsum_ofReal_ne_top),ae_all_iff.mpr hr] with x hx hy
    exact hx.trans (tsum_congr hy)
  have hSf : ⇑(∑' a, S a) =ᵐ[lebesgueTorus3] F := by
    filter_upwards [Lp.coeFn_tsum (by simpa only [ofReal_norm] using hS.tsum_ofReal_ne_top),ae_all_iff.mpr hg] with x hx hy
    exact hx.trans (tsum_congr hy)
  have hP : HasDensityLaplacian ⇑(∑' a, R a) ⇑(∑' a, S a) := by
    apply HasDensityLaplacian.tsum R S hR.of_norm hS.of_norm
    intro a
    apply HasDensityLaplacian.congr_ae _ (hr a).symm (hg a).symm
    intro φ hφ
    have hh := distributional_density_identity_1_1 hp2 hp3 v w lam hlam (E a) (ψ a) (eig a) φ hφ
    change (∫ x, _ * (s a * r a x) ∂lebesgueTorus3) = (∫ x, φ x * (s a * f a x) ∂lebesgueTorus3)
    simp_rw [mul_left_comm _ (s a), integral_const_mul]
    exact congrArg (s a * ·) hh
  refine ⟨hP.congr_ae hRg hSf, ?_⟩
  have hSG : G.val = ∑' a, S a := by
    let I := (Lp0Submodule p (ne_top_of_lt hp3)).subtypeL
    have hh : Summable (fun a => s a • g a) := (show Summable (fun a => ‖s a • g a‖) from hS).of_norm
    exact I.map_tsum hh
  have hN : (∫ x, (∑' a, R a) x ∂lebesgueTorus3) = ((n+1 : ℕ) : ℝ) := by
    rw [← integralTorus3CLM_apply p (ne_top_of_lt hp3), (integralTorus3CLM p (ne_top_of_lt hp3)).map_tsum hR.of_norm]
    calc
      _ = ∑' a, s a * ((n+1 : ℕ) : ℝ) := by
        apply tsum_congr
        intro a
        rw [integralTorus3CLM_apply,integral_congr_ae (hr a), integral_const_mul,periodicDensity_integral,hψ,one_pow,mul_one]
      _ = _ := by rw [tsum_mul_right,hmass,one_mul]
  rw [← hSG] at hP
  have heq := hP.poisson_reconstruction hp (ne_top_of_lt hp3)
  dsimp only at heq
  rw [hN] at heq
  exact (Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ p lebesgueTorus3 => (z : Torus3 → ℝ)) heq)).trans hRg

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 240000 in
theorem eigenstate_density_mem_PeriodicW2p {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (he : ∃ h : H2AsTorus.toL2As (N := n+1) (q := q) Ψ ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain,
      periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,h⟩ = (E : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) Ψ) :
    ∃ u : PeriodicW2p p (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞)<2) hp2) (ne_top_of_lt hp3),
      ⇑u.toLp =ᵐ[lebesgueTorus3] periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ) :=
  ⟨_,eigenstate_reconstruction (n := n) (q := q) hp2 hp3 v w lam hlam E Ψ he⟩

section GroundEnsemble

variable {n q : ℕ} {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
  {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)} {w : AdmissiblePairInteraction}
  {lam : ℝ} {hlam : 0 ≤ lam} (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam)

private theorem groundEnsemble_solution :
    let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
    HasDensityLaplacian (groundEnsembleDensity Γ)
      (fun x => ∑' a, Γ.weight a * densityIdentityRHS n q hp2 hp3 v w lam hlam E (Γ.stateH2 a) x) ∧
      ⇑(groundEnsembleDensityW2p Γ).toLp =ᵐ[lebesgueTorus3] groundEnsembleDensity Γ := by
  intro E
  let := Γ.countable
  have hs := Γ.H2_summable
  have he : Summable (fun a => Γ.weight a * |E| * ‖Γ.stateH2 a‖^2) := by
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hs.mul_left |E|
  exact ensemble_solution (n := n) (q := q) hp2 hp3 v w lam hlam Γ.weight (fun _ => E) Γ.stateH2
    Γ.weight_nonneg Γ.weight_tsum Γ.orthonormal.norm_eq_one hs he Γ.is_ground_eigen

theorem distributional_density_identity_1_1_ensemble (φ : Torus3 → ℝ) (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
    (∫ x, (-(1/2 : ℝ)*∑ i : Fin 3, periodicSecondPartialReal i i φ x) * groundEnsembleDensity Γ x ∂lebesgueTorus3) =
      ∫ x, φ x * (∑' a, Γ.weight a * densityIdentityRHS n q hp2 hp3 v w lam hlam E (Γ.stateH2 a) x) ∂lebesgueTorus3 :=
  (groundEnsemble_solution Γ).1 φ hφ

theorem groundEnsembleDensityW2p_ae_eq :
    ⇑(groundEnsembleDensityW2p Γ).toLp =ᵐ[lebesgueTorus3] groundEnsembleDensity Γ :=
  (groundEnsemble_solution Γ).2

end GroundEnsemble

section GibbsEnsemble

variable {n q : ℕ} {hq : 0 < q} {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
  {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam} {β : ℝ} {hβ : 0 < β}
  {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
  (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v)

private theorem gibbsEnsemble_solution :
    let hp := lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞)<2) hp2
    let u := (negHalfLaplacianCLE hp (ne_top_of_lt hp3)).symm Γ.densitySource
    HasDensityLaplacian Γ.density (fun x => ∑' a, Γ.weight a *
      densityIdentityRHS n q hp2 hp3 v w lam hlam (Γ.spec.eigval a) (Γ.spec.eigvec a) x) ∧
      ((u.val + constW2p (((n+1 : ℕ) : ℝ)/torusVol)).toLp : Torus3 → ℝ) =ᵐ[lebesgueTorus3] Γ.density := by
  have hs (a) : 0 ≤ Γ.weight a := by rw [Γ.weight_eq]; exact div_nonneg (Real.exp_pos _).le Γ.partition_pos.le
  exact ensemble_solution (n := n) (q := q) hp2 hp3 v w lam hlam Γ.weight Γ.spec.eigval Γ.spec.eigvec hs
    Γ.weight_tsum Γ.spec.orthonormal.norm_eq_one (canonicalGibbs_H2_summable Γ) Γ.energy_H2_summable Γ.spec.eigen_eq

theorem distributional_density_identity_1_1_gibbs (φ : Torus3 → ℝ) (hφ : ContDiff ℝ ∞ (φ ∘ torusLift)) :
    (∫ x, (-(1/2 : ℝ)*∑ i : Fin 3, periodicSecondPartialReal i i φ x) * Γ.density x ∂lebesgueTorus3) =
      ∫ x, φ x * (∑' a, Γ.weight a * densityIdentityRHS n q hp2 hp3 v w lam hlam
        (Γ.spec.eigval a) (Γ.spec.eigvec a) x) ∂lebesgueTorus3 :=
  (gibbsEnsemble_solution Γ).1 φ hφ

end GibbsEnsemble

theorem canonicalGibbsDensityW2p_ae_eq (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (hβ : 0 < β)
    (v : Lp0Torus3 p (one_le_two.trans hp2.le) (ne_top_of_lt hp3)) :
    ⇑(canonicalGibbsDensityW2p n q hq hp2 hp3 w lam hlam β hβ v).toLp =ᵐ[lebesgueTorus3]
      canonicalGibbsDensity n q hq hp2.le hp3 w lam hlam β hβ v :=
  (gibbsEnsemble_solution (canonicalGibbsState n q hq hp2.le hp3 w lam hlam β hβ v)).2

theorem densityIdentityRHS_bilin_memLp (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ η : H2AsTorus (n+1) q) :
    MemLp (densityIdentityRHS_bilin n q hp2 hp3 v w lam hlam E Ψ η) p lebesgueTorus3 := by
  let F := densityIdentityRHS n q hp2 hp3 v w lam hlam E
  have h := (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam E (Ψ+η)).sub
    (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam E (Ψ-η))
  change MemLp (fun x => (F (Ψ+η) x-F (Ψ-η) x)/4) p lebesgueTorus3
  simp only [div_eq_mul_inv]
  exact h.mul_const (4:ℝ)⁻¹

/-- The wavefunction polarization and the terms from varying the external potential and energy. -/
def densityIdentityRHSVariation (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (f : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (δE : ℝ) (Ψ η : H2AsTorus (n+1) q) (x : Torus3) : ℝ :=
  let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
  2 * densityIdentityRHS_bilin n q hp2 hp3 v w lam hlam E Ψ η x +
    2 * (δE - f.val x) * periodicDensity (n := n) (q := q) u x -
    2 * ∫ y, f.val y * periodicPairDensity (N := n+1) (q := q) u (x,y) ∂lebesgueTorus3

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 240000 in
theorem eigenstate_density_normalized_reconstruction {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (Ψ : H2AsTorus (n+1) q)
    (hψ : ‖H2AsTorus.toL2As (N := n+1) (q := q) Ψ‖ = 1)
    (he : ∃ h : H2AsTorus.toL2As (N := n+1) (q := q) Ψ ∈ (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain,
      periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_,h⟩ = (E : ℂ) • H2AsTorus.toL2As (N := n+1) (q := q) Ψ) :
    let hp1 : 1 < p := lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2
    let u := (negHalfLaplacianCLE hp1 (ne_top_of_lt hp3)).symm (eigenstateDensitySource (n := n) (q := q) hp2 hp3 v w lam hlam E Ψ he)
    ((u.val + constW2p (((n+1 : ℕ) : ℝ) / torusVol)).toLp : Torus3 → ℝ) =ᵐ[lebesgueTorus3]
      periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ) := by
  have h := eigenstate_reconstruction (n := n) (q := q) hp2 hp3 v w lam hlam E Ψ he
  intro hp1 u
  let ψ := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
  let ρ := periodicDensity (n := n) (q := q) ψ
  let P (M : ℝ) : Prop := ((u.val + constW2p (M / torusVol)).toLp : Torus3 → ℝ) =ᵐ[lebesgueTorus3] ρ
  have hm : (∫ x, ρ x ∂lebesgueTorus3) = ((n+1 : ℕ) : ℝ) := (periodicDensity_integral ψ).trans
    (by change ((n+1:ℕ):ℝ)*‖H2AsTorus.toL2As (N := n+1) (q := q) Ψ‖^2 = _; rw [hψ,one_pow,mul_one])
  exact (congrArg P hm).mp h

/-- Hölder's form estimate on an active three-torus coordinate with the other position fixed. -/
theorem spectatorSlice_form_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (w : AdmissiblePairInteraction) (y : Torus3) (u : PeriodicH1 H) :
    let f (t : Torus3) := w.pot (t-y) * ‖u.toL2 t‖^2
    Integrable f lebesgueTorus3 ∧ ‖∫ t, f t ∂lebesgueTorus3‖ₑ ≤
      eLpNorm w.pot (3/2) lebesgueTorus3 * ((4*periodicSobolevL6Constant)*‖u‖ₑ)^2 := by
  intro f
  let : ENNReal.HolderTriple (3/2) 3 1 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num [Real.holderTriple_iff]
  let : lebesgueTorus3CZ.IsAddRightInvariant := by rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
  let a (t : Torus3) := w.pot (t-y)
  let g (t : Torus3) := ‖u.toL2 t‖^2
  have ht := measurePreserving_sub_right lebesgueTorus3CZ y
  have hw := w.pot_memLp (r := 3/2)
    (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num)
    (by apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp; norm_num)
  have ha : MemLp a (3/2) lebesgueTorus3 := hw.comp_measurePreserving ht
  have hnorm : eLpNorm a (3/2) lebesgueTorus3 = eLpNorm w.pot (3/2) lebesgueTorus3 :=
    eLpNorm_comp_measurePreserving w.measurable.aestronglyMeasurable ht
  obtain ⟨hu,h₆⟩ := sobolev_periodic_H1_L6 u
  have h₂ := eLpNorm_norm_rpow (p := 3) (⇑u.toL2) hu.aestronglyMeasurable (by norm_num : (0 : ℝ)<2)
  norm_num only [Real.rpow_two, ENNReal.ofReal_ofNat, ENNReal.rpow_two] at h₂
  have hg : MemLp g 3 lebesgueTorus3 := h₂.le.trans_lt (ENNReal.pow_lt_top hu.eLpNorm_lt_top)
  have hf : MemLp f 1 lebesgueTorus3 := ha.fun_mul hg
  refine ⟨hf.integrable le_rfl, ?_⟩
  calc
    _ ≤ ∫⁻ t, ‖f t‖ₑ ∂lebesgueTorus3 := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (a • g) 1 lebesgueTorus3 := (eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable).symm
    _ ≤ eLpNorm a (3/2) lebesgueTorus3 * eLpNorm g 3 lebesgueTorus3 :=
      eLpNorm_smul_le_mul_eLpNorm ha.aestronglyMeasurable hg.aestronglyMeasurable
    _ ≤ _ := by rw [hnorm]; exact mul_le_mul_right (h₂.le.trans (pow_le_pow_left' h₆ 2)) _

/-- Integrate the one-coordinate form bound over the remaining spectator positions. -/
theorem spectatorSlices_form_bound {Y H : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : AdmissiblePairInteraction) (y : Y → Torus3) (u : Y → PeriodicH1 H) :
    ‖∫ Z, (∫ t, w.pot (t-y Z)*‖(u Z).toL2 t‖^2 ∂lebesgueTorus3) ∂μ‖ₑ ≤
      ∫⁻ Z, eLpNorm w.pot (3/2) lebesgueTorus3 * (4*periodicSobolevL6Constant)^2 *
        ENNReal.ofReal (‖(u Z).toL2‖^2 + ∑ i : Fin 3, ‖(u Z).d1 i‖^2) ∂μ := by
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono
  intro Z
  have h : ‖u Z‖^2 = ‖(u Z).toL2‖^2 + ∑ i : Fin 3, ‖(u Z).d1 i‖^2 := by
    change ‖(u Z).val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rfl
  apply (spectatorSlice_form_bound w (y Z) (u Z)).2.trans_eq
  change _ = eLpNorm w.pot (3/2) lebesgueTorus3 * (4*periodicSobolevL6Constant)^2 *
      ENNReal.ofReal (‖(u Z).toL2‖^2 + ∑ i : Fin 3, ‖(u Z).d1 i‖^2)
  rw [← h, ENNReal.ofReal_pow (norm_nonneg (u Z)),ofReal_norm,mul_pow,mul_assoc]

theorem densityIdentityRHSVariation_memLp (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (f : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (δE : ℝ) (Ψ η : H2AsTorus (n+1) q) :
    MemLp (densityIdentityRHSVariation n q hp2 hp3 v w lam hlam E f δE Ψ η) p lebesgueTorus3 := by
  let ρ := periodicDensity (n := n) (q := q) (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)
  have hρ : MemLp ρ ⊤ lebesgueTorus3 := (periodicDensity_Linfty_bound (n := n) (q := q) Ψ).trans_lt ENNReal.ofReal_lt_top
  have hv := ((memLp_const (μ := lebesgueTorus3) (p := p) δE).sub (Lp.memLp f.val)).const_mul 2
  have ha := (densityIdentityRHS_bilin_memLp n q hp2 hp3 v w lam hlam E Ψ η).const_mul 2
  have hb := (pairTerms_memLp (n := n) (q := q) hp2 f.val w Ψ).1.mono_exponent hp3.le
  exact (ha.add (hv.fun_mul (r := p) hρ)).sub (hb.const_mul 2)

private theorem potential_variation_algebra (b E e v f ρ K A B W S vf T : ℝ)
    (hv : vf = v+f) (hT : T = A+B) :
    2*b + 2*(e-f)*ρ - 2*B = 2*b +
      ((2*(E+e-vf)*ρ-K-2*T-W-S) - (2*(E-v)*ρ-K-2*A-W-S)) := by
  rw [hv,hT]; ring

private theorem pair_external_add {p : ℝ≥0∞} (hp : 2 ≤ p)
    (v f z : Lp ℝ p lebesgueTorus3) (ha : ⇑z =ᵐ[lebesgueTorus3] fun x => v x + f x)
    (P : Torus3 × Torus3 → ℝ) (hP : MemLp P 3 (lebesgueTorus3.prod lebesgueTorus3)) :
    ∀ᵐ x ∂lebesgueTorus3, (∫ y, z y * P (x,y) ∂lebesgueTorus3) =
      (∫ y, v y * P (x,y) ∂lebesgueTorus3) + ∫ y, f y * P (x,y) ∂lebesgueTorus3 := by
  let : ENNReal.HolderTriple (3/2) 3 1 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num [Real.holderTriple_iff]
  have he : (3/2 : ℝ≥0∞) ≤ p := le_trans (by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num) hp
  have hv := (Lp.memLp v).mono_exponent he
  have hf := (Lp.memLp f).mono_exponent he
  filter_upwards [hP.ae_memLp_prod_right] with x hx
  rw [← integral_add ((hv.fun_mul (r := 1) hx).integrable le_rfl) ((hf.fun_mul (r := 1) hx).integrable le_rfl)]
  exact integral_congr_ae (ha.mono fun y hy =>
    (congrArg (· * P (x,y)) hy).trans (add_mul (v y) (f y) (P (x,y))))

/-- The potential and energy contributions are the exact finite difference at fixed wavefunction. -/
theorem densityIdentityRHSVariation_eq (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (E : ℝ) (f : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (δE : ℝ) (Ψ η : H2AsTorus (n+1) q) :
    densityIdentityRHSVariation n q hp2 hp3 v w lam hlam E f δE Ψ η =ᵐ[lebesgueTorus3] fun x =>
      2 * densityIdentityRHS_bilin n q hp2 hp3 v w lam hlam E Ψ η x +
      (densityIdentityRHS n q hp2 hp3 (v+f) w lam hlam (E+δE) Ψ x - densityIdentityRHS n q hp2 hp3 v w lam hlam E Ψ x) := by
  let u := H2AsTorus.toL2As (N := n+1) (q := q) Ψ
  let P := periodicPairDensity (N := n+1) (q := q) u
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  have ha : ⇑(v+f).val =ᵐ[lebesgueTorus3] fun x => v.val x + f.val x := Lp.coeFn_add v.val f.val
  have hP : MemLp P 3 (lebesgueTorus3.prod lebesgueTorus3) := (periodicPairDensity_memLp3 (N := n+1) (q := q) Ψ).1
  filter_upwards [ha,pair_external_add hp2 v.val f.val (v+f).val ha P hP] with x hx hi
  exact potential_variation_algebra (densityIdentityRHS_bilin n q hp2 hp3 v w lam hlam E Ψ η x)
    E δE (v.val x) (f.val x) (periodicDensity (n := n) (q := q) u x) (densityKineticTerm (n := n) (q := q) Ψ x)
    (∫ y, v.val y * P (x,y) ∂lebesgueTorus3) (∫ y, f.val y * P (x,y) ∂lebesgueTorus3)
    (2*lam*(∫ y, w.pot (x-y)*P (x,y) ∂lebesgueTorus3)) (2*lam*densitySpectatorTerm (n := n) (q := q) w Ψ x)
    ((v+f).val x) (∫ y, (v+f).val y * P (x,y) ∂lebesgueTorus3) hx hi

end FormalChemPDE.Periodic
