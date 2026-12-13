/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.SobolevTorus3
public import FormalChemPDE.Periodic.CalderonZygmundTorus3
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
public import TauCeti.MeasureTheory.Function.Lp.Iterated

@[expose] public section

noncomputable section

namespace FormalChemPDE.Periodic

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The lower bound stored with the interaction is a valid shift in the Hardy estimate. -/
theorem AdmissiblePairInteraction.shifted_hardy_estimates (w : AdmissiblePairInteraction) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ u : PeriodicH1 ℂ,
      Integrable (fun x => w.shifted x ^ 2 * ‖u.toL2 x‖ ^ 2) lebesgueTorus3 ∧
      (∫ x, w.shifted x ^ 2 * ‖u.toL2 x‖ ^ 2 ∂lebesgueTorus3) ≤
        a ^ 2 * (‖u.toL2‖ ^ 2 + ∑ i : Fin 3, ‖u.d1 i‖ ^ 2) := by
  rcases w.isCoulombOrL3 with h | h
  · obtain ⟨a, ha, hG⟩ := periodic_hardy_coulomb_estimates w.lowerBound
    let c := (Real.sqrt torusVol)⁻¹
    refine ⟨c * a, mul_nonneg (by dsimp [c]; positivity) ha, fun u => ?_⟩
    let U := lebesgueToHaarSingle ℂ u.toL2
    obtain ⟨hI, hB⟩ := hG U (fun i => lebesgueToHaarSingle ℂ (u.d1 i)) u.hasWeakPeriodicDeriv
    have hU : ⇑U =ᵐ[lebesgueTorus3] fun x => Real.sqrt torusVol • u.toL2 x := by
      apply Measure.ae_smul_measure (μ := haarTorus3)
      exact lebesgueToHaarSingle_ae u.toL2
    have he : (fun x => w.shifted x ^ 2 * ‖u.toL2 x‖ ^ 2) =ᵐ[lebesgueTorus3]
        fun x => c ^ 2 * ((periodicCoulombGreen x - w.lowerBound)^2 * ‖U x‖^2) := by
      filter_upwards [h, hU] with x hx hUx
      rw [AdmissiblePairInteraction.shifted, hx, hUx, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp [c]
      field_simp [(Real.sqrt_pos.mpr torusVol_pos).ne']
    refine ⟨(hI.const_mul (c ^ 2)).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_const_mul]
    simp only [U, LinearIsometryEquiv.norm_map] at hB
    calc
      _ ≤ c ^ 2 * (a ^ 2 * _) := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
      _ = _ := by ring
  · let W := w.shifted
    have hW : MemLp W 3 lebesgueTorus3 := h.sub (memLp_const w.lowerBound)
    let C := eLpNorm W 3 lebesgueTorus3 * (4 * periodicSobolevL6Constant)
    have hC : C ≠ ⊤ := (ENNReal.mul_lt_top hW.eLpNorm_lt_top
      (ENNReal.mul_lt_top (by norm_num) periodicSobolevL6Constant_lt_top)).ne
    refine ⟨C.toReal, ENNReal.toReal_nonneg, fun u => ?_⟩
    let _ : ENNReal.HolderTriple 3 6 2 := by
      apply ENNReal.HolderTriple.of_toReal
      norm_num [Real.holderTriple_iff]
    obtain ⟨hu, h6⟩ := sobolev_periodic_H1_L6 u
    have hf : MemLp (W • ⇑u.toL2) 2 lebesgueTorus3 := hW.smul hu
    let f := hf.toLp (W • ⇑u.toL2)
    have he : (fun x => ‖f x‖ ^ 2) =ᵐ[lebesgueTorus3]
        fun x => w.shifted x ^ 2 * ‖u.toL2 x‖ ^ 2 := by
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [show f x = (W • ⇑u.toL2) x from hx]
      change ‖W x • u.toL2 x‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hfB : eLpNorm (W • ⇑u.toL2) 2 lebesgueTorus3 ≤ C * ‖u‖ₑ := by
      calc
        _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) hW.aestronglyMeasurable hu.aestronglyMeasurable
        _ ≤ _ := mul_le_mul_right h6 _
        _ = _ := (mul_assoc ..).symm
    have hn : ‖f‖ ≤ C.toReal * ‖u‖ := by
      have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (by finiteness)) hfB
      simpa only [f, Lp.norm_toLp, ENNReal.toReal_mul, toReal_eNorm] using hR
    have hnorm : ‖u‖ ^ 2 = ‖u.toL2‖ ^ 2 + ∑ i : Fin 3, ‖u.d1 i‖ ^ 2 := by
      change ‖u.val‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      rfl
    refine ⟨((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
      (Lp.memLp f)).congr he, ?_⟩
    rw [← integral_congr_ae he, integral_sq_norm_complexLp2, ← hnorm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn _

theorem AdmissiblePairInteraction.hasPeriodicHardyBound (w : AdmissiblePairInteraction) :
    HasPeriodicHardyBound w.pot := by
  obtain ⟨a, ha, h⟩ := w.shifted_hardy_estimates
  exact ⟨w.measurable, w.even, w.lowerBound, a, ha, w.ae_ge, h⟩

/-- Young's inequality at the interpolation exponent 7/8. -/
theorem young_H74 {D Z ε : ℝ} (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hε : 0 < ε) :
    Z * D ^ (7/8 : ℝ) ≤ ε * D + ε⁻¹ ^ 7 * Z^8 := by
  let A := ε * D
  let B := ε⁻¹^7 * Z^8
  have hA : 0 ≤ A := mul_nonneg hε.le hD
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0:ℝ) ≤ 7/8)
    (by norm_num : (0:ℝ) ≤ 1/8) hA hB (by norm_num)
  have he : A^(7/8:ℝ) * B^(1/8:ℝ) = Z * D^(7/8:ℝ) := by
    dsimp only [A, B]
    rw [Real.mul_rpow hε.le hD, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (inv_nonneg.mpr hε.le), ← Real.rpow_natCast_mul hZ]
    norm_num [Real.inv_rpow hε.le]
    field_simp [(Real.rpow_pos_of_pos hε (7/8 : ℝ)).ne']
  rw [← he]
  change _ ≤ A + B
  linarith

def H74FourierConstant : ℝ := Real.sqrt (∑' k : Fin 3 → ℤ, (1 + freqSq k) ^ (-(7/4) : ℝ))

theorem summable_H74_fourier_weight :
    Summable (fun k : Fin 3 → ℤ => (1 + freqSq k) ^ (-(7/4) : ℝ)) := by
  let e := (Equiv.funUnique (Fin 1) (Fin 3 → ℤ)).symm
  have h := e.summable_iff.mpr (H2As_to_L2As_singular_summable 1 0 (r := 7/4) (by norm_num))
  exact h.congr fun k => by simp [e, torusFreqSq]

theorem H2Torus3N.H74_modeRow_bound {n q : ℕ} (u : H2Torus3N (n+1) q) {Z ε : ℝ}
    (hZ : 0 ≤ Z) (hε : 0 < ε) :
    let v := H2Torus3N.toL2 (N := n+1) (q := q) u
    Z * (∑' k, ‖modeRow v k‖) ≤ H74FourierConstant *
      (ε * ‖u‖ + ε⁻¹ ^ 7 * Z^8 * ‖v‖) := by
  let v := H2Torus3N.toL2 (N := n+1) (q := q) u
  let r (k : Fin 3 → ℤ) := ‖modeRow v k‖
  let W (k : Fin 3 → ℤ) := 1 + freqSq k
  let f (k : Fin 3 → ℤ) := (W k ^ (7/8 : ℝ))⁻¹
  let g k := W k * r k
  let B := ε⁻¹ ^ 7 * Z^8
  have hw k : 0 < W k := by dsimp [W]; linarith [freqSq_nonneg k]
  have hf k : 0 ≤ f k := inv_nonneg.mpr (Real.rpow_nonneg (hw k).le _)
  have hg k : 0 ≤ g k := mul_nonneg (hw k).le (norm_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hf2 k : f k ^ (2 : ℝ) = W k ^ (-(7/4) : ℝ) := by
    rw [show f k = (W k) ^ (-(7/8) : ℝ) from (Real.rpow_neg (hw k).le _).symm,
      ← Real.rpow_mul (hw k).le]
    norm_num
  have hfs : Summable (fun k => f k ^ (2:ℝ)) := by
    simpa only [hf2, W] using summable_H74_fourier_weight
  have hgs : Summable (fun k => g k ^ (2:ℝ)) := by
    simpa only [Real.rpow_two, g, mul_pow, W, r, v] using (modeRow_H2_weighted u).1
  have hrs : HasSum (fun k => r k ^ (2:ℝ)) (‖v‖^2) := by
    simpa only [r, LinearIsometryEquiv.norm_map, Real.rpow_two] using hasSum_sliceRows v
  obtain ⟨hfg, hb1⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hf hg hfs hgs
  obtain ⟨hfr, hb2⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hf (fun k => norm_nonneg _) hfs hrs.summable
  have hgg : (∑' k, g k ^ (2:ℝ)) ≤ ‖u‖ ^ 2 := by
    simpa only [g, Real.rpow_two, mul_pow, W, r, v] using (modeRow_H2_weighted u).2
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hb1 hb2
  have hcf : Real.sqrt (∑' k, f k ^ (2:ℝ)) = H74FourierConstant := by simp only [hf2]; rfl
  rw [hcf] at hb1 hb2
  rw [hrs.tsum_eq, Real.sqrt_sq (norm_nonneg _)] at hb2
  have hb1' := hb1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgg) (Real.sqrt_nonneg _))
  rw [Real.sqrt_sq (norm_nonneg _)] at hb1'
  have hle k : Z * r k ≤ ε * (f k * g k) + B * (f k * r k) := by
    have h := mul_le_mul_of_nonneg_right (young_H74 (hw k).le hZ hε)
      (mul_nonneg (hf k) (norm_nonneg (modeRow v k)))
    have hcancel : W k ^ (7/8:ℝ) * f k = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos (hw k) _).ne'
    calc Z * r k = Z * (W k ^ (7/8:ℝ) * f k) * r k := by rw [hcancel, mul_one]
         _ = (Z * W k ^ (7/8:ℝ)) * (f k * r k) := by ring
         _ ≤ _ := h
         _ = _ := by dsimp only [g,B]; ring
  have hrow := ((u.summable_modeRow).1.mul_left Z).tsum_le_tsum hle
    ((hfg.mul_left ε).add (hfr.mul_left B))
  rw [tsum_mul_left, (hfg.mul_left ε).tsum_add (hfr.mul_left B), tsum_mul_left, tsum_mul_left] at hrow
  exact hrow.trans <| (add_le_add (mul_le_mul_of_nonneg_left hb1' hε.le)
    (mul_le_mul_of_nonneg_left hb2 hB)).trans_eq (by ring)

/-- Infinitesimal L² multiplier bound in the continuous first-coordinate representation.
The inhomogeneous H² norm includes the zero Fourier mode. -/
theorem H74_sliceMultiplier_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n q : ℕ} (z : Lp ℂ 2 lebesgueTorus3) (u : H2Torus3N (n+1) q)
      {ε : ℝ}, 0 < ε →
      MemLp (fun x => z x • sliceH2 u x) 2 lebesgueTorus3 ∧
      lpNorm (fun x => z x • sliceH2 u x) 2 lebesgueTorus3 ≤
        ε * ‖u‖ + C * ε⁻¹^7 * ‖z‖^8 * ‖H2Torus3N.toL2 (N := n+1) (q := q) u‖ := by
  let c := (Real.sqrt torusVol)⁻¹
  let K := max 1 (c * H74FourierConstant)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨K^8, pow_nonneg hK.le _, ?_⟩
  intro n q z u ε hε
  let v := H2Torus3N.toL2 (N := n+1) (q := q) u
  let S := embedding_H2_C0L2 n q u
  let F (x : Torus3) := z x • S x
  have hm : AEStronglyMeasurable F lebesgueTorus3 :=
    (Lp.aestronglyMeasurable z).smul S.continuous.aestronglyMeasurable
  have hLp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := ⇑z) (c := ‖S‖) hm
    (.of_forall fun x => by
      change ‖z x • S x‖ ≤ _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (S.norm_coe_le_norm x) (norm_nonneg _)) 2
  have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := ‖S‖)) (Lp.memLp z).eLpNorm_lt_top
  refine ⟨hLp.trans_lt hfin, ?_⟩
  have hnorm : lpNorm F 2 lebesgueTorus3 ≤ ‖S‖ * ‖z‖ := by
    simpa only [lpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
      Lp.norm_def] using ENNReal.toReal_mono hfin.ne hLp
  have hS : ‖S‖ ≤ c * ∑' k, ‖modeRow v k‖ := by
    change ‖(c : ℂ) • sliceSeries u‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    exact (norm_tsum_le_tsum_norm (by simpa only [norm_sliceMonomial] using u.summable_modeRow.1)).trans_eq
      (tsum_congr fun k => norm_sliceMonomial k v)
  have hb := u.H74_modeRow_bound (norm_nonneg z) (div_pos hε hK)
  let R := ε / K * ‖u‖ + (ε / K)⁻¹ ^ 7 * ‖z‖^8 * ‖v‖
  have hr : 0 ≤ R := by dsimp [R]; positivity
  calc lpNorm F 2 lebesgueTorus3 ≤ ‖S‖ * ‖z‖ := hnorm
       _ ≤ (c * ∑' k, ‖modeRow v k‖) * ‖z‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg z)
       _ = c * (‖z‖ * ∑' k, ‖modeRow v k‖) := by ring
       _ ≤ c * (H74FourierConstant * R) := mul_le_mul_of_nonneg_left hb hc
       _ ≤ K * R := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hr
       _ = _ := by dsimp only [R,v]; field_simp [hK.ne', hε.ne']

abbrev L2ScalarTorus2 : Type := Lp ℂ 2 (lebesgueTorus3N 2)

/-- A real-valued many-body wave has a real representative in each spin channel. -/
def IsRealValued {m q : ℕ} (u : H2AsTorus m q) : Prop :=
  ∀ᵐ X ∂lebesgueTorus3N m, ∀ σ, (H2AsTorus.toL2 (N := m) (q := q) u X σ).im = 0

structure PeriodicSpectralDecomp (m q : ℕ) (H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q) where
  index : Type
  [decEq : DecidableEq index]
  [countable : Countable index]
  eigval : index → ℝ
  eigvec : index → H2AsTorus m q
  eigvec_real : ∀ a, IsRealValued (m := m) (q := q) (eigvec a)
  basis : HilbertBasis index ℂ (L2AsTorus m q)
  basis_eq : ∀ a, basis a = H2AsTorus.toL2As (N := m) (q := q) (eigvec a)
  eigen_eq : ∀ a, ∃ h : H2AsTorus.toL2As (N := m) (q := q) (eigvec a) ∈ H.domain,
    H ⟨_, h⟩ = (eigval a : ℂ) • H2AsTorus.toL2As (N := m) (q := q) (eigvec a)
  bddBelow : BddBelow (Set.range eigval)
  finite_below : ∀ t : ℝ, {a : index | eigval a ≤ t}.Finite

attribute [instance] PeriodicSpectralDecomp.decEq PeriodicSpectralDecomp.countable

namespace PeriodicSpectralDecomp

variable {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q}
  (s : PeriodicSpectralDecomp m q H)

theorem orthonormal : Orthonormal ℂ (fun a => H2AsTorus.toL2As (N := m) (q := q) (s.eigvec a)) := by
  simpa only [← s.basis_eq] using s.basis.orthonormal

theorem hasEigenvector (a : s.index) :
    ∃ h : s.basis a ∈ H.domain, H ⟨_, h⟩ = (s.eigval a : ℂ) • s.basis a := by
  simpa only [s.basis_eq] using s.eigen_eq a

theorem isReal (a : s.index) : IsRealValued (m := m) (q := q) (s.eigvec a) := s.eigvec_real a

end PeriodicSpectralDecomp

section GroundState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsGroundEigenstateAt (A : H →ₗ.[ℂ] H) (E : ℝ) (u : A.domain) : Prop :=
  ‖(u : H)‖ = 1 ∧ (∀ x : A.domain, E * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re) ∧
    A u = (E : ℂ) • (u : H)

def IsNonDegenerateGroundState (A : H →ₗ.[ℂ] H) : Prop :=
  ∃ (E : ℝ) (u : A.domain), IsGroundEigenstateAt A E u ∧
    ∀ x : A.domain, A x = (E : ℂ) • (x : H) → ∃ c : ℂ, (x : H) = c • (u : H)

end GroundState

def IsGroundEigenstate {m q : ℕ} (A : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q)
    (u : H2AsTorus m q) : Prop :=
  ∃ (h : H2AsTorus.toL2As (N := m) (q := q) u ∈ A.domain) (E : ℝ),
    IsGroundEigenstateAt A E ⟨_, h⟩

def transportedDiagonal {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (μ : J → ℝ) : H →ₗ.[ℂ] H :=
  LinearPMap.unitaryConj b.repr.symm (Diagonal.diagOp μ)

theorem transportedDiagonal_eq_of_eigenbasis {J H : Type*} [DecidableEq J] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis J ℂ H) (μ : J → ℝ)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hb : ∀ j, ∃ hj : b j ∈ A.domain, A ⟨_, hj⟩ = (μ j : ℂ) • b j) :
    transportedDiagonal b μ = A := by
  let B := transportedDiagonal b μ
  have hB : IsSelfAdjoint B := LinearPMap.isSelfAdjoint_unitaryConj (Diagonal.diagOp_selfAdjoint μ)
  refine (hB.eq_diagonalPMap (b := b) ?_).trans (hA.eq_diagonalPMap hb).symm
  intro j
  let x : (Diagonal.diagOp μ).domain := ⟨_, Diagonal.single_mem_diagDomain μ j⟩
  have hx : Diagonal.diagOp μ x = (μ j : ℂ) • (x : Diagonal.Hd J) := by
    ext k
    rw [lp.coeFn_smul]
    by_cases h : j = k
    · subst k
      simp [x, lp.single_apply]
    · simp [x, lp.single_apply, Ne.symm h]
  have he : b.repr.symm (x : Diagonal.Hd J) = b j := b.repr_symm_single j
  rw [← he]
  exact ⟨LinearPMap.map_mem_unitaryConj_domain _ _ x, (LinearPMap.unitaryConj_apply_map b.repr.symm (Diagonal.diagOp μ) x).trans
    (by rw [hx, map_smul])⟩

namespace NonnegSelfAdjointWithSqrt

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
theorem unitaryConj_nonneg (e : H ≃ₗᵢ[ℂ] K) (T : H →ₗ.[ℂ] H)
    (h : ∀ x : T.domain, 0 ≤ (⟪(x : H), T x⟫_ℂ).re)
    (x : (LinearPMap.unitaryConj e T).domain) :
    0 ≤ (⟪(x : K), LinearPMap.unitaryConj e T x⟫_ℂ).re := by
  have he := e.inner_map_map (e.symm (x : K)) (T ⟨e.symm x, LinearPMap.mem_unitaryConj_domain_iff.mp x.property⟩)
  rw [e.apply_symm_apply] at he
  rw [LinearPMap.unitaryConj_apply, he]
  exact h ⟨e.symm x, LinearPMap.mem_unitaryConj_domain_iff.mp x.property⟩

def conjEquiv (e : H ≃ₗᵢ[ℂ] K) (A : NonnegSelfAdjointWithSqrt H) :
    NonnegSelfAdjointWithSqrt K where
  op := LinearPMap.unitaryConj e A.op
  sqrtOp := LinearPMap.unitaryConj e A.sqrtOp
  op_selfAdjoint := LinearPMap.isSelfAdjoint_unitaryConj A.op_selfAdjoint
  sqrt_selfAdjoint := LinearPMap.isSelfAdjoint_unitaryConj A.sqrt_selfAdjoint
  op_nonneg := unitaryConj_nonneg e _ A.op_nonneg
  sqrt_nonneg := unitaryConj_nonneg e _ A.sqrt_nonneg
  dom_le := fun _ hx => LinearPMap.mem_unitaryConj_domain_iff.mpr
    (A.dom_le (LinearPMap.mem_unitaryConj_domain_iff.mp hx))
  sqrt_sq := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    have hy : y ∈ A.op.domain := by simpa using LinearPMap.mem_unitaryConj_domain_iff.mp hx
    obtain ⟨h, hh⟩ := A.sqrt_sq ⟨y, hy⟩
    have h1 := LinearPMap.unitaryConj_apply_map e A.sqrtOp ⟨y, A.dom_le hy⟩
    have hm : LinearPMap.unitaryConj e A.sqrtOp ⟨e y, _⟩ ∈
        (LinearPMap.unitaryConj e A.sqrtOp).domain := h1 ▸
          LinearPMap.map_mem_unitaryConj_domain e A.sqrtOp ⟨_, h⟩
    refine ⟨hm, ?_⟩
    simp only [h1]
    exact (LinearPMap.unitaryConj_apply_map e A.sqrtOp ⟨_, h⟩).trans
      ((congrArg e hh).trans (LinearPMap.unitaryConj_apply_map e A.op ⟨y, hy⟩).symm)

variable {J : Type*} [DecidableEq J]

/-- Square root in an orthonormal eigenbasis. The construction also permits repeated eigenvalues. -/
def ofCompactResolvent (b : HilbertBasis J ℂ H) (μ : J → ℝ) (hμ : ∀ j, 0 ≤ μ j) :
    NonnegSelfAdjointWithSqrt H :=
  conjEquiv b.repr.symm (ofDiagonal μ hμ)

theorem ofCompactResolvent_op (b : HilbertBasis J ℂ H) (μ : J → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hb : ∀ j, ∃ hj : b j ∈ A.domain, A ⟨_, hj⟩ = (μ j : ℂ) • b j) :
    (ofCompactResolvent b μ hμ).op = A :=
  transportedDiagonal_eq_of_eigenbasis b μ A hA hb

end NonnegSelfAdjointWithSqrt

section Fiber

variable {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem mem_l2_iff_sq {ι : Type*} {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)]
    (f : ∀ j, E j) : Memℓp f 2 ↔ Summable (fun j => ‖f j‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (f := f) (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

theorem sum_sq_l2 {ι : Type*} {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)]
    (x : lp E 2) : (∑' j, ‖x j‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).symm

/-- Fourier coefficients in every copy, flattened into a single family indexed by pairs. -/
def fiberDiagonalEquiv (I : Type*) (b : HilbertBasis J ℂ H) :
    lp (fun _ : I => H) 2 ≃ₗᵢ[ℂ] Diagonal.Hd (I × J) := by
  let F (x : lp (fun _ : I => H) 2) : Diagonal.Hd (I × J) :=
    ⟨fun k => b.repr (x k.1) k.2, (mem_l2_iff_sq _).mpr <|
      (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
        ⟨fun i => (mem_l2_iff_sq _).mp (b.repr (x i)).property,
          by simpa only [sum_sq_l2, LinearIsometryEquiv.norm_map] using
               (mem_l2_iff_sq _).mp x.property⟩⟩
  let T : lp (fun _ : I => H) 2 →ₗᵢ[ℂ] Diagonal.Hd (I × J) :=
    { toFun := F
      map_add' := by
        intro x y
        apply Subtype.ext
        funext ⟨i, j⟩
        change b.repr ((x + y) i) j = _
        change b.repr (x i + y i) j = (b.repr (x i) + b.repr (y i)) j
        rw [map_add]
      map_smul' := by
        intro z x
        apply Subtype.ext
        funext ⟨i, j⟩
        change b.repr ((z • x) i) j = _
        change b.repr (z • x i) j = (z • b.repr (x i)) j
        rw [map_smul]
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖F x‖ ^ 2 = ‖x‖ ^ 2
        rw [← sum_sq_l2 (F x), ((mem_l2_iff_sq _).mp (F x).property).tsum_prod]
        change (∑' i, ∑' j, ‖b.repr (x i) j‖ ^ 2) = _
        simp only [sum_sq_l2, LinearIsometryEquiv.norm_map] }
  refine LinearIsometryEquiv.ofSurjective T fun y => ?_
  obtain ⟨hrow, hsum⟩ := (summable_prod_of_nonneg (f := fun k : I × J => ‖y k‖^2)
    (fun _ => sq_nonneg _)).mp ((mem_l2_iff_sq _).mp y.property)
  let row (i : I) : Diagonal.Hd J := ⟨fun j => y (i,j), (mem_l2_iff_sq _).mpr (hrow i)⟩
  have hrows (i : I) : (∑' j, ‖y (i,j)‖ ^ 2) = ‖row i‖ ^ 2 := sum_sq_l2 (row i)
  let x : lp (fun _ : I => H) 2 :=
    ⟨fun i => b.repr.symm (row i), (mem_l2_iff_sq _).mpr (by
      simpa only [LinearIsometryEquiv.norm_map, ← hrows] using hsum)⟩
  refine ⟨x, Subtype.ext (funext fun ⟨i,j⟩ => ?_)⟩
  change b.repr (b.repr.symm (row i)) j = y (i,j)
  rw [b.repr.apply_symm_apply]

omit [CompleteSpace H] in
theorem fiberDiagonalEquiv_apply (b : HilbertBasis J ℂ H)
    (x : lp (fun _ : I => H) 2) (i : I) (j : J) :
    fiberDiagonalEquiv I b x (i,j) = b.repr (x i) j := rfl

end Fiber

/-- Scalar Fourier transform for the physical product measure on the two-particle torus. -/
def scalarFourierTorus2 : L2ScalarTorus2 ≃ₗᵢ[ℂ] Diagonal.Hd (TorusMode 2) :=
  let e := physicalHaarTransport (H := ℂ) (haarTorus3N 2) (torusVol^2)
    (pow_pos torusVol_pos 2) (lebesgueTorus3N 2) (by
      rw [lebesgueTorus3N_eq_smul_haarTorus3N, withDensity_const, ENNReal.ofReal_pow torusVol_pos.le])
  e.trans (TauCeti.piHilbertBasis (fun _ : Fin 2 => char3HilbertBasis)).repr

def scalarTwoBodyKinetic : L2ScalarTorus2 →ₗ.[ℂ] L2ScalarTorus2 :=
  LinearPMap.unitaryConj scalarFourierTorus2.symm
    (Diagonal.diagOp fun k : TorusMode 2 => torusFreqSq k / 2)

theorem scalarTwoBodyKinetic_isSelfAdjoint : IsSelfAdjoint scalarTwoBodyKinetic :=
  LinearPMap.isSelfAdjoint_unitaryConj (Diagonal.diagOp_selfAdjoint _)

/-- A scalar two-particle H² wave in weighted Fourier coordinates, with norm
`‖(1 + |K|²) û‖₂`. -/
abbrev H2ScalarTorus2 : Type := Diagonal.Hd (TorusMode 2)

def H2ScalarTorus2.toL2 (u : H2ScalarTorus2) : L2ScalarTorus2 :=
  scalarFourierTorus2.symm ⟨fun k => ((1 + torusFreqSq k : ℝ)⁻¹ : ℂ) * (u : Diagonal.Hd _) k, by
    apply (mem_l2_iff_sq _).mpr
    apply ((mem_l2_iff_sq _).mp (u : Diagonal.Hd _).property).of_nonneg_of_le
      (fun _ => sq_nonneg _)
    intro k
    have hk : 0 ≤ torusFreqSq k := Finset.sum_nonneg fun j _ => freqSq_nonneg (k j)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))⟩

theorem H2ScalarTorus2.toL2_fourier (u : H2ScalarTorus2) (k : TorusMode 2) :
    scalarFourierTorus2 (H2ScalarTorus2.toL2 u) k =
      (↑(1 + torusFreqSq k : ℝ) : ℂ)⁻¹ * u k := by
  simp only [H2ScalarTorus2.toL2, LinearIsometryEquiv.apply_symm_apply]

theorem scalarTwoBodyKinetic_mem_iff (u : L2ScalarTorus2) :
    u ∈ scalarTwoBodyKinetic.domain ↔ u ∈ Set.range H2ScalarTorus2.toL2 := by
  rw [scalarTwoBodyKinetic, LinearPMap.mem_unitaryConj_domain_iff]
  let c := scalarFourierTorus2 u
  change Memℓp (fun k => ((torusFreqSq k / 2 : ℝ) : ℂ) * c k) 2 ↔ _
  have hw (k : TorusMode 2) : (↑(1 + torusFreqSq k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 + torusFreqSq k : ℝ) ≠ 0 by linarith [torusFreqSq_nonneg k])
  constructor
  · intro hc
    let f (k : TorusMode 2) := ((torusFreqSq k / 2 : ℝ) : ℂ) * c k
    have h : Memℓp (fun k => (↑(1 + torusFreqSq k : ℝ) : ℂ) * c k) 2 := by
      have he : (fun k => (↑(1 + torusFreqSq k : ℝ) : ℂ) * c k) = ⇑c + (2 : ℂ) • f := by
        funext k
        change _ = c k + 2 * (((torusFreqSq k / 2 : ℝ) : ℂ) * c k)
        push_cast
        ring
      rw [he]
      exact c.property.add (hc.const_smul (2 : ℂ))
    let v : H2ScalarTorus2 := ⟨_, h⟩
    refine ⟨v, scalarFourierTorus2.injective (Subtype.ext (funext fun k => ?_))⟩
    change scalarFourierTorus2 (H2ScalarTorus2.toL2 v) k = c k
    rw [H2ScalarTorus2.toL2_fourier]
    exact inv_mul_cancel_left₀ (hw k) _
  · rintro ⟨v, rfl⟩
    let d := scalarFourierTorus2 (H2ScalarTorus2.toL2 v)
    have he : (fun k => ((torusFreqSq k / 2 : ℝ) : ℂ) * d k) = (2 : ℂ)⁻¹ • (⇑v - ⇑d) := by
      funext k
      change _ = (2 : ℂ)⁻¹ * (v k - scalarFourierTorus2 (H2ScalarTorus2.toL2 v) k)
      dsimp only [d]
      rw [H2ScalarTorus2.toL2_fourier]
      have hne : (1 : ℂ) + ↑(torusFreqSq k) ≠ 0 := by simpa only [Complex.ofReal_add, Complex.ofReal_one] using hw k
      push_cast
      field_simp [hne]
      ring
    rw [he]
    exact (v.property.sub d.property).const_smul _

section Multiplication

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The maximal multiplication operator has graph given by pointwise multiplication a.e. -/
def multiplicationGraph (μ : Measure X) (V : X → ℂ) :
    Submodule ℂ (Lp E 2 μ × Lp E 2 μ) where
  carrier := {xy | ∀ᵐ x ∂μ, xy.2 x = V x • xy.1 x}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    change (0 : Lp E 2 μ) x = V x • (0 : Lp E 2 μ) x
    change (0 : Lp E 2 μ) x = (0 : E) at hx
    rw [hx, smul_zero]
  add_mem' := by
    rintro ⟨u, f⟩ ⟨v, g⟩ hu hv
    filter_upwards [hu, hv, Lp.coeFn_add u v, Lp.coeFn_add f g] with x hf hg huv hfg
    change (f + g) x = V x • (u + v) x
    simpa only [hfg, huv, Pi.add_apply, smul_add] using congrArg₂ (· + ·) hf hg
  smul_mem' := by
    rintro c ⟨u,f⟩ hu
    filter_upwards [hu, Lp.coeFn_smul c u, Lp.coeFn_smul c f] with x hf hcu hcf
    change (c • f) x = V x • (c • u) x
    change f x = V x • u x at hf
    simp only [hcf, hcu, Pi.smul_apply, hf, smul_comm c (V x)]

def potentialMultiplication (μ : Measure X) (V : X → ℂ) : Lp E 2 μ →ₗ.[ℂ] Lp E 2 μ :=
  (multiplicationGraph μ V).toLinearPMap

theorem potentialMultiplication_graph (μ : Measure X) (V : X → ℂ) :
    (potentialMultiplication (E := E) μ V).graph = multiplicationGraph μ V := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u,f⟩ hf (rfl : u = 0)
  apply Lp.ext
  filter_upwards [hf, Lp.coeFn_zero E 2 μ] with x hx hz
  change f x = V x • (0 : Lp E 2 μ) x at hx
  change (0 : Lp E 2 μ) x = (0 : E) at hz
  rw [hz, smul_zero] at hx
  exact hx.trans hz.symm

end Multiplication

/-- The part of an operator in a subspace restricts both coordinates of its graph. -/
def operatorPart {E : Type*} [AddCommGroup E] [Module ℂ E] (S : Submodule ℂ E)
    (A : E →ₗ.[ℂ] E) : S →ₗ.[ℂ] S :=
  (A.graph.comap (S.subtype.prodMap S.subtype)).toLinearPMap

theorem operatorPart_graph {E : Type*} [AddCommGroup E] [Module ℂ E] (S : Submodule ℂ E)
    (A : E →ₗ.[ℂ] E) : (operatorPart S A).graph = A.graph.comap (S.subtype.prodMap S.subtype) := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ (h : ((x : E), (y : E)) ∈ A.graph) (hx : x = 0)
  exact Subtype.ext (A.graph_fst_eq_zero_snd h (by rw [hx]; rfl))

/-- Free kinetic energy on all spin channels before restricting to the antisymmetric sector. -/
def spinKinetic (m q : ℕ) : L2Torus3N m q →ₗ.[ℂ] L2Torus3N m q :=
  let e := ((lebesgueToHaarL2Equiv m q).trans (parsevalEquivTorus3N m q)).trans
    (spinModeBasis m q).repr
  LinearPMap.unitaryConj e.symm (Diagonal.diagOp fun k => torusFreqSq k.1 / 2)

theorem spinKinetic_isSelfAdjoint (m q : ℕ) : IsSelfAdjoint (spinKinetic m q) :=
  LinearPMap.isSelfAdjoint_unitaryConj (Diagonal.diagOp_selfAdjoint _)

def configurationPotential {m : ℕ} (v w : Torus3 → ℝ) (lam : ℝ) (X : Torus3N m) : ℝ :=
  (∑ j, v (X j)) + lam * ∑ i, ∑ j ∈ Finset.Ioi i, w (X i - X j)

theorem configurationPotential_shifted {m : ℕ} (v : Torus3 → ℝ) (w : AdmissiblePairInteraction)
    (lam : ℝ) (X : Torus3N m) : configurationPotential v w.shifted lam X =
      configurationPotential v w.pot lam X - lam * (m.choose 2 : ℝ) * w.lowerBound := by
  have h : (∑ i : Fin m, ∑ _j ∈ Finset.Ioi i, w.lowerBound) =
      (∑ j : Fin m, ∑ _i ∈ Finset.Iio j, w.lowerBound) := Finset.sum_comm' fun _ _ => by simp
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio, ← Finset.sum_mul, ← Nat.cast_sum] at h
  simp only [configurationPotential, AdmissiblePairInteraction.shifted, Finset.sum_sub_distrib]
  have hcnt : (∑ i : Fin m, ∑ _j ∈ Finset.Ioi i, w.lowerBound) = (m.choose 2 : ℝ) * w.lowerBound := by
    simpa only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id, Nat.choose_two_right] using h
  rw [hcnt]
  ring

theorem mem_graph_affine_shift {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ.[ℂ] E) (L : E →ₗ[ℂ] E) (x y : E) :
    (x,y) ∈ (L +ᵥ A).graph ↔ (x,y - L x) ∈ A.graph := by
  constructor
  · intro h
    obtain ⟨⟨z,hz⟩,rfl,hy⟩ := (LinearPMap.mem_graph_iff _).mp h
    change (L +ᵥ A) ⟨z,hz⟩ = y at hy
    rw [LinearPMap.vadd_apply] at hy
    apply (LinearPMap.image_iff (f := A) hz).mp
    change y - L z = A ⟨z,hz⟩
    rw [← hy]
    exact add_sub_cancel_left ..
  · intro h
    obtain ⟨⟨z,hz⟩,rfl,hy⟩ := (LinearPMap.mem_graph_iff _).mp h
    refine (LinearPMap.image_iff (f := L +ᵥ A) hz).mp ?_
    change A ⟨z,hz⟩ = y - L z at hy
    change y = L z + A ⟨z,hz⟩
    rw [hy, add_comm, sub_add_cancel]

theorem potentialMultiplication_add_const {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure X) (V : X → ℂ) (c : ℂ) :
    potentialMultiplication (E := E) μ (fun x => V x + c) =
      (c • (LinearMap.id : Lp E 2 μ →ₗ[ℂ] Lp E 2 μ)) +ᵥ potentialMultiplication μ V := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨u,f⟩
  rw [mem_graph_affine_shift, potentialMultiplication_graph, potentialMultiplication_graph]
  change (∀ᵐ x ∂μ, f x = (V x + c) • u x) ↔
    (∀ᵐ x ∂μ, (f - c • u) x = V x • u x)
  have he : ∀ᵐ x ∂μ, (f - c • u) x = f x - c • u x := by
    filter_upwards [Lp.coeFn_sub f (c • u), Lp.coeFn_smul c u] with x h1 h2
    exact h1.trans (congrArg (f x - ·) h2)
  apply Filter.eventually_congr
  filter_upwards [he] with x hx
  rw [hx, add_smul, sub_eq_iff_eq_add]

theorem operatorPart_scalar_shift {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) (A : E →ₗ.[ℂ] E) (c : ℂ) :
    operatorPart S ((c • (LinearMap.id : E →ₗ[ℂ] E)) +ᵥ A) =
      (c • (LinearMap.id : S →ₗ[ℂ] S)) +ᵥ operatorPart S A := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨x,y⟩
  rw [mem_graph_affine_shift, operatorPart_graph, operatorPart_graph]
  exact mem_graph_affine_shift A (c • LinearMap.id) (x : E) (y : E)

def periodicHamiltonianWithPair (m q : ℕ) (v w : Torus3 → ℝ) (lam : ℝ) :
    L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q :=
  operatorPart (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
    (spinKinetic m q + potentialMultiplication (lebesgueTorus3N m)
      (fun X => (configurationPotential v w lam X : ℂ)))

def periodicHamiltonian (m q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (_hlam : 0 ≤ lam) :
    L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q :=
  periodicHamiltonianWithPair m q v.val w.pot lam

theorem periodicHamiltonian_shifted (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    periodicHamiltonianWithPair m q v.val w.shifted lam =
      ((-(lam * (m.choose 2 : ℝ) * w.lowerBound) : ℝ) : ℂ) •
        (LinearMap.id : L2AsTorus m q →ₗ[ℂ] L2AsTorus m q) +ᵥ
          periodicHamiltonian m q hp2 hp3 v w lam hlam := by
  let c : ℂ := (-(lam * (m.choose 2 : ℝ) * w.lowerBound) : ℝ)
  let V (X : Torus3N m) : ℂ := configurationPotential v.val w.pot lam X
  have he (X : Torus3N m) : (configurationPotential v.val w.shifted lam X : ℂ) = V X + c := by
    rw [configurationPotential_shifted]
    simp [V, c, sub_eq_add_neg]
  simp only [periodicHamiltonian, periodicHamiltonianWithPair, he, potentialMultiplication_add_const]
  rw [← operatorPart_scalar_shift]
  congr 1
  apply LinearPMap.ext
  · simp only [LinearPMap.add_domain, LinearPMap.vadd_domain]
    rfl
  · intro x hx hy
    rw [LinearPMap.add_apply, LinearPMap.vadd_apply, LinearPMap.vadd_apply, LinearPMap.add_apply]
    exact add_left_comm ..

theorem potentialMultiplication_zero {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (μ : Measure X) :
    potentialMultiplication (E := E) μ (fun _ => 0) = 0 := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨u,f⟩
  rw [potentialMultiplication_graph]
  change (∀ᵐ x ∂μ, f x = (0 : ℂ) • u x) ↔ _
  simp only [zero_smul]
  have he : (∀ᵐ x ∂μ, f x = 0) ↔ f = 0 := by
    constructor
    · intro h
      apply Lp.ext
      filter_upwards [h, Lp.coeFn_zero E 2 μ] with x hx h0
      exact hx.trans h0.symm
    · rintro rfl
      exact Lp.coeFn_zero E 2 μ
  rw [he, ← LinearPMap.image_iff (f := 0) (Submodule.mem_top : u ∈ (⊤ : Submodule ℂ _))]
  rfl

theorem operatorPart_zero {E : Type*} [AddCommGroup E] [Module ℂ E] (S : Submodule ℂ E) :
    operatorPart S 0 = 0 := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨x,y⟩
  rw [operatorPart_graph]
  change ((x : E),(y : E)) ∈ (0 : E →ₗ.[ℂ] E).graph ↔ (x,y) ∈ (0 : S →ₗ.[ℂ] S).graph
  rw [← LinearPMap.image_iff (f := 0) (Submodule.mem_top : (x : E) ∈ (⊤ : Submodule ℂ E)),
    ← LinearPMap.image_iff (f := 0) (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ S))]
  change (y : E) = 0 ↔ y = 0
  exact ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩

theorem spinKinetic_vacuum (q : ℕ) : spinKinetic 0 q = 0 := by
  let e := ((lebesgueToHaarL2Equiv 0 q).trans (parsevalEquivTorus3N 0 q)).trans
    (spinModeBasis 0 q).repr
  let w (k : TorusMode 0 × (Fin 0 → Fin q)) : ℝ := torusFreqSq k.1 / 2
  have hw (k) : w k = 0 := by simp [w, torusFreqSq]
  change LinearPMap.unitaryConj e.symm (Diagonal.diagOp w) = 0
  apply LinearPMap.ext
  · apply Submodule.eq_top_iff'.mpr
    intro x
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    change Memℓp (fun k => (w k : ℂ) * e x k) 2
    simp only [hw, Complex.ofReal_zero, zero_mul]
    exact zero_memℓp
  · intro x hx _
    rw [LinearPMap.unitaryConj_apply]
    apply e.injective
    rw [e.apply_symm_apply, LinearPMap.zero_apply, map_zero]
    ext k
    simp [Diagonal.diagOp_apply, hw]

theorem periodicHamiltonian_vacuum (q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    periodicHamiltonian 0 q hp2 hp3 v w lam hlam = 0 := by
  simp only [periodicHamiltonian, periodicHamiltonianWithPair, spinKinetic_vacuum,
    configurationPotential, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero,
    Complex.ofReal_zero, potentialMultiplication_zero, operatorPart_zero]

/-- The zero-particle Fourier space has one coefficient, independently of the spin count. -/
def vacuumHilbertBasis (q : ℕ) : HilbertBasis Unit ℂ (L2AsTorus 0 q) :=
  ⟨((vacuumL2AsEquiv q).trans (singletonPiL2 (ι := Unit) (E := ℂ)).symm).trans
    (lpPiLpₗᵢ (𝕜 := ℂ) (E := fun _ : Unit => ℂ) (p := 2)).symm⟩

theorem vacuumShift_nonneg (q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) (s : ℝ)
    (hs : ∀ x : (periodicHamiltonian 0 q hp2 hp3 v w lam hlam).domain,
      -s * ‖(x : L2AsTorus 0 q)‖^2 ≤
        (⟪(x : L2AsTorus 0 q), periodicHamiltonian 0 q hp2 hp3 v w lam hlam x⟫_ℂ).re) : 0 ≤ s := by
  rw [periodicHamiltonian_vacuum] at hs
  let b := vacuumHilbertBasis q
  have h := hs ⟨b (), Submodule.mem_top⟩
  change -s * ‖b ()‖^2 ≤ (⟪b (), (0 : L2AsTorus 0 q)⟫_ℂ).re at h
  simpa only [b.orthonormal.1 (), one_pow, mul_one, inner_zero_right, Complex.zero_re,
    neg_nonpos] using h

def periodicScalarTwoBodyHamiltonian {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (_hlam : 0 ≤ lam) :
    L2ScalarTorus2 →ₗ.[ℂ] L2ScalarTorus2 :=
  scalarTwoBodyKinetic + potentialMultiplication (lebesgueTorus3N 2)
    (fun X => (configurationPotential v.val w.pot lam X : ℂ))

structure PeriodicGroundStateEnsemble (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) where
  index : Type
  [countable : Countable index]
  weight : index → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  weight_tsum : ∑' a, weight a = 1
  stateH2 : index → H2AsTorus (n + 1) q
  orthonormal : Orthonormal ℂ (fun a => H2AsTorus.toL2As (N := n + 1) (q := q) (stateH2 a))
  is_ground_eigen : ∀ a, ∃ h : H2AsTorus.toL2As (N := n+1) (q := q) (stateH2 a) ∈
      (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam).domain,
    periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam ⟨_, h⟩ =
      (periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam : ℂ) •
        H2AsTorus.toL2As (N := n+1) (q := q) (stateH2 a)

def groundEnsembleDensity {n q : ℕ} {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) (x : Torus3) : ℝ :=
  ∑' a, Γ.weight a * periodicDensity (n := n) (q := q)
    (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.stateH2 a)) x

structure CanonicalGibbsState (n q : ℕ) (_hq : 0 < q) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    (lam : ℝ) (hlam : 0 ≤ lam) (β : ℝ) (_hβ : 0 < β)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) where
  spec : PeriodicSpectralDecomp (n+1) q (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam)
  partition : ℝ
  partition_pos : 0 < partition
  partition_eq : partition = ∑' a, Real.exp (-β * spec.eigval a)
  weight : spec.index → ℝ
  weight_eq : ∀ a, weight a = Real.exp (-β * spec.eigval a) / partition
  weight_tsum : ∑' a, weight a = 1

namespace PeriodicSpectralDecomp

variable {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q} (spec : PeriodicSpectralDecomp m q H)

def gibbsPartition (β : ℝ) : ℝ := ∑' a, Real.exp (-β * spec.eigval a)

theorem gibbsPartition_pos (β : ℝ) (hidx : Nonempty spec.index)
    (hZ : Summable (fun a => Real.exp (-β * spec.eigval a))) : 0 < spec.gibbsPartition β :=
  hZ.tsum_pos (fun _ => (Real.exp_pos _).le) hidx.some (Real.exp_pos _)

end PeriodicSpectralDecomp

namespace CanonicalGibbsState

variable {n q : ℕ} {hq : 0 < q} {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
  {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
  {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam} {β : ℝ} {hβ : 0 < β}

def ofDecomposition (spec : PeriodicSpectralDecomp (n+1) q (periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam))
    (hidx : Nonempty spec.index) (hZ : Summable (fun a => Real.exp (-β * spec.eigval a))) :
    CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v where
  spec := spec
  partition := spec.gibbsPartition β
  partition_pos := spec.gibbsPartition_pos β hidx hZ
  partition_eq := rfl
  weight := fun a => Real.exp (-β * spec.eigval a) / spec.gibbsPartition β
  weight_eq := fun _ => rfl
  weight_tsum := by
    rw [tsum_div_const]
    exact div_self (spec.gibbsPartition_pos β hidx hZ).ne'

def density (Γ : CanonicalGibbsState n q hq hp2 hp3 w lam hlam β hβ v) (x : Torus3) : ℝ :=
  ∑' a, Γ.weight a * periodicDensity (n := n) (q := q)
    (H2AsTorus.toL2As (N := n+1) (q := q) (Γ.spec.eigvec a)) x

end CanonicalGibbsState

set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 450000

theorem transportedDiagonal_mem {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (μ : J → ℝ) (x : H) :
    x ∈ (transportedDiagonal b μ).domain ↔
      Summable (fun j => ‖(μ j : ℂ) * b.repr x j‖ ^ 2) := by
  rw [transportedDiagonal, LinearPMap.mem_unitaryConj_domain_iff]
  exact mem_l2_iff_sq _

theorem transportedDiagonal_repr {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (μ : J → ℝ) (x : (transportedDiagonal b μ).domain) (j : J) :
    b.repr (transportedDiagonal b μ x) j = (μ j : ℂ) * b.repr (x : H) j := by
  have h := LinearPMap.unitaryConj_apply b.repr.symm (Diagonal.diagOp μ) x
  change b.repr (LinearPMap.unitaryConj b.repr.symm (Diagonal.diagOp μ) x) j = _
  rw [h, b.repr.apply_symm_apply]
  rfl

theorem transportedDiagonal_norm_sq {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (μ : J → ℝ) (x : (transportedDiagonal b μ).domain) :
    (∑' j, ‖(μ j : ℂ) * b.repr (x : H) j‖ ^ 2) = ‖transportedDiagonal b μ x‖ ^ 2 := by
  simp only [← transportedDiagonal_repr b μ x, sum_sq_l2, LinearIsometryEquiv.norm_map]

theorem transportedDiagonal_add_const {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (μ : J → ℝ) (s : ℝ) :
    transportedDiagonal b (fun j => μ j + s) =
      ((s : ℂ) • (LinearMap.id : H →ₗ[ℂ] H)) +ᵥ transportedDiagonal b μ := by
  apply LinearPMap.ext
  · ext x
    let f (j : J) := (μ j : ℂ) * b.repr x j
    let g (j : J) := (s : ℂ) * b.repr x j
    have hg : Memℓp g 2 := (b.repr x).property.const_smul (s : ℂ)
    have he (j) : ((μ j + s : ℝ) : ℂ) * b.repr x j = f j + g j := by
      simp [f, g, add_mul]
    rw [LinearPMap.vadd_domain, transportedDiagonal_mem, transportedDiagonal_mem,
      ← mem_l2_iff_sq, ← mem_l2_iff_sq]
    simp only [he]
    change Memℓp (f + g) 2 ↔ Memℓp f 2
    exact ⟨fun h => (add_sub_cancel_right f g) ▸ h.sub hg, fun h => h.add hg⟩
  · intro x hx hy
    apply b.repr.injective
    apply Subtype.ext
    funext j
    rw [transportedDiagonal_repr, LinearPMap.vadd_apply]
    change _ = b.repr ((s : ℂ) • x + transportedDiagonal b μ ⟨x, hy⟩) j
    rw [map_add, map_smul]
    change _ = (s : ℂ) * b.repr x j + b.repr (transportedDiagonal b μ ⟨x, hy⟩) j
    rw [transportedDiagonal_repr, Complex.ofReal_add, add_mul, add_comm]

def ActsComponentwiseAt {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →ₗ.[ℂ] E) (T : lp (fun _ : I => E) 2 →ₗ.[ℂ] lp (fun _ : I => E) 2)
    (x : lp (fun _ : I => E) 2) : Prop :=
  (x ∈ T.domain ↔ ∃ h : ∀ i, x i ∈ A.domain, Summable (fun i => ‖A ⟨x i,h i⟩‖^2)) ∧
  (∀ (hx : x ∈ T.domain) (i : I), ∃ hi : x i ∈ A.domain, (T ⟨x,hx⟩) i = A ⟨x i,hi⟩)

/-- Domain and componentwise action for a diagonal operator replicated across arbitrary fibers. -/
theorem fiberDiagonal_domain_action {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis J ℂ H) (μ : J → ℝ) (x : lp (fun _ : I => H) 2) :
    let e := fiberDiagonalEquiv I b
    let T := LinearPMap.unitaryConj e.symm (Diagonal.diagOp (fun k : I × J => μ k.2))
    let A := transportedDiagonal b μ
    ActsComponentwiseAt A T x := by
  dsimp only [ActsComponentwiseAt]
  let e := fiberDiagonalEquiv I b
  let T := LinearPMap.unitaryConj e.symm (Diagonal.diagOp (fun k : I × J => μ k.2))
  let A := transportedDiagonal b μ
  let F (k : I × J) := ‖(μ k.2 : ℂ) * b.repr (x k.1) k.2‖^2
  have hxF : x ∈ T.domain ↔ Summable F := by
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    exact mem_l2_iff_sq _
  have row (i : I) : x i ∈ A.domain ↔ Summable (fun j => F (i,j)) :=
    transportedDiagonal_mem b μ _
  have rowNorm (i : I) (h : x i ∈ A.domain) : (∑' j, F (i,j)) = ‖A ⟨x i,h⟩‖^2 :=
    transportedDiagonal_norm_sq b μ ⟨x i,h⟩
  have split := summable_prod_of_nonneg (f := F) (fun _ => sq_nonneg _)
  constructor
  · constructor
    · intro hx
      obtain ⟨hr,hs⟩ := split.mp (hxF.mp hx)
      exact ⟨fun i => (row i).mpr (hr i), hs.congr fun i => rowNorm i _⟩
    · rintro ⟨h,hs⟩
      exact hxF.mpr (split.mpr ⟨fun i => (row i).mp (h i), hs.congr fun i => (rowNorm i _).symm⟩)
  · intro hx i
    have hi := (row i).mpr ((split.mp (hxF.mp hx)).1 i)
    refine ⟨hi, b.repr.injective (Subtype.ext (funext fun j => ?_))⟩
    change b.repr ((T ⟨x,hx⟩) i) j = b.repr (A ⟨x i,hi⟩) j
    rw [← fiberDiagonalEquiv_apply, transportedDiagonal_repr]
    change e (LinearPMap.unitaryConj e.symm _ ⟨x,hx⟩) (i,j) = _
    rw [LinearPMap.unitaryConj_apply, e.apply_symm_apply]
    rfl

section ShiftedFiber

variable {m q : ℕ} {H : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q} (spec : PeriodicSpectralDecomp m q H)
  (s : ℝ) (hs : ∀ x : H.domain, -s * ‖(x : L2AsTorus m q)‖^2 ≤ (⟪(x : L2AsTorus m q), H x⟫_ℂ).re)

include hs in
theorem PeriodicSpectralDecomp.shiftedEigval_nonneg (j : spec.index) : 0 ≤ spec.eigval j + s := by
  obtain ⟨h,he⟩ := spec.hasEigenvector j
  have hl := hs ⟨spec.basis j,h⟩
  change -s * ‖spec.basis j‖^2 ≤ (⟪spec.basis j,H ⟨_,h⟩⟫_ℂ).re at hl
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, spec.basis.orthonormal.1 j] at hl
  simp at hl
  linarith

theorem PeriodicSpectralDecomp.shiftedDiagonal_eq (hH : IsSelfAdjoint H) :
    transportedDiagonal spec.basis (fun j => spec.eigval j + s) =
      (s : ℂ) • (LinearMap.id : L2AsTorus m q →ₗ[ℂ] L2AsTorus m q) +ᵥ H := by
  rw [transportedDiagonal_add_const, transportedDiagonal_eq_of_eigenbasis spec.basis spec.eigval H hH spec.hasEigenvector]

variable (I : Type*) [DecidableEq I]

def fiberOp_of_nonneg : NonnegSelfAdjointWithSqrt (lp (fun _ : I => L2AsTorus m q) 2) :=
  NonnegSelfAdjointWithSqrt.conjEquiv (fiberDiagonalEquiv I spec.basis).symm
    (NonnegSelfAdjointWithSqrt.ofDiagonal (fun k : I × spec.index => spec.eigval k.2 + s)
      (fun k => spec.shiftedEigval_nonneg s hs k.2))

theorem fiberOp_of_nonneg_mem_domain_iff (x : lp (fun _ : I => L2AsTorus m q) 2) :
    let A := transportedDiagonal spec.basis (fun j => spec.eigval j + s)
    let T := (fiberOp_of_nonneg spec s hs I).op
    ActsComponentwiseAt A T x :=
  fiberDiagonal_domain_action spec.basis (fun j => spec.eigval j + s) x

theorem fiberOp_of_nonneg_sqrt_mem_domain_iff (x : lp (fun _ : I => L2AsTorus m q) 2) :
    let A := transportedDiagonal spec.basis (fun j => Real.sqrt (spec.eigval j + s))
    let T := (fiberOp_of_nonneg spec s hs I).sqrtOp
    ActsComponentwiseAt A T x :=
  fiberDiagonal_domain_action spec.basis (fun j => Real.sqrt (spec.eigval j + s)) x

theorem fiberOp_of_nonneg_shiftedHamiltonian (hH : IsSelfAdjoint H)
    (x : lp (fun _ : I => L2AsTorus m q) 2) :
    ActsComponentwiseAt ((s : ℂ) • (LinearMap.id : L2AsTorus m q →ₗ[ℂ] L2AsTorus m q) +ᵥ H)
      (fiberOp_of_nonneg spec s hs I).op x := by
  rw [← spec.shiftedDiagonal_eq s hH]
  exact fiberOp_of_nonneg_mem_domain_iff spec s hs I x

end ShiftedFiber

/-- For the vacuum use the singleton physical basis before replicating the shift. -/
def vacuumFiberOp (I : Type*) [DecidableEq I] (q : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    NonnegSelfAdjointWithSqrt (lp (fun _ : I => L2AsTorus 0 q) 2) :=
  NonnegSelfAdjointWithSqrt.conjEquiv (fiberDiagonalEquiv I (vacuumHilbertBasis q)).symm
    (NonnegSelfAdjointWithSqrt.ofDiagonal (fun _ : I × Unit => s) (fun _ => hs))

theorem vacuumFiberOp_mem_domain_iff {I : Type*} [DecidableEq I] (q : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (x : lp (fun _ : I => L2AsTorus 0 q) 2) :
    ActsComponentwiseAt (transportedDiagonal (vacuumHilbertBasis q) (fun _ => s))
      (vacuumFiberOp I q s hs).op x :=
  fiberDiagonal_domain_action (vacuumHilbertBasis q) (fun _ => s) x

theorem measurePreserving_torusPairShear {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    MeasurePreserving (fun X : Torus3N m => Function.update X i (X i - X j))
      (lebesgueTorus3N m) (lebesgueTorus3N m) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let e := (torusSplit i).trans MeasurableEquiv.prodComm
    have he : MeasurePreserving e (lebesgueTorus3N (n+1))
        ((lebesgueTorus3N n).prod lebesgueTorus3) :=
      Measure.measurePreserving_swap.comp (measurePreserving_torusSplit i)
    let : lebesgueTorus3.IsAddRightInvariant := by
      change lebesgueTorus3CZ.IsAddRightInvariant
      rw [← volume_eq_lebesgueTorus3CZ]
      infer_instance
    have hs := (MeasurePreserving.id (lebesgueTorus3N n)).skew_product
      (g := fun (Y : Torus3N n) (x : Torus3) => x - Y k)
      (show Measurable (fun p : Torus3N n × Torus3 => p.2 - p.1 k) by fun_prop)
      (Filter.Eventually.of_forall fun Y => by
        simpa only [sub_eq_add_neg] using (map_add_right_eq_self lebesgueTorus3 (-(Y k))))
    convert he.symm.comp (hs.comp he) using 1
    funext X
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply]
    apply Prod.ext
    · funext l
      exact Function.update_of_ne (i.succAbove_ne l) _ _
    · exact Function.update_self ..

theorem freqSq_sub_le (a b : Fin 3 → ℤ) :
    freqSq (a - b) ≤ 2 * (freqSq a + freqSq b) := by
  unfold freqSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  simp only [Pi.sub_apply, Int.cast_sub]
  nlinarith [sq_nonneg ((a l : ℝ) + b l)]

/-- Action of a maximal multiplication operator on its domain. -/
theorem potentialMultiplication_apply_ae {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (μ : Measure X) (V : X → ℂ)
    (u : (potentialMultiplication (E := E) μ V).domain) :
    ∀ᵐ x ∂μ, potentialMultiplication μ V u x = V x • (u : Lp E 2 μ) x := by
  have h := (potentialMultiplication μ V).mem_graph u
  rwa [potentialMultiplication_graph] at h

theorem potentialMultiplication_isFormalAdjoint {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (μ : Measure X) (V : X → ℝ) :
    let A := potentialMultiplication (E := E) μ (fun x => (V x : ℂ))
    A.IsFormalAdjoint A := by
  dsimp only
  intro u v
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialMultiplication_apply_ae μ _ u,
    potentialMultiplication_apply_ae μ _ v] with x hu hv
  rw [hu, hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem operatorPart_isFormalAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) {A : E →ₗ.[ℂ] E} (hA : A.IsFormalAdjoint A) :
    (operatorPart S A).IsFormalAdjoint (operatorPart S A) := by
  intro u v
  have hg (x : (operatorPart S A).domain) := (operatorPart S A).mem_graph x
  simp only [operatorPart_graph, Submodule.mem_comap] at hg
  obtain ⟨a, ha, ha'⟩ := (LinearPMap.mem_graph_iff A).mp (hg u)
  obtain ⟨b, hb, hb'⟩ := (LinearPMap.mem_graph_iff A).mp (hg v)
  change (a : E) = ((u : S) : E) at ha
  change (b : E) = ((v : S) : E) at hb
  change A a = ((operatorPart S A u : S) : E) at ha'
  change A b = ((operatorPart S A v : S) : E) at hb'
  change ⟪((operatorPart S A u : S) : E), ((v : S) : E)⟫_ℂ =
    ⟪((u : S) : E), ((operatorPart S A v : S) : E)⟫_ℂ
  rw [← ha', ← hb', ← ha, ← hb]
  exact hA a b

section KineticFourier

set_option maxHeartbeats 1800000

variable {m q : ℕ}

abbrev physicalFourierEquiv (m q : ℕ) : L2Torus3N m q ≃ₗᵢ[ℂ] SpinModes m q :=
  (lebesgueToHaarL2Equiv m q).trans (parsevalEquivTorus3N m q)

private def spinFourierMode (k : TorusMode m) (v : SpinSpace m q) : L2Torus3N m q :=
  (physicalFourierEquiv m q).symm (lp.single 2 k v)

private theorem coeff_spinFourierMode (l k : TorusMode m) (v : SpinSpace m q) :
    physicalFourierCoeff l (spinFourierMode k v) = if l = k then v else 0 := by
  change (physicalFourierEquiv m q ((physicalFourierEquiv m q).symm _)) l = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  by_cases h : l = k
  · subst l
    simp
  · simp [h]

private def spinFourierModeH1 (k : TorusMode m) (v : SpinSpace m q) : H1Torus3N m q := by
  let f := spinFourierMode k v
  let d (a : Fin m × Fin 3) := Complex.I * (k a.1 a.2 : ℂ)
  refine ⟨WithLp.toLp 2 (f, WithLp.toLp 2 fun a => d a • f), ?_⟩
  simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf]
  intro l a
  change physicalFourierCoeff l (d a • f) -
    (Complex.I * (l a.1 a.2 : ℂ)) • physicalFourierCoeff l f = 0
  rw [map_smul, show physicalFourierCoeff l f = _ from coeff_spinFourierMode l k v]
  split_ifs with h
  · subst l
    exact sub_self _
  · simp

private def spinFourierModeH2 (k : TorusMode m) (v : SpinSpace m q) : H2Torus3N m q := by
  let g := spinFourierModeH1 k v
  refine ⟨WithLp.toLp 2 (g, WithLp.toLp 2 fun a : Fin m × Fin 3 =>
    (Complex.I * (k a.1 a.2 : ℂ)) • g), ?_⟩
  simp only [secondDerivativeGraph, ClosedSubmodule.mem_iInf]
  intro a
  change H1Torus3N.toL2 ((Complex.I * (k a.1 a.2 : ℂ)) • g) -
    H1Torus3N.d1 a.1 a.2 g = 0
  rw [map_smul]
  exact sub_self _

theorem H2Torus3N.weightedCoeffs_surjective (m q : ℕ) :
    Function.Surjective (H2Torus3N.weightedCoeffs (N := m) (q := q)) := by
  let A := H2Torus3N.weightedCoeffs (N := m) (q := q)
  have hsingle (k : TorusMode m) (v : SpinSpace m q) : lp.single 2 k v ∈ A.toLinearMap.range := by
    let c := ((1 + torusFreqSq k : ℝ) : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [torusFreqSq_nonneg k])
    refine ⟨spinFourierModeH2 k (c⁻¹ • v), Subtype.ext (funext fun l => ?_)⟩
    change ((1 + torusFreqSq l : ℝ) : ℂ) • physicalFourierCoeff l
      (spinFourierMode k (c⁻¹ • v)) = (lp.single 2 k v : SpinModes m q) l
    rw [coeff_spinFourierMode, lp.single_apply]
    by_cases h : l = k
    · subst l
      simpa [c] using smul_inv_smul₀ hc v
    · simp [h]
  intro x
  apply A.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  exact .of_forall fun s => A.toLinearMap.range.sum_mem fun k _ => hsingle k (x k)

private theorem spinModeBasis_repr_apply (v : SpinModes m q) (k : TorusMode m)
    (σ : Fin m → Fin q) : (spinModeBasis m q).repr v (k, σ) = v k σ := by
  rw [HilbertBasis.repr_apply_apply, spinModeBasis_apply, inner_spinModeVector]

theorem spinKinetic_fourierCoeff (u : (spinKinetic m q).domain) (k : TorusMode m) :
    physicalFourierCoeff k (spinKinetic m q u) =
      ((torusFreqSq k / 2 : ℝ) : ℂ) • physicalFourierCoeff k (u : L2Torus3N m q) := by
  let e := (physicalFourierEquiv m q).trans (spinModeBasis m q).repr
  ext σ
  change (physicalFourierEquiv m q (spinKinetic m q u) k) σ =
    ((torusFreqSq k / 2 : ℝ) : ℂ) * (physicalFourierEquiv m q u k) σ
  simp only [← spinModeBasis_repr_apply]
  let A := Diagonal.diagOp (fun j : TorusMode m × (Fin m → Fin q) => torusFreqSq j.1 / 2)
  have hu := LinearPMap.unitaryConj_apply e.symm A u
  have h := congrArg (fun z : L2Torus3N m q => e z (k, σ)) hu
  simp only [e.apply_symm_apply] at h
  exact h

/-- A physical wave is in the kinetic domain exactly when its Fourier Laplacian is in L². -/
theorem spinKinetic_mem_iff_fourier (x : L2Torus3N m q) :
    x ∈ (spinKinetic m q).domain ↔ ∃ y : L2Torus3N m q, ∀ k,
      physicalFourierCoeff k y =
        ((torusFreqSq k / 2 : ℝ) : ℂ) • physicalFourierCoeff k x := by
  refine ⟨fun hx => ⟨_, spinKinetic_fourierCoeff ⟨x, hx⟩⟩, ?_⟩
  rintro ⟨y, hy⟩
  let e := (physicalFourierEquiv m q).trans (spinModeBasis m q).repr
  have he (z : L2Torus3N m q) (j : TorusMode m × (Fin m → Fin q)) :
      e z j = physicalFourierCoeff j.1 z j.2 := spinModeBasis_repr_apply _ _ _
  rw [spinKinetic, LinearPMap.mem_unitaryConj_domain_iff]
  change Memℓp (fun j => ((torusFreqSq j.1 / 2 : ℝ) : ℂ) * e x j) 2
  have hf : (fun j : TorusMode m × (Fin m → Fin q) => ((torusFreqSq j.1 / 2 : ℝ) : ℂ) * e x j) = ⇑(e y) := by
    funext j
    rw [he, he, hy]
    rfl
  rw [hf]
  exact (e y).property

theorem spinKinetic_mem_iff_H2 (x : L2Torus3N m q) :
    x ∈ (spinKinetic m q).domain ↔
      ∃ u : H2Torus3N m q, H2Torus3N.toL2 (N := m) (q := q) u = x := by
  rw [spinKinetic_mem_iff_fourier]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨u, hu⟩ := H2Torus3N.weightedCoeffs_surjective m q
      (physicalFourierEquiv m q (x + (2 : ℂ) • y))
    refine ⟨u, (physicalFourierEquiv m q).injective (Subtype.ext (funext fun k => ?_))⟩
    let t := torusFreqSq k
    let c := ((1 + t : ℝ) : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [t]; linarith [torusFreqSq_nonneg k])
    have h := congrArg (fun f : SpinModes m q => f k) hu
    change c • physicalFourierCoeff k (H2Torus3N.toL2 (N := m) (q := q) u) =
      physicalFourierCoeff k (x + (2 : ℂ) • y) at h
    rw [map_add, map_smul, hy, smul_smul] at h
    have hs : (2 : ℂ) * ((t / 2 : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
    rw [show torusFreqSq k = t from rfl, hs, ← one_smul ℂ (physicalFourierCoeff k x),
      smul_smul, mul_one, ← add_smul] at h
    have hc' : (1 : ℂ) + t = c := by simp [c]
    rw [hc'] at h
    exact (smul_right_injective _ hc) h
  · rintro ⟨u, rfl⟩
    let x := H2Torus3N.toL2 (N := m) (q := q) u
    let e := physicalFourierEquiv m q
    let z := H2Torus3N.weightedCoeffs (N := m) (q := q) u
    refine ⟨(2 : ℂ)⁻¹ • (e.symm z - x), fun k => ?_⟩
    have hz : physicalFourierCoeff k (e.symm z) =
        ((1 + torusFreqSq k : ℝ) : ℂ) • physicalFourierCoeff k x := by
      change e (e.symm z) k = _
      rw [e.apply_symm_apply]
      rfl
    change physicalFourierCoeff k ((2 : ℂ)⁻¹ • (e.symm z - x)) =
      ((torusFreqSq k / 2 : ℝ) : ℂ) • physicalFourierCoeff k x
    simp only [map_smul, map_sub, hz, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul,
      add_sub_cancel_left, smul_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [div_eq_inv_mul]

/-- The H² jet norm is the Fourier graph norm of the physical Laplacian. -/
theorem spinKinetic_H2_norm (u : H2Torus3N m q) :
    let x := H2Torus3N.toL2 (N := m) (q := q) u
    let hx := (spinKinetic_mem_iff_H2 x).mpr ⟨u, rfl⟩
    ‖u‖ = ‖x + (2 : ℂ) • spinKinetic m q ⟨x, hx⟩‖ := by
  intro x hx
  let e := physicalFourierEquiv m q
  have he : e (x + (2 : ℂ) • spinKinetic m q ⟨x, hx⟩) = H2Torus3N.weightedCoeffs (N := m) (q := q) u := by
    apply Subtype.ext
    funext k
    change physicalFourierCoeff k (x + _) = ((1 + torusFreqSq k : ℝ) : ℂ) • physicalFourierCoeff k x
    rw [map_add, map_smul, spinKinetic_fourierCoeff, smul_smul,
      Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    congr 2
    push_cast
    ring
  rw [← e.norm_map, he, LinearIsometry.norm_map]

private theorem spinFourierMode_ae (k : TorusMode m) (v : SpinSpace m q) :
    ⇑(spinFourierMode k v) =ᵐ[lebesgueTorus3N m]
      fun X => (Real.sqrt (torusVol ^ m))⁻¹ • (characterN k X • v) := by
  let x := spinFourierMode k v
  have h := lebesgueToHaarL2Equiv_ae x
  have he : lebesgueToHaarL2Equiv m q x = (parsevalEquivTorus3N m q).symm (lp.single 2 k v) := by
    exact (lebesgueToHaarL2Equiv m q).apply_symm_apply _
  rw [he] at h
  apply (show lebesgueTorus3N m ≪ haarTorus3N m by
    rw [lebesgueTorus3N_eq_smul_haarTorus3N]
    exact Measure.smul_absolutelyContinuous).ae_le
  filter_upwards [h, parsevalN_single_ae k v] with X hx hv
  change x X = _
  rw [← hv, hx, inv_smul_smul₀ (Real.sqrt_pos.mpr (pow_pos torusVol_pos _)).ne']

private theorem fourierCoeff_of_map_modes
    (A : L2Torus3N m q →L[ℂ] L2Torus3N m q) (ρ : TorusMode m ≃ TorusMode m)
    (S : SpinSpace m q →L[ℂ] SpinSpace m q)
    (hA : ∀ k v, A (spinFourierMode k v) = spinFourierMode (ρ k) (S v))
    (x : L2Torus3N m q) (k : TorusMode m) :
    physicalFourierCoeff (ρ k) (A x) = S (physicalFourierCoeff k x) := by
  let U := physicalFourierEquiv m q
  have h := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (U x))
  change HasSum (fun l => spinFourierMode l (physicalFourierCoeff l x)) (U.symm (U x)) at h
  rw [U.symm_apply_apply] at h
  apply (((physicalFourierCoeff (ρ k)).comp A).hasSum h).unique
  apply (hasSum_ite_eq k (S (physicalFourierCoeff k x))).congr_fun
  intro l
  simp only [ContinuousLinearMap.comp_apply, hA, coeff_spinFourierMode, ρ.injective.eq_iff]
  by_cases hl : l = k
  · subst l
    simp
  · simp [hl, Ne.symm hl]

private def spinPerm (π : Equiv.Perm (Fin m)) :
    SpinSpace m q ≃ₗᵢ[ℂ] SpinSpace m q :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (π.arrowCongr (Equiv.refl (Fin q)))

private def modePerm (π : Equiv.Perm (Fin m)) : TorusMode m ≃ TorusMode m :=
  π.arrowCongr (Equiv.refl (Fin 3 → ℤ))

private theorem torusPerm_mode (π : Equiv.Perm (Fin m)) (k : TorusMode m) (v : SpinSpace m q) :
    torusPermL2 ℂ π (spinFourierMode k v) = spinFourierMode (modePerm π k) (spinPerm π v) := by
  let f := spinFourierMode k v
  let S := spinPerm (q := q) π
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Torus3) π.symm
  have hp := measurePreserving_piCongrLeft (fun _ : Fin m => lebesgueTorus3) π.symm
  have hchar (X : Torus3N m) : characterN k (e X) = characterN (modePerm π k) X := by
    refine Eq.trans ?_ (Equiv.prod_comp π (fun l => char3 (k (π.symm l)) (X l)))
    apply Finset.prod_congr rfl
    intro l _
    have hl : e X l = X (π l) := by
      simpa only [e, π.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Torus3) π.symm X (π l)
    simp [hl]
  apply Lp.ext
  refine (S.toContinuousLinearMap.coeFn_compLp' (Lp.compMeasurePreserving _ hp f)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f hp,
    hp.quasiMeasurePreserving.ae (spinFourierMode_ae k v),
    spinFourierMode_ae (modePerm π k) (S v)] with X h1 h2 h3
  change S ((Lp.compMeasurePreserving _ hp f) X) = _
  change (Lp.compMeasurePreserving _ hp f) X = f (e X) at h1
  change f (e X) = (Real.sqrt (torusVol ^ m))⁻¹ • (characterN k (e X) • v) at h2
  rw [h1, h2, h3, ← Complex.coe_smul, map_smul, map_smul, hchar, Complex.coe_smul]

private theorem spinKinetic_perm_graph (π : Equiv.Perm (Fin m)) (x : (spinKinetic m q).domain) :
    ((torusPermL2 ℂ π (x : L2Torus3N m q)), torusPermL2 ℂ π (spinKinetic m q x)) ∈
      (spinKinetic m q).graph := by
  let P := torusPermL2 ℂ (q := q) π
  let ρ := modePerm π
  have hc (y : L2Torus3N m q) (k : TorusMode m) :
      physicalFourierCoeff (ρ k) (P y) = spinPerm π (physicalFourierCoeff k y) :=
    fourierCoeff_of_map_modes P ρ (spinPerm π).toContinuousLinearMap (torusPerm_mode π) y k
  have h (l : TorusMode m) : physicalFourierCoeff l (P (spinKinetic m q x)) =
      ((torusFreqSq l / 2 : ℝ) : ℂ) • physicalFourierCoeff l (P (x : L2Torus3N m q)) := by
    obtain ⟨k, rfl⟩ := ρ.surjective l
    have hw : torusFreqSq (ρ k) = torusFreqSq k := Equiv.sum_comp π.symm (fun i => freqSq (k i))
    rw [hc, hc, spinKinetic_fourierCoeff, map_smul, hw]
  have hx := (spinKinetic_mem_iff_fourier (P (x : L2Torus3N m q))).mpr ⟨_, h⟩
  apply (LinearPMap.image_iff (f := spinKinetic m q) hx).mp
  apply (physicalFourierEquiv m q).injective
  refine Subtype.ext (funext fun l => ?_)
  exact (h l).trans (spinKinetic_fourierCoeff ⟨_, hx⟩ l).symm

end KineticFourier

def freeKineticOp (m q : ℕ) : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q :=
  operatorPart (antisymmetricL2TorusSubspace ℂ m q).toSubmodule (spinKinetic m q)

private theorem mem_antisymmetric_iff {m q : ℕ} (x : L2Torus3N m q) :
    x ∈ antisymmetricL2TorusSubspace ℂ m q ↔
      ∀ π : Equiv.Perm (Fin m), torusPermL2 ℂ π x = (((Equiv.Perm.sign π : ℤ) : ℂ)) • x := by
  simp only [antisymmetricL2TorusSubspace, ClosedSubmodule.mem_iInf]
  apply forall_congr'
  intro π
  exact sub_eq_zero

private theorem spinKinetic_antisymmetric {m q : ℕ} (x : (spinKinetic m q).domain)
    (hx : (x : L2Torus3N m q) ∈ antisymmetricL2TorusSubspace ℂ m q) :
    spinKinetic m q x ∈ antisymmetricL2TorusSubspace ℂ m q := by
  apply (mem_antisymmetric_iff _).mpr
  intro π
  let c : ℂ := (Equiv.Perm.sign π : ℤ)
  have hg := spinKinetic_perm_graph π x
  have h := (spinKinetic m q).graph.smul_mem c ((spinKinetic m q).mem_graph x)
  rw [(mem_antisymmetric_iff _).mp hx π] at hg
  exact (spinKinetic m q).mem_graph_snd_inj hg h rfl

theorem freeKineticOp_domain_eq_H2As (m q : ℕ) :
    (freeKineticOp m q).domain = (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range := by
  let S := (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
  let T := spinKinetic m q
  ext x
  constructor
  · intro hx
    have hg := (freeKineticOp m q).mem_graph ⟨x, hx⟩
    change (x, (freeKineticOp m q) ⟨x, hx⟩) ∈ (operatorPart S T).graph at hg
    rw [operatorPart_graph] at hg
    have h := LinearPMap.mem_domain_of_mem_graph (f := T) (Submodule.mem_comap.mp hg)
    obtain ⟨u, hu⟩ := (spinKinetic_mem_iff_H2 (x : L2Torus3N m q)).mp h
    have huS : H2Torus3N.toL2 (N := m) (q := q) u ∈ S := hu.symm ▸ x.property
    exact ⟨⟨u, huS⟩, Subtype.ext hu⟩
  · rintro ⟨u, rfl⟩
    let y := H2AsTorus.toL2As (N := m) (q := q) u
    have h := (spinKinetic_mem_iff_H2 (y : L2Torus3N m q)).mpr ⟨u.val, rfl⟩
    let z : S := ⟨T ⟨y, h⟩, spinKinetic_antisymmetric ⟨_, h⟩ y.property⟩
    apply LinearPMap.mem_domain_of_mem_graph (y := z)
    change (y, z) ∈ (operatorPart S T).graph
    rw [operatorPart_graph]
    exact T.mem_graph ⟨_, h⟩

theorem periodicHamiltonianWithPair_isFormalAdjoint (m q : ℕ) (v w : Torus3 → ℝ) (lam : ℝ) :
    (periodicHamiltonianWithPair m q v w lam).IsFormalAdjoint
      (periodicHamiltonianWithPair m q v w lam) :=
  operatorPart_isFormalAdjoint _ <| (spinKinetic_isSelfAdjoint m q).isFormalAdjoint.add
    (potentialMultiplication_isFormalAdjoint _ (configurationPotential v w lam))

theorem periodicScalarTwoBodyHamiltonian_isFormalAdjoint {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).IsFormalAdjoint
      (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam) :=
  scalarTwoBodyKinetic_isSelfAdjoint.isFormalAdjoint.add
    (potentialMultiplication_isFormalAdjoint _ (configurationPotential v.val w.pot lam))

def pairShearMode {m : ℕ} (i j : Fin m) (hij : i ≠ j) : TorusMode m ≃ TorusMode m where
  toFun k := Function.update k j (k j - k i)
  invFun k := Function.update k j (k j + k i)
  left_inv k := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [hij]
    · simp [hl]
  right_inv k := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [hij]
    · simp [hl]

theorem pairShearMode_freqSq_le {m : ℕ} (i j : Fin m) (hij : i ≠ j) (k : TorusMode m) :
    torusFreqSq (pairShearMode i j hij k) ≤ 3 * torusFreqSq k := by
  let s := Finset.univ.erase j
  have hrest : (∑ l ∈ s, freqSq ((pairShearMode i j hij k) l)) = ∑ l ∈ s, freqSq (k l) := by
    apply Finset.sum_congr rfl
    intro l hl
    simp [pairShearMode, (Finset.mem_erase.mp hl).1]
  have hi : freqSq (k i) ≤ ∑ l ∈ s, freqSq (k l) :=
    Finset.single_le_sum (fun l _ => freqSq_nonneg (k l)) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  have h₁ := Finset.sum_erase_add Finset.univ (fun l => freqSq (k l)) (Finset.mem_univ j)
  have h₂ := Finset.sum_erase_add Finset.univ (fun l => freqSq ((pairShearMode i j hij k) l)) (Finset.mem_univ j)
  change _ + _ = torusFreqSq k at h₁
  change (∑ l ∈ s, _) + _ = torusFreqSq (pairShearMode i j hij k) at h₂
  rw [hrest] at h₂
  change (∑ l ∈ s, freqSq (k l)) + freqSq (Function.update k j (k j - k i) j) =
    torusFreqSq (pairShearMode i j hij k) at h₂
  rw [Function.update_self] at h₂
  change (∑ l ∈ s, freqSq (k l)) + freqSq (k j) = _ at h₁
  linarith [freqSq_sub_le (k j) (k i), freqSq_nonneg (k j)]

theorem freeKineticOp_isSelfAdjoint (m q : ℕ) : IsSelfAdjoint (freeKineticOp m q) := by
  let T := spinKinetic m q
  let S := (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
  let B := freeKineticOp m q
  have hT : IsSelfAdjoint T := spinKinetic_isSelfAdjoint m q
  have hB : B.IsFormalAdjoint B := operatorPart_isFormalAdjoint S hT.isFormalAdjoint
  apply hB.isSelfAdjoint_of_surjective_pairShift (one_ne_zero : (1 : ℝ) ≠ 0)
  rintro ⟨u, v⟩
  obtain ⟨⟨a,b⟩, he⟩ := hT.surjective_pairShift (one_ne_zero : (1 : ℝ) ≠ 0)
    ((u : L2Torus3N m q), (v : L2Torus3N m q))
  have h₁ : (a : L2Torus3N m q) - T b = u := by
    simpa only [LinearPMap.pairShift_apply, RCLike.ofReal_one, one_smul] using congrArg Prod.fst he
  have h₂ : T a + (b : L2Torus3N m q) = v := by
    simpa only [LinearPMap.pairShift_apply, RCLike.ofReal_one, one_smul] using congrArg Prod.snd he
  have hab (π : Equiv.Perm (Fin m)) :
      let c : ℂ := (Equiv.Perm.sign π : ℤ)
      torusPermL2 ℂ π (a : L2Torus3N m q) = c • a.val ∧
        torusPermL2 ℂ π (b : L2Torus3N m q) = c • b.val := by
    let c : ℂ := (Equiv.Perm.sign π : ℤ)
    let D := torusPermL2 ℂ (q := q) π - c • ContinuousLinearMap.id ℂ _
    have hg (x : T.domain) : (D (x : L2Torus3N m q), D (T x)) ∈ T.graph :=
      T.graph.sub_mem (spinKinetic_perm_graph π x) (T.graph.smul_mem c (T.mem_graph x))
    let d (x : T.domain) : T.domain := ⟨D x, LinearPMap.mem_domain_of_mem_graph (hg x)⟩
    have hd (x : T.domain) : T (d x) = D (T x) :=
      T.mem_graph_snd_inj (T.mem_graph (d x)) (hg x) rfl
    have hu : D (u : L2Torus3N m q) = 0 :=
      sub_eq_zero.mpr ((mem_antisymmetric_iff _).mp u.property π)
    have hv : D (v : L2Torus3N m q) = 0 :=
      sub_eq_zero.mpr ((mem_antisymmetric_iff _).mp v.property π)
    have hz := hT.isFormalAdjoint.norm_smul_sub_sq_add_norm_add_smul_sq 1 (d a) (d b)
    simp only [RCLike.ofReal_one, one_smul, one_pow, one_mul, hd] at hz
    change ‖D (a : L2Torus3N m q) - D (T b)‖^2 + ‖D (T a) + D (b : L2Torus3N m q)‖^2 =
      _ at hz
    rw [← map_sub, ← map_add, h₁, h₂, hu, hv, norm_zero] at hz
    have hn : ‖D (a : L2Torus3N m q)‖^2 + ‖D (b : L2Torus3N m q)‖^2 = 0 := by
      change _ = (‖D (a : L2Torus3N m q)‖^2 + ‖D (b : L2Torus3N m q)‖^2) + _ at hz
      nlinarith [sq_nonneg ‖D (T a)‖, sq_nonneg ‖D (T b)‖, sq_nonneg ‖D (a : L2Torus3N m q)‖,
        sq_nonneg ‖D (b : L2Torus3N m q)‖]
    obtain ⟨ha,hb⟩ := sq_add_sq_eq_zero.mp hn
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp ha), sub_eq_zero.mp (norm_eq_zero.mp hb)⟩
  have ha := (mem_antisymmetric_iff _).mpr fun π => (hab π).1
  have hb := (mem_antisymmetric_iff _).mpr fun π => (hab π).2
  have liftGraph (x : T.domain) (h : x.val ∈ S) :
      ((⟨x, h⟩ : S), (⟨T x, spinKinetic_antisymmetric x h⟩ : S)) ∈ B.graph := by
    rw [show B = operatorPart S T from rfl, operatorPart_graph]
    exact T.mem_graph x
  let lift (x : T.domain) (h : x.val ∈ S) : B.domain :=
    ⟨⟨x, h⟩, LinearPMap.mem_domain_of_mem_graph (liftGraph x h)⟩
  have action (x : T.domain) (h : x.val ∈ S) : (B (lift x h) : L2Torus3N m q) = T x :=
    congrArg Subtype.val (B.mem_graph_snd_inj (B.mem_graph (lift x h)) (liftGraph x h) rfl)
  refine ⟨(lift a ha, lift b hb), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · simp only [LinearPMap.pairShift_apply, RCLike.ofReal_one, one_smul]
    change (a : L2Torus3N m q) - (B (lift b hb) : L2Torus3N m q) = _
    rw [action]
    exact h₁
  · simp only [LinearPMap.pairShift_apply, RCLike.ofReal_one, one_smul]
    change (B (lift a ha) : L2Torus3N m q) + (b : L2Torus3N m q) = _
    rw [action]
    exact h₂

private theorem char3_add_argument (k : Fin 3 → ℤ) (x y : Torus3) :
    char3 k (x + y) = char3 k x * char3 k y := by
  simp only [char3, Pi.add_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul, Finset.prod_mul_distrib]

private theorem characterN_add_argument {m : ℕ} (k : TorusMode m) (X Y : Torus3N m) :
    characterN k (X + Y) = characterN k X * characterN k Y := by
  simp only [characterN, Pi.add_apply, char3_add_argument, Finset.prod_mul_distrib]

private theorem characterN_add_mode {m : ℕ} (k l : TorusMode m) (X : Torus3N m) :
    characterN (k + l) X = characterN k X * characterN l X := by
  have hc (a b : Fin 3 → ℤ) (x : Torus3) : char3 (a+b) x = char3 a x * char3 b x :=
    congrArg (fun f : C(Torus3,ℂ) => f x) (char3C_mul a b).symm
  simp only [characterN, Pi.add_apply, hc, Finset.prod_mul_distrib]

private theorem characterN_pairShear {m : ℕ} (i j : Fin m) (hij : i ≠ j)
    (k : TorusMode m) (X : Torus3N m) :
    characterN k (Function.update X i (X i - X j)) = characterN (pairShearMode i j hij k) X := by
  have hx : Function.update X i (X i - X j) = X + Pi.single i (-(X j)) := by
    funext l
    by_cases h : l = i
    · subst l
      simp [sub_eq_add_neg]
    · simp [h]
  have hk : pairShearMode i j hij k = k + Pi.single j (-(k i)) := by
    funext l
    by_cases h : l = j
    · subst l
      simp [pairShearMode, sub_eq_add_neg]
    · simp [pairShearMode, h]
  rw [hx, hk, characterN_add_argument, characterN_add_mode]
  congr 1
  unfold characterN
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun l _ hl => by
    simp [hl, char3]), Finset.prod_eq_single_of_mem j (Finset.mem_univ _) (fun l _ hl => by
    simp [hl, char3])]
  simp only [Pi.single_eq_same, char3_neg_argument]

private theorem spinFourierCoeff_pairShear {m q : ℕ} (i j : Fin m) (hij : i ≠ j)
    (x : L2Torus3N m q) (k : TorusMode m) :
    let hp := measurePreserving_torusPairShear i j hij
    physicalFourierCoeff (pairShearMode i j hij k) (Lp.compMeasurePreserving _ hp x) =
      physicalFourierCoeff k x := by
  let hp := measurePreserving_torusPairShear i j hij
  let U : L2Torus3N m q →L[ℂ] L2Torus3N m q := (Lp.compMeasurePreservingₗᵢ ℂ _ hp).toContinuousLinearMap
  apply fourierCoeff_of_map_modes U (pairShearMode i j hij) (ContinuousLinearMap.id ℂ _)
  intro l v
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (spinFourierMode l v) hp).trans ?_
  filter_upwards [hp.quasiMeasurePreserving.ae (spinFourierMode_ae l v),
    spinFourierMode_ae (pairShearMode i j hij l) v] with X h1 h2
  exact h1.trans ((congrArg (fun z : ℂ => (Real.sqrt (torusVol ^ m))⁻¹ • (z • v))
    (characterN_pairShear i j hij l X)).trans h2.symm)

private theorem H2Torus3N.of_reindexed_fourier {m q : ℕ} (u : H2Torus3N m q)
    (y : L2Torus3N m q) (ρ : Equiv.Perm (TorusMode m))
    (hr : ∀ k, torusFreqSq (ρ k) ≤ 3 * torusFreqSq k)
    (hy : ∀ k, physicalFourierCoeff (ρ k) y =
      physicalFourierCoeff k (H2Torus3N.toL2 (N := m) (q := q) u)) :
    ∃ v : H2Torus3N m q, H2Torus3N.toL2 (N := m) (q := q) v = y ∧ ‖v‖ ≤ 3 * ‖u‖ := by
  let x := H2Torus3N.toL2 (N := m) (q := q) u
  let W (k : TorusMode m) : ℂ := (1 + torusFreqSq k : ℝ)
  let f (k : TorusMode m) := W k • physicalFourierCoeff k y
  let g (k : TorusMode m) := W k • physicalFourierCoeff k x
  have hW (k) : ‖W k‖ = 1 + torusFreqSq k := by
    dsimp only [W]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [torusFreqSq_nonneg k])]
  have hu : HasSum (fun k => ‖g k‖^2) (‖u‖^2) := u.weighted_sum
  have hle (k) : ‖f (ρ k)‖^2 ≤ 9 * ‖g k‖^2 := by
    have ht : 1 + torusFreqSq (ρ k) ≤ 3 * (1 + torusFreqSq k) := by linarith [hr k]
    have hh := mul_le_mul_of_nonneg_right ht (norm_nonneg (physicalFourierCoeff k x))
    rw [show f (ρ k) = W (ρ k) • physicalFourierCoeff k x from
      congrArg (fun v : SpinSpace m q => W (ρ k) • v) (hy k), norm_smul, hW]
    calc _ ≤ (3 * ((1 + torusFreqSq k) * ‖physicalFourierCoeff k x‖)) ^ 2 := by
              apply pow_le_pow_left₀ (mul_nonneg (by linarith [torusFreqSq_nonneg (ρ k)]) (norm_nonneg _)) _ 2
              simpa only [mul_assoc] using hh
         _ = _ := by simp only [g, norm_smul, hW, mul_pow]; ring
  have hss : Summable (fun k => ‖f (ρ k)‖^2) := Summable.of_nonneg_of_le
    (fun _ => sq_nonneg _) hle (hu.mul_left 9).summable
  have hs : Summable (fun k => ‖f k‖^2) := ρ.summable_iff.mp hss
  let z : SpinModes m q := ⟨f, (mem_l2_iff_sq f).mpr hs⟩
  obtain ⟨v, hv⟩ := H2Torus3N.weightedCoeffs_surjective m q z
  refine ⟨v, (physicalFourierEquiv m q).injective (Subtype.ext (funext fun k => ?_)), ?_⟩
  · have h := congrArg (fun t : SpinModes m q => t k) hv
    have hc : W k ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [torusFreqSq_nonneg k])
    exact smul_right_injective (SpinSpace m q) hc h
  · have hz : ‖v‖ = ‖z‖ := by rw [← hv, LinearIsometry.norm_map]
    rw [hz]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3 * ‖u‖)).mp
    have hb := hss.tsum_le_tsum hle (hu.mul_left 9).summable
    rw [ρ.tsum_eq (fun k => ‖f k‖ ^ 2), (hu.mul_left 9).tsum_eq] at hb
    change (∑' k, ‖z k‖ ^ 2) ≤ _ at hb
    rw [sum_sq_l2] at hb
    nlinarith

theorem H2Torus3N.pairShear {m q : ℕ} (i j : Fin m) (hij : i ≠ j) (u : H2Torus3N m q) :
    ∃ v : H2Torus3N m q,
      H2Torus3N.toL2 (N := m) (q := q) v =
        Lp.compMeasurePreserving _ (measurePreserving_torusPairShear i j hij)
          (H2Torus3N.toL2 (N := m) (q := q) u) ∧ ‖v‖ ≤ 3 * ‖u‖ :=
  u.of_reindexed_fourier _ _ (pairShearMode_freqSq_le i j hij) (spinFourierCoeff_pairShear i j hij _)

def torusPairShearEquiv {m : ℕ} (i j : Fin m) (hij : i ≠ j) : Torus3N m ≃ᵐ Torus3N m where
  toFun X := Function.update X i (X i - X j)
  invFun X := Function.update X i (X i + X j)
  left_inv X := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [hij.symm]
    · simp [hl]
  right_inv X := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [hij.symm]
    · simp [hl]
  measurable_toFun := by
    change Measurable (fun X : Torus3N m => Function.update X i (X i - X j))
    exact measurable_pi_iff.mpr fun l => by
      by_cases h : l = i
      · subst l
        simp only [Function.update_self]
        fun_prop
      · simpa only [Function.update_of_ne h] using (measurable_pi_apply l)
  measurable_invFun := by
    change Measurable (fun X : Torus3N m => Function.update X i (X i + X j))
    exact measurable_pi_iff.mpr fun l => by
      by_cases h : l = i
      · subst l
        simp only [Function.update_self]
        fun_prop
      · simpa only [Function.update_of_ne h] using (measurable_pi_apply l)

private theorem pairShearMode_inv_freqSq_le {m : ℕ} (i j : Fin m) (hij : i ≠ j) (k : TorusMode m) :
    torusFreqSq ((pairShearMode i j hij).symm k) ≤ 3 * torusFreqSq k := by
  let s := Finset.univ.erase j
  let l := (pairShearMode i j hij).symm k
  have he : (∑ a ∈ s, freqSq (l a)) = ∑ a ∈ s, freqSq (k a) := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [l, pairShearMode, (Finset.mem_erase.mp ha).1]
  have hi : freqSq (k i) ≤ ∑ a ∈ s, freqSq (k a) :=
    Finset.single_le_sum (fun a _ => freqSq_nonneg (k a)) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  have hk : (∑ a ∈ s, freqSq (k a)) + freqSq (k j) = torusFreqSq k :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hl : (∑ a ∈ s, freqSq (l a)) + freqSq (l j) = torusFreqSq l :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  rw [he, show l j = k j + k i from Function.update_self ..] at hl
  have h := freqSq_sub_le (k j) (-(k i))
  rw [sub_neg_eq_add, freqSq_neg] at h
  change torusFreqSq l ≤ _
  linarith [freqSq_nonneg (k j)]

section PhysicalMultiplier

set_option maxHeartbeats 1800000

open Filter Topology

private def rowBox {n : ℕ} (A : Finset (Fin 3 → ℤ)) (B : Finset (TorusMode n)) :
    Finset (TorusMode (n+1)) := (A ×ˢ B).map splitMode.toEmbedding

private theorem characterN_splitMode {n : ℕ} (a : Fin 3 → ℤ) (k : TorusMode n)
    (x : Torus3) (Y : Torus3N n) :
    characterN (splitMode (a,k)) (Fin.cons x Y) = char3 a x * characterN k Y := by
  simp [characterN, splitMode, Fin.insertNthEquiv, Fin.prod_univ_succ]

private theorem rowBox_sum {n : ℕ} {E : Type*} [AddCommMonoid E]
    (A : Finset (Fin 3 → ℤ)) (B : Finset (TorusMode n)) (f : TorusMode (n+1) → E) :
    ∑ k ∈ rowBox A B, f k = ∑ a ∈ A, ∑ k ∈ B, f (splitMode (a,k)) := by
  simp [rowBox, Finset.sum_product]

private theorem eLpNorm_rowBox_mul {n q : ℕ} (A : Finset (Fin 3 → ℤ)) (B : Finset (TorusMode n))
    (u : L2Torus3N (n+1) q) (z : Torus3 → ℂ) (hz : AEStronglyMeasurable z haarTorus3) :
    eLpNorm (fun X => z (X 0) • manyPoly (rowBox A B) (fun K => physicalFourierCoeff K u) X)
      2 (haarTorus3N (n+1)) ≤ eLpNorm z 2 haarTorus3 * ∑ a ∈ A, ‖modeRow u a‖ₑ := by
  let c (K : TorusMode (n+1)) := physicalFourierCoeff K u
  let g (a : Fin 3 → ℤ) := spectatorPolynomial B (fun k => c (splitMode (a,k)))
  let F (a : Fin 3 → ℤ) (p : Torus3 × Torus3N n) := (z p.1 * char3 a p.1) • g a p.2
  let μ := haarTorus3.prod (haarTorus3N n)
  let e := torusSplit (n := n) 0
  have he := (measurePreserving_torusSplit_haar (n := n) 0).symm
  have hcons (p : Torus3 × Torus3N n) : e.symm p = Fin.cons p.1 p.2 := by
    change Fin.insertNth (α := fun _ : Fin (n+1) => Torus3) 0 p.1 p.2 = _
    simp only [Fin.insertNth_zero']
  let f (X : Torus3N (n+1)) := z (X 0) • manyPoly (rowBox A B) c X
  have hm : AEStronglyMeasurable f (haarTorus3N (n+1)) :=
    (hz.comp_quasiMeasurePreserving (measurePreserving_eval (fun _ : Fin (n+1) => haarTorus3) 0).quasiMeasurePreserving).smul
      (continuous_manyPoly _ _).aestronglyMeasurable
  have hs : (f ∘ e.symm) =ᵐ[μ] ∑ a ∈ A, F a := by
    have h (a : Fin 3 → ℤ) := Measure.quasiMeasurePreserving_snd (μ := haarTorus3)
      (ν := haarTorus3N n) |>.ae (spectatorPolynomial_ae B (fun k => c (splitMode (a,k))))
    filter_upwards [ae_all_iff.mpr h] with p hp
    simp only [Function.comp_apply, f, hcons, Fin.cons_zero, manyPoly, rowBox_sum,
      characterN_splitMode, Finset.sum_apply, F, g, hp, Finset.smul_sum, mul_smul]
  have hterm (a : Fin 3 → ℤ) : eLpNorm (F a) 2 μ ≤ eLpNorm z 2 haarTorus3 * ‖modeRow u a‖ₑ := by
    have hza := hz.mul (continuous_char3 a).aestronglyMeasurable
    rw [show eLpNorm (F a) 2 μ = _ from TauCeti.eLpNorm_prod_smul hza (Lp.aestronglyMeasurable (g a))]
    have heq : eLpNorm (fun x => z x * char3 a x) 2 haarTorus3 = eLpNorm z 2 haarTorus3 :=
      eLpNorm_congr_norm_ae hza hz (.of_forall fun x => by rw [norm_mul, norm_char3, mul_one])
    have hn : ‖g a‖ ≤ ‖modeRow u a‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [show ‖g a‖^2 = _ from spectatorPolynomial_norm B _, modeRow_norm_sq]
      exact Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
        ((hasSum_physicalFourierCoeff_sq u).summable.comp_injective
          (splitMode.injective.comp (Prod.mk_right_injective a)))
    change eLpNorm (z * char3 a) 2 haarTorus3 = eLpNorm z 2 haarTorus3 at heq
    rw [heq, ← Lp.eNorm_def]
    exact mul_le_mul_right (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hn) _
  change eLpNorm f 2 _ ≤ _
  rw [← eLpNorm_comp_measurePreserving hm he, eLpNorm_congr_ae hs, Finset.mul_sum]
  exact (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun a _ => hterm a)

private theorem eLpNorm_firstCoordinate_haar {n q : ℕ} (u : H2Torus3N (n+1) q)
    (z : Torus3 → ℂ) (hz : AEStronglyMeasurable z haarTorus3) :
    let v := H2Torus3N.toL2 (N := n+1) (q := q) u
    eLpNorm (fun X => z (X 0) • lebesgueToHaarL2Equiv (n+1) q v X) 2 (haarTorus3N (n+1)) ≤
      eLpNorm z 2 haarTorus3 * ENNReal.ofReal (∑' a, ‖modeRow v a‖) := by
  intro v
  let U := lebesgueToHaarL2Equiv (n+1) q v
  let A (s : Finset (TorusMode (n+1))) := s.image (fun k => (splitMode.symm k).1)
  let B (s : Finset (TorusMode (n+1))) := s.image (fun k => (splitMode.symm k).2)
  let sets s := rowBox (A s) (B s)
  have hsets : Tendsto sets atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro s k hk
    apply Finset.mem_map.mpr
    exact ⟨splitMode.symm k, Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hk, Finset.mem_image_of_mem _ hk⟩, splitMode.apply_symm_apply _⟩
  obtain ⟨ns, hns⟩ := manyPoly_approx_ae_along U sets hsets
  let Z (X : Torus3N (n+1)) := z (X 0)
  have hZ : AEStronglyMeasurable Z (haarTorus3N (n+1)) :=
    hz.comp_quasiMeasurePreserving (measurePreserving_eval (fun _ : Fin (n+1) => haarTorus3) 0).quasiMeasurePreserving
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := ℕ)) (f := fun t X => Z X • manyPoly (sets (ns t))
    (parsevalEquivTorus3N (n+1) q U) X) (.of_forall fun t => ?_)
    (fun t => hZ.smul (continuous_manyPoly _ _).aestronglyMeasurable) (hZ.smul (Lp.aestronglyMeasurable U)) ?_
  · refine (eLpNorm_rowBox_mul (A (ns t)) (B (ns t)) v z hz).trans (mul_le_mul_right ?_ _)
    have h := u.summable_modeRow.1.sum_le_tsum (A (ns t)) (fun _ _ => norm_nonneg _)
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal h
  · filter_upwards [hns] with X hX
    exact hX.const_smul (Z X)

private theorem eLpNorm_physicalMultiplier_eq_haar {m q : ℕ} (z : Torus3N m → ℂ)
    (x : L2Torus3N m q) :
    eLpNorm (fun X => z X • x X) 2 (lebesgueTorus3N m) =
      eLpNorm (fun X => z X • lebesgueToHaarL2Equiv m q x X) 2 (haarTorus3N m) := by
  let f (X : Torus3N m) := z X • x X
  let c := Real.sqrt (torusVol ^ m)
  have h : (fun X => z X • lebesgueToHaarL2Equiv m q x X) =ᵐ[haarTorus3N m] c • f := by
    filter_upwards [lebesgueToHaarL2Equiv_ae x] with X hx
    rw [hx, smul_comm]
    rfl
  rw [eLpNorm_congr_ae h, eLpNorm_const_smul]
  change eLpNorm f 2 _ = _
  rw [congrArg (fun μ : Measure (Torus3N m) => eLpNorm f 2 μ) (lebesgueTorus3N_eq_smul_haarTorus3N m),
    eLpNorm_smul_measure_of_ne_zero (pow_ne_zero m (ENNReal.ofReal_pos.mpr torusVol_pos).ne'), smul_eq_mul]
  congr 1
  dsimp only [c]
  rw [← ENNReal.ofReal_pow torusVol_pos.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
    ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
  norm_num

private theorem firstCoordinate_row_bound {n q : ℕ} (u : H2Torus3N (n+1) q)
    (z : Lp ℂ 2 lebesgueTorus3) :
    let v := H2Torus3N.toL2 (N := n+1) (q := q) u
    let f := fun X : Torus3N (n+1) => z (X 0) • v X
    MemLp f 2 (lebesgueTorus3N (n+1)) ∧
      lpNorm f 2 (lebesgueTorus3N (n+1)) ≤ ‖z‖ * ∑' k, ‖modeRow v k‖ := by
  intro v f
  have hμ : haarTorus3 ≤ lebesgueTorus3 := haarTorus3_le_lebesgueTorus3CZ
  have hz := (Lp.aestronglyMeasurable z).mono_measure hμ
  have h := eLpNorm_firstCoordinate_haar u z hz
  have he : eLpNorm f 2 (lebesgueTorus3N (n+1)) ≤ ENNReal.ofReal (‖z‖ * ∑' k, ‖modeRow v k‖) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, Lp.eNorm_def]
    refine (eLpNorm_physicalMultiplier_eq_haar (fun X => z (X 0)) v).le.trans <|
      h.trans (mul_le_mul_left (eLpNorm_mono_measure _ hμ) _)
  exact ⟨he.trans_lt ENNReal.ofReal_lt_top, (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)))⟩

private theorem firstCoordinate_H74 {n q : ℕ} (u : H2Torus3N (n+1) q)
    (z : Lp ℂ 2 lebesgueTorus3) {δ : ℝ} (hδ : 0 < δ) :
    let v := H2Torus3N.toL2 (N := n+1) (q := q) u
    let f := fun X : Torus3N (n+1) => z (X 0) • v X
    MemLp f 2 (lebesgueTorus3N (n+1)) ∧
      lpNorm f 2 (lebesgueTorus3N (n+1)) ≤ H74FourierConstant *
        (δ * ‖u‖ + δ⁻¹^7 * ‖z‖^8 * ‖v‖) :=
  ⟨(firstCoordinate_row_bound u z).1, (firstCoordinate_row_bound u z).2.trans
    (u.H74_modeRow_bound (norm_nonneg _) hδ)⟩

private theorem torusPermL2_ae {m q : ℕ} (π : Equiv.Perm (Fin m)) (x : L2Torus3N m q) :
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Torus3) π.symm
    ∀ᵐ X ∂lebesgueTorus3N m, torusPermL2 ℂ π x X = spinPerm π (x (e X)) := by
  let hp := measurePreserving_piCongrLeft (fun _ : Fin m => lebesgueTorus3) π.symm
  refine ((spinPerm (q := q) π).toContinuousLinearMap.coeFn_compLp' (Lp.compMeasurePreserving _ hp x)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving x hp] with X h using congrArg (spinPerm π) h

private theorem eLpNorm_permMultiplier {m q : ℕ} (π : Equiv.Perm (Fin m))
    (z : Torus3N m → ℂ) (hz : AEStronglyMeasurable z (lebesgueTorus3N m)) (x : L2Torus3N m q) :
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Torus3) π.symm
    eLpNorm (fun X => z (e X) • torusPermL2 ℂ π x X) 2 (lebesgueTorus3N m) =
      eLpNorm (fun X => z X • x X) 2 (lebesgueTorus3N m) := by
  intro e
  let hp := measurePreserving_piCongrLeft (fun _ : Fin m => lebesgueTorus3) π.symm
  refine Eq.trans ?_ (eLpNorm_comp_measurePreserving (hz.smul (Lp.aestronglyMeasurable x)) hp)
  refine eLpNorm_congr_norm_ae ((hz.comp_quasiMeasurePreserving hp.quasiMeasurePreserving).smul
    (Lp.aestronglyMeasurable _)) ((hz.smul (Lp.aestronglyMeasurable x)).comp_quasiMeasurePreserving hp.quasiMeasurePreserving) ?_
  filter_upwards [torusPermL2_ae π x] with X hX
  change ‖z (e X) • torusPermL2 ℂ π x X‖ = ‖z (e X) • x (e X)‖
  rw [hX, norm_smul, norm_smul, LinearIsometryEquiv.norm_map]

private theorem norm_torusPermL2 {m q : ℕ} (π : Equiv.Perm (Fin m)) (x : L2Torus3N m q) :
    ‖torusPermL2 ℂ π x‖ = ‖x‖ := by
  have h := eLpNorm_permMultiplier π (fun _ => (1 : ℂ)) aestronglyMeasurable_const x
  simpa only [one_smul, Lp.norm_def] using congrArg ENNReal.toReal h

private theorem permutedH2 {m q : ℕ} (π : Equiv.Perm (Fin m)) (u : H2Torus3N m q) :
    let x := H2Torus3N.toL2 (N := m) (q := q) u
    ∃ v : H2Torus3N m q, H2Torus3N.toL2 (N := m) (q := q) v = torusPermL2 ℂ π x ∧ ‖v‖ = ‖u‖ := by
  intro x
  let T := spinKinetic m q
  let P := torusPermL2 ℂ (q := q) π
  have h : x ∈ T.domain := (spinKinetic_mem_iff_H2 x).mpr ⟨u, rfl⟩
  have hg := spinKinetic_perm_graph π ⟨x, h⟩
  have hp : P x ∈ T.domain := LinearPMap.mem_domain_of_mem_graph hg
  obtain ⟨v, hv⟩ := (spinKinetic_mem_iff_H2 _).mp hp
  refine ⟨v, hv, ?_⟩
  let y := H2Torus3N.toL2 (N := m) (q := q) v
  let y' : T.domain := ⟨y, (spinKinetic_mem_iff_H2 y).mpr ⟨v, rfl⟩⟩
  let x' : T.domain := ⟨x, h⟩
  have ht : T y' = P (T x') := T.mem_graph_snd_inj (T.mem_graph y') hg hv
  calc ‖v‖ = ‖y + (2 : ℂ) • T y'‖ := spinKinetic_H2_norm v
       _ = ‖P x + (2 : ℂ) • P (T x')‖ := congrArg norm
         (congrArg₂ (· + ·) hv (congrArg ((2 : ℂ) • ·) ht))
       _ = ‖P (x + (2 : ℂ) • T x')‖ := by rw [map_add, map_smul]
       _ = ‖x + (2 : ℂ) • T x'‖ := norm_torusPermL2 π _
       _ = ‖u‖ := (spinKinetic_H2_norm u).symm

private theorem coord_H74 {m q : ℕ} (j : Fin m) (u : H2Torus3N m q) (z : Lp ℂ 2 lebesgueTorus3)
    {δ : ℝ} (hδ : 0 < δ) :
    let v := H2Torus3N.toL2 (N := m) (q := q) u
    let f := fun X : Torus3N m => z (X j) • v X
    MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤ H74FourierConstant *
      (δ * ‖u‖ + δ⁻¹^7 * ‖z‖^8 * ‖v‖) := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ n =>
    intro v f
    let π := Equiv.swap j 0
    obtain ⟨w, hw, hn⟩ := permutedH2 π u
    have h₁ := firstCoordinate_H74 w z hδ
    dsimp only at h₁
    rw [hw, hn, norm_torusPermL2] at h₁
    have hz := (Lp.aestronglyMeasurable z).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => lebesgueTorus3) j)
    have he := eLpNorm_permMultiplier π (fun X => z (X j)) hz v
    have hj (X : Torus3N (n+1)) :
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => Torus3) π.symm X) j = X 0 := by
      simpa [π] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Torus3) π.symm X 0
    simp only [hj] at he
    exact ⟨he.ge.trans_lt h₁.1, (congrArg ENNReal.toReal he).ge.trans h₁.2⟩

private theorem pair_H74 {m q : ℕ} (i j : Fin m) (hij : i ≠ j) (u : H2Torus3N m q)
    (z : Lp ℂ 2 lebesgueTorus3) {δ : ℝ} (hδ : 0 < δ) :
    let x := H2Torus3N.toL2 (N := m) (q := q) u
    let f := fun X : Torus3N m => z (X i - X j) • x X
    MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤ H74FourierConstant *
      (δ * (3 * ‖u‖) + δ⁻¹^7 * ‖z‖^8 * ‖x‖) := by
  intro x f
  let e := torusPairShearEquiv i j hij
  have he : MeasurePreserving e (lebesgueTorus3N m) (lebesgueTorus3N m) :=
    measurePreserving_torusPairShear i j hij
  let y := Lp.compMeasurePreserving _ he.symm x
  let ρ := pairShearMode i j hij
  have hxy : Lp.compMeasurePreserving _ he y = x := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving y he).trans ?_
    filter_upwards [he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving x he.symm)] with X h
    exact h.trans (congrArg (fun X => x X) (e.symm_apply_apply X))
  have hf (l : TorusMode m) : physicalFourierCoeff (ρ.symm l) y = physicalFourierCoeff l x := by
    have h := spinFourierCoeff_pairShear i j hij y (ρ.symm l)
    change physicalFourierCoeff (ρ (ρ.symm l)) (Lp.compMeasurePreserving _ he y) = _ at h
    rw [ρ.apply_symm_apply, hxy] at h
    exact h.symm
  obtain ⟨v,hv,hn⟩ := u.of_reindexed_fourier y ρ.symm (pairShearMode_inv_freqSq_le i j hij) hf
  have h := coord_H74 i v z hδ
  dsimp only at h
  rw [hv] at h
  let g := fun X : Torus3N m => z (X i) • y X
  have hfg : (g ∘ e) =ᵐ[lebesgueTorus3N m] f := by
    filter_upwards [he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving x he.symm)] with X hx
    change z (e X i) • y (e X) = z (X i - X j) • x X
    rw [show e X i = X i - X j from Function.update_self .., show y (e X) = x (e.symm (e X)) from hx,
      e.symm_apply_apply]
  have heq := (eLpNorm_congr_ae (p := 2) hfg).symm.trans (eLpNorm_comp_measurePreserving h.1.aestronglyMeasurable he)
  have hy : ‖y‖ = ‖x‖ := Lp.norm_compMeasurePreserving x he.symm
  refine ⟨heq.le.trans_lt h.1, (congrArg ENNReal.toReal heq).le.trans (h.2.trans ?_)⟩
  rw [hy]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hn hδ.le) le_rfl)
    (Real.sqrt_nonneg _)

theorem spinKinetic_H2_le_shift {m q : ℕ} (u : H2Torus3N m q) :
    let x := H2Torus3N.toL2 (N := m) (q := q) u
    let hx := (spinKinetic_mem_iff_H2 x).mpr ⟨u,rfl⟩
    ‖u‖ ≤ 2 * ‖x + spinKinetic m q ⟨x,hx⟩‖ := by
  intro x hx
  let y := x + spinKinetic m q ⟨x,hx⟩
  have h (k : TorusMode m) :
      ‖physicalFourierCoeff k y‖ = (1 + torusFreqSq k / 2) * ‖physicalFourierCoeff k x‖ := by
    have hc (a : ℝ) (v : SpinSpace m q) : v + ((a/2 : ℝ) : ℂ) • v = ((1 + a/2 : ℝ) : ℂ) • v := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    rw [show physicalFourierCoeff k y = _ from map_add (physicalFourierCoeff k) x _,
      spinKinetic_fourierCoeff, hc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [torusFreqSq_nonneg k])]
  have H := u.hasSum_norm
  have H' := (hasSum_physicalFourierCoeff_sq y).mul_left 4
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp

  have hh := H.tsum_eq
  have hb : ‖u‖^2 ≤ 4 * ‖y‖^2 := by
    rw [← hh, ← H'.tsum_eq]
    apply H.summable.tsum_le_tsum _ H'.summable
    intro k
    rw [h, mul_pow]
    change (1 + torusFreqSq k)^2 * ‖physicalFourierCoeff k x‖^2 ≤ _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [torusFreqSq_nonneg k]
  change _ ≤ (2 * ‖y‖)^2
  nlinarith

def H74MultiplierConstant : ℝ := (6 * max 1 H74FourierConstant)^8

private theorem H74_scaled_bound {U D X Z F ε : ℝ} (hε : 0 < ε) (hU : 0 ≤ U)
    (_hD : 0 ≤ D) (hX : 0 ≤ X) (_hZ : 0 ≤ Z) (hUD : U ≤ 2 * D)
    (hF : ∀ δ > 0, F ≤ H74FourierConstant * (δ * (3 * U) + δ⁻¹^7 * Z^8 * X)) :
    F ≤ ε * D + H74MultiplierConstant * ε⁻¹^7 * Z^8 * X := by
  let K := max 1 H74FourierConstant
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hc : H74FourierConstant ≤ K := le_max_right ..
  have hδ : 0 < ε / (6 * K) := div_pos hε (by positivity)
  let δ := ε / (6 * K)
  calc F ≤ H74FourierConstant * (δ * (3 * U) + δ⁻¹^7 * Z^8 * X) := hF δ hδ
       _ ≤ K * (δ * (3 * (2 * D)) + δ⁻¹^7 * Z^8 * X) := by gcongr
       _ = ε * D + (6*K)^7*K * ε⁻¹^7 * Z^8 * X := by dsimp only [δ]; field_simp [hK.ne', hε.ne']; ring
       _ ≤ _ := by
         unfold H74MultiplierConstant
         change _ ≤ ε * D + (6*K)^8 * ε⁻¹^7 * Z^8 * X
         gcongr
         calc (6*K)^7*K ≤ (6*K)^7*(6*K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = _ := (pow_succ (6*K) 7).symm

theorem multiplier_H74_bound {m q : ℕ} (j : Fin m) (z : Lp ℂ 2 lebesgueTorus3)
    (u : H2Torus3N m q) {ε : ℝ} (hε : 0 < ε) :
    let x := H2Torus3N.toL2 (N := m) (q := q) u
    let hx := (spinKinetic_mem_iff_H2 x).mpr ⟨u,rfl⟩
    let f := fun X : Torus3N m => z (X j) • x X
    MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤
      ε * ‖x + spinKinetic m q ⟨x,hx⟩‖ + H74MultiplierConstant * ε⁻¹^7 * ‖z‖^8 * ‖x‖ := by
  intro x hx f
  refine ⟨(coord_H74 j u z hε).1, H74_scaled_bound hε (norm_nonneg u) (norm_nonneg _)
    (norm_nonneg x) (norm_nonneg z) (spinKinetic_H2_le_shift u) (fun δ hδ => ?_)⟩
  apply (coord_H74 j u z hδ).2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  gcongr
  linarith [norm_nonneg u]

theorem pair_multiplier_H74_bound {m q : ℕ} (i j : Fin m) (hij : i ≠ j) (z : Lp ℂ 2 lebesgueTorus3)
    (u : H2Torus3N m q) {ε : ℝ} (hε : 0 < ε) :
    let x := H2Torus3N.toL2 (N := m) (q := q) u
    let hx := (spinKinetic_mem_iff_H2 x).mpr ⟨u,rfl⟩
    let f := fun X : Torus3N m => z (X i - X j) • x X
    MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤
      ε * ‖x + spinKinetic m q ⟨x,hx⟩‖ + H74MultiplierConstant * ε⁻¹^7 * ‖z‖^8 * ‖x‖ := by
  intro x hx f
  exact ⟨(pair_H74 i j hij u z hε).1, H74_scaled_bound hε (norm_nonneg u) (norm_nonneg _)
    (norm_nonneg x) (norm_nonneg z) (spinKinetic_H2_le_shift u) (fun _ hδ => (pair_H74 i j hij u z hδ).2)⟩

end PhysicalMultiplier

theorem potentialMultiplication_mem_iff {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (μ : Measure X) (z : X → ℂ) (x : Lp E 2 μ) :
    x ∈ (potentialMultiplication μ z).domain ↔ MemLp (fun t => z t • x t) 2 μ := by
  constructor
  · intro hx
    exact (Lp.memLp (potentialMultiplication μ z ⟨x,hx⟩)).ae_eq
      (potentialMultiplication_apply_ae μ z ⟨x,hx⟩)
  · intro h
    apply LinearPMap.mem_domain_of_mem_graph (y := h.toLp _)
    rw [potentialMultiplication_graph]
    exact h.coeFn_toLp

private theorem sum_strictPair_twice {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    2 * (∑ i, ∑ j ∈ Finset.Ioi i, f i j) = ∑ i, ∑ j, (if i = j then 0 else f i j) := by
  have h₁ (i : Fin m) : (∑ j ∈ Finset.Ioi i, f i j) = ∑ j, if i < j then f i j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have h₂ : (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hf i j]
  simp_rw [h₁]
  rw [two_mul]
  nth_rw 2 [h₂]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.asymm]
  · simp
  · simp [h, h.ne', h.asymm]

theorem configurationPotential_perm {m : ℕ} (v w : Torus3 → ℝ) (hw : ∀ r, w (-r) = w r)
    (lam : ℝ) (π : Equiv.Perm (Fin m)) (X : Torus3N m) :
    configurationPotential v w lam (X ∘ π) = configurationPotential v w lam X := by
  have h (Y : Torus3N m) := sum_strictPair_twice (fun i j => w (Y i - Y j)) (fun i j => by
    rw [← hw (Y i - Y j), neg_sub])
  have hπ : (∑ i, ∑ j, if i = j then 0 else w (X (π i) - X (π j))) =
      ∑ i, ∑ j, if i = j then 0 else w (X i - X j) := by
    let g (i j : Fin m) := if i = j then 0 else w (X i - X j)
    calc _ = ∑ i, ∑ j, g (π i) (π j) := by simp only [g, π.injective.eq_iff]
         _ = ∑ i, ∑ j, g i j := by
               simp only [Equiv.sum_comp π]
               exact Equiv.sum_comp π (fun i => ∑ j, g i j)
         _ = _ := rfl
  have he : (∑ i, ∑ j ∈ Finset.Ioi i, w ((X ∘ π) i - (X ∘ π) j)) =
      ∑ i, ∑ j ∈ Finset.Ioi i, w (X i - X j) := by
    have h' := h (X ∘ π)
    simp only [Function.comp_apply] at h' ⊢
    linarith only [h', h X, hπ]
  unfold configurationPotential
  rw [he]
  congr 1
  exact Equiv.sum_comp π (fun i => v (X i))

private theorem configurationPotential_preserves_antisymmetric {m q : ℕ} (v w : Torus3 → ℝ)
    (hw : ∀ r, w (-r) = w r) (lam : ℝ)
    (x : (potentialMultiplication (E := SpinSpace m q) (lebesgueTorus3N m)
      (fun X => (configurationPotential v w lam X : ℂ))).domain)
    (hx : (x : L2Torus3N m q) ∈ antisymmetricL2TorusSubspace ℂ m q) :
    potentialMultiplication _ _ x ∈ antisymmetricL2TorusSubspace ℂ m q := by
  let Z (X : Torus3N m) : ℂ := configurationPotential v w lam X
  let V := potentialMultiplication (E := SpinSpace m q) (lebesgueTorus3N m) Z
  apply (mem_antisymmetric_iff _).mpr
  intro π
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => Torus3) π.symm
  have hp := measurePreserving_piCongrLeft (fun _ : Fin m => lebesgueTorus3) π.symm
  have he (X : Torus3N m) : e X = X ∘ π := by
    funext l
    simpa only [e, Function.comp_apply, π.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Torus3) π.symm X (π l)
  let c : ℂ := (Equiv.Perm.sign π : ℤ)
  have hP := torusPermL2_ae π (x : L2Torus3N m q)
  rw [(mem_antisymmetric_iff _).mp hx π] at hP
  apply Lp.ext
  filter_upwards [torusPermL2_ae π (V x), hp.quasiMeasurePreserving.ae (potentialMultiplication_apply_ae _ Z x),
    potentialMultiplication_apply_ae _ Z x, Lp.coeFn_smul c (V x), hP, Lp.coeFn_smul c (x : L2Torus3N m q)]
    with X h1 h2 h3 h4 h5 h6
  change torusPermL2 ℂ π (V x) X = (c • V x) X
  change V x (e X) = Z (e X) • (x : L2Torus3N m q) (e X) at h2
  change (c • (x : L2Torus3N m q)) X = spinPerm π ((x : L2Torus3N m q) (e X)) at h5
  change (c • V x) X = c • V x X at h4
  change (c • (x : L2Torus3N m q)) X = c • (x : L2Torus3N m q) X at h6
  have hZ : Z (e X) = Z X := by rw [he]; exact congrArg Complex.ofReal (configurationPotential_perm v w hw lam π X)
  change torusPermL2 ℂ π (V x) X = spinPerm π (V x (e X)) at h1
  rw [h1, h4, h2, map_smul, ← h5, h6, hZ, h3, smul_comm]



set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

private theorem quasiMeasurePreserving_pairDifference {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    QuasiMeasurePreserving (fun X : Torus3N m => X i - X j) (lebesgueTorus3N m) lebesgueTorus3 := by
  have h := (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => lebesgueTorus3) i).comp
    (measurePreserving_torusPairShear i j hij).quasiMeasurePreserving
  simpa only [Function.comp_def, Function.eval, Function.update_self] using h

private theorem configurationMultiplier_bound {m q : ℕ} (v w : Torus3 → ℝ)
    (v₂ w₂ : Lp ℂ 2 lebesgueTorus3) (hv : ⇑v₂ =ᵐ[lebesgueTorus3] fun r => (v r : ℂ))
    (hw : ⇑w₂ =ᵐ[lebesgueTorus3] fun r => (w r : ℂ)) (lam : ℝ) (hlam : 0 ≤ lam)
    {Z : ℝ} (hvZ : ‖v₂‖ ≤ Z) (hwZ : ‖w₂‖ ≤ Z) (x : (spinKinetic m q).domain) {δ : ℝ} (hδ : 0 < δ) :
    let μ := lebesgueTorus3N m
    let f := fun X => (configurationPotential v w lam X : ℂ) • (x : L2Torus3N m q) X
    let D := δ * ‖spinKinetic m q x‖ + (δ + H74MultiplierConstant * δ⁻¹^7 * Z^8) * ‖(x : L2Torus3N m q)‖
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ ((m : ℝ) + lam * ∑ i : Fin m, ((Finset.Ioi i).card : ℝ)) * D := by
  intro μ f D
  obtain ⟨u,hu⟩ := (spinKinetic_mem_iff_H2 (x : L2Torus3N m q)).mp x.property
  let B (h : Torus3N m → SpinSpace m q) := MemLp h 2 μ ∧ lpNorm h 2 μ ≤ D
  let F (i : Fin m) (X : Torus3N m) := (v (X i) : ℂ) • (x : L2Torus3N m q) X
  let G (i j : Fin m) (X : Torus3N m) := (w (X i - X j) : ℂ) • (x : L2Torus3N m q) X
  have hC : 0 ≤ H74MultiplierConstant := by unfold H74MultiplierConstant; positivity
  have hbound {z : Lp ℂ 2 lebesgueTorus3} (hz : ‖z‖ ≤ Z) :
      δ * ‖(x : L2Torus3N m q) + spinKinetic m q x‖ +
        H74MultiplierConstant * δ⁻¹^7 * ‖z‖^8 * ‖(x : L2Torus3N m q)‖ ≤ D := by
    calc _ ≤ δ * (‖(x : L2Torus3N m q)‖ + ‖spinKinetic m q x‖) +
          H74MultiplierConstant * δ⁻¹^7 * Z^8 * ‖(x : L2Torus3N m q)‖ := by
            gcongr
            exact norm_add_le ..
         _ = _ := by dsimp [D]; ring
  have hF (i : Fin m) : B (F i) := by
    have h := multiplier_H74_bound i v₂ u hδ
    dsimp only at h
    have hT : spinKinetic m q ⟨_, (spinKinetic_mem_iff_H2 _).mpr ⟨u,rfl⟩⟩ = spinKinetic m q x :=
      congrArg (spinKinetic m q) (Subtype.ext hu)
    rw [hT, hu] at h
    have he : (fun X : Torus3N m => v₂ (X i) • (x : L2Torus3N m q) X) =ᵐ[μ] F i := by
      filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin m => lebesgueTorus3) i).ae hv]
        with X hX using congrArg (· • (x : L2Torus3N m q) X) hX
    exact ⟨h.1.ae_eq he, (congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) he)).ge.trans (h.2.trans (hbound hvZ))⟩
  have hG (i j : Fin m) (hj : j ∈ Finset.Ioi i) : B (G i j) := by
    have hij := (Finset.mem_Ioi.mp hj).ne
    have h := pair_multiplier_H74_bound i j hij w₂ u hδ
    dsimp only at h
    have hT : spinKinetic m q ⟨_, (spinKinetic_mem_iff_H2 _).mpr ⟨u,rfl⟩⟩ = spinKinetic m q x :=
      congrArg (spinKinetic m q) (Subtype.ext hu)
    rw [hT, hu] at h
    have he : (fun X : Torus3N m => w₂ (X i-X j) • (x : L2Torus3N m q) X) =ᵐ[μ] G i j := by
      filter_upwards [(quasiMeasurePreserving_pairDifference i j hij).ae hw] with X hX
      exact congrArg (· • (x : L2Torus3N m q) X) hX
    exact ⟨h.1.ae_eq he, (congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) he)).ge.trans (h.2.trans (hbound hwZ))⟩
  let g := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, G i j
  have hgi (i : Fin m) := memLp_finsetSum' (Finset.Ioi i) (fun j hj => (hG i j hj).1)
  have hg : MemLp g 2 μ := memLp_finsetSum' _ fun i _ => hgi i
  have hf : MemLp (∑ i, F i) 2 μ := memLp_finsetSum' _ fun i _ => (hF i).1
  have hreal : f = (∑ i, F i) + (lam : ℂ) • g := by
    funext X
    simp only [f, configurationPotential, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
      add_smul, mul_smul, Finset.sum_smul, Pi.add_apply, Pi.smul_apply, g, Finset.sum_apply, F, G]
  rw [hreal]
  refine ⟨hf.add (hg.const_smul _), (lpNorm_add_le hf one_le_two).trans ?_⟩
  have h1 := (lpNorm_sum_le (s := Finset.univ) (fun i _ => (hF i).1) one_le_two).trans
    (Finset.sum_le_sum fun i _ => (hF i).2)
  have h2 : lpNorm g 2 μ ≤ (∑ i : Fin m, ((Finset.Ioi i).card : ℝ)) * D := by
    refine (lpNorm_sum_le (fun i _ => hgi i) one_le_two).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (lpNorm_sum_le (fun j hj => (hG i j hj).1) one_le_two).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.Ioi i) (fun j hj => (hG i j hj).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam, add_mul, mul_assoc]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hlam)

def configurationMultiplicity (m : ℕ) (lam : ℝ) : ℝ :=
  (m : ℝ) + lam * ∑ i : Fin m, ((Finset.Ioi i).card : ℝ)

private theorem configurationMultiplicity_nonneg (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ configurationMultiplicity m lam := add_nonneg (Nat.cast_nonneg _) (mul_nonneg hlam (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))

def configurationGraphConstant (m : ℕ) (lam Z ε : ℝ) : ℝ :=
  let N := configurationMultiplicity m lam
  let δ := ε / (1 + N)
  N * (δ + H74MultiplierConstant * δ⁻¹^7 * Z^8)

private theorem configurationPotential_relativeBound {m q : ℕ} (v w : Torus3 → ℝ)
    (v₂ w₂ : Lp ℂ 2 lebesgueTorus3) (hv : ⇑v₂ =ᵐ[lebesgueTorus3] fun r => (v r : ℂ))
    (hw : ⇑w₂ =ᵐ[lebesgueTorus3] fun r => (w r : ℂ)) (lam : ℝ) (hlam : 0 ≤ lam)
    {Z : ℝ} (hvZ : ‖v₂‖ ≤ Z) (hwZ : ‖w₂‖ ≤ Z) {ε : ℝ} (hε : 0 < ε) :
    let V := potentialMultiplication (E := SpinSpace m q) (lebesgueTorus3N m)
      (fun X => (configurationPotential v w lam X : ℂ))
    V.IsRelativelyBounded (spinKinetic m q) (configurationGraphConstant m lam Z ε) ε := by
  intro V
  let N := configurationMultiplicity m lam
  have hn : 0 ≤ N := configurationMultiplicity_nonneg m hlam
  let δ := ε / (1 + N)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let T := spinKinetic m q
  have h (x : T.domain) := configurationMultiplier_bound v w v₂ w₂ hv hw lam hlam hvZ hwZ x hδ
  have hm : T.domain ≤ V.domain := fun x hx =>
    (potentialMultiplication_mem_iff _ _ x).mpr (h ⟨x,hx⟩).1
  refine ⟨hm, fun x => ?_⟩
  let y : V.domain := ⟨x,hm x.property⟩
  have he := potentialMultiplication_apply_ae (lebesgueTorus3N m)
    (fun X => (configurationPotential v w lam X : ℂ)) y
  have he' := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) he)
  have hb : ‖V y‖ ≤ N * (δ * ‖T x‖ + (δ + H74MultiplierConstant * δ⁻¹^7 * Z^8) * ‖(x : L2Torus3N m q)‖) :=
    he'.le.trans (h x).2
  have hc : N * δ ≤ ε := by
    have ht : (1 + N) * δ = ε := mul_div_cancel₀ _ (by linarith : 1 + N ≠ 0)
    linarith [show 0 ≤ δ by exact hδ.le, show (1+N)*δ = δ + N*δ by ring]
  calc ‖V y‖ ≤ _ := hb
       _ = configurationGraphConstant m lam Z ε * ‖(x : L2Torus3N m q)‖ + N*δ*‖T x‖ := by
             change _ = (N * (δ + _)) * _ + _
             ring
       _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

private theorem operatorPart_add_on_domain {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) (A V : E →ₗ.[ℂ] E) (hD : A.domain ≤ V.domain)
    (hA : ∀ x : A.domain, (x : E) ∈ S → A x ∈ S)
    (hV : ∀ x : V.domain, (x : E) ∈ S → V x ∈ S) :
    operatorPart S (A + V) = operatorPart S A + operatorPart S V := by
  have part (T : E →ₗ.[ℂ] E) (x : S) :
      x ∈ (operatorPart S T).domain ↔ ∃ h : (x : E) ∈ T.domain, T ⟨x,h⟩ ∈ S := by
    rw [LinearPMap.mem_domain_iff]
    simp only [operatorPart_graph, Submodule.mem_comap]
    constructor
    · rintro ⟨z,h⟩
      have hx := LinearPMap.mem_domain_of_mem_graph (f := T) h
      exact ⟨hx, (T.mem_graph_snd_inj h (T.mem_graph ⟨x,hx⟩) rfl) ▸ z.property⟩
    · rintro ⟨hx,hz⟩
      exact ⟨⟨_,hz⟩,T.mem_graph ⟨x,hx⟩⟩
  have act (T : E →ₗ.[ℂ] E) (x : (operatorPart S T).domain) (h : ((x : S) : E) ∈ T.domain) :
      (operatorPart S T x : E) = T ⟨_,h⟩ := by
    have hg := (operatorPart S T).mem_graph x
    rw [operatorPart_graph] at hg
    exact T.mem_graph_snd_inj ((Submodule.mem_comap).mp hg) (T.mem_graph ⟨_,h⟩) rfl
  apply LinearPMap.ext
  · ext x
    rw [LinearPMap.add_domain, Submodule.mem_inf, part, part, part]
    constructor
    · rintro ⟨h,_⟩
      exact ⟨⟨h.1,hA ⟨_,h.1⟩ x.property⟩, ⟨h.2,hV ⟨_,h.2⟩ x.property⟩⟩
    · rintro ⟨⟨h,ha⟩,⟨_,hv⟩⟩
      exact ⟨⟨h,hD h⟩, S.add_mem ha hv⟩
  · intro x hx hy
    obtain ⟨h,_⟩ := (part _ _).mp hx
    apply Subtype.ext
    rw [LinearPMap.add_apply, Submodule.coe_add, act (A+V) _ h, act A _ h.1, act V _ h.2]
    rfl

private theorem operatorPart_relativeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) {A V : E →ₗ.[ℂ] E} {a b : ℝ} (h : V.IsRelativelyBounded A a b)
    (hV : ∀ x : V.domain, (x : E) ∈ S → V x ∈ S) :
    (operatorPart S V).IsRelativelyBounded (operatorPart S A) a b := by
  have hg (T : E →ₗ.[ℂ] E) (x : (operatorPart S T).domain) :
      (((x : S) : E), (operatorPart S T x : E)) ∈ T.graph := by
    have ht := (operatorPart S T).mem_graph x
    rw [operatorPart_graph] at ht
    exact ht
  have d (x : (operatorPart S A).domain) : ((x : S) : E) ∈ A.domain := LinearPMap.mem_domain_of_mem_graph (hg A x)
  let z (x : (operatorPart S A).domain) : V.domain := ⟨_, h.domain_le (d x)⟩
  have hd : (operatorPart S A).domain ≤ (operatorPart S V).domain := by
    intro y hy
    let x : (operatorPart S A).domain := ⟨y,hy⟩
    apply LinearPMap.mem_domain_of_mem_graph (y := (⟨V (z x),hV (z x) y.property⟩ : S))
    rw [operatorPart_graph]
    exact V.mem_graph (z x)
  refine ⟨hd, fun x => ?_⟩
  have he₁ := V.mem_graph_snd_inj (hg V ⟨_,hd x.property⟩) (V.mem_graph (z x)) rfl
  have he₂ := A.mem_graph_snd_inj (hg A x) (A.mem_graph ⟨_,d x⟩) rfl
  change ‖(operatorPart S V ⟨_,hd x.property⟩ : E)‖ ≤ a * ‖((x : S) : E)‖ + b * ‖(operatorPart S A x : E)‖
  rw [he₁,he₂]
  exact h.norm_apply_le ⟨_,d x⟩

section PhysicalHamiltonian

variable {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

def externalL2Inclusion {p : ℝ≥0∞} (hp2 : 2 ≤ p) :
    letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
    Lp ℝ p lebesgueTorus3 →L[ℝ] Lp ℂ 2 lebesgueTorus3 := by
  letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  exact (Complex.ofRealCLM.compLpL 2 lebesgueTorus3).comp (Lp.ofExponentLEL ℝ ℝ hp2)

def complexPairL2 (w : AdmissiblePairInteraction) : Lp ℂ 2 lebesgueTorus3 :=
  Complex.ofRealCLM.compLp ((w.pot_memLp one_le_two (by norm_num)).toLp w.pot)

def potentialSize : ℝ :=
  ‖externalL2Inclusion hp2‖ * ‖v‖ + ‖complexPairL2 w‖

def periodicPotentialOp (m q : ℕ) : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q :=
  operatorPart (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
    (potentialMultiplication (lebesgueTorus3N m) (fun X => (configurationPotential v.val w.pot lam X : ℂ)))

include hlam in
private theorem spinPotential_relativeBound (m q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let V := potentialMultiplication (E := SpinSpace m q) (lebesgueTorus3N m)
      (fun X => (configurationPotential v.val w.pot lam X : ℂ))
    V.IsRelativelyBounded (spinKinetic m q)
      (configurationGraphConstant m lam (potentialSize hp2 hp3 v w) ε) ε := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let v₂ := externalL2Inclusion hp2 v.val
  let w₂ := complexPairL2 w
  have hv : ⇑v₂ =ᵐ[lebesgueTorus3] fun r => (v.val r : ℂ) := by
    change ⇑(Complex.ofRealCLM.compLp (Lp.ofExponentLEL ℝ ℝ (ν := lebesgueTorus3) hp2 v.val)) =ᵐ[_] _
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Lp.ofExponentLEL ℝ ℝ (ν := lebesgueTorus3) hp2 v.val)] with r hr
    simpa only [Lp.coeFn_ofExponentLEL, Complex.ofRealCLM_apply] using hr
  have hw : ⇑w₂ =ᵐ[lebesgueTorus3] fun r => (w.pot r : ℂ) := by
    let h := w.pot_memLp one_le_two (by norm_num : (2 : ℝ≥0∞) < 3)
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (h.toLp w.pot), h.coeFn_toLp] with r h1 h2
    exact h1.trans (congrArg Complex.ofReal h2)
  refine configurationPotential_relativeBound _ _ v₂ w₂ hv hw lam hlam ?_ ?_ hε
  · exact ((externalL2Inclusion hp2).le_opNorm v.val).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem periodicPotentialOp_isFormalAdjoint (m q : ℕ) :
    (periodicPotentialOp hp2 hp3 v w lam m q).IsFormalAdjoint (periodicPotentialOp hp2 hp3 v w lam m q) :=
  operatorPart_isFormalAdjoint _ (potentialMultiplication_isFormalAdjoint _ _)

include hlam in
theorem periodicPotentialOp_relativeBound (m q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (periodicPotentialOp hp2 hp3 v w lam m q).IsRelativelyBounded (freeKineticOp m q)
      (configurationGraphConstant m lam (potentialSize hp2 hp3 v w) ε) ε :=
  operatorPart_relativeBound _ (spinPotential_relativeBound hp2 hp3 v w lam hlam m q hε)
    (configurationPotential_preserves_antisymmetric v.val w.pot w.even lam)

theorem periodicHamiltonian_eq_add (m q : ℕ) :
    periodicHamiltonian m q hp2 hp3 v w lam hlam = freeKineticOp m q + periodicPotentialOp hp2 hp3 v w lam m q :=
  operatorPart_add_on_domain _ _ _ (spinPotential_relativeBound hp2 hp3 v w lam hlam m q zero_lt_one).domain_le
    spinKinetic_antisymmetric (configurationPotential_preserves_antisymmetric v.val w.pot w.even lam)

theorem periodicHamiltonian_isSelfAdjoint (m q : ℕ) :
    IsSelfAdjoint (periodicHamiltonian m q hp2 hp3 v w lam hlam) := by
  rw [periodicHamiltonian_eq_add]
  exact (freeKineticOp_isSelfAdjoint m q).add_of_isRelativelyBounded
    (periodicPotentialOp_isFormalAdjoint hp2 hp3 v w lam m q)
    (periodicPotentialOp_relativeBound hp2 hp3 v w lam hlam m q (by norm_num : 0 < (1/2:ℝ))) (by norm_num)

theorem periodicHamiltonian_domain_eq_H2As (m q : ℕ) :
    (periodicHamiltonian m q hp2 hp3 v w lam hlam).domain =
      (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range := by
  rw [periodicHamiltonian_eq_add, (periodicPotentialOp_relativeBound hp2 hp3 v w lam hlam m q zero_lt_one).domain_add,
    freeKineticOp_domain_eq_H2As]

def periodicGraphConstant (m : ℕ) : ℝ :=
  configurationGraphConstant m lam (potentialSize hp2 hp3 v w) (1/2)

theorem periodicHamiltonian_graph_norm_equiv (m q : ℕ)
    (u : (periodicHamiltonian m q hp2 hp3 v w lam hlam).domain) :
    ∃ h : (u : L2AsTorus m q) ∈ (freeKineticOp m q).domain,
      (1/2 : ℝ) * ‖freeKineticOp m q ⟨_,h⟩‖ - periodicGraphConstant hp2 hp3 v w lam m * ‖(u : L2AsTorus m q)‖ ≤
        ‖periodicHamiltonian m q hp2 hp3 v w lam hlam u‖ ∧
      ‖periodicHamiltonian m q hp2 hp3 v w lam hlam u‖ ≤ (3/2 : ℝ) * ‖freeKineticOp m q ⟨_,h⟩‖ +
        periodicGraphConstant hp2 hp3 v w lam m * ‖(u : L2AsTorus m q)‖ := by
  revert u
  rw [periodicHamiltonian_eq_add]
  intro u
  let T := freeKineticOp m q
  let V := periodicPotentialOp hp2 hp3 v w lam m q
  let x : T.domain := ⟨u,u.property.1⟩
  let y : V.domain := ⟨u,u.property.2⟩
  have h := (periodicPotentialOp_relativeBound hp2 hp3 v w lam hlam m q (by norm_num : 0 < (1/2:ℝ))).norm_apply_le x
  change ‖V y‖ ≤ periodicGraphConstant hp2 hp3 v w lam m * ‖(u : L2AsTorus m q)‖ + 1/2 * ‖T x‖ at h
  refine ⟨u.property.1, ?_⟩
  change _ ≤ ‖T x + V y‖ ∧ ‖T x + V y‖ ≤ _
  constructor
  · have hrev := norm_sub_le (T x + V y) (V y)
    rw [add_sub_cancel_right] at hrev
    linarith
  · linarith [norm_add_le (T x) (V y)]

end PhysicalHamiltonian

section ScalarMultiplier

private def scalarSpinMap : ℂ ≃ₗᵢ[ℂ] SpinSpace 2 1 := (singletonPiL2 (ι := Fin 2 → Fin 1) (E := ℂ)).symm

private def embedScalarWave : L2ScalarTorus2 →L[ℂ] L2Torus3N 2 1 :=
  scalarSpinMap.toContinuousLinearMap.compLpL 2 (lebesgueTorus3N 2)

private theorem embedScalarWave_ae (x : L2ScalarTorus2) :
    ⇑(embedScalarWave x) =ᵐ[lebesgueTorus3N 2] fun X => scalarSpinMap (x X) :=
  scalarSpinMap.toContinuousLinearMap.coeFn_compLp x

private theorem scalarSpinNorm (x : L2ScalarTorus2) : ‖embedScalarWave x‖ = ‖x‖ := by
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [embedScalarWave_ae x] with X hx using hx ▸ scalarSpinMap.norm_map _

private theorem embedScalarWave_coeff (x : L2ScalarTorus2) (k : TorusMode 2) :
    physicalFourierCoeff k (embedScalarWave x) = scalarSpinMap (scalarFourierTorus2 x k) := by
  let B : HilbertBasis (TorusMode 2) ℂ (Lp ℂ 2 (haarTorus3N 2)) := TauCeti.piHilbertBasis (fun _ : Fin 2 => char3HilbertBasis)
  let hμ : lebesgueTorus3N 2 = (haarTorus3N 2).withDensity (fun _ => ENNReal.ofReal (torusVol^2)) := by
    rw [lebesgueTorus3N_eq_smul_haarTorus3N, withDensity_const, ENNReal.ofReal_pow torusVol_pos.le]
  let e := physicalHaarTransport (H := ℂ) _ _ (pow_pos torusVol_pos 2) _ hμ
  have unit (l : TorusMode 2) (a : ℂ) :
      embedScalarWave (scalarFourierTorus2.symm (lp.single 2 l a)) = spinFourierMode l (scalarSpinMap a) := by
    let z := scalarFourierTorus2.symm (lp.single 2 l a)
    have hz : e z = a • B l := by
      change e (e.symm (B.repr.symm _)) = _
      rw [e.apply_symm_apply, ← B.repr_symm_single l, ← map_smul, ← lp.single_smul]
      simp
    have he := physicalHaarTransport_ae _ _ (pow_pos torusVol_pos 2) _ hμ z
    change ⇑(e z) =ᵐ[_] _ at he
    rw [hz] at he
    have hz' : ⇑z =ᵐ[lebesgueTorus3N 2] fun X => (Real.sqrt (torusVol^2))⁻¹ • (characterN l X * a) := by
      apply (show lebesgueTorus3N 2 ≪ haarTorus3N 2 by rw [lebesgueTorus3N_eq_smul_haarTorus3N]; exact Measure.smul_absolutelyContinuous).ae_le
      filter_upwards [he, Lp.coeFn_smul a (B l), basisCharacterN_ae l] with X h1 h2 h3
      rw [← inv_smul_smul₀ (Real.sqrt_pos.mpr (pow_pos torusVol_pos 2)).ne' (z X), ← h1, h2]
      change _ • (a * B l X) = _
      rw [show B l X = characterN l X from h3, mul_comm]
    apply Lp.ext
    filter_upwards [embedScalarWave_ae z, hz', spinFourierMode_ae l (scalarSpinMap a)] with X h1 h2 h3
    rw [h1, h2, h3, ← Complex.coe_smul, map_smul, ← smul_eq_mul, map_smul, Complex.coe_smul]
  have h := scalarFourierTorus2.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (scalarFourierTorus2 x))
  change HasSum _ (scalarFourierTorus2.symm (scalarFourierTorus2 x)) at h
  rw [scalarFourierTorus2.symm_apply_apply] at h
  apply (((physicalFourierCoeff k).comp embedScalarWave).hasSum h).unique
  apply (hasSum_ite_eq k (scalarSpinMap (scalarFourierTorus2 x k))).congr_fun
  intro l
  change physicalFourierCoeff k (embedScalarWave (scalarFourierTorus2.symm _)) = (if l = k then _ else _)
  rw [unit, coeff_spinFourierMode]
  by_cases h : l = k
  · subst l; simp
  · simp [h, Ne.symm h]

private theorem scalarKinetic_graph_embed (x : scalarTwoBodyKinetic.domain) :
    (embedScalarWave (x : L2ScalarTorus2), embedScalarWave (scalarTwoBodyKinetic x)) ∈ (spinKinetic 2 1).graph := by
  have h (k : TorusMode 2) : scalarFourierTorus2 (scalarTwoBodyKinetic x) k =
      ((torusFreqSq k / 2 : ℝ) : ℂ) * scalarFourierTorus2 (x : L2ScalarTorus2) k := by
    have hh := LinearPMap.unitaryConj_apply scalarFourierTorus2.symm
      (Diagonal.diagOp (fun k : TorusMode 2 => torusFreqSq k / 2)) x
    have hh' := congrArg (fun y : L2ScalarTorus2 => scalarFourierTorus2 y k) hh
    simp only [scalarFourierTorus2.apply_symm_apply] at hh'
    exact hh'
  have hy (k : TorusMode 2) : physicalFourierCoeff k (embedScalarWave (scalarTwoBodyKinetic x)) =
      ((torusFreqSq k / 2 : ℝ) : ℂ) • physicalFourierCoeff k (embedScalarWave (x : L2ScalarTorus2)) := by
    rw [embedScalarWave_coeff, embedScalarWave_coeff, h, ← smul_eq_mul, map_smul]
  have hm := (spinKinetic_mem_iff_fourier _).mpr ⟨_,hy⟩
  apply (LinearPMap.image_iff (f := spinKinetic 2 1) hm).mp
  apply (physicalFourierEquiv 2 1).injective
  exact Subtype.ext (funext fun k => (hy k).trans (spinKinetic_fourierCoeff ⟨_,hm⟩ k).symm)

private theorem eLpNorm_scalarSpin_mul (z : Torus3N 2 → ℂ) (hz : AEStronglyMeasurable z (lebesgueTorus3N 2))
    (x : L2ScalarTorus2) : eLpNorm (fun X => z X • embedScalarWave x X) 2 (lebesgueTorus3N 2) =
      eLpNorm (fun X => z X * x X) 2 (lebesgueTorus3N 2) := by
  apply eLpNorm_congr_norm_ae (hz.smul (Lp.aestronglyMeasurable _)) (hz.mul (Lp.aestronglyMeasurable _))
  filter_upwards [embedScalarWave_ae x] with X hX
  change ‖z X • embedScalarWave x X‖ = ‖z X * x X‖
  rw [hX, norm_smul, norm_mul, LinearIsometryEquiv.norm_map]

private theorem scalar_multiplier_transfer (z : Torus3N 2 → ℂ)
    (hz : AEStronglyMeasurable z (lebesgueTorus3N 2)) (x : scalarTwoBodyKinetic.domain)
    {C : ℝ} (h : MemLp (fun X => z X • embedScalarWave (x : L2ScalarTorus2) X) 2 (lebesgueTorus3N 2) ∧
      lpNorm (fun X => z X • embedScalarWave (x : L2ScalarTorus2) X) 2 (lebesgueTorus3N 2) ≤ C) :
    MemLp (fun X => z X * (x : L2ScalarTorus2) X) 2 (lebesgueTorus3N 2) ∧
      lpNorm (fun X => z X * (x : L2ScalarTorus2) X) 2 (lebesgueTorus3N 2) ≤ C := by
  have he := eLpNorm_scalarSpin_mul z hz (x : L2ScalarTorus2)
  exact ⟨he.ge.trans_lt h.1,(congrArg ENNReal.toReal he).ge.trans h.2⟩

private theorem scalar_graph_multiplier_bound (z : Torus3N 2 → ℂ)
    (hz : AEStronglyMeasurable z (lebesgueTorus3N 2)) (x : scalarTwoBodyKinetic.domain)
    {ε b : ℝ} (h : ∀ v : H2Torus3N 2 1,
      let y := H2Torus3N.toL2 (N := 2) (q := 1) v
      let h' := (spinKinetic_mem_iff_H2 y).mpr ⟨v,rfl⟩
      let f := fun X => z X • y X
      MemLp f 2 (lebesgueTorus3N 2) ∧ lpNorm f 2 (lebesgueTorus3N 2) ≤
        ε * ‖y + spinKinetic 2 1 ⟨y,h'⟩‖ + b * ‖y‖) :
    MemLp (fun X => z X * (x : L2ScalarTorus2) X) 2 (lebesgueTorus3N 2) ∧
      lpNorm (fun X => z X * (x : L2ScalarTorus2) X) 2 (lebesgueTorus3N 2) ≤
        ε * ‖(x : L2ScalarTorus2) + scalarTwoBodyKinetic x‖ + b * ‖(x : L2ScalarTorus2)‖ := by
  have hg := scalarKinetic_graph_embed x
  obtain ⟨v,hv⟩ := (spinKinetic_mem_iff_H2 _).mp (LinearPMap.mem_domain_of_mem_graph hg)
  have ht := (spinKinetic 2 1).mem_graph_snd_inj ((spinKinetic 2 1).mem_graph
    ⟨_,(spinKinetic_mem_iff_H2 _).mpr ⟨v,rfl⟩⟩) hg hv
  have h' := h v
  dsimp only at h'
  rw [ht,hv,← map_add,scalarSpinNorm,scalarSpinNorm] at h'
  exact scalar_multiplier_transfer z hz x h'

theorem H2ScalarTorus2.multiplier_H74_bound (j : Fin 2) (z : Lp ℂ 2 lebesgueTorus3)
    (u : H2ScalarTorus2) {ε : ℝ} (hε : 0 < ε) :
    let x := H2ScalarTorus2.toL2 u
    let hx := (scalarTwoBodyKinetic_mem_iff x).mpr ⟨u,rfl⟩
    let f := fun X : Torus3N 2 => z (X j) * x X
    MemLp f 2 (lebesgueTorus3N 2) ∧ lpNorm f 2 (lebesgueTorus3N 2) ≤
      ε * ‖x + scalarTwoBodyKinetic ⟨x,hx⟩‖ + H74MultiplierConstant * ε⁻¹^7 * ‖z‖^8 * ‖x‖ := by
  intro x hx f
  exact scalar_graph_multiplier_bound _ ((Lp.aestronglyMeasurable z).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => lebesgueTorus3) j)) ⟨x,hx⟩ (fun v =>
      FormalChemPDE.Periodic.multiplier_H74_bound j z v hε)

theorem H2ScalarTorus2.pair_multiplier_H74_bound (i j : Fin 2) (hij : i ≠ j) (z : Lp ℂ 2 lebesgueTorus3)
    (u : H2ScalarTorus2) {ε : ℝ} (hε : 0 < ε) :
    let x := H2ScalarTorus2.toL2 u
    let hx := (scalarTwoBodyKinetic_mem_iff x).mpr ⟨u,rfl⟩
    let f := fun X : Torus3N 2 => z (X i - X j) * x X
    MemLp f 2 (lebesgueTorus3N 2) ∧ lpNorm f 2 (lebesgueTorus3N 2) ≤
      ε * ‖x + scalarTwoBodyKinetic ⟨x,hx⟩‖ + H74MultiplierConstant * ε⁻¹^7 * ‖z‖^8 * ‖x‖ := by
  intro x hx f
  exact scalar_graph_multiplier_bound _ ((Lp.aestronglyMeasurable z).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_pairDifference i j hij)) ⟨x,hx⟩ (fun v =>
      FormalChemPDE.Periodic.pair_multiplier_H74_bound i j hij z v hε)

end ScalarMultiplier

section ScalarHamiltonian

variable {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)

include hlam in
private theorem scalarPotential_relativeBound {ε : ℝ} (hε : 0 < ε) :
    let V := potentialMultiplication (E := ℂ) (lebesgueTorus3N 2)
      (fun X => (configurationPotential v.val w.pot lam X : ℂ))
    V.IsRelativelyBounded scalarTwoBodyKinetic (configurationGraphConstant 2 lam (potentialSize hp2 hp3 v w) ε) ε := by
  intro V
  let μ := lebesgueTorus3N 2
  let Z (X : Torus3N 2) : ℂ := configurationPotential v.val w.pot lam X
  let U := potentialMultiplication (E := SpinSpace 2 1) μ Z
  have hz : Measurable Z := by
    have hv := (Lp.stronglyMeasurable v.val).measurable
    have hw := w.measurable
    dsimp only [Z, configurationPotential]
    fun_prop
  let C := configurationGraphConstant 2 lam (potentialSize hp2 hp3 v w) ε
  have hs := spinPotential_relativeBound hp2 hp3 v w lam hlam 2 1 hε
  have hbound (x : scalarTwoBodyKinetic.domain) :
      MemLp (fun X => Z X * (x : L2ScalarTorus2) X) 2 μ ∧
        lpNorm (fun X => Z X * (x : L2ScalarTorus2) X) 2 μ ≤ C * ‖(x : L2ScalarTorus2)‖ + ε * ‖scalarTwoBodyKinetic x‖ := by
    have hg := scalarKinetic_graph_embed x
    let y : (spinKinetic 2 1).domain := ⟨_,LinearPMap.mem_domain_of_mem_graph hg⟩
    let y' : U.domain := ⟨y,hs.domain_le y.property⟩
    have ht : spinKinetic 2 1 y = embedScalarWave (scalarTwoBodyKinetic x) :=
      (spinKinetic 2 1).mem_graph_snd_inj ((spinKinetic 2 1).mem_graph y) hg rfl
    have he := potentialMultiplication_apply_ae μ Z y'
    have hb := hs.norm_apply_le y
    change ‖U y'‖ ≤ C * ‖embedScalarWave (x : L2ScalarTorus2)‖ + ε * ‖spinKinetic 2 1 y‖ at hb
    rw [ht,scalarSpinNorm,scalarSpinNorm] at hb
    apply scalar_multiplier_transfer Z hz.aestronglyMeasurable x
    exact ⟨(Lp.memLp (U y')).ae_eq he, (congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) he)).ge.trans hb⟩
  have hd : scalarTwoBodyKinetic.domain ≤ V.domain := fun x hx => (potentialMultiplication_mem_iff _ _ x).mpr (hbound ⟨x,hx⟩).1
  refine ⟨hd,fun x => ?_⟩
  have hh := potentialMultiplication_apply_ae μ Z (⟨x,hd x.property⟩ : V.domain)
  exact (congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) hh)).le.trans (hbound x).2

theorem periodicScalarTwoBodyHamiltonian_isSelfAdjoint :
    IsSelfAdjoint (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam) :=
  scalarTwoBodyKinetic_isSelfAdjoint.add_of_isRelativelyBounded
    (potentialMultiplication_isFormalAdjoint _ _)
    (scalarPotential_relativeBound hp2 hp3 v w lam hlam (by norm_num : 0 < (1/2 : ℝ))) (by norm_num)

theorem periodicScalarTwoBodyHamiltonian_domain_eq_H2 (x : L2ScalarTorus2) :
    x ∈ (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).domain ↔
      x ∈ Set.range H2ScalarTorus2.toL2 := by
  rw [periodicScalarTwoBodyHamiltonian, (scalarPotential_relativeBound hp2 hp3 v w lam hlam zero_lt_one).domain_add]
  exact scalarTwoBodyKinetic_mem_iff x

end ScalarHamiltonian

theorem configurationGraphConstant_le_polynomial (m : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) {ε : ℝ} (hε : 0 ≤ ε) :
    configurationGraphConstant m lam (potentialSize hp2 hp3 v w) ε ≤
      configurationGraphConstant m lam (‖externalL2Inclusion hp2‖ + ‖complexPairL2 w‖) ε * (1 + ‖v‖)^8 := by
  let N := configurationMultiplicity m lam
  have hN : 0 ≤ N := configurationMultiplicity_nonneg m hlam
  let δ := ε / (1 + N)
  have hδ : 0 ≤ δ := div_nonneg hε (by linarith)
  let K := ‖externalL2Inclusion hp2‖ + ‖complexPairL2 w‖
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hZ : potentialSize hp2 hp3 v w ≤ K * (1 + ‖v‖) := by
    unfold potentialSize
    dsimp only [K]
    nlinarith [norm_nonneg (externalL2Inclusion hp2), mul_nonneg (norm_nonneg (complexPairL2 w)) (norm_nonneg v)]
  let A := H74MultiplierConstant * δ⁻¹^7
  have hA : 0 ≤ A := by dsimp only [A,H74MultiplierConstant]; positivity
  change N * (δ + A * (potentialSize hp2 hp3 v w)^8) ≤ N * (δ + A * K^8) * (1+‖v‖)^8
  have hZ0 : 0 ≤ potentialSize hp2 hp3 v w := by unfold potentialSize; positivity
  have hp := pow_le_pow_left₀ hZ0 hZ 8
  rw [mul_pow] at hp
  have h1 : 1 ≤ (1+‖v‖)^8 := one_le_pow₀ (by linarith [norm_nonneg v])
  calc _ ≤ N * (δ * (1+‖v‖)^8 + A * (K^8 * (1+‖v‖)^8)) := by
            apply mul_le_mul_of_nonneg_left _ hN
            exact add_le_add (le_mul_of_one_le_right hδ h1) (mul_le_mul_of_nonneg_left hp hA)
       _ = _ := by ring

theorem periodicGraphConstant_le_polynomial (m : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :
    periodicGraphConstant hp2 hp3 v w lam m ≤
      configurationGraphConstant m lam (‖externalL2Inclusion hp2‖ + ‖complexPairL2 w‖) (1/2) * (1 + ‖v‖)^8 :=
  configurationGraphConstant_le_polynomial m hp2 hp3 w lam hlam v (by norm_num)

section DirectionalHardy

open Filter Topology

private def normalizedCharH1 (k : Fin 3 → ℤ) (a : ℂ) : PeriodicH1 ℂ := by
  let U := (lebesgueToHaarSingle ℂ).trans (parsevalEquivTorus3 ℂ)
  let f := U.symm (lp.single 2 k a)
  let d (b : Fin 3) := Complex.I * (k b : ℂ)
  refine ⟨WithLp.toLp 2 (f, WithLp.toLp 2 fun b => d b • f), ?_⟩
  simp only [firstDerivativeGraph, ClosedSubmodule.mem_iInf]
  intro l b
  change normalizedFourierCoeff ℂ l (d b • f) -
    (Complex.I * (l b : ℂ)) • normalizedFourierCoeff ℂ l f = 0
  have hc : normalizedFourierCoeff ℂ l f = (lp.single 2 k a : FourierL2 ℂ) l := by
    change U (U.symm _) l = _
    rw [U.apply_symm_apply]
  rw [map_smul, hc]
  by_cases h : l = k
  · subst l
    exact sub_self _
  · simp [h]

private theorem normalizedCharH1_ae (k : Fin 3 → ℤ) (a : ℂ) :
    ⇑(normalizedCharH1 k a).toL2 =ᵐ[lebesgueTorus3] fun x =>
      (Real.sqrt torusVol)⁻¹ • (char3 k x * a) := by
  apply Measure.ae_smul_measure (μ := haarTorus3)
  let z := (normalizedCharH1 k a).toL2
  have he : lebesgueToHaarSingle ℂ z = smulCharLp k a :=
    ((lebesgueToHaarSingle ℂ).apply_symm_apply _).trans (parsevalEquivTorus3_symm_single k a)
  have h := lebesgueToHaarSingle_ae z
  rw [he] at h
  filter_upwards [h, coeFn_smulCharLp k a] with x hx hy
  change z x = _
  rw [← show smulCharLp k a x = char3 k x * a from hy, hx, inv_smul_smul₀ (Real.sqrt_pos.mpr torusVol_pos).ne']

private theorem charH1_exists (k : Fin 3 → ℤ) (a : ℂ) :
    ∃ u : PeriodicH1 ℂ,
      (⇑u.toL2 =ᵐ[lebesgueTorus3] fun x => char3 k x * a) ∧
      ∀ b : Fin 3, ⇑(u.d1 b) =ᵐ[lebesgueTorus3] fun x => char3 k x * (Complex.I * (k b : ℂ) * a) := by
  let c : ℂ := Real.sqrt torusVol
  let v := normalizedCharH1 k a
  let u := c • v
  have hc : Real.sqrt torusVol ≠ 0 := (Real.sqrt_pos.mpr torusVol_pos).ne'
  have he : ⇑(PeriodicH1.toL2 u) =ᵐ[lebesgueTorus3] fun x => char3 k x * a := by
    change ⇑(PeriodicH1.toL2 (c • v)) =ᵐ[_] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c v.toL2, normalizedCharH1_ae k a] with x hx hy
    rw [hx]
    change c • v.toL2 x = _
    rw [show v.toL2 x = _ from hy, ← Complex.coe_smul, Complex.ofReal_inv]
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hc) _
  refine ⟨u,he,fun b => ?_⟩
  have hd : u.d1 b = (Complex.I * (k b : ℂ)) • u.toL2 := by
    change PeriodicH1.d1 b (c • v) = _ • PeriodicH1.toL2 (c • v)
    rw [map_smul, map_smul, smul_comm]
    rfl
  rw [hd]
  filter_upwards [he, Lp.coeFn_smul (Complex.I * (k b : ℂ)) u.toL2] with x hx h'
  rw [h']
  change (Complex.I * (k b : ℂ)) * u.toL2 x = _
  rw [hx]; ring

private theorem hardy_poly_haar {ι : Type*} (S : Finset ι) (k : ι → Fin 3 → ℤ) (c : ι → ℂ)
    (w : AdmissiblePairInteraction) {a : ℝ}
    (hw : ∀ u : PeriodicH1 ℂ, Integrable (fun x => w.shifted x^2 * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, w.shifted x^2 * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤ a^2 * (‖u.toL2‖^2 + ∑ b, ‖u.d1 b‖^2)) :
    let P := fun x => ∑ l ∈ S, char3 (k l) x * c l
    let D := fun (b : Fin 3) x => ∑ l ∈ S, char3 (k l) x * (Complex.I * (k l b : ℂ) * c l)
    Integrable (fun x => w.shifted x^2 * ‖P x‖^2) haarTorus3 ∧
      (∫ x, w.shifted x^2 * ‖P x‖^2 ∂haarTorus3) ≤ a^2 *
        ((∫ x, ‖P x‖^2 ∂haarTorus3) + ∑ b, ∫ x, ‖D b x‖^2 ∂haarTorus3) := by
  intro P D
  choose u hu hd using fun l => charH1_exists (k l) (c l)
  let v := ∑ l ∈ S, u l
  have hv : ⇑v.toL2 =ᵐ[lebesgueTorus3] P := by
    change ⇑(PeriodicH1.toL2 (∑ l ∈ S,u l)) =ᵐ[_] _
    rw [map_sum]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [(ae_ball_iff (Finset.countable_toSet S)).mpr (fun l _ => hu l)] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun l hl => hx l hl)
  have hvd (b : Fin 3) : ⇑(v.d1 b) =ᵐ[lebesgueTorus3] D b := by
    change ⇑(PeriodicH1.d1 b (∑ l ∈ S,u l)) =ᵐ[_] _
    rw [map_sum]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [(ae_ball_iff (Finset.countable_toSet S)).mpr (fun l _ => hd l b)] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun l hl => hx l hl)
  have he : (fun x => w.shifted x^2 * ‖v.toL2 x‖^2) =ᵐ[lebesgueTorus3] fun x => w.shifted x^2 * ‖P x‖^2 := by
    filter_upwards [hv] with x hx using by rw [hx]
  obtain ⟨hi,hb⟩ := hw v
  have val (f : Lp ℂ 2 lebesgueTorus3) (g : Torus3 → ℂ) (h : ⇑f =ᵐ[lebesgueTorus3] g) :
      ‖f‖^2 = torusVol * ∫ x, ‖g x‖^2 ∂haarTorus3 := by
    have heq : (fun x => ‖f x‖^2) =ᵐ[lebesgueTorus3] fun x => ‖g x‖^2 := h.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx
    rw [← integral_sq_norm_complexLp2, integral_congr_ae heq, lebesgueTorus3,
      integral_smul_measure, ENNReal.toReal_ofReal torusVol_pos.le, smul_eq_mul]
  rw [integral_congr_ae he, val _ _ hv, Finset.sum_congr rfl (fun b _ => val _ _ (hvd b)), ← Finset.mul_sum,
    lebesgueTorus3, integral_smul_measure, ENNReal.toReal_ofReal torusVol_pos.le, smul_eq_mul] at hb
  refine ⟨(hi.congr he).mono_measure haarTorus3_le_lebesgueTorus3CZ, ?_⟩
  apply (mul_le_mul_iff_right₀ torusVol_pos).mp
  calc torusVol * _ ≤ _ := hb
       _ = _ := by ring

private theorem hardy_poly_spin_haar {ι : Type*} {m q : ℕ} (s : Finset ι) (k : ι → Fin 3 → ℤ)
    (c : ι → SpinSpace m q) (w : AdmissiblePairInteraction) {a : ℝ}
    (hw : ∀ u : PeriodicH1 ℂ, Integrable (fun x => w.shifted x^2 * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, w.shifted x^2 * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤ a^2 * (‖u.toL2‖^2 + ∑ b, ‖u.d1 b‖^2)) :
    let P := fun x => ∑ l ∈ s, char3 (k l) x • c l
    let D := fun (b : Fin 3) x => ∑ l ∈ s, char3 (k l) x • ((Complex.I * (k l b : ℂ)) • c l)
    (∫ x, w.shifted x^2 * ‖P x‖^2 ∂haarTorus3) ≤ a^2 *
        ((∫ x, ‖P x‖^2 ∂haarTorus3) + ∑ b, ∫ x, ‖D b x‖^2 ∂haarTorus3) := by
  intro P D
  let p (σ : Fin m → Fin q) (x : Torus3) := ∑ l ∈ s, char3 (k l) x * c l σ
  let d (σ : Fin m → Fin q) (b : Fin 3) (x : Torus3) :=
    ∑ l ∈ s, char3 (k l) x * (Complex.I * (k l b : ℂ) * c l σ)
  have hp (x) : ‖P x‖^2 = ∑ σ, ‖p σ x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [P, p, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hd b x : ‖D b x‖^2 = ∑ σ, ‖d σ b x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [D, d, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hσ (σ : Fin m → Fin q) := hardy_poly_haar s k (fun l => c l σ) w hw
  have hpi (σ) : Integrable (fun x => ‖p σ x‖^2) haarTorus3 :=
    (show Continuous (fun x => ‖p σ x‖^2) from (continuous_finsetSum s (fun l _ => (continuous_char3 _).mul continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdi (σ b) : Integrable (fun x => ‖d σ b x‖^2) haarTorus3 :=
    (show Continuous (fun x => ‖d σ b x‖^2) from (continuous_finsetSum s (fun l _ => (continuous_char3 _).mul continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [hp, hd, Finset.mul_sum]
  rw [integral_finsetSum _ (fun σ _ => (hσ σ).1), integral_finsetSum _ (fun σ _ => hpi σ)]
  simp_rw [integral_finsetSum _ (fun σ _ => hdi σ _)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ => (hσ σ).2

private theorem manyPoly_integral_sq {m q : ℕ} (S : Finset (TorusMode m)) (c : TorusMode m → SpinSpace m q) :
    (∫ X, ‖manyPoly S c X‖^2 ∂haarTorus3N m) = ∑ k ∈ S, ‖c k‖^2 := by
  rw [← spectatorPolynomial_norm, ← integral_sq_norm_complexLp2]
  apply integral_congr_ae
  filter_upwards [spectatorPolynomial_ae S c] with X h using congrArg (fun y => ‖y‖^2) h.symm
private theorem hardy_manyPoly_slice {n q : ℕ} (j : Fin (n+1)) (i : Fin n) (Y : Torus3N n)
    (S : Finset (TorusMode (n+1))) (c : TorusMode (n+1) → SpinSpace (n+1) q)
    (w : AdmissiblePairInteraction) {a : ℝ}
    (hw : ∀ u : PeriodicH1 ℂ, Integrable (fun x => w.shifted x^2 * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, w.shifted x^2 * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤ a^2 * (‖u.toL2‖^2 + ∑ b, ‖u.d1 b‖^2)) :
    let X := fun t : Torus3 => j.insertNth (α := fun _ => Torus3) t Y
    let d := fun (b : Fin 3) (k : TorusMode (n+1)) => (Complex.I * (k j b : ℂ)) • c k
    (∫ t, w.shifted (Y i - t)^2 * ‖manyPoly S c (X t)‖^2 ∂haarTorus3) ≤
      a^2 * ((∫ t, ‖manyPoly S c (X t)‖^2 ∂haarTorus3) +
        ∑ b, ∫ t, ‖manyPoly S (d b) (X t)‖^2 ∂haarTorus3) := by
  intro X d
  let : haarTorus3.IsAddRightInvariant := by unfold haarTorus3; infer_instance
  let Z := X (Y i)
  have hc (t : Torus3) (k : TorusMode (n+1)) :
      characterN k (X (t + Y i)) = char3 (k j) t * characterN k Z := by
    have hbase : X (t + Y i) = Pi.single j t + Z := by
      funext l
      apply j.forall_iff_succAbove.mpr _ l
      exact ⟨by simp [X,Z], fun r => by simp [X,Z,j.succAbove_ne r]⟩
    rw [hbase, characterN_add_argument]
    congr 1
    unfold characterN
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _) (fun l _ hl => by simp [hl, char3])]
    simp
  let c' k := characterN k Z • c k
  have hv t : manyPoly S c (X (t + Y i)) = ∑ k ∈ S, char3 (k j) t • c' k := by
    simp only [manyPoly, hc, mul_smul, c']
  have hd b t : manyPoly S (d b) (X (t + Y i)) =
      ∑ k ∈ S, char3 (k j) t • ((Complex.I * (k j b : ℂ)) • c' k) := by
    simp only [manyPoly, d, c', hc, mul_smul]
    exact Finset.sum_congr rfl fun k _ => by simp only [← mul_smul]; congr 1; ring
  have hw' t : w.shifted (Y i - (t + Y i)) = w.shifted t := by
    rw [show Y i - (t + Y i) = -t by abel, AdmissiblePairInteraction.shifted, w.even]
    rfl
  have transI (f : Torus3 → ℝ) : (∫ t, f (t + Y i) ∂haarTorus3) = ∫ t, f t ∂haarTorus3 :=
    integral_add_right_eq_self f (Y i)
  have hval := transI (fun t => ‖manyPoly S c (X t)‖^2)
  have hder (b : Fin 3) := transI (fun t => ‖manyPoly S (d b) (X t)‖^2)
  have hpot := transI (fun t => w.shifted (Y i - t)^2 * ‖manyPoly S c (X t)‖^2)
  simp only [hw',hv] at hpot
  simp only [hv] at hval
  simp only [hd] at hder
  rw [← hpot, ← hval, Finset.sum_congr rfl (fun b _ => (hder b).symm)]
  exact hardy_poly_spin_haar S (fun k => k j) c' w hw

private theorem hardy_manyPoly_integral {m q : ℕ} (i j : Fin m) (hij : i ≠ j)
    (S : Finset (TorusMode m)) (c : TorusMode m → SpinSpace m q) (w : AdmissiblePairInteraction) {a : ℝ}
    (hw : ∀ u : PeriodicH1 ℂ, Integrable (fun x => w.shifted x^2 * ‖u.toL2 x‖^2) lebesgueTorus3 ∧
      (∫ x, w.shifted x^2 * ‖u.toL2 x‖^2 ∂lebesgueTorus3) ≤ a^2 * (‖u.toL2‖^2 + ∑ b, ‖u.d1 b‖^2)) :
    let μ := haarTorus3N m
    let f := fun X => w.shifted (X i - X j)^2 * ‖manyPoly S c X‖^2
    Integrable f μ ∧ (∫ X, f X ∂μ) ≤ a^2 *
      ((∑ k ∈ S, ‖c k‖^2) + ∑ b : Fin 3, ∑ k ∈ S, ‖(Complex.I * (k j b : ℂ)) • c k‖^2) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hij
    intro μ f
    let e := (torusSplit j).trans MeasurableEquiv.prodComm
    have he : MeasurePreserving e μ ((haarTorus3N n).prod haarTorus3) :=
      Measure.measurePreserving_swap.comp (measurePreserving_torusSplit_haar j)
    let W (X : Torus3N (n+1)) := w.shifted (X (j.succAbove l) - X j)
    have hW : MemLp W 2 μ := by
      have h := (w.pot_memLp one_le_two (by norm_num : (2:ℝ≥0∞)<3)).sub (memLp_const w.lowerBound)
      have hmu : lebesgueTorus3N (n+1) = (ENNReal.ofReal torusVol ^ (n+1)) • μ :=
        lebesgueTorus3N_eq_smul_haarTorus3N _
      have heval := measurePreserving_eval (fun _ : Fin (n+1) => haarTorus3) (j.succAbove l)
      let sh (X : Torus3N (n+1)) := Function.update X (j.succAbove l) (X (j.succAbove l) - X j)
      have hp : MeasurePreserving sh μ μ := by
        have hp' := measurePreserving_torusPairShear (j.succAbove l) j hij
        refine ⟨hp'.measurable, ?_⟩
        have hh := hp'.map_eq
        rw [hmu, Measure.map_smul _ (hp'.measurable.aemeasurable (μ := μ))] at hh
        let C := ENNReal.ofReal torusVol ^ (n+1)
        have hC : C ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr torusVol_pos).ne'
        have hfin : C ≠ ⊤ := by dsimp [C]; finiteness
        have h := congrArg (fun M : Measure (Torus3N (n+1)) => C⁻¹ • M) hh
        change C⁻¹ • (C • μ.map sh) = C⁻¹ • (C • μ) at h
        simpa only [smul_smul, ENNReal.inv_mul_cancel hC hfin, one_smul] using h
      have hg := (h.mono_measure haarTorus3_le_lebesgueTorus3CZ).comp_measurePreserving (heval.comp hp)
      simpa only [W, sh, Function.comp_def, Function.eval, Function.update_self,
        AdmissiblePairInteraction.shifted, Pi.sub_apply] using hg
    have hi : Integrable f μ := by
      have hW2 := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
      have hW' : Integrable (fun X => W X^2) μ := by simpa [Real.norm_eq_abs, sq_abs] using hW2
      let P : C(Torus3N (n+1), SpinSpace (n+1) q) := ⟨_,continuous_manyPoly S c⟩
      exact hW'.mul_bdd (P.continuous.norm.pow 2).aestronglyMeasurable (.of_forall fun X => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_coe_le_norm X) 2)
    refine ⟨hi, ?_⟩
    let d (b : Fin 3) (k : TorusMode (n+1)) := (Complex.I * (k j b : ℂ)) • c k
    let F (g : TorusMode (n+1) → SpinSpace (n+1) q) (X : Torus3N (n+1)) := ‖manyPoly S g X‖^2
    have hI g : Integrable (F g) μ := ((continuous_manyPoly S g).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    let row (g : Torus3N (n+1) → ℝ) (Y : Torus3N n) := ∫ t, g (e.symm (Y,t)) ∂haarTorus3
    have hprod (g : Torus3N (n+1) → ℝ) (hg : Integrable g μ) :
        Integrable (row g) (haarTorus3N n) ∧ (∫ Y, row g Y ∂haarTorus3N n) = ∫ X, g X ∂μ := by
      have hgi := he.symm.integrable_comp_of_integrable hg
      exact ⟨hgi.integral_prod_left, (integral_prod _ hgi).symm.trans (he.symm.integral_comp' g)⟩
    have hpoint (Y : Torus3N n) : row f Y ≤ a^2 * (row (F c) Y + ∑ b, row (F (d b)) Y) := by
      have hh := hardy_manyPoly_slice j l Y S c w hw
      have he' (t : Torus3) : e.symm (Y,t) = j.insertNth (α := fun _ => Torus3) t Y := rfl
      simp only [row, f, F, he', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact hh
    rw [← (hprod f hi).2]
    refine (integral_mono (hprod f hi).1 (((hprod (F c) (hI c)).1.add
      (integrable_finsetSum _ (fun b _ => (hprod (F (d b)) (hI _)).1))).const_mul (a^2)) hpoint).trans_eq ?_
    rw [integral_const_mul, integral_add' (hprod _ (hI c)).1 (integrable_finsetSum Finset.univ (fun b _ => (hprod _ (hI (d b))).1)),
      integral_finsetSum _ (fun b _ => (hprod _ (hI (d b))).1), (hprod _ (hI c)).2]
    simp only [fun g => (hprod _ (hI g)).2, F, μ, manyPoly_integral_sq, d]

theorem periodic_pair_bound_8A3 (w : AdmissiblePairInteraction) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {m q : ℕ} (i j : Fin m), i ≠ j → ∀ u : H1Torus3N m q,
      let x := H1Torus3N.toL2 (N := m) (q := q) u
      let f := fun X : Torus3N m => (w.shifted (X i - X j) : ℂ) • x X
      MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤
        a * Real.sqrt (‖x‖^2 + ∑ b : Fin 3, ‖H1Torus3N.d1 (q := q) j b u‖^2) := by
  obtain ⟨a,ha,hw⟩ := w.shifted_hardy_estimates
  refine ⟨a,ha,?_⟩
  intro m q i j hij u x f
  let μ := haarTorus3N m
  let U := lebesgueToHaarL2Equiv m q x
  let d (b : Fin 3) := H1Torus3N.d1 (q := q) j b u
  let E := ‖x‖^2 + ∑ b, ‖d b‖^2
  have hE : 0 ≤ E := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let W (X : Torus3N m) : ℂ := w.shifted (X i - X j)
  have hW : Measurable W := Complex.continuous_ofReal.measurable.comp
    ((w.measurable.sub measurable_const).comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
  let c (k : TorusMode m) := physicalFourierCoeff k x
  have hb (S : Finset (TorusMode m)) : eLpNorm (fun X => W X • manyPoly S c X) 2 μ ≤
      ENNReal.ofReal (a * Real.sqrt E) := by
    obtain ⟨hI,hB⟩ := hardy_manyPoly_integral i j hij S c w hw
    let F (X : Torus3N m) := W X • manyPoly S c X
    have hnorm X : ‖F X‖^2 = w.shifted (X i - X j)^2 * ‖manyPoly S c X‖^2 := by
      simp [F, W, norm_smul, mul_pow, Real.norm_eq_abs]
    have hM : MemLp F 2 μ := (memLp_two_iff_integrable_sq_norm
      (hW.aestronglyMeasurable.smul (continuous_manyPoly S c).aestronglyMeasurable)).mpr
        (hI.congr (.of_forall fun X => (hnorm X).symm))
    let z := hM.toLp F
    have he : (fun X => ‖z X‖^2) =ᵐ[μ] fun X => w.shifted (X i-X j)^2 * ‖manyPoly S c X‖^2 := by
      filter_upwards [hM.coeFn_toLp] with X hx
      exact (congrArg (fun v : SpinSpace m q => ‖v‖^2) hx).trans (hnorm X)
    rw [← integral_congr_ae he, integral_sq_norm_complexLp2] at hB
    have hsum (y : L2Torus3N m q) : ∑ k ∈ S, ‖physicalFourierCoeff k y‖^2 ≤ ‖y‖^2 :=
      ((hasSum_physicalFourierCoeff_sq y).summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq
        (hasSum_physicalFourierCoeff_sq y).tsum_eq
    have hD (b : Fin 3) : ∑ k ∈ S, ‖(Complex.I * (k j b : ℂ)) • c k‖^2 ≤ ‖d b‖^2 := by
      simpa only [d, u.fourierCoeff_d1 (j,b)] using hsum (d b)
    have hle := hB.trans (mul_le_mul_of_nonneg_left (add_le_add (hsum x)
      (Finset.sum_le_sum fun b _ => hD b)) (sq_nonneg a))
    have hn : ‖z‖ ≤ a * Real.sqrt E := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (Real.sqrt_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hE]
      exact hle
    have h' := ENNReal.ofReal_le_ofReal hn
    rwa [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hM.coeFn_toLp] at h'
  obtain ⟨ns,hns⟩ := manyPoly_approx_ae U
  have h := Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := ℕ)) (.of_forall fun t => hb (ns t))
    (fun t => hW.aestronglyMeasurable.smul (continuous_manyPoly (ns t) c).aestronglyMeasurable)
    (hW.aestronglyMeasurable.smul (Lp.aestronglyMeasurable U))
    (hns.mono fun X hX => hX.const_smul (W X))
  have h' := (eLpNorm_physicalMultiplier_eq_haar W x).le.trans h
  exact ⟨h'.trans_lt ENNReal.ofReal_lt_top, (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg ha (Real.sqrt_nonneg _)))⟩

theorem periodic_pair_bound_8A3_antisymmetric (w : AdmissiblePairInteraction) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {m q : ℕ} (i j : Fin m), i ≠ j → ∀ u : H1AsTorus m q,
      let x := H1AsTorus.toL2 (N := m) (q := q) u
      let f := fun X : Torus3N m => (w.shifted (X i - X j) : ℂ) • x X
      MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤
        a * Real.sqrt (‖x‖^2 + ∑ b : Fin 3, ‖H1AsTorus.d1 (q := q) j b u‖^2) := by
  obtain ⟨a,ha,h⟩ := periodic_pair_bound_8A3 w
  exact ⟨a,ha,fun i j hij u => h i j hij u.val⟩

end DirectionalHardy

/-- A symmetric contraction for a stronger norm is a contraction in the positive
quadratic form. Squaring a symmetric map bounds the supremum of its Rayleigh quotients. -/
private theorem form_contraction {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup D] [Module ℂ D] (J Q : D →ₗ[ℂ] E)
    (hs : ∀ x y, (⟪J x,Q y⟫_ℂ).re = (⟪J y,Q x⟫_ℂ).re)
    (hp : ∀ x, 0 ≤ (⟪J x,Q x⟫_ℂ).re)
    (L : D → D) (hL : ∀ x y, (⟪J (L x),Q y⟫_ℂ).re = (⟪J x,Q (L y)⟫_ℂ).re)
    (hc : ∀ x, ‖Q (L x)‖ ≤ ‖Q x‖) (x : D) : (⟪J x,Q (L x)⟫_ℂ).re ≤ (⟪J x,Q x⟫_ℂ).re := by
  let B (y z : D) := (⟪J y,Q z⟫_ℂ).re
  let P (F : D → D) := (∀ y z, B (F y) z = B y (F z)) ∧ ∀ y, ‖Q (F y)‖ ≤ ‖Q y‖
  let S : Set ℝ := {t | ∃ F, P F ∧ t = B x (F x)}
  have hne : S.Nonempty := ⟨_, L, ⟨hL,hc⟩, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨‖J x‖ * ‖Q x‖, ?_⟩
    rintro _ ⟨F,hF,rfl⟩
    exact (re_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left (hF.2 x) (norm_nonneg _))
  have hsup : sSup S ≤ (B x x + sSup S)/2 := by
    apply csSup_le hne
    rintro _ ⟨F,hF,rfl⟩
    have hsq : P (F ∘ F) := ⟨fun y z => (hF.1 (F y) z).trans (hF.1 y (F z)),
      fun y => (hF.2 (F y)).trans (hF.2 y)⟩
    have hmax : B x (F (F x)) ≤ sSup S := le_csSup hbd ⟨F ∘ F, hsq,rfl⟩
    have h := hp (x - F x)
    simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re] at h
    change 0 ≤ (B x x - B (F x) x) - (B x (F x) - B (F x) (F x)) at h
    rw [show B (F x) x = B x (F x) from hs _ _, hF.1 x (F x)] at h
    linarith
  have hmax : B x (L x) ≤ sSup S := le_csSup hbd ⟨L,⟨hL,hc⟩,rfl⟩
  change B x (L x) ≤ B x x
  linarith

private theorem form_lower_from_relative_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T V : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    (hT0 : ∀ x : T.domain, 0 ≤ (⟪(x : E),T x⟫_ℂ).re) (hV : V.IsFormalAdjoint V)
    {a : ℝ} (ha : 0 ≤ a) (hb : V.IsRelativelyBounded T a (1/4)) (x : T.domain) :
    -(1/2 : ℝ) * (⟪(x : E),T x⟫_ℂ).re - ((4*a+1)/2) * ‖(x : E)‖^2 ≤
      (⟪(x : E),V ⟨x,hb.domain_le x.property⟩⟫_ℂ).re := by
  let s := 4*a+1
  have hs : 0 < s := by dsimp [s]; linarith
  let J := T.domain.subtype
  let Q := (s : ℂ) • J + T.toFun
  let Z := V.toFun.comp (Submodule.inclusion hb.domain_le)
  have q (y : T.domain) : Q y = (s : ℂ) • (y : E) + T y := rfl
  have hdiag (y : T.domain) : (⟪J y,Q y⟫_ℂ).re = s * ‖(y : E)‖^2 + (⟪(y : E),T y⟫_ℂ).re := by
    rw [q, inner_add_right, inner_smul_right]
    change ((s : ℂ) * ⟪(y : E),(y : E)⟫_ℂ + ⟪(y : E),T y⟫_ℂ).re = _
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hsym (y z : T.domain) : ⟪J y,Q z⟫_ℂ = ⟪Q y,J z⟫_ℂ := by
    simp only [q, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      J, Submodule.subtype_apply, hT.isFormalAdjoint y z]
  have hn (y : T.domain) : s * ‖(y : E)‖ ≤ ‖Q y‖ ∧ ‖T y‖ ≤ ‖Q y‖ := by
    have h := norm_add_sq (𝕜 := ℂ) ((s : ℂ) • (y : E)) (T y)
    rw [← q, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, inner_smul_left,
      Complex.conj_ofReal] at h
    change ‖Q y‖^2 = (s * ‖(y : E)‖)^2 + 2 * ((s:ℂ) * ⟪(y:E),T y⟫_ℂ).re + ‖T y‖^2 at h
    rw [Complex.re_ofReal_mul] at h
    have ht := mul_nonneg hs.le (hT0 y)
    exact ⟨(sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖T y‖]),
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg (s * ‖(y : E)‖)])⟩
  have hsur : Function.Surjective Q := by
    have hneg (y : T.domain) : (- (s : ℂ)) • (y : E) - T y = -(Q y) := by rw [q, neg_smul]; abel
    have H := hT.smul_sub_surjective_of_norm_le (c := -(s:ℂ)) hs (fun y => by rw [hneg,norm_neg]; exact (hn y).1)
    intro z
    obtain ⟨y,hy⟩ := H (-z)
    exact ⟨y,neg_injective ((hneg y).symm.trans hy)⟩
  choose L hL using fun y : T.domain => hsur ((-2 : ℂ) • Z y)
  have hZ (y z : T.domain) : ⟪Z y,(z : E)⟫_ℂ = ⟪(y : E),Z z⟫_ℂ :=
    hV ⟨y,hb.domain_le y.property⟩ ⟨z,hb.domain_le z.property⟩
  have hC (y : T.domain) : ‖Q (L y)‖ ≤ ‖Q y‖ := by
    rw [hL, norm_smul]
    have h := hb.norm_apply_le y
    change ‖Z y‖ ≤ _ at h
    have hn₁ := (hn y).1
    change (4*a+1)*‖(y : E)‖ ≤ _ at hn₁
    norm_num
    nlinarith [(hn y).2,norm_nonneg (y : E)]
  have hh := form_contraction J Q (fun y z => (congrArg Complex.re (hsym y z)).trans (inner_re_symm (𝕜 := ℂ) (Q y) (J z)))
    (fun y => (hdiag y).symm ▸ add_nonneg (mul_nonneg hs.le (sq_nonneg _)) (hT0 y))
    L (fun y z => by
      apply congrArg Complex.re
      rw [hsym,hL,hL,inner_smul_left,inner_smul_right]
      change _ * ⟪Z y,(z : E)⟫_ℂ = _ * ⟪(y : E),Z z⟫_ℂ
      rw [hZ]; simp only [map_neg, map_ofNat]) hC x
  rw [hdiag,hL,inner_smul_right] at hh
  change ((-2:ℂ) * ⟪(x : E),Z x⟫_ℂ).re ≤ (4*a+1)*‖(x : E)‖^2 + _ at hh
  simp only [neg_mul, Complex.neg_re, two_mul, Complex.add_re] at hh
  change _ ≤ (⟪(x : E),Z x⟫_ℂ).re
  linarith

private theorem coordinateGradient_hasSum {m q : ℕ} (u : H1Torus3N m q) (j : Fin m) :
    HasSum (fun k => freqSq (k j) * ‖physicalFourierCoeff k (H1Torus3N.toL2 (N := m) (q := q) u)‖^2)
      (∑ b : Fin 3, ‖H1Torus3N.d1 (q := q) j b u‖^2) := by
  refine (hasSum_sum (s := Finset.univ) (fun b _ =>
    hasSum_physicalFourierCoeff_sq (H1Torus3N.d1 (q := q) j b u))).congr_fun fun k => ?_
  simp only [u.fourierCoeff_d1 (j,_), norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow, sq_abs, freqSq, Finset.sum_mul]

theorem H2Torus3N.pairShear_gradient_bound {m q : ℕ} (i j : Fin m) (hij : i ≠ j)
    (u v : H2Torus3N m q) (hv : H2Torus3N.toL2 (N := m) (q := q) v =
       Lp.compMeasurePreserving _ (measurePreserving_torusPairShear i j hij)
          (H2Torus3N.toL2 (N := m) (q := q) u)) :
    (∑ b : Fin 3, ‖H1Torus3N.d1 (q := q) i b (H2Torus3N.toH1 (N := m) v)‖^2) +
      (∑ b : Fin 3, ‖H1Torus3N.d1 (q := q) j b (H2Torus3N.toH1 (N := m) v)‖^2) ≤
      3 * ((∑ b : Fin 3, ‖H1Torus3N.d1 (q := q) i b (H2Torus3N.toH1 (N := m) u)‖^2) +
      (∑ b : Fin 3, ‖H1Torus3N.d1 (q := q) j b (H2Torus3N.toH1 (N := m) u)‖^2)) := by
  let x := H2Torus3N.toL2 (N := m) (q := q) u
  let y := H2Torus3N.toL2 (N := m) (q := q) v
  have h (z : H2Torus3N m q) := (coordinateGradient_hasSum (H2Torus3N.toH1 (N := m) (q := q) z) i).add
    (coordinateGradient_hasSum (H2Torus3N.toH1 (N := m) (q := q) z) j)
  let ρ := pairShearMode i j hij
  have hu := (h u).mul_left 3
  have hz := ρ.hasSum_iff.mpr (h v)
  rw [← hz.tsum_eq, ← hu.tsum_eq]
  apply hz.summable.tsum_le_tsum _ hu.summable
  intro k
  change freqSq (ρ k i) * ‖physicalFourierCoeff (ρ k) y‖^2 + freqSq (ρ k j) * ‖physicalFourierCoeff (ρ k) y‖^2 ≤
    3 * (freqSq (k i) * ‖physicalFourierCoeff k x‖^2 + freqSq (k j) * ‖physicalFourierCoeff k x‖^2)
  rw [show physicalFourierCoeff (ρ k) y = physicalFourierCoeff k x from
    (congrArg (physicalFourierCoeff (ρ k)) hv).trans (spinFourierCoeff_pairShear i j hij x k),
    ← add_mul, ← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [ρ,pairShearMode, Equiv.coe_fn_mk, Function.update_of_ne hij, Function.update_self]
  linarith [freqSq_sub_le (k j) (k i),freqSq_nonneg (k j)]

private theorem operatorPart_action_graph {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) (A : E →ₗ.[ℂ] E) (x : (operatorPart S A).domain) :
    (((x : S) : E),(operatorPart S A x : E)) ∈ A.graph := by
  have h := (operatorPart S A).mem_graph x
  rw [operatorPart_graph] at h
  exact h

theorem freeKineticOp_action {m q : ℕ} (x : (freeKineticOp m q).domain) :
    ∃ h : ((x : L2AsTorus m q) : L2Torus3N m q) ∈ (spinKinetic m q).domain,
      (freeKineticOp m q x : L2Torus3N m q) = spinKinetic m q ⟨_,h⟩ := by
  have hg := operatorPart_action_graph (antisymmetricL2TorusSubspace ℂ m q).toSubmodule (spinKinetic m q) x
  have h := LinearPMap.mem_domain_of_mem_graph hg
  exact ⟨h,(spinKinetic m q).mem_graph_snd_inj hg ((spinKinetic m q).mem_graph ⟨_,h⟩) rfl⟩

theorem H2AsTorus.multiplier_H74_bound {m q : ℕ} (j : Fin m) (z : Lp ℂ 2 lebesgueTorus3)
    (u : H2AsTorus m q) {ε : ℝ} (hε : 0 < ε) :
    let x := H2AsTorus.toL2As (N := m) (q := q) u
    let hx := (freeKineticOp_domain_eq_H2As m q).symm ▸
      (show x ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range from ⟨u,rfl⟩)
    let f := fun X : Torus3N m => z (X j) • (x : L2Torus3N m q) X
    MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤
      ε * ‖x + freeKineticOp m q ⟨x,hx⟩‖ + H74MultiplierConstant * ε⁻¹^7 * ‖z‖^8 * ‖x‖ := by
  intro x hx f
  obtain ⟨_,h⟩ := freeKineticOp_action ⟨x,hx⟩
  change _ ∧ _ ≤ ε * ‖(x : L2Torus3N m q) + (freeKineticOp m q ⟨x,hx⟩ : L2Torus3N m q)‖ + _
  rw [h]
  exact FormalChemPDE.Periodic.multiplier_H74_bound j z u.val hε

theorem H2AsTorus.pair_multiplier_H74_bound {m q : ℕ} (i j : Fin m) (hij : i ≠ j)
    (z : Lp ℂ 2 lebesgueTorus3) (u : H2AsTorus m q) {ε : ℝ} (hε : 0 < ε) :
    let x := H2AsTorus.toL2As (N := m) (q := q) u
    let hx := (freeKineticOp_domain_eq_H2As m q).symm ▸
      (show x ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range from ⟨u,rfl⟩)
    let f := fun X : Torus3N m => z (X i-X j) • (x : L2Torus3N m q) X
    MemLp f 2 (lebesgueTorus3N m) ∧ lpNorm f 2 (lebesgueTorus3N m) ≤
      ε * ‖x + freeKineticOp m q ⟨x,hx⟩‖ + H74MultiplierConstant * ε⁻¹^7 * ‖z‖^8 * ‖x‖ := by
  intro x hx f
  obtain ⟨_,h⟩ := freeKineticOp_action ⟨x,hx⟩
  change _ ∧ _ ≤ ε * ‖(x : L2Torus3N m q) + (freeKineticOp m q ⟨x,hx⟩ : L2Torus3N m q)‖ + _
  rw [h]
  exact FormalChemPDE.Periodic.pair_multiplier_H74_bound i j hij z u.val hε

theorem freeKineticOp_nonneg (m q : ℕ) (x : (freeKineticOp m q).domain) :
    0 ≤ (⟪(x : L2AsTorus m q),freeKineticOp m q x⟫_ℂ).re := by
  obtain ⟨hx,h⟩ := freeKineticOp_action x
  change 0 ≤ (⟪((x : L2AsTorus m q) : L2Torus3N m q),(freeKineticOp m q x : L2Torus3N m q)⟫_ℂ).re
  rw [h]
  let e := (physicalFourierEquiv m q).trans (spinModeBasis m q).repr
  let r (j : TorusMode m × (Fin m → Fin q)) := torusFreqSq j.1 / 2
  exact NonnegSelfAdjointWithSqrt.unitaryConj_nonneg e.symm (Diagonal.diagOp r)
    (Diagonal.diagOp_nonneg r (fun j => div_nonneg (torusFreqSq_nonneg _) (by norm_num))) ⟨_,hx⟩

private theorem configurationGraphConstant_nonneg (m : ℕ) (lam Z ε : ℝ) (hlam : 0 ≤ lam) (hε : 0 < ε) :
    0 ≤ configurationGraphConstant m lam Z ε := by
  have hN := configurationMultiplicity_nonneg m hlam
  unfold configurationGraphConstant
  have hδ : 0 ≤ ε / (1+configurationMultiplicity m lam) := by positivity
  exact mul_nonneg hN (add_nonneg hδ (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (by positivity)) (by positivity)))

/-- One constant for the upper and lower graph inequalities and for the quadratic form. -/
def periodicHamiltonianBound {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (m : ℕ) : ℝ :=
  max (periodicGraphConstant hp2 hp3 v w lam m)
    ((4 * configurationGraphConstant m lam (potentialSize hp2 hp3 v w) (1/4) + 1)/2)

theorem periodicHamiltonian_graph_form_bounds (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : (periodicHamiltonian m q hp2 hp3 v w lam hlam).domain) :
    let C := periodicHamiltonianBound hp2 hp3 v w lam m
    ∃ h : (u : L2AsTorus m q) ∈ (freeKineticOp m q).domain,
      let t := freeKineticOp m q ⟨_,h⟩
      let y := periodicHamiltonian m q hp2 hp3 v w lam hlam u
      (1/2 : ℝ)*‖t‖ - C*‖(u : L2AsTorus m q)‖ ≤ ‖y‖ ∧
      ‖y‖ ≤ (3/2 : ℝ)*‖t‖ + C*‖(u : L2AsTorus m q)‖ ∧
      (1/2 : ℝ)*(⟪(u : L2AsTorus m q),t⟫_ℂ).re - C*‖(u : L2AsTorus m q)‖^2 ≤
        (⟪(u : L2AsTorus m q),y⟫_ℂ).re := by
  let C := periodicHamiltonianBound hp2 hp3 v w lam m
  obtain ⟨h,hl,hr⟩ := periodicHamiltonian_graph_norm_equiv hp2 hp3 v w lam hlam m q u
  refine ⟨h, ?_, ?_, ?_⟩
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)) _).trans hl
  · exact hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
  · let T := freeKineticOp m q
    let V := periodicPotentialOp hp2 hp3 v w lam m q
    let a := configurationGraphConstant m lam (potentialSize hp2 hp3 v w) (1/4)
    have hrel := periodicPotentialOp_relativeBound hp2 hp3 v w lam hlam m q (by norm_num : (0:ℝ)<1/4)
    let x : T.domain := ⟨u,h⟩
    let z : V.domain := ⟨u,hrel.domain_le h⟩
    have he : periodicHamiltonian m q hp2 hp3 v w lam hlam u = T x + V z := by
      have hg := (periodicHamiltonian m q hp2 hp3 v w lam hlam).mem_graph u
      have eq := periodicHamiltonian_eq_add hp2 hp3 v w lam hlam m q
      have hg' := (congrArg (fun A : L2AsTorus m q →ₗ.[ℂ] L2AsTorus m q => A.graph) eq) ▸ hg
      exact (T+V).mem_graph_snd_inj hg' ((T+V).mem_graph ⟨u,⟨h,hrel.domain_le h⟩⟩) rfl
    have ha := configurationGraphConstant_nonneg m lam (potentialSize hp2 hp3 v w) (1/4) hlam (by norm_num)
    have hq := form_lower_from_relative_bound (freeKineticOp_isSelfAdjoint m q) (freeKineticOp_nonneg m q)
      (periodicPotentialOp_isFormalAdjoint hp2 hp3 v w lam m q) ha hrel x
    change - (1/2 : ℝ) * (⟪(u : L2AsTorus m q),T x⟫_ℂ).re - ((4*a+1)/2)*‖(u : L2AsTorus m q)‖^2 ≤ (⟪(u : L2AsTorus m q),V z⟫_ℂ).re at hq
    have hC : ((4*a+1)/2)*‖(u : L2AsTorus m q)‖^2 ≤ C * ‖(u : L2AsTorus m q)‖^2 :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
    change (1/2 : ℝ) * (⟪(u : L2AsTorus m q),T x⟫_ℂ).re - C*‖(u : L2AsTorus m q)‖^2 ≤ _
    rw [he,inner_add_right,Complex.add_re]
    linarith

theorem periodicHamiltonianBound_le_polynomial (m : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)) :
    let K := ‖externalL2Inclusion hp2‖ + ‖complexPairL2 w‖
    periodicHamiltonianBound hp2 hp3 v w lam m ≤
      max (configurationGraphConstant m lam K (1/2)) ((4 * configurationGraphConstant m lam K (1/4) + 1)/2) *
        (1 + ‖v‖)^8 := by
  intro K
  let R := (1+‖v‖)^8
  have hR : 1 ≤ R := one_le_pow₀ (by linarith [norm_nonneg v])
  have h := configurationGraphConstant_le_polynomial m hp2 hp3 w lam hlam v (by norm_num : (0:ℝ) ≤ 1/4)
  apply max_le
  · exact (periodicGraphConstant_le_polynomial m hp2 hp3 w lam hlam v).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (show 0 ≤ R from zero_le_one.trans hR))
    change (4 * configurationGraphConstant m lam (potentialSize hp2 hp3 v w) (1/4) + 1)/2 ≤
      ((4 * configurationGraphConstant m lam K (1/4) + 1)/2) * R
    change _ ≤ configurationGraphConstant m lam K (1/4) * R at h
    nlinarith only [h,hR]

theorem periodicScalarTwoBodyHamiltonian_graph_form_bounds {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).domain) :
    let C := periodicHamiltonianBound hp2 hp3 v w lam 2
    ∃ h : (u : L2ScalarTorus2) ∈ scalarTwoBodyKinetic.domain,
      let t := scalarTwoBodyKinetic ⟨_,h⟩
      let y := periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam u
      (1/2 : ℝ)*‖t‖ - C*‖(u : L2ScalarTorus2)‖ ≤ ‖y‖ ∧
      ‖y‖ ≤ (3/2 : ℝ)*‖t‖ + C*‖(u : L2ScalarTorus2)‖ ∧
      (1/2 : ℝ)*(⟪(u : L2ScalarTorus2),t⟫_ℂ).re - C*‖(u : L2ScalarTorus2)‖^2 ≤
        (⟪(u : L2ScalarTorus2),y⟫_ℂ).re := by
  let V := potentialMultiplication (E := ℂ) (lebesgueTorus3N 2) (fun X => (configurationPotential v.val w.pot lam X : ℂ))
  let T := scalarTwoBodyKinetic
  let x : T.domain := ⟨u,u.property.1⟩
  let z : V.domain := ⟨u,u.property.2⟩
  let C := periodicHamiltonianBound hp2 hp3 v w lam 2
  refine ⟨u.property.1,?_⟩
  change _ ≤ ‖T x + V z‖ ∧ ‖T x + V z‖ ≤ _ ∧ _ ≤ (⟪(u : L2ScalarTorus2),T x + V z⟫_ℂ).re
  have hr := scalarPotential_relativeBound hp2 hp3 v w lam hlam (by norm_num : (0:ℝ)<1/2)
  have hc : periodicGraphConstant hp2 hp3 v w lam 2 * ‖(u : L2ScalarTorus2)‖ ≤ C * ‖(u : L2ScalarTorus2)‖ :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
  have h := hr.norm_apply_le x
  change ‖V z‖ ≤ periodicGraphConstant hp2 hp3 v w lam 2 * ‖(u : L2ScalarTorus2)‖ + 1/2 * ‖T x‖ at h
  have ht : ∀ t : T.domain, 0 ≤ (⟪(t : L2ScalarTorus2),T t⟫_ℂ).re :=
    NonnegSelfAdjointWithSqrt.unitaryConj_nonneg scalarFourierTorus2.symm _
      (Diagonal.diagOp_nonneg (fun k : TorusMode 2 => torusFreqSq k / 2)
        (fun k => div_nonneg (torusFreqSq_nonneg k) (by norm_num)))
  let a := configurationGraphConstant 2 lam (potentialSize hp2 hp3 v w) (1/4)
  have hq := form_lower_from_relative_bound scalarTwoBodyKinetic_isSelfAdjoint ht
    (potentialMultiplication_isFormalAdjoint _ _) (configurationGraphConstant_nonneg 2 lam _ _ hlam (by norm_num))
    (scalarPotential_relativeBound hp2 hp3 v w lam hlam (by norm_num : (0:ℝ)<1/4)) x
  change - (1/2:ℝ)*(⟪(u:L2ScalarTorus2),T x⟫_ℂ).re - ((4*a+1)/2)*‖(u:L2ScalarTorus2)‖^2 ≤
    (⟪(u:L2ScalarTorus2),V z⟫_ℂ).re at hq
  have hc' : ((4*a+1)/2)*‖(u:L2ScalarTorus2)‖^2 ≤ C*‖(u:L2ScalarTorus2)‖^2 :=
    mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  change 1/2 * ‖T x‖ - C*‖(u:L2ScalarTorus2)‖ ≤ _ ∧ _ ≤ 3/2 * ‖T x‖ + C*‖(u:L2ScalarTorus2)‖ ∧
    1/2 * (⟪(u:L2ScalarTorus2),T x⟫_ℂ).re - C*‖(u:L2ScalarTorus2)‖^2 ≤ _
  refine ⟨?_,?_,?_⟩
  · have hrev := norm_sub_le (T x + V z) (V z)
    rw [add_sub_cancel_right] at hrev
    linarith
  · linarith [norm_add_le (T x) (V z)]
  · rw [inner_add_right, Complex.add_re]
    linarith

private theorem spinKinetic_form (m q : ℕ) (u : H1Torus3N m q) (z : H2Torus3N m q) :
    let y := H2Torus3N.toL2 (N := m) (q := q) z
    let h := (spinKinetic_mem_iff_H2 y).mpr ⟨z,rfl⟩
    ⟪H1Torus3N.toL2 (N := m) (q := q) u, spinKinetic m q ⟨y,h⟩⟫_ℂ =
      (1/2 : ℂ) * ∑ i, ∑ b, ⟪H1Torus3N.d1 (q := q) i b u,
        H1Torus3N.d1 (q := q) i b (H2Torus3N.toH1 (N := m) z)⟫_ℂ := by
  intro y h
  let U := physicalFourierEquiv m q
  have hi (f g : L2Torus3N m q) :
      HasSum (fun k => ⟪physicalFourierCoeff k f,physicalFourierCoeff k g⟫_ℂ) ⟪f,g⟫_ℂ := by
    rw [← U.inner_map_map f g]
    exact lp.hasSum_inner (U f) (U g)
  let z₁ := H2Torus3N.toH1 (N := m) (q := q) z
  let x := H1Torus3N.toL2 (N := m) (q := q) u
  apply (hi x (spinKinetic m q ⟨y,h⟩)).unique
  apply ((hasSum_sum (s := Finset.univ) (fun i _ => hasSum_sum (s := Finset.univ)
    (fun b _ => hi (H1Torus3N.d1 (q := q) i b u) (H1Torus3N.d1 (q := q) i b z₁)))).mul_left (1/2:ℂ)).congr_fun
  intro k
  let I := ⟪physicalFourierCoeff k x,physicalFourierCoeff k y⟫_ℂ
  have hd i b : ⟪physicalFourierCoeff k (H1Torus3N.d1 (q := q) i b u),
      physicalFourierCoeff k (H1Torus3N.d1 (q := q) i b z₁)⟫_ℂ = ((k i b : ℂ)^2) * I := by
    rw [u.fourierCoeff_d1 (i,b), z₁.fourierCoeff_d1 (i,b), inner_smul_left, inner_smul_right, ← mul_assoc,
      RCLike.conj_mul]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    change ((↑(|(k i b : ℝ)| : ℝ) : ℂ)^2) * I = _
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, Complex.ofReal_intCast]
  simp only [spinKinetic_fourierCoeff, inner_smul_right, hd, ← Finset.sum_mul]
  change ((torusFreqSq k / 2 : ℝ) : ℂ) * I = (1/2:ℂ) * ((∑ i, ∑ b, (k i b : ℂ)^2) * I)
  simp only [torusFreqSq, freqSq, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_intCast,
    Complex.ofReal_ofNat]
  ring

private theorem physical_terms_integrable {m q : ℕ} (y : H2Torus3N m q) (u : L2Torus3N m q)
    (z : Lp ℂ 2 lebesgueTorus3) (z' : Torus3 → ℝ)
    (hz : ⇑z =ᵐ[lebesgueTorus3] fun t => (z' t : ℂ)) :
    let x := H2Torus3N.toL2 (N := m) (q := q) y
    (∀ j : Fin m, Integrable (fun X => (z' (X j) : ℂ) * ⟪u X,x X⟫_ℂ) (lebesgueTorus3N m)) ∧
    (∀ i j : Fin m, i ≠ j → Integrable (fun X => (z' (X i - X j) : ℂ) * ⟪u X,x X⟫_ℂ) (lebesgueTorus3N m)) := by
  intro x
  have point (f : Torus3N m → Torus3) (hf : QuasiMeasurePreserving f (lebesgueTorus3N m) lebesgueTorus3)
      (h : MemLp (fun X => z (f X) • x X) 2 (lebesgueTorus3N m)) :
      Integrable (fun X => (z' (f X) : ℂ) * ⟪u X,x X⟫_ℂ) (lebesgueTorus3N m) := by
    refine (L2.integrable_inner (𝕜 := ℂ) u (h.toLp _)).congr ?_
    filter_upwards [h.coeFn_toLp, hf.ae hz] with X hX he
    change ⟪u X, h.toLp _ X⟫_ℂ = _
    rw [hX, inner_smul_right, he]
  exact ⟨fun j => point _ (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => lebesgueTorus3) j)
    (multiplier_H74_bound j z y zero_lt_one).1, fun i j hij => point _
    (quasiMeasurePreserving_pairDifference i j hij) (pair_multiplier_H74_bound i j hij z y zero_lt_one).1⟩

set_option maxHeartbeats 4000000 in
theorem periodicHamiltonian_form_eq (m q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : H1AsTorus m q) (z : H2AsTorus m q) :
    let y := H2AsTorus.toL2As (N := m) (q := q) z
    let h := (periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam m q).symm ▸
      (show y ∈ (H2AsTorus.toL2As (N := m) (q := q)).toLinearMap.range from ⟨z,rfl⟩)
    ⟪H1AsTorus.toL2As (N := m) (q := q) u,periodicHamiltonian m q hp2 hp3 v w lam hlam ⟨y,h⟩⟫_ℂ =
      periodicForm (toL2Lp v.val hp2) w.pot lam u (H2AsTorus.toH1As (N := m) (q := q) z) := by
  intro y h
  let x := H2AsTorus.toL2 (N := m) (q := q) z
  let a := H1AsTorus.toL2 (N := m) (q := q) u
  let Z (X : Torus3N m) : ℂ := configurationPotential v.val w.pot lam X
  let μ := lebesgueTorus3N m
  let V := potentialMultiplication (E := SpinSpace m q) μ Z
  let T := spinKinetic m q
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let S := (antisymmetricL2TorusSubspace ℂ m q).toSubmodule
  have hg : (x,(H ⟨y,h⟩ : L2Torus3N m q)) ∈ (T+V).graph := by
    have h' := H.mem_graph ⟨y,h⟩
    change (y,H ⟨y,h⟩) ∈ (operatorPart S (T+V)).graph at h'
    rw [operatorPart_graph] at h'
    exact h'
  have hx := LinearPMap.mem_domain_of_mem_graph hg
  have haction := (T+V).mem_graph_snd_inj hg ((T+V).mem_graph ⟨x,hx⟩) rfl
  let t : T.domain := ⟨x,hx.1⟩
  let d : V.domain := ⟨x,hx.2⟩
  let g (X : Torus3N m) := ⟪a X,x X⟫_ℂ
  have hv0 := ((Lp.memLp v.val).mono_exponent hp2).coeFn_toLp
  change ⇑(toL2Lp v.val hp2) =ᵐ[_] ⇑v.val at hv0
  let v' := toL2Lp v.val hp2
  let v₂ := Complex.ofRealCLM.compLp v'
  have hv2 : ⇑v₂ =ᵐ[lebesgueTorus3] fun r => (v.val r : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v',hv0] with r h1 h2
    exact h1.trans (congrArg Complex.ofReal h2)
  have hw2 : ⇑(complexPairL2 w) =ᵐ[lebesgueTorus3] fun r => (w.pot r : ℂ) := by
    let h := w.pot_memLp one_le_two (by norm_num : (2:ℝ≥0∞)<3)
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (h.toLp w.pot),h.coeFn_toLp] with r h1 h2
    exact h1.trans (congrArg Complex.ofReal h2)
  let f (j : Fin m) (X : Torus3N m) := (v.val (X j) : ℂ) * g X
  let f' (j : Fin m) (X : Torus3N m) := (v' (X j) : ℂ) * g X
  let b (i j : Fin m) (X : Torus3N m) := (w.pot (X i-X j) : ℂ) * g X
  have hf (i : Fin m) : Integrable (f i) μ := (physical_terms_integrable z.val a v₂ v.val hv2).1 i
  have hb (i j : Fin m) (hj : j ∈ Finset.Ioi i) : Integrable (b i j) μ :=
    (physical_terms_integrable z.val a (complexPairL2 w) w.pot hw2).2 i j (Finset.mem_Ioi.mp hj).ne
  have hff' (i : Fin m) : (∫ X, f i X ∂μ) = ∫ X, f' i X ∂μ := by
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin m => lebesgueTorus3) i).ae hv0] with X hX
    exact congrArg (fun z : ℝ => (z : ℂ) * g X) hX.symm
  have hpot : ⟪a,V d⟫_ℂ = (∑ i, ∫ X, f' i X ∂μ) + (lam : ℂ) * ∑ i, ∑ j ∈ Finset.Ioi i, ∫ X, b i j X ∂μ := by
    rw [L2.inner_def]
    have he : (fun X => ⟪a X,V d X⟫_ℂ) =ᵐ[μ] fun X => (∑ i, f i X) + (lam : ℂ) * ∑ i, ∑ j ∈ Finset.Ioi i, b i j X := by
      filter_upwards [potentialMultiplication_apply_ae μ Z d] with X hX
      rw [show V d X = Z X • x X from hX,inner_smul_right]
      simp only [Z, configurationPotential, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_sum, add_mul, mul_assoc, Finset.sum_mul, f, g, b]
    have hbi i := integrable_finsetSum (Finset.Ioi i) (hb i)
    rw [integral_congr_ae he, integral_add (integrable_finsetSum _ (fun i _ => hf i))
      ((integrable_finsetSum _ (fun i _ => hbi i)).const_mul (lam:ℂ)), integral_const_mul,
      integral_finsetSum _ (fun i _ => hf i), integral_finsetSum _ (fun i _ => hbi i)]
    simp only [hff',fun i => integral_finsetSum (Finset.Ioi i) (hb i)]
  change ⟪a,(H ⟨y,h⟩ : L2Torus3N m q)⟫_ℂ = _
  rw [haction]
  change ⟪a,T t + V d⟫_ℂ = _
  rw [inner_add_right,hpot]
  have ht := spinKinetic_form m q u.val z.val
  change ⟪a,T t⟫_ℂ = _ at ht
  rw [ht]
  exact (add_assoc ..).symm

end FormalChemPDE.Periodic
