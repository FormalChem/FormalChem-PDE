module

public import FormalChemPDE.FeynmanKac.TorusHeatKernel
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

namespace FormalChemPDE.FeynmanKac

open FormalChemPDE.Periodic MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

local notation "Ω" => Torus3N 2
local notation "μ" => lebesgueTorus3N 2
local notation "P" => torusHeatKernel6

section Operators

variable {p : ℝ≥0∞} {hp : 1 ≤ p} {htop : p ≠ ⊤}
  (v : Lp0Torus3 p hp htop) (w : AdmissiblePairInteraction) (lam t M : ℝ)

def truncatedPotential (X : Ω) : ℝ :=
  max (-M) (min M (configurationPotential v.val w.pot lam X))

theorem truncatedPotential_measurable : Measurable (truncatedPotential v w lam M) := by
  have hv := (Lp.stronglyMeasurable v.val).measurable
  have hw := w.measurable
  unfold truncatedPotential configurationPotential
  fun_prop

theorem abs_truncatedPotential_le (hM : 0 ≤ M) (X : Ω) :
    |truncatedPotential v w lam M X| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_truncatedPotential_le_abs (hM : 0 ≤ M) (X : Ω) :
    |truncatedPotential v w lam M X| ≤ |configurationPotential v.val w.pot lam X| := by
  unfold truncatedPotential
  grind

def truncatedWeight (X : Ω) := Real.exp (-t * truncatedPotential v w lam M X)

private theorem truncatedWeight_meas : Measurable (truncatedWeight v w lam t M) :=
  (measurable_const.mul (truncatedPotential_measurable v w lam M)).exp

private theorem truncatedWeight_bound (X : Ω) : truncatedWeight v w lam t M X ≤ Real.exp (|t| * |M|) := by
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold truncatedPotential
  grind

theorem truncatedWeight_mem :
    MemLp (fun X => (truncatedWeight v w lam t M X : ℂ)) ∞ μ := by
  refine memLp_top_of_bound (truncatedWeight_meas v w lam t M).complex_ofReal.aestronglyMeasurable
    (Real.exp (|t| * |M|)) (.of_forall fun X => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, truncatedWeight, abs_of_pos (Real.exp_pos _)]
  exact truncatedWeight_bound v w lam t M X

def expNegTruncatedPotentialOp : L2ScalarTorus2 →L[ℂ] L2ScalarTorus2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 ((truncatedWeight_mem v w lam t M).toLp _)

theorem expNegTruncatedPotentialOp_apply_ae (f : L2ScalarTorus2) :
    ∀ᵐ X ∂μ, expNegTruncatedPotentialOp v w lam t M f X =
      (Real.exp (-t * truncatedPotential v w lam M X) : ℂ) * f X := by
  have hw := truncatedWeight_mem v w lam t M
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hw.toLp _) f,
    hw.coeFn_toLp] with X hX he
  rw [he] at hX
  exact hX

theorem expNegTruncatedPotentialOp_norm_le (ht : 0 ≤ t) (hM : 0 ≤ M) :
    ‖expNegTruncatedPotentialOp v w lam t M‖ ≤ Real.exp (t * M) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [expNegTruncatedPotentialOp_apply_ae v w lam t M f] with X hX
  rw [hX, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by simpa only [truncatedWeight, abs_of_nonneg ht, abs_of_nonneg hM] using truncatedWeight_bound v w lam t M X) (norm_nonneg _)

theorem expNegTruncatedPotentialOp_selfAdjoint :
    IsSelfAdjoint (expNegTruncatedPotentialOp v w lam t M) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [expNegTruncatedPotentialOp_apply_ae v w lam t M f,
    expNegTruncatedPotentialOp_apply_ae v w lam t M g] with X hf hg
  simp only [ContinuousLinearMap.coe_coe, hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem expNegTruncatedPotentialOp_conj (f : L2ScalarTorus2) :
    expNegTruncatedPotentialOp v w lam t M (star f) =
      star (expNegTruncatedPotentialOp v w lam t M f) := by
  apply Lp.ext
  filter_upwards [expNegTruncatedPotentialOp_apply_ae v w lam t M f,
    expNegTruncatedPotentialOp_apply_ae v w lam t M (star f), Lp.coeFn_star f,
    Lp.coeFn_star (expNegTruncatedPotentialOp v w lam t M f)] with X hf hg hs he
  simp only [hg, he, Pi.star_apply, hf, hs, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem expNegTruncatedPotentialOp_nonneg (f : L2ScalarTorus2)
    (hf : ∀ᵐ X ∂μ, (f X).im = 0 ∧ 0 ≤ (f X).re) :
    ∀ᵐ X ∂μ, (expNegTruncatedPotentialOp v w lam t M f X).im = 0 ∧
      0 ≤ (expNegTruncatedPotentialOp v w lam t M f X).re := by
  filter_upwards [expNegTruncatedPotentialOp_apply_ae v w lam t M f, hf] with X he h
  simp only [he, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    h.1, mul_zero, zero_mul, add_zero, sub_zero, true_and]
  exact mul_nonneg (Real.exp_pos _).le h.2

theorem expNegTruncatedPotentialOp_zero :
    expNegTruncatedPotentialOp v w lam 0 M = 1 := by
  ext f
  filter_upwards [expNegTruncatedPotentialOp_apply_ae v w lam 0 M f] with X hX
  simpa using hX

theorem expNegTruncatedPotentialOp_add (s t M : ℝ) :
    expNegTruncatedPotentialOp v w lam (s+t) M =
      expNegTruncatedPotentialOp v w lam s M ∘L expNegTruncatedPotentialOp v w lam t M := by
  ext f
  filter_upwards [expNegTruncatedPotentialOp_apply_ae v w lam (s+t) M f,
    expNegTruncatedPotentialOp_apply_ae v w lam s M (expNegTruncatedPotentialOp v w lam t M f),
    expNegTruncatedPotentialOp_apply_ae v w lam t M f] with X hst hs ht
  simp only [ContinuousLinearMap.comp_apply, hst, hs, ht, neg_add, add_mul, Real.exp_add,
    Complex.ofReal_mul, mul_assoc]

def discreteTrotterOp (m : ℕ) (M : ℝ) : L2ScalarTorus2 →L[ℂ] L2ScalarTorus2 :=
  (freeHeatSemigroup (1 / (m : ℝ)) ∘L expNegTruncatedPotentialOp v w lam (1 / m) M) ^ m

theorem discreteTrotterOp_step_norm_le (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ‖freeHeatSemigroup (1 / (m : ℝ)) ∘L expNegTruncatedPotentialOp v w lam (1 / m) M‖ ≤
      Real.exp (M / m) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (freeHeatSemigroup_contraction _)
    (expNegTruncatedPotentialOp_norm_le v w lam _ M (by positivity) hM)
    (norm_nonneg _) zero_le_one).trans_eq ?_
  rw [one_mul, div_mul_eq_mul_div, one_mul]

theorem discreteTrotterOp_norm_le (m : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ‖discreteTrotterOp v w lam m M‖ ≤ Real.exp M := by
  unfold discreteTrotterOp
  rcases m.eq_zero_or_pos with hm | hm
  · rw [hm, pow_zero]
    exact ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp hM)
  refine (norm_pow_le' _ hm).trans ((pow_le_pow_left₀ (norm_nonneg _)
    (discreteTrotterOp_step_norm_le v w lam m M hM) m).trans ?_)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  exact le_of_eq (mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0))

theorem discreteTrotterOp_conj (m : ℕ) (M : ℝ) (f : L2ScalarTorus2) :
    discreteTrotterOp v w lam m M (star f) = star (discreteTrotterOp v w lam m M f) := by
  unfold discreteTrotterOp
  -- Keep the time fixed while iterating.
  have aux (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
      let A := freeHeatSemigroup r ∘L expNegTruncatedPotentialOp v w lam r M
      (A ^ n) (star f) = star ((A ^ n) f) := by
    intro A
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp only [A, ContinuousLinearMap.comp_apply, expNegTruncatedPotentialOp_conj,
        freeHeatSemigroup_conj hr]
  exact aux (1 / m) (by positivity) m

end Operators

/-! Bounded measurable integrands on finite products. All bounds in this section
may depend on the number of slices and on the cutoff. -/

private structure BM {A : Type} [MeasurableSpace A] (f : A → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

namespace BM

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {f g : A → ℝ}

private theorem const (c : ℝ) : BM (fun _ : A => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

private theorem comp (hf : BM f) {u : B → A} (hu : Measurable u) :
    BM (fun b => f (u b)) := by
  obtain ⟨C,hC⟩ := hf.bound
  exact ⟨hf.meas.comp hu, C, fun b => hC (u b)⟩

private theorem mul (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas, C * D, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

private theorem exp (hf : BM f) : BM (fun x => Real.exp (f x)) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.meas.exp, Real.exp C, fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))

private theorem sum {n : ℕ} {u : Fin n → A → ℝ} (h : ∀ i, BM (u i)) :
    BM (fun x => ∑ i, u i x) := by
  choose C hC using fun i => (h i).bound
  exact ⟨Finset.measurable_fun_sum _ fun i _ => (h i).meas, ∑ i, C i,
    fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i x)⟩

private theorem int (hf : BM f) (ν : Measure A) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨C,hC⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (.of_forall hC)

private theorem mul_int (hf : BM f) {ν : Measure A} (hg : Integrable g ν) :
    Integrable (fun x => f x * g x) ν := by
  obtain ⟨C,hC⟩ := hf.bound
  exact hg.bdd_mul hf.meas.aestronglyMeasurable (.of_forall hC)

private theorem integral {u : A → B → ℝ} (h : BM (Function.uncurry u))
    (ν : Measure B) [IsFiniteMeasure ν] : BM (fun a => ∫ b, u a b ∂ν) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable, C * ν.real Set.univ,
    fun a => norm_integral_le_of_norm_le_const (.of_forall fun b => hC (a,b))⟩

end BM

private theorem heatBM {t : ℝ} (ht : 0 < t) : BM (P t) := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn
    (torusHeatKernel6_continuous ht).continuousOn
  exact ⟨torusHeatKernel6_measurable ht, C, fun x => h x (Set.mem_univ _)⟩

private theorem heat_comp {t : ℝ} (ht : 0 < t) {A : Type} [MeasurableSpace A]
    {x y : A → Ω} (hx : Measurable x) (hy : Measurable y) :
    BM (fun a => P t (x a - y a)) := (heatBM ht).comp (hx.sub hy)

private theorem heat_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : Ω) :
    (∫ y, P s (x - y) * P t (y - z) ∂μ) = P (s+t) (x-z) := by
  have : (μ).IsAddRightInvariant := by
    have : lebesgueTorus3.IsAddRightInvariant := by
      rw [← show volume = lebesgueTorus3 from volume_eq_lebesgueTorus3CZ]
      infer_instance
    unfold lebesgueTorus3N
    infer_instance
  rw [← torusHeatKernel6_conv hs ht, ← integral_sub_right_eq_self
    («μ» := μ) (fun y => P s (x-z-y) * P t y) z]
  simp only [sub_sub_sub_cancel_right]

/-! The path has n interior vertices and n + 1 edges. -/

local notation "Paths" => (fun n : ℕ => Fin n → Ω)
private abbrev pathVol (n : ℕ) : Measure (Paths n) := Measure.pi fun _ => μ

def pathDensity (t : ℝ) : (n : ℕ) → Ω → Ω → Paths n → ℝ
  | 0, x, z, _ => P t (x-z)
  | n+1, x, z, ω => P t (x - ω 0) * pathDensity t n (ω 0) z (fun i => ω i.succ)

private theorem pathBM {t : ℝ} (ht : 0 < t) (n : ℕ) {A : Type} [MeasurableSpace A]
    {x z : A → Ω} {u : A → Paths n} (hx : Measurable x) (hz : Measurable z)
    (hu : Measurable u) : BM (fun a => pathDensity t n (x a) (z a) (u a)) := by
  induction n generalizing x with
  | zero => exact heat_comp ht hx hz
  | succ n ih =>
    have h0 := (measurable_pi_apply 0).comp hu
    exact (heat_comp ht hx h0).mul (ih h0 (Measurable.of_eval fun i : Fin n =>
      (measurable_pi_apply i.succ).comp hu))

private theorem path_pos {t : ℝ} (ht : 0 < t) (n : ℕ) (x z : Ω) (ω : Paths n) :
    0 < pathDensity t n x z ω := by
  induction n generalizing x with
  | zero => exact torusHeatKernel6_pos ht _
  | succ n ih => exact mul_pos (torusHeatKernel6_pos ht _) (ih _ _)

private def pathInt (t : ℝ) (n : ℕ) (x z : Ω) (F : Paths n → ℝ) : ℝ :=
  ∫ ω, pathDensity t n x z ω * F ω ∂pathVol n

private theorem pathInt_zero (t : ℝ) (x z : Ω) (c : ℝ) :
    pathInt t 0 x z (fun _ => c) = P t (x-z) * c := by
  simp [pathInt, pathDensity, integral_const, Measure.real, pathVol, Measure.pi_empty_univ]

private theorem pathInt_succ {t : ℝ} (ht : 0 < t) (n : ℕ) (x z : Ω)
    {F : Ω × Paths n → ℝ} (hF : BM F) :
    pathInt t (n+1) x z (fun ω => F (ω 0, fun i => ω i.succ)) =
      ∫ y, P t (x-y) * pathInt t n y z (fun ω => F (y,ω)) ∂μ := by
  let G (a : Ω × Paths n) := P t (x-a.1) * pathDensity t n a.1 z a.2 * F a
  have hG : BM G := ((heat_comp ht measurable_const measurable_fst).mul
    (pathBM ht n measurable_fst measurable_const measurable_snd)).mul hF
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).integral_comp' G
  simp only [MeasurableEquiv.piFinSuccAbove_apply] at h
  refine h.trans ((integral_prod _ (hG.int ((μ).prod (pathVol n)))).trans ?_)
  simp only [G, pathInt, integral_const_mul, mul_assoc]

private theorem path_mass {t : ℝ} (ht : 0 < t) (n : ℕ) (x z : Ω) :
    pathInt t n x z (fun _ => 1) = P ((n+1 : ℝ)*t) (x-z) := by
  induction n generalizing x with
  | zero => simp [pathInt_zero]
  | succ n ih =>
    rw [pathInt_succ ht n x z (BM.const 1)]
    simp_rw [ih]
    rw [heat_conv ht (by positivity), Nat.cast_succ]
    congr 2
    ring

private theorem path_marginal {t : ℝ} (ht : 0 < t) {n : ℕ} (i : Fin n)
    (x z : Ω) {f : Ω → ℝ} (hf : BM f) :
    pathInt t n x z (fun ω => f (ω i)) =
      ∫ y, P ((i.val+1 : ℝ)*t) (x-y) * P ((i.rev.val+1 : ℝ)*t) (y-z) * f y ∂μ := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [pathInt_succ ht n x z (hf.comp measurable_fst)]
      apply integral_congr_ae
      filter_upwards with y
      have h := path_mass ht n y z
      simp only [pathInt, mul_one] at h
      simp only [pathInt, integral_mul_const, h, Fin.rev_zero, Fin.val_last, Fin.val_zero,
        Nat.cast_zero, zero_add, one_mul, mul_assoc]
    | succ i =>
      let a := (i.val+1 : ℝ)*t
      let b := (i.rev.val+1 : ℝ)*t
      have ha : 0 < a := by unfold a; positivity
      have hb : 0 < b := by unfold b; positivity
      have hF : BM (fun p : Ω × Paths n => f (p.2 i)) :=
        hf.comp ((measurable_pi_apply i).comp measurable_snd)
      rw [pathInt_succ ht n x z hF]
      simp_rw [ih i, ← integral_const_mul]
      have hi : BM (Function.uncurry fun u y : Ω =>
          P t (x-u) * (P a (u-y) * P b (y-z) * f y)) :=
        (heat_comp ht measurable_const measurable_fst).mul
          (((heat_comp ha measurable_fst measurable_snd).mul
            (heat_comp hb measurable_snd measurable_const)).mul (hf.comp measurable_snd))
      rw [integral_integral_swap (hi.int ((μ).prod μ))]
      apply integral_congr_ae
      filter_upwards with y
      simp only [← mul_assoc, integral_mul_const, heat_conv ht ha,
        Fin.rev_succ, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
      rw [show t+a = (i.val+1+1 : ℝ)*t by unfold a; ring]

/-- The normalized product of heat kernels for n interior sites, with time step t. -/
def discreteBridge (t : ℝ) (n : ℕ) (x z : Ω) : Measure (Paths n) :=
  (Measure.pi fun _ : Fin n => μ).withDensity fun ω =>
    ENNReal.ofReal (pathDensity t n x z ω / P ((n+1 : ℝ)*t) (x-z))

theorem discreteBridge_probability {t : ℝ} (ht : 0 < t) (n : ℕ) (x z : Ω) :
    IsProbabilityMeasure (discreteBridge t n x z) := by
  have hD : BM (pathDensity t n x z) := pathBM ht n measurable_const measurable_const measurable_id
  have hp := torusHeatKernel6_pos (show 0 < (n+1 : ℝ)*t by positivity) (x-z)
  have h := path_mass ht n x z
  simp only [pathInt, mul_one] at h
  rw [isProbabilityMeasure_iff, discreteBridge, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      ((hD.int (pathVol n)).div_const _) (.of_forall fun ω =>
        (div_pos (path_pos ht n x z ω) hp).le), integral_div, h, div_self hp.ne',
    ENNReal.ofReal_one]

private theorem bridge_integral {t : ℝ} (ht : 0 < t) (n : ℕ) (x z : Ω)
    (F : Paths n → ℝ) :
    (∫ ω, F ω ∂discreteBridge t n x z) = pathInt t n x z F / P ((n+1 : ℝ)*t) (x-z) := by
  have hD : BM (pathDensity t n x z) := pathBM ht n measurable_const measurable_const measurable_id
  have hp := torusHeatKernel6_pos (show 0 < (n+1 : ℝ)*t by positivity) (x-z)
  rw [discreteBridge, integral_withDensity_eq_integral_toReal_smul
    (hD.meas.div_const _).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top),
    pathInt, ← integral_div]
  apply integral_congr_ae
  filter_upwards with ω
  rw [ENNReal.toReal_ofReal (div_pos (path_pos ht n x z ω) hp).le, smul_eq_mul, div_mul_eq_mul_div]

theorem discreteBridge_marginal {t : ℝ} (ht : 0 < t) {n : ℕ} (i : Fin n)
    (x z : Ω) {f : Ω → ℝ} (hf : Measurable f) (hB : ∃ C, ∀ y, ‖f y‖ ≤ C) :
    (∫ ω, f (ω i) ∂discreteBridge t n x z) =
      ∫ y, (P ((i.val+1 : ℝ)*t) (x-y) * P ((i.rev.val+1 : ℝ)*t) (y-z) /
        P ((n+1 : ℝ)*t) (x-z)) * f y ∂μ := by
  rw [bridge_integral ht, path_marginal ht i x z ⟨hf,hB⟩, ← integral_div]
  simp only [div_mul_eq_mul_div]

/-! Hölder estimates in three dimensions. Capping the three absolute values
separately permits every Fubini argument before taking the uniform bound. -/

private def cap (M : ℝ) (u : Torus3 → ℝ) (x : Torus3) := min M |u x|

private theorem capBM {M : ℝ} (hM : 0 ≤ M) {u : Torus3 → ℝ} (hu : Measurable u) :
    BM (cap M u) := by
  refine ⟨measurable_const.min hu.norm, M, fun x => ?_⟩
  rw [Real.norm_eq_abs, cap, abs_of_nonneg (le_min hM (abs_nonneg _))]
  exact min_le_left _ _

private def cost (q : ℝ) (u : Torus3 → ℝ) :=
  (4 * (2 * Real.pi) ^ (-(3/2 : ℝ))) ^ (1/q) *
    (eLpNorm u (ENNReal.ofReal q) lebesgueTorus3).toReal

private theorem cost_nn (q : ℝ) (u : Torus3 → ℝ) : 0 ≤ cost q u := by
  unfold cost
  positivity

private theorem heat_cap_bound {q : ℝ} (hq : 2 < q) {u : Torus3 → ℝ}
    (hu : Measurable u) (huq : MemLp u (ENNReal.ofReal q) lebesgueTorus3)
    {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) (x : Torus3) :
    (∫ y, torusHeatKernel3 t (x-y) * cap M u y ∂lebesgueTorus3) ≤
      cost q u * (1 + t ^ (-(3/(2*q)))) := by
  have h := Real.HolderConjugate.conjExponent (show 1 < q by linarith)
  have hc := (capBM hM hu).meas.aestronglyMeasurable («μ» := lebesgueTorus3)
  have hK := (torusHeatKernel3_measurable ht).aestronglyMeasurable («μ» := lebesgueTorus3)
  have hT : MeasurePreserving (fun y => x-y) lebesgueTorus3 lebesgueTorus3 := by
    rw [← show volume = lebesgueTorus3 from volume_eq_lebesgueTorus3CZ]
    exact volume.measurePreserving_sub_left x
  have hS := hK.comp_measurePreserving hT
  have hcap : eLpNorm (cap M u) (ENNReal.ofReal q) lebesgueTorus3 ≤
      eLpNorm u (ENNReal.ofReal q) lebesgueTorus3 := by
    apply eLpNorm_mono hc
    intro y
    rw [Real.norm_eq_abs, cap, abs_of_nonneg (le_min hM (abs_nonneg _)), Real.norm_eq_abs]
    exact min_le_right _ _
  have := h.symm.ennrealOfReal
  have hmul := eLpNorm_smul_le_mul_eLpNorm (r := 1)
    (p := ENNReal.ofReal q.conjExponent) (q := ENNReal.ofReal q) hS hc
  rw [eLpNorm_comp_measurePreserving hK hT] at hmul
  have hle := hmul.trans (mul_le_mul' (torusHeatKernel3_eLpNorm_le ht h) hcap)
  let F := (torusHeatKernel3 t ∘ (fun y => x-y)) • cap M u
  have hf : AEStronglyMeasurable F lebesgueTorus3 := hS.mul hc
  change (∫ y, F y ∂lebesgueTorus3) ≤ _
  refine (le_abs_self _).trans ((norm_integral_le_integral_norm F).trans ?_)
  rw [integral_norm_eq_lintegral_eNorm hf, ← eLpNorm_one_eq_lintegral_eNorm hf]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top huq.eLpNorm_lt_top.ne) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), cost]
  ring

section Potential

variable {p : ℝ≥0∞} {hp : 1 ≤ p} {htop : p ≠ ⊤}
  (v : Lp0Torus3 p hp htop) (w : AdmissiblePairInteraction) (lam : ℝ)

private theorem truncBM {M : ℝ} (hM : 0 ≤ M) : BM (truncatedPotential v w lam M) :=
  ⟨truncatedPotential_measurable v w lam M, M, abs_truncatedPotential_le v w lam M hM⟩

private theorem absBM {A : Type} [MeasurableSpace A] {f : A → ℝ} (h : BM f) :
    BM (fun a => |f a|) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.meas.norm, C, fun a => by simpa only [Real.norm_eq_abs, abs_abs] using hC a⟩

private theorem trunc_pointwise {M : ℝ} (hM : 0 ≤ M) (y : Ω) :
    |truncatedPotential v w lam M y| ≤
      cap M v.val (y 0) + cap M v.val (y 1) + cap M (fun a => lam * w.pot a) (y 0-y 1) := by
  have h := abs_truncatedPotential_le_abs v w lam M hM y
  have hm := abs_truncatedPotential_le v w lam M hM y
  simp only [configurationPotential, Fin.sum_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide,
    Finset.sum_singleton, Finset.sum_empty, add_zero] at h
  unfold cap
  grind

private theorem potential_estimate (hp2 : 2 < p) (hp3 : p < 3) :
    ∃ r C : ℝ, -1 < r ∧ r < 0 ∧ 0 ≤ C ∧
      ∀ M : ℝ, 0 ≤ M → ∀ t : ℝ, 0 < t → ∀ x : Ω,
      (∫ y, P t (x-y) * |truncatedPotential v w lam M y| ∂μ) ≤ C * (1 + t ^ r) := by
  let q := (min p (5/2 : ℝ≥0∞)).toReal
  have htop' : min p (5/2 : ℝ≥0∞) ≠ ∞ := ne_top_of_le_ne_top htop (min_le_left _ _)
  have hq : 2 < q := by
    have he : (2 : ℝ≥0∞) < min p (5/2 : ℝ≥0∞) :=
      lt_min hp2 (by rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num)
    simpa [q] using (ENNReal.toReal_lt_toReal (by norm_num) htop').mpr he
  have hqeq : ENNReal.ofReal q = min p (5/2 : ℝ≥0∞) := ENNReal.ofReal_toReal htop'
  let u := fun x => lam * w.pot x
  have hu : Measurable u := measurable_const.mul w.measurable
  have hv := (Lp.stronglyMeasurable v.val).measurable
  have hvq : MemLp v.val (ENNReal.ofReal q) lebesgueTorus3 :=
    (Lp.memLp v.val).mono_exponent (hqeq.le.trans (min_le_left _ _))
  have huq : MemLp u (ENNReal.ofReal q) lebesgueTorus3 :=
    ((w.pot_memLp hp hp3).const_mul lam).mono_exponent (hqeq.le.trans (min_le_left _ _))
  let r := -(3/(2*q))
  have hr : r < 0 := by unfold r; exact neg_neg_of_pos (by positivity)
  have hr' : -1 < r := by
    unfold r
    exact neg_lt_neg ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨r, cost q v.val + cost q v.val + cost q u, hr', hr,
    add_nonneg (add_nonneg (cost_nn _ _) (cost_nn _ _)) (cost_nn _ _), ?_⟩
  intro M hM t ht x
  have hk : BM (fun y : Ω => P t (x-y)) := heat_comp ht measurable_const measurable_id
  have hV := capBM hM hv
  have hU := capBM hM hu
  have h0 := (hk.mul (hV.comp (measurable_pi_apply 0))).int μ
  have h1 := (hk.mul (hV.comp (measurable_pi_apply 1))).int μ
  have h2 := (hk.mul (hU.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1)))).int μ
  refine (integral_mono ((hk.mul (absBM (truncBM v w lam hM))).int μ)
    ((h0.add h1).add h2) (fun y => ?_)).trans ?_
  · simp only [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (trunc_pointwise v w lam hM y) (torusHeatKernel6_pos ht _).le
  rw [integral_add' (h0.add h1) h2, integral_add' h0 h1]
  simp only [Pi.sub_apply]
  rw [
    torusHeatKernel6_fst_marginal ht (hV.int _) x,
    torusHeatKernel6_snd_marginal ht (hV.int _) x,
    torusHeatKernel6_pair_marginal ht (hU.int _) x, add_mul, add_mul]
  exact add_le_add (add_le_add (heat_cap_bound hq hv hvq hM ht _)
    (heat_cap_bound hq hv hvq hM ht _))
    ((heat_cap_bound hq hu huq hM (by positivity) _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_rpow_of_nonpos ht (by linarith) hr.le)) (cost_nn _ _)))

end Potential

/-! The denominator is uniformly positive at time one. One of the two
transition times is at least half, so we can bound that kernel uniformly. -/

private def floorHeat : ℝ :=
  ((2 * Real.pi * 1) ^ (-(3/2 : ℝ)) *
    Real.exp (-(3 * Real.pi ^ 2) / (2 * 1))) ^ 2

private theorem floor_pos : 0 < floorHeat := by unfold floorHeat; positivity

private def halfBound : ℝ :=
  (4 * (2 * Real.pi) ^ (-(3/2 : ℝ)) * (1 + (1/2 : ℝ) ^ (-(3/2 : ℝ)))) ^ 2

private theorem half_nn : 0 ≤ halfBound := sq_nonneg _

private theorem heat_half {a : ℝ} (ha : 1/2 ≤ a) (x : Ω) : P a x ≤ halfBound := by
  refine (torusHeatKernel6_bounds (by linarith : 0 < a) x).2.trans ?_
  unfold halfBound
  have ha' : 0 < a := by linarith
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (by norm_num) ha (by norm_num)))
    (by positivity)) _

private theorem split_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (x z y : Ω) :
    P a (x-y) * P b (y-z) ≤ halfBound * (P a (x-y) + P b (z-y)) := by
  rw [← torusHeatKernel6_even b (y-z), neg_sub, mul_add]
  have hA := (torusHeatKernel6_pos ha (x-y)).le
  have hB := (torusHeatKernel6_pos hb (z-y)).le
  rcases le_total (1/2 : ℝ) a with h | h
  · exact le_add_of_nonneg_of_le (mul_nonneg half_nn hA)
      (mul_le_mul_of_nonneg_right (heat_half h _) hB)
  · rw [mul_comm (P a _)]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (heat_half (by linarith) _) hA)
      (mul_nonneg half_nn hB)

private def slice (t : ℝ) {n : ℕ} (i : Fin n) : ℝ := (i.val+1 : ℝ)*t

private theorem slice_pos {t : ℝ} (ht : 0 < t) {n : ℕ} (i : Fin n) : 0 < slice t i := by
  unfold slice
  positivity

private theorem slice_add {t : ℝ} {n : ℕ} (htn : (n+1 : ℝ)*t = 1) (i : Fin n) :
    slice t i + slice t i.rev = 1 := by
  have h : (i.val : ℝ) + i.rev.val + 1 = n := by
    exact_mod_cast (show i.val + i.rev.val + 1 = n by rw [Fin.val_rev]; omega)
  unfold slice
  rw [← add_mul, show (i.val+1 : ℝ) + (i.rev.val+1) = n+1 by linarith, htn]

private theorem marginal_bound {t : ℝ} (ht : 0 < t) {n : ℕ} (htn : (n+1 : ℝ)*t = 1)
    (i : Fin n) (x z : Ω) {f : Ω → ℝ} (hf : BM f) (hn : ∀ y, 0 ≤ f y)
    {C r : ℝ} (hC : ∀ a : ℝ, 0 < a → ∀ u : Ω, (∫ y, P a (u-y) * f y ∂μ) ≤ C * (1+a^r)) :
    (∫ ω, f (ω i) ∂discreteBridge t n x z) ≤
      halfBound * C / floorHeat * ((1 + slice t i ^ r) + (1 + slice t i.rev ^ r)) := by
  let a := slice t i
  let b := slice t i.rev
  have ha := slice_pos ht i
  have hb := slice_pos ht i.rev
  have hA : BM (fun y : Ω => P a (x-y)) := heat_comp ha measurable_const measurable_id
  have hB : BM (fun y : Ω => P b (z-y)) := heat_comp hb measurable_const measurable_id
  have hB' : BM (fun y : Ω => P b (y-z)) := heat_comp hb measurable_id measurable_const
  have hi := (hA.mul hf).int μ
  have hj := (hB.mul hf).int μ
  have hle := integral_mono (((hA.mul hB').mul hf).int μ)
    ((hi.add hj).const_mul halfBound) (fun y => by
      simp only [Pi.add_apply, ← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (split_bound ha hb (slice_add htn i) x z y) (hn y))
  rw [integral_const_mul, integral_add' hi hj] at hle
  have hd : floorHeat ≤ P 1 (x-z) := (torusHeatKernel6_bounds one_pos _).1
  rw [bridge_integral ht, path_marginal ht i x z hf, htn]
  refine (div_le_div_of_nonneg_left (integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (torusHeatKernel6_pos ha _).le (torusHeatKernel6_pos hb _).le)
      (hn y)) floor_pos hd).trans ?_
  refine (div_le_div_of_nonneg_right (hle.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hC a ha x) (hC b hb z)) half_nn)) floor_pos.le).trans_eq ?_
  unfold a b
  ring

/-- Compare right endpoints to the integral on (0,n+1], then rescale to unit time. -/
private theorem riemann_bound {r : ℝ} (hr : -1 < r) (hr0 : r < 0)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (htn : (n+1 : ℝ)*t = 1) :
    t * (∑ i : Fin n, (1 + slice t i ^ r)) ≤ 1 + 1/(r+1) := by
  have ha : AntitoneOn (fun x : ℝ => x ^ r) (Set.Ioc 0 (0 + ((n+1 : ℕ) : ℝ))) :=
    fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos hx.1 h hr0.le
  have h := ha.sum_le_integral_of_integrableOn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp
      (intervalIntegral.intervalIntegrable_rpow' hr))
  rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r+1 ≠ 0),
    sub_zero, Finset.sum_range_succ] at h
  simp only [zero_add, Nat.cast_succ] at h
  have hsum : (∑ i : Fin n, (i.val+1 : ℝ) ^ r) ≤ (n+1 : ℝ) ^ (r+1) / (r+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k+1 : ℝ) ^ r)]
    exact (le_add_of_nonneg_right (by positivity)).trans h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_add]
  apply add_le_add (by nlinarith : t * n ≤ 1)
  simp only [slice, Real.mul_rpow (by positivity : (0 : ℝ) ≤ (_ : ℕ)+1) ht.le,
    ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (by positivity :
    0 ≤ t ^ r)) ht.le).trans_eq ?_
  rw [Real.rpow_add_one (by positivity : (n+1 : ℝ) ≠ 0)]
  have he := Real.mul_rpow (z := r) (by positivity : (0 : ℝ) ≤ n+1) ht.le
  rw [htn, Real.one_rpow] at he
  calc
    _ = ((n+1 : ℝ)*t) * ((n+1 : ℝ)^r * t^r) / (r+1) := by ring
    _ = _ := by rw [htn, ← he, one_mul]

private def budget (r C : ℝ) := halfBound * C / floorHeat * (2 * (1 + 1/(r+1)))

private theorem bridge_bound {r C : ℝ} (hr : -1 < r) (hr0 : r < 0) (hc : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (htn : (n+1 : ℝ)*t = 1) (x z : Ω)
    {V : Ω → ℝ} (hV : BM V)
    (hC : ∀ a : ℝ, 0 < a → ∀ u : Ω, (∫ y, P a (u-y) * |V y| ∂μ) ≤ C * (1+a^r)) :
    t * (∫ ω, ∑ i : Fin n, |V (ω i)| ∂discreteBridge t n x z) ≤ budget r C := by
  have := discreteBridge_probability ht n x z
  let R (i : Fin n) := 1 + slice t i ^ r
  let D := halfBound * C / floorHeat
  have hd : 0 ≤ D := div_nonneg (mul_nonneg half_nn hc) floor_pos.le
  rw [integral_finsetSum _ fun i _ =>
    ((absBM hV).comp (measurable_pi_apply i)).int (discreteBridge t n x z)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    marginal_bound ht htn i x z (absBM hV) (fun _ => abs_nonneg _) hC) ht.le).trans ?_
  change t * (∑ i : Fin n, D * (R i + R (Fin.revPerm i))) ≤ _
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp]
  calc
    _ = D * (2 * (t * ∑ i : Fin n, R i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (riemann_bound hr hr0 ht n htn) (by norm_num)) hd

private theorem actionBM {n : ℕ} {V : Ω → ℝ} (hV : BM V) (t : ℝ) :
    BM (fun ω : Paths n => -t * ∑ i, V (ω i)) :=
  (BM.const _).mul (BM.sum fun i => hV.comp (measurable_pi_apply i))

private theorem jensen {r C : ℝ} (hr : -1 < r) (hr0 : r < 0) (hc : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (htn : (n+1 : ℝ)*t = 1) (x z : Ω)
    {V : Ω → ℝ} (hV : BM V)
    (hC : ∀ a : ℝ, 0 < a → ∀ u : Ω, (∫ y, P a (u-y) * |V y| ∂μ) ≤ C * (1+a^r)) :
    floorHeat * Real.exp (-budget r C) ≤
      pathInt t n x z (fun ω => Real.exp (-t * ∑ i, V (ω i))) := by
  let ν := discreteBridge t n x z
  have : IsProbabilityMeasure ν := discreteBridge_probability ht n x z
  have hA := actionBM (n := n) hV t
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ => Set.mem_univ _) (hA.int ν) (hA.exp.int ν)
  have hd : floorHeat ≤ P ((n+1 : ℝ)*t) (x-z) := by
    rw [htn]
    exact (torusHeatKernel6_bounds one_pos _).1
  have he : -budget r C ≤ ∫ ω, -t * ∑ i, V (ω i) ∂ν := by
    rw [integral_const_mul, neg_mul, neg_le_neg_iff]
    refine le_trans ?_ (bridge_bound hr hr0 hc ht htn x z hV hC)
    exact mul_le_mul_of_nonneg_left (integral_mono
      ((BM.sum fun i : Fin n => hV.comp (measurable_pi_apply i)).int ν)
      ((BM.sum fun i : Fin n => (absBM hV).comp (measurable_pi_apply i)).int ν)
      (fun ω => Finset.sum_le_sum fun i _ => le_abs_self _)) ht.le
  have h := (Real.exp_le_exp.mpr he).trans hj
  rw [bridge_integral ht] at h
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans
    ((le_div_iff₀ (floor_pos.trans_le hd)).mp h)

/-! Finite-dimensional integral kernel. The exponential at z stays outside
the n-dimensional path integral, including when n = 0. -/

def discreteTrotterKernel (V : Ω → ℝ) (t : ℝ) (n : ℕ) (x z : Ω) : ℝ :=
  Real.exp (-t * V z) * ∫ ω, pathDensity t n x z ω *
    Real.exp (-t * ∑ i, V (ω i)) ∂(Measure.pi fun _ : Fin n => μ)

private theorem kernelBM {V : Ω → ℝ} (hV : BM V) {t : ℝ} (ht : 0 < t)
    (n : ℕ) {A : Type} [MeasurableSpace A] {x z : A → Ω}
    (hx : Measurable x) (hz : Measurable z) :
    BM (fun a => discreteTrotterKernel V t n (x a) (z a)) := by
  refine ((BM.const (-t)).mul (hV.comp hz)).exp.mul ?_
  apply BM.integral (ν := pathVol n)
  exact (pathBM ht n (hx.comp measurable_fst) (hz.comp measurable_fst) measurable_snd).mul
    ((actionBM hV t).exp.comp measurable_snd)

theorem discreteTrotterKernel_zero (V : Ω → ℝ) (t : ℝ) (x z : Ω) :
    discreteTrotterKernel V t 0 x z = P t (x-z) * Real.exp (-t * V z) := by
  change Real.exp _ * pathInt t 0 x z (fun ω => Real.exp (-t * ∑ i, V (ω i))) = _
  simp [pathInt_zero, mul_comm]

private theorem kernel_succ {V : Ω → ℝ} (hV : BM V) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (x z : Ω) :
    discreteTrotterKernel V t (n+1) x z =
      ∫ y, P t (x-y) * Real.exp (-t * V y) * discreteTrotterKernel V t n y z ∂μ := by
  let F (a : Ω × Paths n) := Real.exp (-t * V a.1) * Real.exp (-t * ∑ i, V (a.2 i))
  have hF : BM F := (((BM.const (-t)).mul (hV.comp measurable_fst)).exp).mul
    ((actionBM hV t).exp.comp measurable_snd)
  have he (ω : Paths (n+1)) :
      Real.exp (-t * ∑ i, V (ω i)) = F (ω 0, fun i => ω i.succ) := by
    rw [Fin.sum_univ_succ, mul_add, Real.exp_add]
  change Real.exp _ * pathInt t (n+1) x z (fun ω => Real.exp (-t * ∑ i, V (ω i))) = _
  simp_rw [he]
  rw [pathInt_succ ht n x z hF, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [pathInt, F, discreteTrotterKernel, pathVol,
    mul_left_comm (pathDensity t n y z _) (Real.exp (-t * V y)), integral_const_mul]
  ring

section Representation

variable {p : ℝ≥0∞} {hp : 1 ≤ p} {htop : p ≠ ⊤}
  (v : Lp0Torus3 p hp htop) (w : AdmissiblePairInteraction) (lam : ℝ)

private theorem re_integral {F : Ω → ℂ} (hF : Integrable F μ) :
    (∫ y, F y ∂μ).re = ∫ y, (F y).re ∂μ := (integral_re hF).symm

private theorem re_integrable (f : L2ScalarTorus2) : Integrable (fun y => (f y).re) μ :=
  ((Lp.memLp f).integrable (by norm_num)).re

private theorem step_re {t : ℝ} (ht : 0 < t) (M : ℝ) (f : L2ScalarTorus2) :
    ∀ᵐ x ∂μ, ((freeHeatSemigroup t ∘L expNegTruncatedPotentialOp v w lam t M) f x).re =
      ∫ y, P t (x-y) * Real.exp (-t * truncatedPotential v w lam M y) * (f y).re ∂μ := by
  let g := expNegTruncatedPotentialOp v w lam t M f
  filter_upwards [freeHeatSemigroup_eq_conv ht g] with x hx
  have hk : BM (fun y : Ω => P t (x-y)) := heat_comp ht measurable_const measurable_id
  obtain ⟨C,hC⟩ := hk.bound
  have hi : Integrable (fun y => (P t (x-y) : ℂ) * g y) μ :=
    ((Lp.memLp g).integrable (by norm_num)).bdd_mul hk.meas.complex_ofReal.aestronglyMeasurable
      (.of_forall fun y => by rw [Complex.norm_real]; exact hC y)
  change (freeHeatSemigroup t g x).re = _
  rw [hx, re_integral hi]
  apply integral_congr_ae
  filter_upwards [expNegTruncatedPotentialOp_apply_ae v w lam t M f] with y hy
  simp only [g, hy, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_assoc]

private theorem power_re {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (n : ℕ)
    (f : L2ScalarTorus2) :
    ∀ᵐ x ∂μ, (((freeHeatSemigroup t ∘L expNegTruncatedPotentialOp v w lam t M) ^ (n+1)) f x).re =
      ∫ z, discreteTrotterKernel (truncatedPotential v w lam M) t n x z * (f z).re ∂μ := by
  let A := freeHeatSemigroup t ∘L expNegTruncatedPotentialOp v w lam t M
  let V := truncatedPotential v w lam M
  have hV : BM V := truncBM v w lam hM
  induction n with
  | zero =>
    simp only [zero_add, pow_one, discreteTrotterKernel_zero]
    exact step_re v w lam ht M f
  | succ n ih =>
    rw [pow_succ']
    filter_upwards [step_re v w lam ht M ((A ^ (n+1)) f)] with x hx
    rw [mul_apply_eq_comp, hx]
    let W (y : Ω) := P t (x-y) * Real.exp (-t * V y)
    have hW : BM W := (heat_comp ht measurable_const measurable_id).mul
      (((BM.const _).mul hV).exp)
    let K := discreteTrotterKernel V t n
    have hint : Integrable (Function.uncurry fun y z => W y * K y z * (f z).re)
        ((μ).prod μ) :=
      ((hW.comp measurable_fst).mul (kernelBM hV ht n measurable_fst measurable_snd)).mul_int
        ((re_integrable f).comp_snd μ)
    calc
      _ = ∫ y, ∫ z, W y * K y z * (f z).re ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards [ih] with y hy
        simp only [mul_assoc, integral_const_mul, W, K, V, A, hy]
      _ = _ := by
        rw [integral_integral_swap hint]
        simp only [integral_mul_const, kernel_succ hV ht, W, K, V]

theorem discreteTrotterOp_re_eq_kernel (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (f : L2ScalarTorus2) :
    ∀ᵐ x ∂μ, (discreteTrotterOp v w lam (n+1) M f x).re =
      ∫ z, discreteTrotterKernel (truncatedPotential v w lam M) (1 / ((n+1 : ℕ) : ℝ))
        n x z * (f z).re ∂μ :=
  power_re v w lam (by positivity) hM n f

private theorem inner_re_eq (g u : L2ScalarTorus2) (hg : ∀ᵐ x ∂μ, (g x).im = 0) :
    (⟪g,u⟫_ℂ).re = ∫ x, (g x).re * (u x).re ∂μ := by
  rw [L2.inner_def, re_integral (L2.integrable_inner g u)]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    hx, neg_zero, zero_mul, sub_zero, mul_comm]

theorem discreteTrotterOp_inner_re_eq_kernel (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (f g : L2ScalarTorus2) (hg : ∀ᵐ x ∂μ, (g x).im = 0) :
    (⟪g,discreteTrotterOp v w lam (n+1) M f⟫_ℂ).re =
      ∫ x, (g x).re * (∫ z, discreteTrotterKernel (truncatedPotential v w lam M)
        (1 / ((n+1 : ℕ) : ℝ)) n x z * (f z).re ∂μ) ∂μ := by
  rw [inner_re_eq _ _ hg]
  apply integral_congr_ae
  filter_upwards [discreteTrotterOp_re_eq_kernel v w lam n hM f] with x hx
  rw [hx]

end Representation

theorem discreteTrotterKernel_eq_bridge (V : Ω → ℝ) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (x z : Ω) :
    discreteTrotterKernel V t n x z = Real.exp (-t * V z) * P ((n+1 : ℝ)*t) (x-z) *
      ∫ ω, Real.exp (-t * ∑ i, V (ω i)) ∂discreteBridge t n x z := by
  rw [bridge_integral ht, mul_assoc, mul_div_cancel₀ _
    (torusHeatKernel6_pos (by positivity) _).ne']
  rfl

theorem discreteBridge_unit_marginal {n : ℕ} (i : Fin n) (x z : Ω)
    {f : Ω → ℝ} (hf : Measurable f) (hB : ∃ C, ∀ y, ‖f y‖ ≤ C) :
    (∫ ω, f (ω i) ∂discreteBridge (1 / (n+1 : ℝ)) n x z) =
      ∫ y, (P ((i.val+1 : ℝ)/(n+1)) (x-y) * P (1-(i.val+1 : ℝ)/(n+1)) (y-z) /
        P 1 (x-z)) * f y ∂μ := by
  have h : (n+1 : ℝ) * (1/(n+1)) = 1 := mul_div_cancel₀ _ (by positivity)
  have he := slice_add h i
  unfold slice at he
  rw [discreteBridge_marginal (by positivity) i x z hf hB, h,
    show (i.rev.val+1 : ℝ) * (1/(n+1)) = 1 - (i.val+1 : ℝ) * (1/(n+1)) by linarith,
    mul_one_div]

theorem discreteBridge_uniform_bound
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) :
    ∃ B : ℝ, ∀ (n : ℕ) (M : ℝ), 0 ≤ M → ∀ x z : Ω,
      (1/(n+1 : ℝ)) * (∫ ω, ∑ i, |truncatedPotential v w lam M (ω i)|
        ∂discreteBridge (1/(n+1 : ℝ)) n x z) ≤ B := by
  obtain ⟨r,C,hr,hr0,hc,hC⟩ := potential_estimate v w lam hp2 hp3
  exact ⟨budget r C, fun n M hM x z => bridge_bound hr hr0 hc (by positivity)
    (mul_div_cancel₀ _ (by positivity)) x z (truncBM v w lam hM) (hC M hM)⟩

/-- With no interior site the endpoint weight is the only potential factor. -/
theorem discreteTrotterKernel_one_lower_bound {p : ℝ≥0∞} {hp : 1 ≤ p} {htop : p ≠ ⊤}
    (v : Lp0Torus3 p hp htop) (w : AdmissiblePairInteraction) (lam M : ℝ)
    (hM : 0 ≤ M) (x z : Ω) :
    ((2 * Real.pi * 1) ^ (-(3/2 : ℝ)) *
      Real.exp (-(3 * Real.pi ^ 2) / (2 * 1))) ^ 2 * Real.exp (-M) ≤
        discreteTrotterKernel (truncatedPotential v w lam M) 1 0 x z := by
  rw [discreteTrotterKernel_zero, neg_one_mul]
  exact mul_le_mul (torusHeatKernel6_bounds one_pos _).1
    (Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans
      (abs_truncatedPotential_le v w lam M hM z))))
    (Real.exp_pos _).le (torusHeatKernel6_pos one_pos _).le

theorem discreteTrotterKernel_lower_bound
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (M : ℝ), 0 ≤ M → ∀ x z : Ω,
      c * Real.exp (-(M / (n+1 : ℝ))) ≤
        discreteTrotterKernel (truncatedPotential v w lam M) (1/(n+1 : ℝ)) n x z := by
  obtain ⟨r,C,hr,hr0,hc,hC⟩ := potential_estimate v w lam hp2 hp3
  refine ⟨floorHeat * Real.exp (-budget r C), mul_pos floor_pos (Real.exp_pos _), ?_⟩
  intro n M hM x z
  have ht : 0 < 1/(n+1 : ℝ) := by positivity
  have htn : (n+1 : ℝ) * (1/(n+1)) = 1 := mul_div_cancel₀ _ (by positivity)
  rw [mul_comm]
  refine mul_le_mul ?_ (jensen hr hr0 hc ht htn x z (truncBM v w lam hM) (hC M hM))
    (mul_pos floor_pos (Real.exp_pos _)).le (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right
    ((le_abs_self _).trans (abs_truncatedPotential_le v w lam M hM z)) (by positivity)

private theorem inner_lower {c : ℝ} (g u : L2ScalarTorus2)
    (hg : ∀ᵐ x ∂μ, (g x).im = 0 ∧ 0 ≤ (g x).re)
    (hu : ∀ᵐ x ∂μ, c ≤ (u x).re) :
    (∫ x, (g x).re ∂μ) * c ≤ (⟪g,u⟫_ℂ).re := by
  rw [← integral_mul_const, L2.inner_def, re_integral (L2.integrable_inner g u)]
  refine integral_mono_ae ((re_integrable g).mul_const _) (L2.integrable_inner (𝕜 := ℂ) g u).re ?_
  filter_upwards [hg, hu] with x hx hy
  change (g x).re * c ≤ (⟪g x, u x⟫_ℂ).re
  simp only [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, hx.1,
    neg_zero, mul_zero, sub_zero]
  rw [mul_comm (u x).re]
  exact mul_le_mul_of_nonneg_left hy hx.2

theorem discreteTrotter_jensen_lower_bound
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (M : ℝ), 0 < M →
      ∀ (f g : L2ScalarTorus2),
        (∀ᵐ X ∂lebesgueTorus3N 2, (f X).im = 0 ∧ 0 ≤ (f X).re) →
        (∀ᵐ X ∂lebesgueTorus3N 2, (g X).im = 0 ∧ 0 ≤ (g X).re) →
        c_star * Real.exp (-(M / (m : ℝ))) *
          (∫ X, (g X).re ∂lebesgueTorus3N 2) * (∫ X, (f X).re ∂lebesgueTorus3N 2) ≤
          (⟪g, discreteTrotterOp v w lam m M f⟫_ℂ).re := by
  obtain ⟨c,hc,hK⟩ := discreteTrotterKernel_lower_bound hp2 hp3 v w |lam|
  rw [abs_of_nonneg hlam] at hK
  refine ⟨c,hc,?_⟩
  rintro (_ | n) hm M hM f g hf hg
  · omega
  rw [mul_comm _ (∫ x, (g x).re ∂μ), mul_assoc]
  apply inner_lower g _ hg
  filter_upwards [discreteTrotterOp_re_eq_kernel v w lam n hM.le f] with x hx
  rw [hx, ← integral_const_mul, Nat.cast_succ]
  have hker : BM (discreteTrotterKernel (truncatedPotential v w lam M) (1/(n+1 : ℝ)) n x) :=
    kernelBM (truncBM v w lam hM.le) (by positivity) n measurable_const measurable_id
  refine integral_mono_ae ((re_integrable f).const_mul _) (hker.mul_int (re_integrable f)) ?_
  filter_upwards [hf] with y hy
  exact mul_le_mul_of_nonneg_right (hK n M hM.le x y) hy.2

end FormalChemPDE.FeynmanKac
