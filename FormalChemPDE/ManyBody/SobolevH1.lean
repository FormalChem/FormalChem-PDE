/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.ManyBody.Config
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # The many-body first-order Sobolev space

The value and all weak derivatives form a closed subspace of a Hilbert direct sum.
Dilating a smooth radial cutoff and convolving with a normalized bump approximate
every element in the graph norm.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace FormalChemPDE

variable {N q : ℕ}

/-- Distributional derivative in the unit coordinate direction indexed by `k`. -/
@[expose] def HasWeakPartialDeriv (u g : L2ManyBody N q) (k : Fin N × Fin 3) : Prop :=
  ∀ φ : Config N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ X, fderiv ℝ φ X (EuclideanSpace.single k 1) • u X = - ∫ X, φ X • g X

private theorem partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Config N → E} (hf : ContDiff ℝ ∞ f) (v : Config N) :
    ContDiff ℝ ∞ (fun X => fderiv ℝ f X v) :=
  (hf.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem integrable_test_smul (u : L2ManyBody N q) {φ : Config N → ℝ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) : Integrable (fun X => φ X • u X) :=
  ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hs

theorem integrable_test_partial_smul (u : L2ManyBody N q) {φ : Config N → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (k : Fin N × Fin 3) :
    Integrable (fun X => fderiv ℝ φ X (EuclideanSpace.single k 1) • u X) :=
  integrable_test_smul u (partial_smooth hφ _).continuous (hs.fderiv_apply ℝ _)

theorem HasWeakPartialDeriv.unique {u g g' : L2ManyBody N q} {k : Fin N × Fin 3}
    (h : HasWeakPartialDeriv u g k) (h' : HasWeakPartialDeriv u g' k) : g = g' := by
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp g).sub (Lp.memLp g')).locallyIntegrable (by norm_num)) (fun φ hφ hs => by
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (integrable_test_smul g hφ.continuous hs)
        (integrable_test_smul g' hφ.continuous hs)]
      exact sub_eq_zero.mpr (neg_injective ((h φ hφ hs).symm.trans (h' φ hφ hs))))
  exact Lp.ext (hz.mono fun _ hx => sub_eq_zero.mp hx)

abbrev H1GraphAmbient (N q : ℕ) :=
  WithLp 2 (L2ManyBody N q × PiLp 2 (fun _ : Fin N × Fin 3 => L2ManyBody N q))

private def projValue : H1GraphAmbient N q →L[ℂ] L2ManyBody N q := WithLp.fstL 2 ℂ _ _

private def projPartial (k : Fin N × Fin 3) : H1GraphAmbient N q →L[ℂ] L2ManyBody N q :=
  (PiLp.proj 2 _ k).comp (WithLp.sndL 2 ℂ _ _)

private def testPair {φ : Config N → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    L2ManyBody N q →L[ℂ] SpinSpace N q :=
  let f := fun x => (φ x : ℂ)
  let hf : MemLp f 2 volume := (Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport
    (hs.comp_left Complex.ofReal_zero)
  (ContinuousLinearMap.lsmul ℂ ℂ).lpPairing volume 2 2 (hf.toLp f)

private theorem testPair_apply {φ : Config N → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (u : L2ManyBody N q) : testPair hc hs u = ∫ X, φ X • u X := by
  unfold testPair
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (p := 2) (μ := (volume : Measure (Config N)))
    ((Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero))] with x hx
  exact (congrArg (fun c : ℂ => c • u x) hx).trans (IsScalarTower.algebraMap_smul ℂ (φ x) (u x))

private def weakTest (k : Fin N × Fin 3) {φ : Config N → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) : H1GraphAmbient N q →L[ℂ] SpinSpace N q :=
  (testPair (partial_smooth hφ (EuclideanSpace.single k 1)).continuous
    (hs.fderiv_apply ℝ _)).comp projValue + (testPair hφ.continuous hs).comp (projPartial k)

/-- Each test function and coordinate imposes one continuous linear constraint. -/
def h1Graph (N q : ℕ) : Submodule ℂ (H1GraphAmbient N q) :=
  ⨅ (k : Fin N × Fin 3) (φ : Config N → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ),
    (weakTest k hφ hs).ker

theorem mem_h1Graph_iff (z : H1GraphAmbient N q) :
    z ∈ h1Graph N q ↔ ∀ k, HasWeakPartialDeriv z.fst (z.snd k) k := by
  simp only [h1Graph, Submodule.mem_iInf, HasWeakPartialDeriv]
  apply forall_congr' fun k => forall_congr' fun φ => forall_congr' fun hφ => forall_congr' fun hs => ?_
  change testPair (partial_smooth hφ _).continuous (hs.fderiv_apply ℝ _) z.fst +
    testPair hφ.continuous hs (z.snd k) = 0 ↔ _
  rw [testPair_apply, testPair_apply, add_eq_zero_iff_eq_neg]

theorem isClosed_h1Graph : IsClosed (h1Graph N q : Set (H1GraphAmbient N q)) := by
  simp only [h1Graph, Submodule.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

abbrev SobolevH1 (N q : ℕ) := ↥(h1Graph N q)

namespace SobolevH1

instance : CompleteSpace (SobolevH1 N q) := isClosed_h1Graph.completeSpace_coe

def toL2 : SobolevH1 N q →L[ℂ] L2ManyBody N q := projValue.comp (h1Graph N q).subtypeL

def weakDeriv (k : Fin N × Fin 3) : SobolevH1 N q →L[ℂ] L2ManyBody N q :=
  (projPartial k).comp (h1Graph N q).subtypeL

theorem hasWeakPartialDeriv (u : SobolevH1 N q) (k : Fin N × Fin 3) :
    HasWeakPartialDeriv (toL2 u) (weakDeriv k u) k := (mem_h1Graph_iff u.val).mp u.property k

theorem toL2_injective : Function.Injective (toL2 (N := N) (q := q)) := by
  intro u v h
  apply Subtype.ext
  apply WithLp.ofLp_injective
  apply Prod.ext h
  apply PiLp.ext
  intro k
  exact (h ▸ hasWeakPartialDeriv u k).unique (hasWeakPartialDeriv v k)

theorem norm_toL2_le (u : SobolevH1 N q) : ‖toL2 u‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u.val

theorem norm_sq (u : SobolevH1 N q) :
    ‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ∑ k, ‖weakDeriv k u‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = ‖u.val.fst‖ ^ 2 + ∑ k, ‖u.val.snd k‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]

def gradNormSq (u : SobolevH1 N q) : ℝ := ∑ k, ‖weakDeriv k u‖ ^ 2

def particleGradNormSq (u : SobolevH1 N q) (i : Fin N) : ℝ :=
  ∑ b : Fin 3, ‖weakDeriv (i,b) u‖ ^ 2

theorem gradNormSq_eq_sum_particleGradNormSq (u : SobolevH1 N q) :
    gradNormSq u = ∑ i, particleGradNormSq u i := Fintype.sum_prod_type _

def ofWeakDeriv (u : L2ManyBody N q) (g : Fin N × Fin 3 → L2ManyBody N q)
    (h : ∀ k, HasWeakPartialDeriv u (g k) k) : SobolevH1 N q :=
  ⟨WithLp.toLp 2 (u, WithLp.toLp 2 g), (mem_h1Graph_iff _).mpr h⟩

@[simp] theorem toL2_ofWeakDeriv (u : L2ManyBody N q) (g : Fin N × Fin 3 → L2ManyBody N q)
    (h : ∀ k, HasWeakPartialDeriv u (g k) k) : toL2 (ofWeakDeriv u g h) = u := by rfl

@[simp] theorem weakDeriv_ofWeakDeriv (u : L2ManyBody N q) (g : Fin N × Fin 3 → L2ManyBody N q)
    (h : ∀ k, HasWeakPartialDeriv u (g k) k) (k) : weakDeriv k (ofWeakDeriv u g h) = g k := by rfl

/-- Embed a smooth compactly supported wavefunction using its classical partial derivatives. -/
def ofSmoothCompact (f : Config N → SpinSpace N q) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    SobolevH1 N q := by
  let hf2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  let hg2 (k : Fin N × Fin 3) : MemLp (fun X => fderiv ℝ f X (EuclideanSpace.single k 1)) 2 volume :=
    (partial_smooth hf _).continuous.memLp_of_hasCompactSupport (hs.fderiv_apply ℝ _)
  refine ofWeakDeriv (hf2.toLp f) (fun k => (hg2 k).toLp _) fun k φ hφ hφs => ?_
  let v : Config N := EuclideanSpace.single k 1
  have heq (ψ : Config N → ℝ) {w : Config N → SpinSpace N q} (hw : MemLp w 2 volume) :
      (∫ X, ψ X • hw.toLp w X) = ∫ X, ψ X • w X :=
    integral_congr_ae (hw.coeFn_toLp.mono fun X h => congrArg (ψ X • ·) h)
  rw [heq, heq]
  have hi {ψ : Config N → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
      {w : Config N → SpinSpace N q} (hw : Continuous w) : Integrable (fun X => ψ X • w X) :=
    (hψ.smul hw).integrable_of_hasCompactSupport (hψs.smul_right)
  apply neg_eq_iff_eq_neg.mp
  exact (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (v := v) (hi (partial_smooth hφ v).continuous (hφs.fderiv_apply ℝ v) hf.continuous)
    (hi hφ.continuous hφs (partial_smooth hf v).continuous)
    (hi hφ.continuous hφs hf.continuous) (fun X _ => hφ.differentiable (by simp) X)
    (fun X _ => hf.differentiable (by simp) X)).symm

theorem ofSmoothCompact_toL2_ae (f : Config N → SpinSpace N q) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : ⇑(toL2 (ofSmoothCompact f hf hs)) =ᵐ[volume] f :=
  (hf.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp

theorem ofSmoothCompact_weakDeriv_ae (f : Config N → SpinSpace N q) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (k : Fin N × Fin 3) :
    ⇑(weakDeriv k (ofSmoothCompact f hf hs)) =ᵐ[volume] fun X => fderiv ℝ f X (EuclideanSpace.single k 1) :=
  ((partial_smooth hf _).continuous.memLp_of_hasCompactSupport (hs.fderiv_apply ℝ _)).coeFn_toLp

end SobolevH1

theorem dense_H1_in_L2 : Dense (Set.range (SobolevH1.toL2 (N := N) (q := q))) := by
  apply (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure (Config N)))
    (F := SpinSpace N q) (p := 2) (by norm_num)).mono
  rintro u ⟨f, h, hs, hf⟩
  exact ⟨SobolevH1.ofSmoothCompact f hf hs, Lp.ext ((SobolevH1.ofSmoothCompact_toL2_ae f hf hs).trans h.symm)⟩

section Translation

variable {E : Type*} [NormedAddCommGroup E]

def translateL2 (h : Config N) (u : Lp E 2 (volume : Measure (Config N))) :
    Lp E 2 (volume : Measure (Config N)) := Lp.compMeasurePreserving _ (measurePreserving_add_left volume h) u

theorem translateL2_ae (h : Config N) (u : Lp E 2 (volume : Measure (Config N))) :
    ⇑(translateL2 h u) =ᵐ[volume] fun X => u (h + X) := Lp.coeFn_compMeasurePreserving _ _

private theorem continuous_translateL2_of_compact (u : Lp E 2 (volume : Measure (Config N)))
    {f : Config N → E} (hf : ⇑u =ᵐ[volume] f) (hs : HasCompactSupport f) (hc : Continuous f) :
    Continuous (fun h => translateL2 h u) := by
  have hrep (h : Config N) : ⇑(translateL2 h u) =ᵐ[volume] fun x => f (h + x) :=
    (translateL2_ae h u).trans ((measurePreserving_add_left volume h).quasiMeasurePreserving.ae hf)
  obtain ⟨R, _, hR⟩ := hs.exists_pos_le_norm
  apply continuous_iff_continuousAt.mpr
  intro h₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let K := Metric.closedBall (0 : Config N) (R + ‖h₀‖ + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  let I : Lp ℝ 2 (volume : Measure (Config N)) :=
    indicatorConstLp 2 hK.measurableSet hK.measure_lt_top.ne 1
  let a := ε / (‖I‖ + 1)
  have ha : 0 < a := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hc) a ha
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun h hh => ?_⟩
  have hb : ‖translateL2 h u - translateL2 h₀ u‖ ≤ a * ‖I‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hI : ⇑I =ᵐ[volume] K.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_sub (translateL2 h u) (translateL2 h₀ u), hrep h, hrep h₀, hI]
      with x hx hx₁ hx₂ hi
    rw [hx, Pi.sub_apply, hx₁, hx₂, hi]
    by_cases hmem : x ∈ K
    · rw [indicator_of_mem hmem, norm_one, mul_one, ← dist_eq_norm]
      exact (hmod (a := h + x) (b := h₀ + x) (by simpa [dist_eq_norm] using (lt_min_iff.mp hh).1)).le
    · rw [indicator_of_notMem hmem, norm_zero, mul_zero]
      change x ∉ Metric.closedBall 0 _ at hmem
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
      have hn : ‖h‖ - ‖h₀‖ ≤ dist h h₀ := by simpa only [dist_eq_norm] using norm_sub_norm_le h h₀
      have hb' (s : Config N) : ‖x‖ ≤ ‖s + x‖ + ‖s‖ := by simpa using norm_sub_le (s + x) s
      rw [hR _ (by linarith [hb' h, (lt_min_iff.mp hh).2]),
        hR _ (by linarith [hb' h₀]), sub_zero, norm_zero]
  rw [dist_eq_norm]
  apply hb.trans_lt
  calc a * ‖I‖ < a * (‖I‖ + 1) := by nlinarith
       _ = ε := div_mul_cancel₀ _ (by positivity)

theorem continuous_translateL2 [NormedSpace ℝ E] (u : Lp E 2 (volume : Measure (Config N))) :
    Continuous (fun h => translateL2 h u) := by
  have hj : Continuous (fun p : Lp E 2 (volume : Measure (Config N)) × Config N =>
      translateL2 p.2 p.1) := by
    apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 (Lp.dense_hasCompactSupport_contDiff (by norm_num))
    · rintro v ⟨f, hf, hs, hc⟩
      exact continuous_translateL2_of_compact v hf hs hc.continuous
    · intro h
      exact (Lp.isometry_compMeasurePreserving (measurePreserving_add_left volume h)).lipschitzWith
  exact hj.comp (continuous_const.prodMk continuous_id)

@[simp] theorem translateL2_zero (u : Lp E 2 (volume : Measure (Config N))) :
    translateL2 0 u = u := Lp.ext ((translateL2_ae 0 u).mono fun X h => by simpa using h)

theorem tendsto_norm_translateL2_sub [NormedSpace ℝ E] (u : Lp E 2 (volume : Measure (Config N))) :
    Tendsto (fun h => ‖translateL2 h u - u‖) (𝓝 0) (𝓝 0) := by
  simpa using (((continuous_translateL2 u).sub (continuous_const (y := u))).norm.tendsto (0 : Config N))

end Translation

namespace SobolevH1

private def mulL2 {χ : Config N → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (u : L2ManyBody N q) : L2ManyBody N q :=
  ((hc.memLp_top_of_hasCompactSupport hs volume).smul (Lp.memLp u) (r := 2)).toLp _

private theorem mulL2_ae {χ : Config N → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (u : L2ManyBody N q) : ⇑(mulL2 hc hs u) =ᵐ[volume] fun X => χ X • u X :=
  MemLp.coeFn_toLp _

private theorem weak_cutoff {u g : L2ManyBody N q} {k : Fin N × Fin 3}
    (hg : HasWeakPartialDeriv u g k) {χ : Config N → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) :
    HasWeakPartialDeriv (mulL2 hc.continuous hs u)
      (mulL2 hc.continuous hs g +
        mulL2 (partial_smooth hc _).continuous (hs.fderiv_apply ℝ (EuclideanSpace.single k 1)) u) k := by
  intro φ hφ hφs
  let v : Config N := EuclideanSpace.single k 1
  let D (f : Config N → ℝ) := fun X => fderiv ℝ f X v
  have hD (X : Config N) : D (φ * χ) X = D φ X * χ X + φ X * D χ X := by
    unfold D
    rw [fderiv_mul (hφ.differentiable (by simp) X) (hc.differentiable (by simp) X)]
    simp [mul_comm, add_comm]
  have hleft : (fun X => D φ X • mulL2 hc.continuous hs u X) =ᵐ[volume]
      fun X => (D φ X * χ X) • u X := (mulL2_ae hc.continuous hs u).mono fun X hx => by simp [hx, smul_smul]
  have hright : (fun X => φ X • (mulL2 hc.continuous hs g +
      mulL2 (partial_smooth hc v).continuous (hs.fderiv_apply ℝ v) u) X) =ᵐ[volume]
      fun X => (φ X * χ X) • g X + (φ X * D χ X) • u X := by
    filter_upwards [Lp.coeFn_add (mulL2 hc.continuous hs g)
      (mulL2 (partial_smooth hc v).continuous (hs.fderiv_apply ℝ v) u),
      mulL2_ae hc.continuous hs g, mulL2_ae (partial_smooth hc v).continuous (hs.fderiv_apply ℝ v) u]
      with X ha hb hd
    simp only [Pi.add_apply] at ha
    rw [ha, hb, hd, smul_add, smul_smul, smul_smul]
  have A := integrable_test_smul u ((partial_smooth hφ v).continuous.mul hc.continuous) hs.mul_left
  have B := integrable_test_smul u (hφ.continuous.mul (partial_smooth hc v).continuous) hφs.mul_right
  have C := integrable_test_smul g (hφ.continuous.mul hc.continuous) hφs.mul_right
  change Integrable (fun X => (D φ X * χ X) • u X) at A
  change Integrable (fun X => (φ X * D χ X) • u X) at B
  change Integrable (fun X => (φ X * χ X) • g X) at C
  have he := hg (φ * χ) (hφ.mul hc) hφs.mul_right
  change (∫ X, D (φ * χ) X • u X) = - ∫ X, (φ X * χ X) • g X at he
  simp_rw [hD, add_smul] at he
  rw [integral_add A B] at he
  change (∫ X, D φ X • mulL2 hc.continuous hs u X) = _
  rw [integral_congr_ae hleft, integral_congr_ae hright, integral_add C B]
  rw [eq_neg_iff_add_eq_zero] at he ⊢
  simpa [add_assoc, add_comm, add_left_comm] using he

def cutoff (u : SobolevH1 N q) (χ : Config N → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) : SobolevH1 N q :=
  ofWeakDeriv _ _ fun k => weak_cutoff (hasWeakPartialDeriv u k) hc hs

theorem cutoff_toL2_ae (u : SobolevH1 N q) (χ : Config N → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) : ⇑(toL2 (cutoff u χ hc hs)) =ᵐ[volume] fun X => χ X • toL2 u X :=
  mulL2_ae hc.continuous hs (toL2 u)

theorem cutoff_weakDeriv_ae (u : SobolevH1 N q) (χ : Config N → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (k : Fin N × Fin 3) :
    ⇑(weakDeriv k (cutoff u χ hc hs)) =ᵐ[volume] fun X =>
      χ X • weakDeriv k u X + fderiv ℝ χ X (EuclideanSpace.single k 1) • toL2 u X := by
  exact (Lp.coeFn_add _ _).trans ((mulL2_ae _ _ _).add (mulL2_ae _ _ _))

end SobolevH1

namespace SobolevH1

theorem tendsto_of_components {ι : Type*} {l : Filter ι} {f : ι → SobolevH1 N q} {u : SobolevH1 N q}
    (h : Tendsto (fun i => toL2 (f i)) l (𝓝 (toL2 u)))
    (hg : ∀ k, Tendsto (fun i => weakDeriv k (f i)) l (𝓝 (weakDeriv k u))) :
    Tendsto f l (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  exact ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h.prodMk_nhds
    (((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr hg)))

private theorem mulL2_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a : ι → Config N → ℝ} (ha : ∀ i, Continuous (a i)) (hs : ∀ i, HasCompactSupport (a i))
    {M c : ℝ} (hb : ∀ i x, |a i x - c| ≤ M) (hc : ∀ x, Tendsto (fun i => a i x) l (𝓝 c))
    (u : L2ManyBody N q) : Tendsto (fun i => mulL2 (ha i) (hs i) u) l (𝓝 (c • u)) := by
  let F := fun i x => (a i x - c)^2 * ‖u x‖^2
  have hint := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hF : Tendsto (fun i => ∫ x, F i x) l (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := F) (f := fun _ => (0 : ℝ)) (fun x => M^2 * ‖u x‖^2)
      (.of_forall fun i => (((ha i).sub continuous_const).pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).norm.pow 2))
      (.of_forall fun i => .of_forall fun x => by
        dsimp [F]
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hb i x).trans (le_abs_self _))) (sq_nonneg _))
      (hint.const_mul _) (.of_forall fun x => by
        simpa [F] using ((((hc x).sub_const c).pow 2).mul_const (‖u x‖^2)))
    simpa using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn (i) : ‖mulL2 (ha i) (hs i) u - c • u‖^2 = ∫ x, F i x := by
    let w := mulL2 (ha i) (hs i) u - c • u
    calc
      ‖w‖^2 = inner ℝ w w := (real_inner_self_eq_norm_sq _).symm
      _ = ∫ x, ‖w x‖^2 := by simp only [L2.inner_def, real_inner_self_eq_norm_sq]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (mulL2 (ha i) (hs i) u) (c • u), mulL2_ae (ha i) (hs i) u,
          Lp.coeFn_smul c u] with x hw hm hcu
        change ‖(mulL2 (ha i) (hs i) u - c • u) x‖^2 = _
        rw [hw, Pi.sub_apply, hm, hcu, Pi.smul_apply, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simpa only [← hn, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hF.sqrt

private def invRadius (R : ℝ) : ℝ := (max R 1)⁻¹

private theorem invRadius_pos (R : ℝ) : 0 < invRadius R := inv_pos.mpr (lt_max_of_lt_right zero_lt_one)

private theorem invRadius_tendsto : Tendsto invRadius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ h => by simp [invRadius, h])

private def radialProfile (x : Config N) : ℝ := Real.smoothTransition (2 - ‖x‖ ^ 2)

private theorem radialProfile_smooth : ContDiff ℝ ∞ (radialProfile (N := N)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem radialProfile_compact : HasCompactSupport (radialProfile (N := N)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Config N) 2)
  intro x hx
  contrapose hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [Function.notMem_support]
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_nonneg (‖x‖ - 2)]

private theorem radialProfile_zero : radialProfile (0 : Config N) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  norm_num

def radialCutoffFn (R : ℝ) (X : Config N) : ℝ :=
  radialProfile (invRadius R • X)

theorem radialCutoffFn_apply (R : ℝ) (X : Config N) :
    radialCutoffFn R X = Real.smoothTransition (2 - ‖(max R 1)⁻¹ • X‖ ^ 2) := by rfl

theorem radialCutoffFn_smooth (R : ℝ) :
    ContDiff ℝ ∞ (radialCutoffFn (N := N) R) := by
  unfold radialCutoffFn
  exact radialProfile_smooth.comp (contDiff_id.const_smul _)

theorem radialCutoffFn_compact (R : ℝ) :
    HasCompactSupport (radialCutoffFn (N := N) R) := radialProfile_compact.comp_smul (invRadius_pos R).ne'

def radialCutoff (u : SobolevH1 N q) (R : ℝ) : SobolevH1 N q :=
  cutoff u _ (radialCutoffFn_smooth (N := N) R) (radialCutoffFn_compact (N := N) R)

theorem tendsto_radialCutoff (u : SobolevH1 N q) :
    Tendsto (radialCutoff u) atTop (𝓝 u) := by
  let χ := radialCutoffFn (N := N)
  have hχ := radialCutoffFn_smooth (N := N)
  have hs := radialCutoffFn_compact (N := N)
  have hscale (x : Config N) : Tendsto (fun R => invRadius R • x) atTop (𝓝 0) := by
    simpa using invRadius_tendsto.smul_const x
  have hval (w : L2ManyBody N q) : Tendsto (fun R => mulL2 (hχ R).continuous (hs R) w) atTop (𝓝 w) := by
    simpa only [one_smul] using mulL2_tendsto (fun R => (hχ R).continuous) hs (M := 1) (c := 1)
      (fun R x => by
        change |Real.smoothTransition (2 - ‖invRadius R • x‖ ^ 2) - 1| ≤ 1
        exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2 - ‖invRadius R • x‖ ^ 2)],
          by linarith [Real.smoothTransition.le_one (2 - ‖invRadius R • x‖ ^ 2)]⟩)
      (fun x => by
        simpa only [radialCutoffFn, Function.comp_def, radialProfile_zero] using
          (radialProfile_smooth.continuous.tendsto 0).comp (hscale x)) w
  apply tendsto_of_components (hval _)
  intro k
  let v : Config N := EuclideanSpace.single k 1
  let D := fun R x => fderiv ℝ (χ R) x v
  have hD (R x) : D R x = invRadius R * fderiv ℝ (radialProfile (N := N)) (invRadius R • x) v := by
    let L : Config N →L[ℝ] Config N := invRadius R • ContinuousLinearMap.id ℝ _
    have he := (radialProfile_smooth.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
    exact (congrArg (fun A : Config N →L[ℝ] ℝ => A v) he.fderiv).trans (by simp [L])
  obtain ⟨M, hM⟩ := (radialProfile_compact.fderiv_apply ℝ v).exists_bound_of_continuous
    (partial_smooth radialProfile_smooth v).continuous
  have hgrad := mulL2_tendsto (fun R => (partial_smooth (hχ R) v).continuous)
    (fun R => (hs R).fderiv_apply ℝ v) (M := M) (c := 0) (fun R x => by
      change |D R x - 0| ≤ M
      rw [sub_zero, hD, abs_mul, abs_of_pos (invRadius_pos R)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (le_max_right R 1))).trans
        (hM _)) (fun x => by
      change Tendsto (fun R => D R x) atTop (𝓝 0)
      simp_rw [hD]
      simpa using invRadius_tendsto.mul
        (((partial_smooth radialProfile_smooth v).continuous.tendsto 0).comp (hscale x))) (toL2 u)
  simpa only [radialCutoff, cutoff, weakDeriv_ofWeakDeriv, zero_smul, add_zero] using (hval (weakDeriv k u)).add hgrad

end SobolevH1

section Mollification

open ContinuousLinearMap
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution with the normalized bump, represented by a smooth function at every point. -/
def mollifyFn (η : ContDiffBump (0 : Config N)) (w : Lp E 2 (volume : Measure (Config N))) :
    Config N → E := η.normed volume ⋆[lsmul ℝ ℝ] ⇑w

theorem mollifyFn_smooth (η : ContDiffBump (0 : Config N)) (w : Lp E 2 (volume : Measure (Config N))) :
    ContDiff ℝ ∞ (mollifyFn η w) :=
  η.hasCompactSupport_normed.contDiff_convolution_left _ η.contDiff_normed
    ((Lp.memLp w).locallyIntegrable (by norm_num))

theorem mollifyFn_compact (η : ContDiffBump (0 : Config N)) {w : Lp E 2 (volume : Measure (Config N))}
    {f : Config N → E} (hw : ⇑w =ᵐ[volume] f) (hs : HasCompactSupport f) :
    HasCompactSupport (mollifyFn η w) := by
  unfold mollifyFn
  rw [convolution_congr (lsmul ℝ ℝ) (Filter.EventuallyEq.rfl) hw]
  exact η.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hs

theorem HasWeakPartialDeriv.fderiv_mollifyFn {u g : L2ManyBody N q} {k : Fin N × Fin 3}
    (h : HasWeakPartialDeriv u g k) (η : ContDiffBump (0 : Config N)) (x : Config N) :
    fderiv ℝ (mollifyFn η u) x (EuclideanSpace.single k 1) = mollifyFn η g x := by
  let K := η.normed volume
  let v : Config N := EuclideanSpace.single k 1
  let L := lsmul ℝ ℝ (E := SpinSpace N q)
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hK : ContDiff ℝ ∞ K := η.contDiff_normed
  have hs : HasCompactSupport K := η.hasCompactSupport_normed
  have hd (y : Config N) : fderiv ℝ (fun z => K (x - z)) y v = -(fderiv ℝ K (x - y) v) := by
    have hp := (hK.differentiable (by simp) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    exact (congrArg (fun A : Config N →L[ℝ] ℝ => A v) hp.fderiv).trans (by simp)
  have hi := h (fun y => K (x - y)) (hK.comp (contDiff_const.sub contDiff_id))
    (hs.comp_homeomorph (Homeomorph.subLeft x))
  change (∫ y, fderiv ℝ (fun z => K (x-z)) y v • u y) = - ∫ y, K (x-y) • g y at hi
  simp_rw [hd, neg_smul, integral_neg] at hi
  have hu' := hs.hasFDerivAt_convolution_left L (hK.of_le (by simp)) hu x
  change fderiv ℝ (K ⋆[L] ⇑u) x v = (K ⋆[L] ⇑g) x
  rw [hu'.fderiv, convolution_eq_swap, convolution_lsmul_swap]
  have hi' := (hs.fderiv ℝ).convolutionExists_left (L.precompL (Config N))
    (hK.continuous_fderiv (by simp)) hu x
  rw [ContinuousLinearMap.integral_apply hi'.integrable_swap]
  exact neg_injective hi

/-- The same convolution as a Bochner average of translations in the Hilbert space. -/
def mollifyL2 (η : ContDiffBump (0 : Config N)) (w : Lp E 2 (volume : Measure (Config N))) :
    Lp E 2 (volume : Measure (Config N)) := ∫ h, η.normed volume h • translateL2 (-h) w

variable [CompleteSpace E]

theorem tendsto_mollifyL2 {ι : Type*} {l : Filter ι} {η : ι → ContDiffBump (0 : Config N)}
    (hη : Tendsto (fun i => (η i).rOut) l (𝓝 0)) (w : Lp E 2 (volume : Measure (Config N))) :
    Tendsto (fun i => mollifyL2 (η i) w) l (𝓝 w) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hη
    (continuous_translateL2 w) 0
  simpa only [mollifyL2, convolution_lsmul, zero_sub, translateL2_zero] using h

theorem mollifyL2_ae (η : ContDiffBump (0 : Config N)) (w : Lp E 2 (volume : Measure (Config N))) :
    ⇑(mollifyL2 η w) =ᵐ[volume] mollifyFn η w := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (mollifyFn_smooth η w).continuous.locallyIntegrable
  intro ψ hψ hs
  let P : Lp E 2 (volume : Measure (Config N)) →L[ℝ] E :=
    (lsmul ℝ ℝ).lpPairing volume 2 2 ((hψ.continuous.memLp_of_hasCompactSupport hs).toLp ψ)
  have hP (v : Lp E 2 (volume : Measure (Config N))) : P v = ∫ x, ψ x • v x := by
    unfold P
    rw [lpPairing_eq_integral]
    exact integral_congr_ae (((hψ.continuous.memLp_of_hasCompactSupport hs (p := 2) (μ := volume)).coeFn_toLp).mono
      fun x hx => congrArg (fun s : ℝ => s • v x) hx)
  let K := η.normed volume
  have hi : Integrable (fun h => K h • translateL2 (-h) w) :=
    (η.continuous_normed.smul ((continuous_translateL2 w).comp continuous_neg)).integrable_of_hasCompactSupport
      η.hasCompactSupport_normed.smul_right
  -- Young's scalar inequality bounds the Fubini integrand by two integrable products.
  have hprod : Integrable (fun p : Config N × Config N => ψ p.1 • (K p.2 • w (p.1 - p.2)))
      (volume.prod volume) := by
    have hψ2 := (hψ.continuous.memLp_of_hasCompactSupport hs (p := 2) (μ := volume)).integrable_sq
    have hw2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
    have hK : Integrable K := η.integrable_normed
    have bound := (hψ2.mul_prod hK.norm).add (hK.norm.convolution_integrand (lsmul ℝ ℝ) hw2)
    apply bound.mono' ((hψ.continuous.comp continuous_fst).aestronglyMeasurable.smul
      (η.continuous_normed.aestronglyMeasurable.convolution_integrand (lsmul ℝ ℝ) (Lp.aestronglyMeasurable w)))
    apply Eventually.of_forall
    rintro ⟨x,h⟩
    change ‖ψ x • (K h • w (x-h))‖ ≤ ψ x ^ 2 * ‖K h‖ + ‖K h‖ * ‖w (x-h)‖ ^ 2
    simp only [norm_smul, Real.norm_eq_abs]
    have hh : |ψ x| * ‖w (x-h)‖ ≤ (ψ x)^2 + ‖w (x-h)‖^2 := by
      nlinarith [sq_nonneg (|ψ x| - ‖w (x-h)‖), sq_abs (ψ x), sq_nonneg (ψ x), sq_nonneg ‖w (x-h)‖]
    linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (K h))]
  change (∫ x, ψ x • mollifyL2 η w x) = _
  rw [← hP, mollifyL2, ← P.integral_comp_comm hi]
  calc
    _ = ∫ h, ∫ x, ψ x • (K h • w (x - h)) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro h
      change P (K h • translateL2 (-h) w) = _
      rw [P.map_smul, hP, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [translateL2_ae (-h) w] with x hx
      change K h • (ψ x • translateL2 (-h) w x) = _
      rw [hx, neg_add_eq_sub, smul_comm]
    _ = ∫ x, ∫ h, ψ x • (K h • w (x - h)) := (integral_integral_swap hprod).symm
    _ = _ := by simp only [mollifyFn, convolution_lsmul, integral_smul, K]

end Mollification

namespace SobolevH1

def mollifyCompact (u : SobolevH1 N q) (η : ContDiffBump (0 : Config N))
    {f : Config N → SpinSpace N q} (hu : ⇑(toL2 u) =ᵐ[volume] f) (hs : HasCompactSupport f) : SobolevH1 N q :=
  ofSmoothCompact (mollifyFn η (toL2 u)) (mollifyFn_smooth _ _) (mollifyFn_compact η hu hs)

theorem toL2_mollifyCompact (u : SobolevH1 N q) (η : ContDiffBump (0 : Config N))
    {f : Config N → SpinSpace N q} (hu : ⇑(toL2 u) =ᵐ[volume] f) (hs : HasCompactSupport f) :
    toL2 (mollifyCompact u η hu hs) = mollifyL2 η (toL2 u) :=
  Lp.ext ((ofSmoothCompact_toL2_ae _ _ _).trans (mollifyL2_ae _ _).symm)

theorem weakDeriv_mollifyCompact (u : SobolevH1 N q) (η : ContDiffBump (0 : Config N))
    {f : Config N → SpinSpace N q} (hu : ⇑(toL2 u) =ᵐ[volume] f) (hs : HasCompactSupport f)
    (k : Fin N × Fin 3) : weakDeriv k (mollifyCompact u η hu hs) = mollifyL2 η (weakDeriv k u) := by
  apply Lp.ext
  exact ((ofSmoothCompact_weakDeriv_ae _ _ _ k).trans
    (.of_forall fun x => (hasWeakPartialDeriv u k).fderiv_mollifyFn η x)).trans (mollifyL2_ae _ _).symm

theorem tendsto_mollifyCompact (u : SobolevH1 N q) {f : Config N → SpinSpace N q}
    (hu : ⇑(toL2 u) =ᵐ[volume] f) (hs : HasCompactSupport f)
    {ι : Type*} {l : Filter ι} {η : ι → ContDiffBump (0 : Config N)}
    (hη : Tendsto (fun i => (η i).rOut) l (𝓝 0)) :
    Tendsto (fun i => mollifyCompact u (η i) hu hs) l (𝓝 u) := by
  apply tendsto_of_components
  · simpa only [toL2_mollifyCompact] using! tendsto_mollifyL2 hη (toL2 u)
  · intro k
    simpa only [weakDeriv_mollifyCompact] using! tendsto_mollifyL2 hη (weakDeriv k u)

end SobolevH1

theorem dense_smoothCompactSupport_H1 (u : SobolevH1 N q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Config N → SpinSpace N q) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f),
      ‖SobolevH1.ofSmoothCompact f hf hs - u‖ < ε := by
  obtain ⟨R, hR⟩ := ((Metric.tendsto_nhds.mp (u.tendsto_radialCutoff)) (ε / 2) (half_pos hε)).exists
  let w := u.radialCutoff R
  let χ := SobolevH1.radialCutoffFn (N := N) R
  have hc := SobolevH1.radialCutoffFn_smooth (N := N) R
  have hs := SobolevH1.radialCutoffFn_compact (N := N) R
  have hw : ⇑(SobolevH1.toL2 w) =ᵐ[volume] χ • (⇑(SobolevH1.toL2 u)) :=
    u.cutoff_toL2_ae _ hc hs
  let r := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  let η := fun n : ℕ => (⟨r n/2, r n, half_pos (hr _), half_lt_self (hr _)⟩ : ContDiffBump (0 : Config N))
  have hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
    simpa only [η, r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp (w.tendsto_mollifyCompact hw hs.smul_right hη))
    (ε/2) (half_pos hε)).exists
  refine ⟨mollifyFn (η n) (SobolevH1.toL2 w), mollifyFn_smooth _ _, mollifyFn_compact _ hw hs.smul_right, ?_⟩
  change ‖w.mollifyCompact (η n) hw hs.smul_right - u‖ < ε
  rw [← dist_eq_norm]
  exact (dist_triangle _ w _).trans_lt (by linarith)

end FormalChemPDE
