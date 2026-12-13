module

public import FormalChemPDE.ManyBody.Config
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-! # Distributional derivatives and second-order Sobolev spaces in particle coordinates -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Convolution

namespace FormalChemPDE.UCP

/-- Particle-major coordinate order. -/
def configIndex (N : ℕ) : Fin N × Fin 3 ≃ Fin (3 * N) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm N 3))

abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

def configEquivEuclidean (N : ℕ) : Config N ≃ₗᵢ[ℝ] Euclid (3 * N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (configIndex N)

theorem measurePreserving_configEquivEuclidean (N : ℕ) :
    MeasurePreserving (configEquivEuclidean N) volume volume :=
  (configEquivEuclidean N).measurePreserving

variable {N d : ℕ}

@[simp] theorem particlePos_configEquivEuclidean_symm (i : Fin N) (x : Euclid (3 * N))
    (b : Fin 3) : particlePos i ((configEquivEuclidean N).symm x) b =
      x (configIndex N (i,b)) := by
  rw [particlePos_apply, configEquivEuclidean, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

@[simp] theorem configEquivEuclidean_apply (X : Config N) (i : Fin N) (b : Fin 3) :
    configEquivEuclidean N X (configIndex N (i,b)) = particlePos i X b := by
  rw [← particlePos_configEquivEuclidean_symm, LinearIsometryEquiv.symm_apply_apply]

@[simp] theorem configEquivEuclidean_single (k : Fin N × Fin 3) (r : ℝ) :
    configEquivEuclidean N (EuclideanSpace.single k r) =
      EuclideanSpace.single (configIndex N k) r :=
  LinearIsometryEquiv.piLpCongrLeft_single _ _ _

variable {u v g h χ φ : Euclid d → ℂ} {i j : Fin d} {Ω U : Set (Euclid d)}

def coordDeriv (i : Fin d) (u : Euclid d → ℂ) (x : Euclid d) : ℂ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

def classicalLaplacian (u : Euclid d → ℂ) (x : Euclid d) : ℂ :=
  ∑ i, coordDeriv i (coordDeriv i u) x

theorem coordDeriv_contDiff (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    ContDiff ℝ ∞ (coordDeriv i u) :=
  (hu.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem coordDeriv_compact (hu : HasCompactSupport u) (i : Fin d) :
    HasCompactSupport (coordDeriv i u) := hu.fderiv_apply ℝ _

theorem tsupport_coordDeriv_subset (i : Fin d) (u : Euclid d → ℂ) :
    tsupport (coordDeriv i u) ⊆ tsupport u := tsupport_fderiv_apply_subset ℝ _

theorem classicalLaplacian_contDiff (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (classicalLaplacian u) :=
  ContDiff.sum fun i _ => coordDeriv_contDiff (coordDeriv_contDiff hu i) i

theorem tsupport_classicalLaplacian_subset (u : Euclid d → ℂ) :
    tsupport (classicalLaplacian u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun hm =>
    hn (tsupport_coordDeriv_subset i u (tsupport_coordDeriv_subset i _ hm)))

theorem classicalLaplacian_compact (hu : HasCompactSupport u) :
    HasCompactSupport (classicalLaplacian u) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (tsupport_classicalLaplacian_subset u)

private theorem intTest (hg : LocallyIntegrableOn g Ω volume)
    (hp : Continuous φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ Ω) :
    Integrable (fun x => g x * φ x) volume :=
  (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right g φ).trans (subset_tsupport φ))).mp
    (((hg.mono_set ht).integrableOn_isCompact hs).mul_continuousOn hp.continuousOn hs)

/-- Complex bilinear distribution pairing. Both representatives are locally integrable
on the indicated set, so the Bochner integral cannot mask a nonintegrable derivative. -/
structure WeakPair (T : (Euclid d → ℂ) → Euclid d → ℂ) (u g : Euclid d → ℂ)
    (Ω : Set (Euclid d)) : Prop where
  value : LocallyIntegrableOn u Ω volume
  deriv : LocallyIntegrableOn g Ω volume
  test : ∀ φ : Euclid d → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, g x * φ x = ∫ x, u x * T φ x

abbrev HasWeakPartialDerivEuclid (d : ℕ) (u g : Euclid d → ℂ) (i : Fin d)
    (Ω : Set (Euclid d) := univ) : Prop :=
  WeakPair (fun φ => -coordDeriv i φ) u g Ω

abbrev HasWeakLaplacian (d : ℕ) (u g : Euclid d → ℂ)
    (Ω : Set (Euclid d) := univ) : Prop :=
  WeakPair classicalLaplacian u g Ω

variable {T : (Euclid d → ℂ) → Euclid d → ℂ}

theorem WeakPair.mono (hg : WeakPair T u g Ω) (hs : U ⊆ Ω) : WeakPair T u g U :=
  ⟨hg.value.mono_set hs, hg.deriv.mono_set hs,
    fun ψ hp hc ht => hg.test ψ hp hc (ht.trans hs)⟩

theorem WeakPair.unique (hg : WeakPair T u g Ω) (hh : WeakPair T u h Ω) (ho : IsOpen Ω) :
    g =ᵐ[volume.restrict Ω] h := by
  have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.deriv.sub hh.deriv)
    (fun ψ hp hc ht => by
      let f := Complex.ofRealCLM ∘ ψ
      have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hp
      have hs : HasCompactSupport f := hc.comp_left Complex.ofReal_zero
      have ht' : tsupport f ⊆ Ω := (tsupport_comp_subset Complex.ofReal_zero ψ).trans ht
      have eq := (hg.test f hf hs ht').trans (hh.test f hf hs ht').symm
      rw [← sub_eq_zero, ← integral_sub (intTest hg.deriv hf.continuous hs ht')
        (intTest hh.deriv hf.continuous hs ht')] at eq
      simpa only [Pi.sub_apply, Complex.real_smul, sub_mul, mul_comm (Complex.ofReal _),
        f, Function.comp_apply, Complex.ofRealCLM_apply] using eq)
  exact (ae_restrict_iff' ho.measurableSet).mpr
    (hz.mono fun _ hx hm => sub_eq_zero.mp (hx hm))

theorem HasWeakLaplacian.unique (hg : HasWeakLaplacian d u g Ω)
    (hh : HasWeakLaplacian d u h Ω) (ho : IsOpen Ω) : g =ᵐ[volume.restrict Ω] h :=
  WeakPair.unique hg hh ho

theorem HasWeakLaplacian.mono (hg : HasWeakLaplacian d u g Ω) (hs : U ⊆ Ω) :
    HasWeakLaplacian d u g U := WeakPair.mono hg hs

theorem HasWeakPartialDerivEuclid.unique (hg : HasWeakPartialDerivEuclid d u g i Ω)
    (hh : HasWeakPartialDerivEuclid d u h i Ω) (ho : IsOpen Ω) : g =ᵐ[volume.restrict Ω] h :=
  WeakPair.unique hg hh ho

theorem weakLaplacian_unique
    (d : ℕ) (u g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ)
    (h₁ : HasWeakLaplacian d u g₁) (h₂ : HasWeakLaplacian d u g₂) :
    g₁ =ᵐ[volume] g₂ := by
  simpa using h₁.unique h₂ isOpen_univ

def weakRep (T : (Euclid d → ℂ) → Euclid d → ℂ) (u : Euclid d → ℂ) : Euclid d → ℂ := by
  classical
  exact if h : ∃ g, WeakPair T u g univ then h.choose else 0

def weakGrad (d : ℕ) (u : Euclid d → ℂ) (i : Fin d) : Euclid d → ℂ :=
  weakRep (fun φ => -coordDeriv i φ) u

def weakLaplacian (d : ℕ) (u : Euclid d → ℂ) : Euclid d → ℂ :=
  weakRep classicalLaplacian u

theorem WeakPair.canonical (hg : WeakPair T u g univ) :
    WeakPair T u (weakRep T u) univ := by
  have hex : ∃ h, WeakPair T u h univ := ⟨g, hg⟩
  rw [weakRep, dite_eq_left hex]
  exact hex.choose_spec

theorem WeakPair.eq_rep (hg : WeakPair T u g univ) : weakRep T u =ᵐ[volume] g := by
  simpa using hg.canonical.unique hg isOpen_univ

theorem HasWeakLaplacian.eq_weakLaplacian (hg : HasWeakLaplacian d u g) :
    weakLaplacian d u =ᵐ[volume] g := hg.eq_rep

theorem HasWeakLaplacian.eqOn (hg : HasWeakLaplacian d u g Ω) (ho : IsOpen Ω)
    (hh : HasWeakLaplacian d u h) : weakLaplacian d u =ᵐ[volume.restrict Ω] g :=
  (hh.canonical.mono (subset_univ Ω)).unique hg ho

theorem WeakPair.congr (hg : WeakPair T u g Ω) (hu : u =ᵐ[volume] v)
    (hh : g =ᵐ[volume] h) : WeakPair T v h Ω := by
  refine ⟨hg.value.congr (ae_restrict_of_ae hu), hg.deriv.congr (ae_restrict_of_ae hh), ?_⟩
  intro ψ hp hc ht
  exact (integral_congr_ae (hh.symm.mul EventuallyEq.rfl)).trans
    ((hg.test ψ hp hc ht).trans (integral_congr_ae (hu.mul EventuallyEq.rfl)))

theorem HasWeakLaplacian.congr_on (hg : HasWeakLaplacian d u g Ω) (ho : IsOpen Ω)
    (he : u =ᵐ[volume.restrict Ω] v) : HasWeakLaplacian d v g Ω := by
  refine ⟨hg.value.congr he, hg.deriv, ?_⟩
  intro ψ hp hc hs
  rw [hg.test ψ hp hc hs]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with x hx
  by_cases hm : x ∈ Ω
  · rw [hx hm]
  · rw [image_eq_zero_of_notMem_tsupport (f := classicalLaplacian ψ)
      (fun h => hm (hs (tsupport_classicalLaplacian_subset ψ h))), mul_zero, mul_zero]

theorem weakLaplacian_eq_zero_of_not_exists (hn : ¬ ∃ g, HasWeakLaplacian d u g) :
    weakLaplacian d u = 0 := by
  unfold weakLaplacian weakRep
  rw [dite_eq_right hn]

theorem weakLaplacian_of_ae_eq (he : u =ᵐ[volume] v) :
    weakLaplacian d u =ᵐ[volume] weakLaplacian d v := by
  by_cases hex : ∃ g, HasWeakLaplacian d u g
  · obtain ⟨g,hg⟩ := hex
    exact hg.eq_rep.trans (hg.congr he EventuallyEq.rfl).eq_rep.symm
  · have hn : ¬ ∃ g, HasWeakLaplacian d v g :=
      fun ⟨_, hg⟩ => hex ⟨_, hg.congr he.symm EventuallyEq.rfl⟩
    rw [weakLaplacian_eq_zero_of_not_exists hex, weakLaplacian_eq_zero_of_not_exists hn]

theorem WeakPair.add (hg : WeakPair T u g univ) (hh : WeakPair T v h univ)
    (ht : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Continuous (T ψ) ∧ HasCompactSupport (T ψ)) :
    WeakPair T (u + v) (g + h) univ := by
  refine ⟨hg.value.add hh.value, hg.deriv.add hh.deriv, ?_⟩
  intro ψ hp hc hs
  obtain ⟨htp,htc⟩ := ht ψ hp hc
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (intTest hg.deriv hp.continuous hc hs) (intTest hh.deriv hp.continuous hc hs),
    integral_add (intTest hg.value htp htc (subset_univ _))
      (intTest hh.value htp htc (subset_univ _)), hg.test ψ hp hc hs, hh.test ψ hp hc hs]

theorem weakLaplacian_add (hg : HasWeakLaplacian d u g) (hh : HasWeakLaplacian d v h) :
    weakLaplacian d (u + v) =ᵐ[volume] weakLaplacian d u + weakLaplacian d v :=
  (hg.canonical.add hh.canonical fun _ hp hs =>
    ⟨(classicalLaplacian_contDiff hp).continuous, classicalLaplacian_compact hs⟩).eq_rep

theorem WeakPair.smul (hg : WeakPair T u g Ω) (c : ℂ) : WeakPair T (c • u) (c • g) Ω := by
  refine ⟨hg.value.smul c, hg.deriv.smul c, ?_⟩
  intro ψ hp hc hs
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hg.test ψ hp hc hs]

theorem weakLaplacian_smul (c : ℂ) (hg : HasWeakLaplacian d u g) :
    weakLaplacian d (c • u) =ᵐ[volume] c • weakLaplacian d u :=
  (hg.canonical.smul c).eq_rep

theorem HasWeakPartialDerivEuclid.ibp (hg : HasWeakPartialDerivEuclid d u g i Ω)
    (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ Ω) :
    ∫ x, g x * φ x = - ∫ x, u x * coordDeriv i φ x := by
  rw [hg.test φ hp hs ht]
  simp only [Pi.neg_apply, mul_neg, integral_neg]

theorem hasWeakPartialDerivEuclid_of_contDiff (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    HasWeakPartialDerivEuclid d u (coordDeriv i u) i := by
  have hv := hu.continuous.locallyIntegrable.locallyIntegrableOn (μ := volume) univ
  have hd := (coordDeriv_contDiff hu i).continuous.locallyIntegrable.locallyIntegrableOn
    (μ := volume) univ
  refine ⟨hv, hd, ?_⟩
  intro ψ hp hc hs
  simp only [Pi.neg_apply, mul_neg, integral_neg]
  exact neg_eq_iff_eq_neg.mp (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := EuclideanSpace.single i 1) (intTest hd hp.continuous hc hs)
    (intTest hv (coordDeriv_contDiff hp i).continuous (coordDeriv_compact hc i) (subset_univ _))
    (intTest hv hp.continuous hc hs) (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hp.differentiable (by simp) x)).symm

theorem hasWeakLaplacian_trace (hu : LocallyIntegrable u volume)
    {a b : Fin d → Euclid d → ℂ}
    (ha : ∀ i, HasWeakPartialDerivEuclid d u (a i) i)
    (hb : ∀ i, HasWeakPartialDerivEuclid d (a i) (b i) i) :
    HasWeakLaplacian d u (fun x => ∑ i, b i x) := by
  refine ⟨hu.locallyIntegrableOn _, locallyIntegrableOn_univ.mpr
    (locallyIntegrable_finsetSum _ fun i _ => locallyIntegrableOn_univ.mp (hb i).deriv), ?_⟩
  intro ψ hp hc hs
  simp only [classicalLaplacian, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => intTest (hb i).deriv hp.continuous hc hs),
    integral_finsetSum _ (fun i _ => intTest (hu.locallyIntegrableOn univ)
      (coordDeriv_contDiff (coordDeriv_contDiff hp i) i).continuous
      (coordDeriv_compact (coordDeriv_compact hc i) i) (subset_univ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hb i).ibp hp hc hs, (ha i).ibp (coordDeriv_contDiff hp i) (coordDeriv_compact hc i)
    (subset_univ _), neg_neg]

theorem hasWeakLaplacian_of_contDiff (hu : ContDiff ℝ ∞ u) :
    HasWeakLaplacian d u (classicalLaplacian u) :=
  hasWeakLaplacian_trace hu.continuous.locallyIntegrable
    (hasWeakPartialDerivEuclid_of_contDiff hu)
    (fun i => hasWeakPartialDerivEuclid_of_contDiff (coordDeriv_contDiff hu i) i)

theorem weakLaplacian_of_contDiff (hu : ContDiff ℝ ∞ u) :
    weakLaplacian d u =ᵐ[volume] classicalLaplacian u :=
  (hasWeakLaplacian_of_contDiff hu).eq_rep

theorem coordDeriv_mul (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin d) (x : Euclid d) :
    coordDeriv i (u * v) x = u x * coordDeriv i v x + v x * coordDeriv i u x := by
  unfold coordDeriv
  rw [fderiv_mul (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  rfl

theorem HasWeakPartialDerivEuclid.add (hg : HasWeakPartialDerivEuclid d u g i)
    (hh : HasWeakPartialDerivEuclid d v h i) : HasWeakPartialDerivEuclid d (u + v) (g + h) i :=
  WeakPair.add hg hh fun _ hp hs =>
    ⟨(coordDeriv_contDiff hp i).continuous.neg, (coordDeriv_compact hs i).neg⟩

theorem HasWeakPartialDerivEuclid.mul_smooth (hg : HasWeakPartialDerivEuclid d u g i)
    (hp : ContDiff ℝ ∞ χ) :
    HasWeakPartialDerivEuclid d (χ * u) (χ * g + coordDeriv i χ * u) i := by
  have hv := locallyIntegrableOn_univ.mp hg.value
  have hd := locallyIntegrableOn_univ.mp hg.deriv
  have hl : LocallyIntegrable (χ * g) volume := hd.continuous_mul hp.continuous
  have hr : LocallyIntegrable (coordDeriv i χ * u) volume :=
    hv.continuous_mul (coordDeriv_contDiff hp i).continuous
  refine ⟨locallyIntegrableOn_univ.mpr (hv.continuous_mul hp.continuous),
    locallyIntegrableOn_univ.mpr (hl.add hr), ?_⟩
  intro ψ hψ hc hs
  have he := hg.ibp (hp.mul hψ) hc.mul_left (subset_univ _)
  have hi := intTest (hv.locallyIntegrableOn univ) (hp.continuous.mul
    (coordDeriv_contDiff hψ i).continuous) (coordDeriv_compact hc i).mul_left (subset_univ _)
  have hi' := intTest (hv.locallyIntegrableOn univ)
    (hψ.continuous.mul (coordDeriv_contDiff hp i).continuous) hc.mul_right (subset_univ _)
  change (∫ x, g x * (χ * ψ) x) = - ∫ x, u x * coordDeriv i (χ * ψ) x at he
  simp_rw [coordDeriv_mul hp hψ, mul_add] at he
  simp only [Pi.mul_apply] at hi hi'
  rw [integral_add hi hi'] at he
  simp only [Pi.add_apply, add_mul, Pi.neg_apply, mul_neg, integral_neg]
  rw [integral_add (intTest (hl.locallyIntegrableOn _) hψ.continuous hc hs)
    (intTest (hr.locallyIntegrableOn _) hψ.continuous hc hs)]
  simp only [Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] at he ⊢
  linear_combination he

theorem coordDeriv_translate (hu : ContDiff ℝ ∞ u) (i : Fin d) (a : Euclid d) :
    coordDeriv i (fun x => u (x + a)) = fun x => coordDeriv i u (x + a) := by
  funext x
  have he := (hu.differentiable (by simp) (x+a)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const a)
  exact congrArg (fun L : Euclid d →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) he.fderiv

theorem classicalLaplacian_translate (hu : ContDiff ℝ ∞ u) (a : Euclid d) :
    classicalLaplacian (fun x => u (x + a)) = fun x => classicalLaplacian u (x + a) := by
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_translate hu, coordDeriv_translate (coordDeriv_contDiff hu i)]

private theorem local_translate (hu : LocallyIntegrableOn u univ volume) (a : Euclid d) :
    LocallyIntegrableOn (fun x => u (x + a)) univ volume := by
  apply locallyIntegrableOn_univ.mpr
  apply locallyIntegrable_iff.mpr
  intro K hK
  let e := Homeomorph.addRight a
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume a
  exact ((he.integrableOn_comp_preimage e.measurableEmbedding).mpr
    ((locallyIntegrableOn_univ.mp hu).integrableOn_isCompact
      (hK.image e.continuous))).mono_set (subset_preimage_image e K)

theorem WeakPair.translate (hg : WeakPair T u g univ) (a : Euclid d)
    (ht : ∀ ψ, ContDiff ℝ ∞ ψ → T (fun x => ψ (x + -a)) = fun x => T ψ (x + -a)) :
    WeakPair T (fun x => u (x + a)) (fun x => g (x + a)) univ := by
  refine ⟨local_translate hg.value a, local_translate hg.deriv a, ?_⟩
  intro ψ hp hc _
  have he := hg.test (fun x => ψ (x + -a)) (hp.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight (-a))) (subset_univ _)
  rw [ht ψ hp, ← integral_add_right_eq_self (fun x => g x * ψ (x + -a)) a,
    ← integral_add_right_eq_self (fun x => u x * T ψ (x + -a)) a] at he
  simpa only [add_neg_cancel_right] using he

theorem HasWeakPartialDerivEuclid.comp_translate (hg : HasWeakPartialDerivEuclid d u g i)
    (a : Euclid d) : HasWeakPartialDerivEuclid d (fun x => u (x+a)) (fun x => g (x+a)) i :=
  hg.translate a fun _ hp => by rw [coordDeriv_translate hp]; rfl

theorem HasWeakLaplacian.comp_translate (hg : HasWeakLaplacian d u g) (a : Euclid d) :
    HasWeakLaplacian d (fun x => u (x+a)) (fun x => g (x+a)) :=
  hg.translate a fun _ hp => classicalLaplacian_translate hp _

theorem weakLaplacian_comp_translate (hg : HasWeakLaplacian d u g) (a : Euclid d) :
    weakLaplacian d (fun x => u (x+a)) =ᵐ[volume] fun x => weakLaplacian d u (x+a) :=
  (HasWeakLaplacian.comp_translate hg.canonical a).eq_rep

def LocallyMemLp {A B : Type*} [PseudoMetricSpace A] [MeasurableSpace A]
    [NormedAddCommGroup B] (f : A → B) (p : ℝ≥0∞) (μ : Measure A) : Prop :=
  ∀ (x : A) (r : ℝ), 0 < r → MemLp f p (μ.restrict (Metric.ball x r))

theorem LocallyMemLp.mono_exponent {A B : Type*} [PseudoMetricSpace A] [MeasurableSpace A]
    [NormedAddCommGroup B] {f : A → B} {μ : Measure A} [IsFiniteMeasureOnCompacts μ]
    [ProperSpace A] {p q : ℝ≥0∞} (hf : LocallyMemLp f q μ) (hp : p ≤ q) :
    LocallyMemLp f p μ := by
  intro x r hr
  have : IsFiniteMeasure (μ.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact (hf x r hr).mono_exponent hp

private theorem localL2_mul (hu : LocallyMemLp u 2 volume) (hp : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : MemLp (χ * u) 2 volume := by
  obtain ⟨R,hR,hb⟩ := hc.exists_pos_le_norm
  have hl := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
    (hu 0 R hR)
  refine ((hp.continuous.memLp_of_hasCompactSupport (p := ∞) hc).fun_mul hl).ae_eq
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.ball (0 : Euclid d) R
  · rw [indicator_of_mem hx]; rfl
  · rw [indicator_of_notMem hx, Pi.mul_apply, hb x (by simpa using hx), zero_mul, zero_mul]

/-- The first and second weak derivatives are specified independently of their norm bounds. -/
structure HasH2Derivatives (d : ℕ) (u : Euclid d → ℂ) : Prop where
  value : LocallyIntegrable u volume
  first : ∀ i, HasWeakPartialDerivEuclid d u (weakGrad d u i) i
  second : ∀ i j, HasWeakPartialDerivEuclid d (weakGrad d u i) (weakGrad d (weakGrad d u i) j) j

def weakHessian (d : ℕ) (u : Euclid d → ℂ) (i j : Fin d) : Euclid d → ℂ :=
  weakGrad d (weakGrad d u i) j

theorem HasH2Derivatives.trace (hu : HasH2Derivatives d u) :
    HasWeakLaplacian d u (fun x => ∑ i, weakHessian d u i i x) :=
  hasWeakLaplacian_trace hu.value hu.first (fun i => hu.second i i)

theorem HasH2Derivatives.laplacian (hu : HasH2Derivatives d u) :
    HasWeakLaplacian d u (weakLaplacian d u) := hu.trace.canonical

structure IsGlobalH2 (d : ℕ) (u : Euclid d → ℂ) : Prop extends HasH2Derivatives d u where
  memLp : MemLp u 2 volume
  grad_memLp : ∀ i, MemLp (weakGrad d u i) 2 volume
  hessian_memLp : ∀ i j, MemLp (weakHessian d u i j) 2 volume

theorem IsGlobalH2.laplacian_memLp (hu : IsGlobalH2 d u) :
    MemLp (weakLaplacian d u) 2 volume :=
  (memLp_finsetSum _ fun i _ => hu.hessian_memLp i i).ae_eq hu.trace.eq_rep.symm

theorem IsGlobalH2.of_derivatives {a : Fin d → Euclid d → ℂ}
    {b : Fin d → Fin d → Euclid d → ℂ} (hu : MemLp u 2 volume)
    (ha : ∀ i, HasWeakPartialDerivEuclid d u (a i) i)
    (hb : ∀ i j, HasWeakPartialDerivEuclid d (a i) (b i j) j)
    (ha₂ : ∀ i, MemLp (a i) 2 volume) (hb₂ : ∀ i j, MemLp (b i j) 2 volume) :
    IsGlobalH2 d u := by
  have hc (i j : Fin d) : HasWeakPartialDerivEuclid d (weakGrad d u i) (b i j) j :=
    (hb i j).congr (ha i).eq_rep.symm EventuallyEq.rfl
  exact ⟨⟨hu.locallyIntegrable (by norm_num), fun i => (ha i).canonical,
    fun i j => (hc i j).canonical⟩, hu, fun i => (ha₂ i).ae_eq (ha i).eq_rep.symm,
    fun i j => (hb₂ i j).ae_eq (hc i j).eq_rep.symm⟩

theorem IsGlobalH2.of_contDiff (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    IsGlobalH2 d u :=
  of_derivatives (hu.continuous.memLp_of_hasCompactSupport hs)
    (hasWeakPartialDerivEuclid_of_contDiff hu)
    (fun i => hasWeakPartialDerivEuclid_of_contDiff (coordDeriv_contDiff hu i))
    (fun i => (coordDeriv_contDiff hu i).continuous.memLp_of_hasCompactSupport
      (coordDeriv_compact hs i))
    (fun i j => (coordDeriv_contDiff (coordDeriv_contDiff hu i) j).continuous.memLp_of_hasCompactSupport
      (coordDeriv_compact (coordDeriv_compact hs i) j))

theorem IsGlobalH2.translate (hu : IsGlobalH2 d u) (a : Euclid d) :
    IsGlobalH2 d (fun x => u (x+a)) :=
  of_derivatives (hu.memLp.comp_measurePreserving (measurePreserving_add_right volume a))
    (fun i => (hu.first i).comp_translate a) (fun i j => (hu.second i j).comp_translate a)
    (fun i => (hu.grad_memLp i).comp_measurePreserving (measurePreserving_add_right volume a))
    (fun i j => (hu.hessian_memLp i j).comp_measurePreserving (measurePreserving_add_right volume a))

theorem HasH2Derivatives.cutoff_second (hu : HasH2Derivatives d u) (hp : ContDiff ℝ ∞ χ)
    (i j : Fin d) :
    HasWeakPartialDerivEuclid d (χ * weakGrad d u i + coordDeriv i χ * u)
      (χ * weakHessian d u i j + coordDeriv j χ * weakGrad d u i +
        (coordDeriv i χ * weakGrad d u j + coordDeriv j (coordDeriv i χ) * u)) j :=
  ((hu.second i j).mul_smooth hp).add ((hu.first j).mul_smooth (coordDeriv_contDiff hp i))

theorem weakLaplacian_mul_cutoff (hu : HasH2Derivatives d u) (hp : ContDiff ℝ ∞ χ) :
    weakLaplacian d (χ * u) =ᵐ[volume] fun x =>
      χ x * weakLaplacian d u x + 2 * (∑ i, coordDeriv i χ x * weakGrad d u i x) +
        classicalLaplacian χ x * u x := by
  have he := hasWeakLaplacian_trace (u := χ * u) (hu.value.continuous_mul hp.continuous)
    (fun i => (hu.first i).mul_smooth hp) (fun i => hu.cutoff_second hp i i)
  refine he.eq_rep.trans ?_
  filter_upwards [hu.trace.eq_rep] with x hx
  change weakLaplacian d u x = _ at hx
  simp only [hx, Pi.add_apply, Pi.mul_apply, classicalLaplacian, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Local H² in flat coordinates. Distributional equations on all of space restrict
to each ball, with one common choice of representatives on overlaps. -/
structure IsLocalH2Euclid (d : ℕ) (u : Euclid d → ℂ) : Prop extends HasH2Derivatives d u where
  memLp : LocallyMemLp u 2 volume
  grad_memLp : ∀ i, LocallyMemLp (weakGrad d u i) 2 volume
  hessian_memLp : ∀ i j, LocallyMemLp (weakHessian d u i j) 2 volume

def IsLocalH2 (N : ℕ) (u : Config N → ℂ) : Prop :=
  IsLocalH2Euclid (3*N) (u ∘ (configEquivEuclidean N).symm)

theorem IsLocalH2Euclid.laplacian_memLp (hu : IsLocalH2Euclid d u) :
    LocallyMemLp (weakLaplacian d u) 2 volume := fun x r hr =>
  (memLp_finsetSum _ fun i _ => hu.hessian_memLp i i x r hr).ae_eq
    (ae_restrict_of_ae hu.trace.eq_rep.symm)

theorem IsLocalH2Euclid.of_derivatives {a : Fin d → Euclid d → ℂ}
    {b : Fin d → Fin d → Euclid d → ℂ} (hu : LocallyMemLp u 2 volume)
    (ha : ∀ i, HasWeakPartialDerivEuclid d u (a i) i)
    (hb : ∀ i j, HasWeakPartialDerivEuclid d (a i) (b i j) j)
    (ha₂ : ∀ i, LocallyMemLp (a i) 2 volume) (hb₂ : ∀ i j, LocallyMemLp (b i j) 2 volume) :
    IsLocalH2Euclid d u := by
  have hc (i j : Fin d) : HasWeakPartialDerivEuclid d (weakGrad d u i) (b i j) j :=
    (hb i j).congr (ha i).eq_rep.symm EventuallyEq.rfl
  have hv : LocallyIntegrable u volume := by
    intro x
    have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      (hu x 1 zero_lt_one).integrable (by norm_num)⟩
  exact ⟨⟨hv, fun i => (ha i).canonical, fun i j => (hc i j).canonical⟩, hu,
    fun i x r hr => (ha₂ i x r hr).ae_eq (ae_restrict_of_ae (ha i).eq_rep.symm),
    fun i j x r hr => (hb₂ i j x r hr).ae_eq (ae_restrict_of_ae (hc i j).eq_rep.symm)⟩

theorem IsGlobalH2.localize (hu : IsGlobalH2 d u) : IsLocalH2Euclid d u :=
  ⟨hu.toHasH2Derivatives, fun _ _ _ => hu.memLp.restrict _,
    fun i _ _ _ => (hu.grad_memLp i).restrict _, fun i j _ _ _ => (hu.hessian_memLp i j).restrict _⟩

theorem IsGlobalH2.toIsLocalH2
    {N : ℕ} {u : Config N → ℂ} (hu : IsGlobalH2 (3 * N) (u ∘ (configEquivEuclidean N).symm)) :
    IsLocalH2 N u := hu.localize

theorem IsLocalH2Euclid.mul_cutoff (hu : IsLocalH2Euclid d u) (hp : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) : IsGlobalH2 d (χ * u) := by
  apply IsGlobalH2.of_derivatives (localL2_mul hu.memLp hp hs)
    (fun i => (hu.first i).mul_smooth hp) (hu.cutoff_second hp)
  · intro i
    exact (localL2_mul (hu.grad_memLp i) hp hs).add
      (localL2_mul hu.memLp (coordDeriv_contDiff hp i) (coordDeriv_compact hs i))
  · intro i j
    exact ((localL2_mul (hu.hessian_memLp i j) hp hs).add
      (localL2_mul (hu.grad_memLp i) (coordDeriv_contDiff hp j) (coordDeriv_compact hs j))).add
      ((localL2_mul (hu.grad_memLp j) (coordDeriv_contDiff hp i) (coordDeriv_compact hs i)).add
        (localL2_mul hu.memLp (coordDeriv_contDiff (coordDeriv_contDiff hp i) j)
          (coordDeriv_compact (coordDeriv_compact hs i) j)))

structure IsAnnulusH2 (d : ℕ) (δ R : ℝ) (u : Euclid d → ℂ) : Prop extends IsGlobalH2 d u where
  support : ∀ᵐ x ∂volume, u x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R

def IsShiftedAnnulusH2 (N : ℕ) (X₀ : Config N) (δ R : ℝ) (u : Config N → ℂ) : Prop :=
  IsAnnulusH2 (3*N) δ R (fun x => u ((configEquivEuclidean N).symm x + X₀))

theorem IsLocalH2.mul_cutoff {f χ : Config N → ℂ} (hf : IsLocalH2 N f)
    (hp : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    IsGlobalH2 (3*N) ((χ * f) ∘ (configEquivEuclidean N).symm) :=
  IsLocalH2Euclid.mul_cutoff hf (hp.comp (configEquivEuclidean N).symm.contDiff)
    (hs.comp_homeomorph (configEquivEuclidean N).symm.toHomeomorph)

theorem IsLocalH2.shifted_cutoff {f χ : Config N → ℂ} (hf : IsLocalH2 N f)
    (hp : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) {X₀ : Config N} {δ R : ℝ}
    (hr : ∀ X, χ X ≠ 0 → δ ≤ ‖X - X₀‖ ∧ ‖X - X₀‖ ≤ R) :
    IsShiftedAnnulusH2 N X₀ δ R (χ * f) := by
  constructor
  · simpa only [Function.comp_apply, map_add, LinearIsometryEquiv.symm_apply_apply] using
      (hf.mul_cutoff hp hs).translate (configEquivEuclidean N X₀)
  · refine Eventually.of_forall fun x hx => ?_
    simpa using hr _ (left_ne_zero_of_mul hx)

def schrodingerResidual (N : ℕ) (v w : Pos3 → ℝ) (lam E : ℝ) (u : Config N → ℂ)
    (X : Config N) : ℂ :=
  -(1/2 : ℂ) * weakLaplacian (3*N) (u ∘ (configEquivEuclidean N).symm)
    (configEquivEuclidean N X) +
  (((∑ j : Fin N, v (particlePos j X)) +
    lam * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, w (particlePos i X - particlePos j X) - E : ℝ) : ℂ) * u X

section Mollification

open ContinuousLinearMap

variable (ρ : ContDiffBump (0 : Euclid d))

def smoothAverage (ρ : ContDiffBump (0 : Euclid d)) (u : Euclid d → ℂ) : Euclid d → ℂ :=
  ρ.normed volume ⋆[lsmul ℝ ℝ] u

theorem smoothAverage_contDiff (hu : LocallyIntegrable u volume) :
    ContDiff ℝ ∞ (smoothAverage ρ u) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hu

theorem smoothAverage_memLp (hu : MemLp u 2 volume) : MemLp (smoothAverage ρ u) 2 volume :=
  (Lp.memLp _).ae_eq (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top ρ hu)

private theorem coordDeriv_average (hu : LocallyIntegrable u volume) (i : Fin d) :
    coordDeriv i (smoothAverage ρ u) =
      (fun z => fderiv ℝ (ρ.normed volume) z (EuclideanSpace.single i 1)) ⋆[lsmul ℝ ℝ] u := by
  funext x
  let K := ρ.normed volume
  let L := lsmul ℝ ℝ (E := ℂ)
  have hs : HasCompactSupport K := ρ.hasCompactSupport_normed
  have hp : ContDiff ℝ ∞ K := ρ.contDiff_normed
  have hi := (hs.fderiv ℝ).convolutionExists_left (L.precompL (Euclid d))
    (hp.continuous_fderiv (by simp)) hu x
  unfold coordDeriv smoothAverage
  rw [(hs.hasFDerivAt_convolution_left L (hp.of_le (by simp)) hu x).fderiv,
    convolution_eq_swap, convolution_lsmul_swap, ContinuousLinearMap.integral_apply hi.integrable_swap]
  rfl

theorem coordDeriv_average_memLp (hu : MemLp u 2 volume) (i : Fin d) :
    MemLp (coordDeriv i (smoothAverage ρ u)) 2 volume := by
  rw [coordDeriv_average ρ (hu.locallyIntegrable (by norm_num))]
  have hp : ContDiff ℝ ∞ (ρ.normed volume) := ρ.contDiff_normed
  have hc : Continuous (fun z => fderiv ℝ (ρ.normed volume) z (EuclideanSpace.single i 1)) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (Lp.memLp _).ae_eq (TauCeti.convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top
    (hc.integrable_of_hasCompactSupport (ρ.hasCompactSupport_normed.fderiv_apply ℝ _)) hu)

theorem HasWeakPartialDerivEuclid.smoothAverage (hg : HasWeakPartialDerivEuclid d u g i) :
    coordDeriv i (UCP.smoothAverage ρ u) = UCP.smoothAverage ρ g := by
  rw [coordDeriv_average ρ (locallyIntegrableOn_univ.mp hg.value)]
  funext x
  let K := ρ.normed volume
  let e : Euclid d := EuclideanSpace.single i 1
  have hs : HasCompactSupport K := ρ.hasCompactSupport_normed
  have hp : ContDiff ℝ ∞ K := ρ.contDiff_normed
  let ψ := fun y => Complex.ofRealCLM (K (x-y))
  have hψ : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (hp.comp (contDiff_const.sub contDiff_id))
  have hc : HasCompactSupport ψ :=
    (hs.comp_homeomorph (Homeomorph.subLeft x)).comp_left Complex.ofReal_zero
  have hd (y) : coordDeriv i ψ y = -(Complex.ofRealCLM (fderiv ℝ K (x-y) e)) := by
    have he := Complex.ofRealCLM.hasFDerivAt.comp y
      ((hp.differentiable (by simp) (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
    exact (congrArg (fun L : Euclid d →L[ℝ] ℂ => L e) he.fderiv).trans (by simp)
  have he := hg.ibp hψ hc (subset_univ _)
  unfold UCP.smoothAverage
  rw [convolution_lsmul_swap, convolution_lsmul_swap]
  simp_rw [hd] at he
  simp only [ψ, Complex.ofRealCLM_apply, mul_neg, integral_neg, neg_neg] at he
  simpa only [K, e, Complex.real_smul, mul_comm] using he.symm

theorem IsGlobalH2.average_first (hu : IsGlobalH2 d u) (i : Fin d) :
    coordDeriv i (smoothAverage ρ u) = smoothAverage ρ (weakGrad d u i) :=
  (hu.first i).smoothAverage ρ

theorem IsGlobalH2.average_second (hu : IsGlobalH2 d u) (i j : Fin d) :
    coordDeriv j (coordDeriv i (smoothAverage ρ u)) = smoothAverage ρ (weakHessian d u i j) := by
  rw [hu.average_first]
  exact (hu.second i j).smoothAverage ρ

private theorem average_support {δ R : ℝ} (hu : IsAnnulusH2 d δ R u) :
    tsupport (smoothAverage ρ u) ⊆
      {x | δ - ρ.rOut ≤ ‖x‖ ∧ ‖x‖ ≤ R + ρ.rOut} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro x hx
  by_contra hn
  apply hx
  unfold smoothAverage
  rw [convolution_lsmul_swap]
  apply integral_eq_zero_of_ae
  filter_upwards [hu.support] with y hy
  change ρ.normed volume (x-y) • u y = (0 : ℂ)
  by_cases h : u y = 0
  · rw [h, smul_zero]
  by_cases hk : ρ.normed volume (x-y) = 0
  · rw [hk, zero_smul]
  have hm : x-y ∈ Function.support (ρ.normed volume) := hk
  rw [ρ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hm
  have hy' := hy h
  apply False.elim
  apply hn
  change δ - ρ.rOut ≤ ‖x‖ ∧ ‖x‖ ≤ R + ρ.rOut
  constructor
  · linarith [norm_sub_norm_le y x, norm_sub_rev x y]
  · linarith [norm_sub_norm_le x y]

theorem IsGlobalH2.average_laplacian (hu : IsGlobalH2 d u) :
    classicalLaplacian (smoothAverage ρ u) = smoothAverage ρ (weakLaplacian d u) := by
  funext x
  unfold classicalLaplacian
  simp_rw [hu.average_second ρ]
  unfold smoothAverage
  rw [convolution_congr (lsmul ℝ ℝ) (EventuallyEq.rfl (f := ρ.normed volume)) hu.trace.eq_weakLaplacian]
  simp_rw [convolution_lsmul_swap, Finset.smul_sum]
  symm
  apply integral_finsetSum
  intro i _
  exact (ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    ρ.continuous_normed ((hu.hessian_memLp i i).locallyIntegrable (by norm_num)) x).integrable_swap

private theorem small_bumps (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ ρ : ℕ → ContDiffBump (0 : Euclid d),
      (∀ n, (ρ n).rOut < a) ∧ Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := by
  let r (n : ℕ) := min (a/2) ((n : ℝ) + 1)⁻¹
  have hr (n) : 0 < r n := by unfold r; positivity
  refine ⟨fun n => ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩,
    fun n => (min_le_left _ _).trans_lt (half_lt_self ha), ?_⟩
  have ht := (tendsto_const_nhds (x := a/2)).min
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [min_eq_right (half_pos ha).le, one_div] using ht

/-- Simultaneous L² convergence of the value, all first and second derivatives, and the
trace. The expanded annulus is fixed before taking the limit. -/
theorem exists_smooth_approx_annulusH2 {δ R η : ℝ} (hu : IsAnnulusH2 d δ R u) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ f : ℕ → Euclid d → ℂ,
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧
        tsupport (f n) ⊆ {x | δ / 2 < ‖x‖ ∧ ‖x‖ < R + η}) ∧
      Tendsto (fun n => eLpNorm (f n - u) 2 volume) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (coordDeriv i (f n) - weakGrad d u i) 2 volume)
        atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun n => eLpNorm
        (coordDeriv j (coordDeriv i (f n)) - weakHessian d u i j) 2 volume) atTop (𝓝 0)) ∧
      Tendsto (fun n => eLpNorm (classicalLaplacian (f n) - weakLaplacian d u) 2 volume)
        atTop (𝓝 0) := by
  let a := min (δ / 2) η
  have ha : 0 < a := lt_min (half_pos hδ) hη
  obtain ⟨b,hb,ht⟩ := small_bumps d ha
  have conv {w : Euclid d → ℂ} (hw : MemLp w 2 volume) :
      Tendsto (fun n => eLpNorm (smoothAverage (b n) w - w) 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top ht hw
  refine ⟨fun n => smoothAverage (b n) u, ?_, conv hu.memLp, ?_, ?_, ?_⟩
  · intro n
    have hsub := average_support (b n) hu
    refine ⟨smoothAverage_contDiff _ hu.value, ?_, ?_⟩
    · apply (isCompact_closedBall (0 : Euclid d) (R + (b n).rOut)).of_isClosed_subset
        (isClosed_tsupport _)
      intro x hx
      simpa using (hsub hx).2
    · intro x hx
      obtain ⟨hl,hr⟩ := hsub hx
      have hn := hb n
      unfold a at hn
      change δ / 2 < ‖x‖ ∧ ‖x‖ < R + η
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hn
      constructor <;> linarith
  · intro i
    simp_rw [hu.average_first]
    exact conv (hu.grad_memLp i)
  · intro i j
    simp_rw [hu.average_second]
    exact conv (hu.hessian_memLp i j)
  · simp_rw [hu.average_laplacian]
    exact conv hu.laplacian_memLp

end Mollification

section Energy

open scoped InnerProductSpace

private theorem inner_integrable (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => ⟪u x, v x⟫_ℝ) volume := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem inner_ibp (hp : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hi : MemLp (coordDeriv i u) 2 volume) (hj : MemLp (coordDeriv i v) 2 volume) :
    (∫ x, ⟪u x, coordDeriv i v x⟫_ℝ) = -∫ x, ⟪coordDeriv i u x, v x⟫_ℝ :=
  integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerSL ℝ)
    (v := EuclideanSpace.single i 1) (inner_integrable hi hv) (inner_integrable hu hj)
    (inner_integrable hu hv) (fun x _ => hp.differentiable (by simp) x)
    (fun x _ => hq.differentiable (by simp) x)

theorem coordDeriv_comm (hp : ContDiff ℝ ∞ u) (i j : Fin d) :
    coordDeriv i (coordDeriv j u) = coordDeriv j (coordDeriv i u) := by
  funext x
  have hd (k l : Fin d) : coordDeriv k (coordDeriv l u) x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    have hf := ((hp.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single l 1) x)
    exact (congrArg (fun L : Euclid d →L[ℝ] ℂ => L (EuclideanSpace.single k 1))
      hf.fderiv).trans (by simp)
  rw [hd, hd]
  exact hp.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private theorem inner_average_tendsto {ρ : ℕ → ContDiffBump (0 : Euclid d)}
    (ht : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0))
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Tendsto (fun n => ∫ x, ⟪smoothAverage (ρ n) u x, smoothAverage (ρ n) v x⟫_ℝ)
      atTop (𝓝 (∫ x, ⟪u x, v x⟫_ℝ)) := by
  have hlim := (TauCeti.tendsto_normedBumpLp ENNReal.ofNat_ne_top ht (hu.toLp u)).inner
    (𝕜 := ℝ) (TauCeti.tendsto_normedBumpLp ENNReal.ofNat_ne_top ht (hv.toLp v))
  have he : ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x, ⟪u x, v x⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [he] at hlim
  refine hlim.congr fun n => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (ρ n) hu,
    TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (ρ n) hv] with x hx hy
  rw [hx, hy]
  rfl

private theorem average_energy (hu : IsGlobalH2 d u) (ρ : ContDiffBump (0 : Euclid d))
    (i j : Fin d) :
    (∫ x, ⟪smoothAverage ρ (weakHessian d u i j) x, smoothAverage ρ (weakHessian d u i j) x⟫_ℝ) =
      ∫ x, ⟪smoothAverage ρ (weakHessian d u i i) x, smoothAverage ρ (weakHessian d u j j) x⟫_ℝ := by
  let f := smoothAverage ρ u
  have hp : ContDiff ℝ ∞ f := smoothAverage_contDiff ρ hu.value
  have h₁ (k : Fin d) : MemLp (coordDeriv k f) 2 volume := coordDeriv_average_memLp ρ hu.memLp k
  have h₂ (k l : Fin d) : MemLp (coordDeriv l (coordDeriv k f)) 2 volume := by
    unfold f
    rw [hu.average_second]
    exact smoothAverage_memLp ρ (hu.hessian_memLp k l)
  have h₃ (k l m : Fin d) : MemLp (coordDeriv m (coordDeriv l (coordDeriv k f))) 2 volume := by
    unfold f
    rw [hu.average_second]
    exact coordDeriv_average_memLp ρ (hu.hessian_memLp k l) m
  have ha := inner_ibp (coordDeriv_contDiff hp i)
    (coordDeriv_contDiff (coordDeriv_contDiff hp i) j) (h₁ i) (h₂ i j) (h₂ i j) (h₃ i j j)
  have hb := inner_ibp (coordDeriv_contDiff hp i)
    (coordDeriv_contDiff (coordDeriv_contDiff hp j) j) (h₁ i) (h₂ j j) (h₂ i i) (h₃ j j i)
  rw [coordDeriv_comm hp j i, coordDeriv_comm (coordDeriv_contDiff hp j) j i] at ha
  rw [← coordDeriv_comm hp j i] at ha
  simp_rw [← hu.average_second ρ]
  exact neg_injective (ha.symm.trans hb)

theorem IsGlobalH2.mixed_energy (hu : IsGlobalH2 d u) (i j : Fin d) :
    (∫ x, ‖weakHessian d u i j x‖ ^ 2) =
      ∫ x, ⟪weakHessian d u i i x, weakHessian d u j j x⟫_ℝ := by
  obtain ⟨ρ,_,ht⟩ := small_bumps d zero_lt_one
  have ha := inner_average_tendsto ht (hu.hessian_memLp i j) (hu.hessian_memLp i j)
  have hb := inner_average_tendsto ht (hu.hessian_memLp i i) (hu.hessian_memLp j j)
  simpa only [real_inner_self_eq_norm_sq] using
    tendsto_nhds_unique (ha.congr fun n => average_energy hu (ρ n) i j) hb

/-- The Hessian and the weak Laplacian have exactly the same squared L² norm. -/
theorem IsGlobalH2.hessian_energy (hu : IsGlobalH2 d u) :
    ∑ i, ∑ j, (∫ x, ‖weakHessian d u i j x‖ ^ 2) = ∫ x, ‖weakLaplacian d u x‖ ^ 2 := by
  simp_rw [hu.mixed_energy]
  have hi (i j : Fin d) := inner_integrable (hu.hessian_memLp i i) (hu.hessian_memLp j j)
  simp_rw [← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply integral_congr_ae
  filter_upwards [hu.trace.eq_weakLaplacian] with x hx
  rw [hx, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]

theorem IsGlobalH2.grad_energy (hu : IsGlobalH2 d u) :
    ∑ i, (∫ x, ‖weakGrad d u i x‖ ^ 2) = - ∫ x, ⟪u x, weakLaplacian d u x⟫_ℝ := by
  obtain ⟨ρ,_,ht⟩ := small_bumps d zero_lt_one
  have he (i : Fin d) : (∫ x, ‖weakGrad d u i x‖ ^ 2) =
      - ∫ x, ⟪u x, weakHessian d u i i x⟫_ℝ := by
    have ha := inner_average_tendsto ht (hu.grad_memLp i) (hu.grad_memLp i)
    have hb := (inner_average_tendsto ht hu.memLp (hu.hessian_memLp i i)).neg
    simp_rw [← real_inner_self_eq_norm_sq]
    refine tendsto_nhds_unique (ha.congr fun n => ?_) hb
    have hp := smoothAverage_contDiff (ρ n) hu.value
    have hg := coordDeriv_average_memLp (ρ n) hu.memLp i
    have hs : MemLp (coordDeriv i (coordDeriv i (smoothAverage (ρ n) u))) 2 volume := by
      rw [hu.average_second]
      exact smoothAverage_memLp _ (hu.hessian_memLp i i)
    have hi := inner_ibp hp (coordDeriv_contDiff hp i) (smoothAverage_memLp _ hu.memLp) hg hg hs
    simp_rw [← hu.average_second, ← hu.average_first]
    exact neg_eq_iff_eq_neg.mp hi.symm
  simp_rw [he, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun i _ => inner_integrable hu.memLp (hu.hessian_memLp i i))]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu.trace.eq_weakLaplacian] with x hx
  rw [hx, inner_sum]

end Energy

/-- Locality of distributional differentiation, used outside the closed annulus. -/
theorem WeakPair.zero_on (hg : WeakPair T u g univ) (ho : IsOpen Ω)
    (hz : ∀ᵐ x ∂volume, x ∈ Ω → u x = 0)
    (ht : ∀ ψ, tsupport (T ψ) ⊆ tsupport ψ) : ∀ᵐ x ∂volume, x ∈ Ω → g x = 0 := by
  have hw : WeakPair T (0 : Euclid d → ℂ) g Ω := by
    refine ⟨continuous_const.locallyIntegrable.locallyIntegrableOn _,
      hg.deriv.mono_set (subset_univ _), ?_⟩
    intro ψ hp hc hs
    rw [hg.test ψ hp hc (subset_univ _)]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    by_cases hm : x ∈ Ω
    · rw [hx hm]; rfl
    · rw [image_eq_zero_of_notMem_tsupport (f := T ψ) (fun h => hm (hs (ht ψ h))),
        mul_zero, mul_zero]
  have h0 : WeakPair T (0 : Euclid d → ℂ) 0 Ω :=
    ⟨hw.value, hw.value, fun _ _ _ _ => by simp⟩
  exact (ae_restrict_iff' ho.measurableSet).mp (hw.unique h0 ho)

variable {δ R : ℝ}

private theorem support_derivative (hg : WeakPair T u g univ)
    (hs : ∀ᵐ x ∂volume, u x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R)
    (ht : ∀ ψ, tsupport (T ψ) ⊆ tsupport ψ) :
    ∀ᵐ x ∂volume, g x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
  have ho : IsOpen {x : Euclid d | δ ≤ ‖x‖ ∧ ‖x‖ ≤ R}ᶜ :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).isOpen_compl
  have h0 := hg.zero_on ho (hs.mono fun _ h hm => Classical.byContradiction fun hn => hm (h hn)) ht
  exact h0.mono fun _ h hn => Classical.byContradiction fun hm => hn (h hm)

theorem IsAnnulusH2.grad_support (hu : IsAnnulusH2 d δ R u) (i : Fin d) :
    ∀ᵐ x ∂volume, weakGrad d u i x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R :=
  support_derivative (hu.first i) hu.support fun ψ =>
    (tsupport_comp_subset (g := Neg.neg) neg_zero (coordDeriv i ψ)).trans
      (tsupport_coordDeriv_subset i ψ)

theorem IsAnnulusH2.hessian_support (hu : IsAnnulusH2 d δ R u) (i j : Fin d) :
    ∀ᵐ x ∂volume, weakHessian d u i j x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R :=
  support_derivative (hu.second i j) (hu.grad_support i) fun ψ =>
    (tsupport_comp_subset (g := Neg.neg) neg_zero (coordDeriv j ψ)).trans
      (tsupport_coordDeriv_subset j ψ)

theorem IsAnnulusH2.laplacian_support (hu : IsAnnulusH2 d δ R u) :
    ∀ᵐ x ∂volume, weakLaplacian d u x ≠ 0 → δ ≤ ‖x‖ ∧ ‖x‖ ≤ R :=
  support_derivative hu.laplacian hu.support tsupport_classicalLaplacian_subset

section ParticleCoordinates

variable {f ψ : Config N → ℂ}

def configDeriv (k : Fin N × Fin 3) (f : Config N → ℂ) (X : Config N) : ℂ :=
  fderiv ℝ f X (EuclideanSpace.single k 1)

def configWeakGrad (f : Config N → ℂ) (k : Fin N × Fin 3) (X : Config N) : ℂ :=
  weakGrad (3*N) (f ∘ (configEquivEuclidean N).symm) (configIndex N k) (configEquivEuclidean N X)

def configWeakLaplacian (f : Config N → ℂ) (X : Config N) : ℂ :=
  weakLaplacian (3*N) (f ∘ (configEquivEuclidean N).symm) (configEquivEuclidean N X)

theorem coordDeriv_config (hp : ContDiff ℝ ∞ ψ) (k : Fin N × Fin 3) :
    coordDeriv (configIndex N k) (ψ ∘ (configEquivEuclidean N).symm) =
      configDeriv k ψ ∘ (configEquivEuclidean N).symm := by
  funext x
  let e := configEquivEuclidean N
  have hd := (hp.differentiable (by simp) (e.symm x)).hasFDerivAt.comp x e.symm.hasFDerivAt
  unfold coordDeriv
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ ψ (e.symm x) (e.symm (EuclideanSpace.single (configIndex N k) 1)) = _
  rw [← configEquivEuclidean_single]
  change fderiv ℝ ψ (e.symm x) (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  rfl

theorem classicalLaplacian_config (hp : ContDiff ℝ ∞ ψ) (X : Config N) :
    classicalLaplacian (ψ ∘ (configEquivEuclidean N).symm) (configEquivEuclidean N X) =
      ∑ k, configDeriv k (configDeriv k ψ) X := by
  unfold classicalLaplacian
  rw [← (configIndex N).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ContDiff ℝ ∞ (configDeriv k ψ) :=
    (hp.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)
  rw [coordDeriv_config hp, coordDeriv_config hk, Function.comp_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem IsLocalH2.flat (hf : IsLocalH2 N f) :
    IsLocalH2Euclid (3*N) (f ∘ (configEquivEuclidean N).symm) := hf

private theorem local_config {w : Euclid (3*N) → ℂ} (hw : LocallyMemLp w 2 volume) :
    LocallyMemLp (w ∘ configEquivEuclidean N) 2 volume := by
  intro X r hr
  have h := (hw (configEquivEuclidean N X) r hr).comp_measurePreserving
    ((measurePreserving_configEquivEuclidean N).restrict_preimage measurableSet_ball)
  rwa [(configEquivEuclidean N).isometry.preimage_ball] at h

theorem IsLocalH2.memLp (hf : IsLocalH2 N f) : LocallyMemLp f 2 volume := by
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
    local_config hf.flat.memLp

theorem IsLocalH2.grad_memLp (hf : IsLocalH2 N f) (k : Fin N × Fin 3) :
    LocallyMemLp (configWeakGrad f k) 2 volume :=
  local_config (hf.flat.grad_memLp (configIndex N k))

theorem IsLocalH2.laplacian_memLp (hf : IsLocalH2 N f) :
    LocallyMemLp (configWeakLaplacian f) 2 volume :=
  local_config hf.flat.laplacian_memLp

private theorem integral_config (w : Euclid (3*N) → ℂ) :
    ∫ x, w x = ∫ X, w (configEquivEuclidean N X) :=
  ((measurePreserving_configEquivEuclidean N).integral_comp
    (configEquivEuclidean N).toHomeomorph.measurableEmbedding w).symm

theorem IsLocalH2.grad_test (hf : IsLocalH2 N f) (k : Fin N × Fin 3)
    (hp : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    (∫ X, configWeakGrad f k X * ψ X) = - ∫ X, f X * configDeriv k ψ X := by
  have he := (hf.flat.first (configIndex N k)).ibp
    (hp.comp (configEquivEuclidean N).symm.contDiff)
    (hs.comp_homeomorph (configEquivEuclidean N).symm.toHomeomorph) (subset_univ _)
  rw [integral_config, integral_config (fun x =>
    (f ∘ (configEquivEuclidean N).symm) x *
      coordDeriv (configIndex N k) (ψ ∘ (configEquivEuclidean N).symm) x),
    coordDeriv_config hp] at he
  simpa only [configWeakGrad, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using he

theorem IsLocalH2.laplacian_test (hf : IsLocalH2 N f) (hp : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) :
    (∫ X, configWeakLaplacian f X * ψ X) =
      ∫ X, f X * ∑ k, configDeriv k (configDeriv k ψ) X := by
  have he := hf.flat.laplacian.test (ψ ∘ (configEquivEuclidean N).symm)
    (hp.comp (configEquivEuclidean N).symm.contDiff)
    (hs.comp_homeomorph (configEquivEuclidean N).symm.toHomeomorph) (subset_univ _)
  rw [integral_config, integral_config (fun x =>
    (f ∘ (configEquivEuclidean N).symm) x * classicalLaplacian (ψ ∘ (configEquivEuclidean N).symm) x)]
    at he
  simpa only [configWeakLaplacian, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply,
    classicalLaplacian_config hp] using he

theorem IsLocalH2.laplacian_translate (hf : IsLocalH2 N f) (X₀ : Config N) :
    weakLaplacian (3*N) (fun x => f ((configEquivEuclidean N).symm x + X₀)) =ᵐ[volume]
      fun x => configWeakLaplacian f ((configEquivEuclidean N).symm x + X₀) := by
  simpa only [configWeakLaplacian, Function.comp_apply, map_add,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply] using
    weakLaplacian_comp_translate hf.flat.laplacian (configEquivEuclidean N X₀)

end ParticleCoordinates

end FormalChemPDE.UCP
