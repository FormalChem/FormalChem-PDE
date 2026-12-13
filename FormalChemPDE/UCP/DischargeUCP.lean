module

public import FormalChemPDE.UCP.GarrigueUCP
public import FormalChemPDE.UCP.EuclideanH2
public import FormalChemPDE.DFT.Theorem4E1
public import FormalChemPDE.Periodic.Theorem8BHelpers
import all FormalChemPDE.ManyBody.Config
import all FormalChemPDE.Periodic.PeriodicManyBody

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology InnerProductSpace ComplexConjugate
open FormalChemPDE.Coulomb FormalChemPDE.Periodic

namespace FormalChemPDE.UCP

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

variable {N q : ℕ}

/-- The scalar dichotomy does not require any decay at infinity. -/
def HasLocalScalarUCP {N : ℕ} (u : Config N → ℂ) : Prop :=
  (∀ᵐ X ∂volume, u X = 0) ∨ (∀ᵐ X ∂volume, u X ≠ 0)

theorem garrigue_local_scalar_ucp
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p)
    {v w : Pos3 → ℝ} (hv : LocallyMemLp v p volume) (hw : LocallyMemLp w p volume)
    {lam E : ℝ} {u : Config N → ℂ} (hu : IsLocalH2 N u)
    (hpde : schrodingerResidual N v w lam E u =ᵐ[volume] 0) :
    HasLocalScalarUCP u := by
  by_cases hpos : 0 < volume {X | u X = 0}
  · exact .inl (garrigue_ucp_euclidean_of_residual hN hp2 hv hw hu hpde hpos)
  · right
    simpa only [ae_iff, not_ne_iff] using nonpos_iff_eq_zero.mp (not_lt.mp hpos)

private theorem exists_nonzero_spin {A : Type} [MeasurableSpace A] {μ : Measure A}
    {z : Lp (SpinSpace N q) 2 μ} (hz : z ≠ 0) :
    ∃ σ : Fin N → Fin q, ¬ (∀ᵐ X ∂μ, z X σ = 0) := by
  by_contra! h
  apply hz
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr h, Lp.coeFn_zero (SpinSpace N q) 2 μ] with X hx h0
  rw [h0]
  exact PiLp.ext hx

theorem hasUniqueContinuation_of_garrigue_eigenstate
    {n qSpin : ℕ} (v : PotentialSpaceV) (_hv : IsGarriguePotential v)
    {lam E : ℝ} (hlam : 0 ≤ lam) (Ψ : H1As (n + 1) qSpin)
    (_hnorm : ‖H1As.toL2As Ψ‖ = 1)
    (_heig : ∃ h : H1As.toL2As Ψ ∈ (coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam).domain,
      coulombHamiltonian (.ofPotentialSpaceV n qSpin v) lam hlam ⟨H1As.toL2As Ψ, h⟩ =
        (E : ℂ) • H1As.toL2As Ψ) :
    FormalChemPDE.DFT.HasUniqueContinuation Ψ := by
  have hz : (H1As.toL2As Ψ).val ≠ 0 := by
    intro h
    rw [show H1As.toL2As Ψ = 0 from Subtype.ext h, norm_zero] at _hnorm
    exact zero_ne_one _hnorm
  obtain ⟨σ,hσ⟩ := exists_nonzero_spin hz
  obtain ⟨p,hp,_,_,hv,hw⟩ := _hv.toLocallyMemLp
  obtain ⟨hu,he⟩ := coulombHamiltonian_apply_spin_ae v _hv hlam _ _heig σ
  refine ⟨σ, ?_⟩
  rw [← H1As.toL2As_val]
  exact (garrigue_local_scalar_ucp (Nat.succ_pos n) hp hv hw hu he).resolve_left hσ

theorem hasUniqueContinuation_of_nuclearCoulomb_eigenstate
    {n qSpin M : ℕ} (Z : Fin M → ℝ) (R : Fin M → Pos3)
    {lam E : ℝ} (hlam : 0 ≤ lam) (Ψ : H1As (n + 1) qSpin)
    (hnorm : ‖H1As.toL2As Ψ‖ = 1)
    (heig : ∃ h : H1As.toL2As Ψ ∈ (coulombHamiltonian (.nuclearCoulomb Z R) lam hlam).domain,
      coulombHamiltonian (.nuclearCoulomb Z R) lam hlam ⟨H1As.toL2As Ψ, h⟩ =
        (E : ℂ) • H1As.toL2As Ψ) :
    FormalChemPDE.DFT.HasUniqueContinuation Ψ := by
  apply hasUniqueContinuation_of_garrigue_eigenstate _ (nuclearCoulombV_isGarriguePotential Z R)
    (E := E) hlam Ψ hnorm
  rwa [coulombHamiltonian_ofPotentialSpaceV_nuclearCoulomb_eq]

theorem hasUniqueContinuation_of_garrigue_groundState
    {n qSpin : ℕ} (v : PotentialSpaceV) (hv : IsGarriguePotential v)
    {lam E : ℝ} (hlam : 0 ≤ lam) (Ψ : H1As (n + 1) qSpin)
    (hg : DFT.IsGroundState (manyBodyForm (.ofPotentialSpaceV n qSpin v) lam) Ψ E) :
    DFT.HasUniqueContinuation Ψ := by
  obtain ⟨h,he⟩ := hg.is_eigenstate hlam
  exact hasUniqueContinuation_of_garrigue_eigenstate v hv (E := E) hlam Ψ hg.1 ⟨h, he h⟩

/-! ## Transfer between physical torus measure and Euclidean volume -/

def torusCover (N : ℕ) : Config N → Torus3N N :=
  fun X j => euclideanToTorus3 (particlePos j X)

private def flatCover (N : ℕ) : Euclid (3*N) → Torus3N N :=
  torusCover N ∘ (configEquivEuclidean N).symm

private def HasCells {A B : Type} [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace B]
    (F : A → B) (μ : Measure A) (ν : Measure B) : Prop :=
  ∀ x, ∃ s ∈ 𝓝 x, MeasurableSet s ∧ MeasurePreserving F (μ.restrict s) ν

private theorem cube_nhds (x : Fin 3 → ℝ) :
    periodCube (fun i => x i - Real.pi) ∈ 𝓝 x := by
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x Real.pi_pos)
  intro y hy i _
  have h := (norm_le_pi_norm (y - x) i).trans_lt
    (show ‖y - x‖ < Real.pi by rwa [← dist_eq_norm])
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem pos_cells :
    HasCells euclideanToTorus3 volume lebesgueTorus3 := by
  intro x
  have h := PiLp.volume_preserving_ofLp (Fin 3)
  refine ⟨_, (PiLp.continuous_ofLp 2 _).continuousAt.preimage_mem_nhds (cube_nhds x.ofLp),
    h.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ioc), ?_⟩
  exact (measurePreserving_torusLift _).comp (h.restrict_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc))

private theorem config_cells (N : ℕ) :
    HasCells (torusCover N) volume (lebesgueTorus3N N) := by
  intro X
  let t := fun (j : Fin N) (i : Fin 3) => particlePos j X i - Real.pi
  let s := univ.pi fun j => periodCube (t j)
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hc : Continuous (Config.blocks N) := by
    change Continuous (fun Y : Config N => fun j i => Y (j,i))
    fun_prop
  refine ⟨Config.blocks N ⁻¹' s, hc.continuousAt.preimage_mem_nhds ?_, hc.measurable hs, ?_⟩
  · exact set_pi_mem_nhds finite_univ fun j _ => cube_nhds (particlePos j X).ofLp
  · have h := measurePreserving_pi (fun j => volume.restrict (periodCube (t j)))
      (fun _ => lebesgueTorus3) (fun j => measurePreserving_torusLift (t j))
    have he : volume.restrict s = Measure.pi fun j => volume.restrict (periodCube (t j)) :=
      Measure.restrict_pi_pi _ _
    rw [← he] at h
    exact h.comp ((Config.blocks_preserving N).restrict_preimage hs)

private theorem flat_cells (N : ℕ) :
    HasCells (flatCover N) volume (lebesgueTorus3N N) := by
  intro x
  let e := (configEquivEuclidean N).symm
  obtain ⟨s,hs,hm,h⟩ := config_cells N (e x)
  exact ⟨e ⁻¹' s, e.continuous.continuousAt.preimage_mem_nhds hs, e.continuous.measurable hm,
    h.comp (e.measurePreserving.restrict_preimage hm)⟩

section Cells

variable {A B : Type} [MetricSpace A] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {F : A → B}

private theorem HasCells.bound (h : HasCells F μ ν) {K : Set A} (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (μ.restrict K).map F ≤ c • ν := by
  classical
  choose s hs _ hp using h
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun x => interior (s x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hs x)⟩)
  have hsub : K ⊆ ⋃ i : t, s i := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩, interior_subset hx⟩
  refine ⟨Fintype.card t, by finiteness, ?_⟩
  rcases isEmpty_or_nonempty A with he|ha
  · simp [Measure.eq_zero_of_isEmpty μ]
  obtain ⟨a⟩ := ha
  have hm := (hp a).measurable
  apply Measure.le_iff.mpr
  intro U hU
  rw [Measure.map_apply hm hU]
  calc
    _ ≤ (Measure.sum fun i : t => μ.restrict (s i)) (F ⁻¹' U) :=
      (Measure.restrict_mono hsub le_rfl |>.trans Measure.restrict_iUnion_le) _
    _ = ∑' i : t, (μ.restrict (s i)) (F ⁻¹' U) := Measure.sum_apply _ (hm hU)
    _ = ∑' _ : t, ν U := tsum_congr fun i => (hp i).measure_preimage hU.nullMeasurableSet
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

private theorem HasCells.localLp [ProperSpace A] {D : Type} [NormedAddCommGroup D]
    {p : ℝ≥0∞} {f : B → D} (h : HasCells F μ ν) (hf : MemLp f p ν) :
    LocallyMemLp (f ∘ F) p μ := by
  intro x r _
  obtain ⟨c,hc,hb⟩ := h.bound (isCompact_closedBall x r)
  have hm := (h x).choose_spec.2.2.measurable
  exact ((hf.of_measure_le_smul hc hb).comp_measurePreserving
    (show MeasurePreserving F (μ.restrict (Metric.closedBall x r)) _ from ⟨hm,rfl⟩)).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)

private theorem HasCells.ae [ProperSpace A] [Nonempty A] (h : HasCells F μ ν)
    {P : B → Prop} (hp : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (F x) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  rw [← Measure.restrict_univ (μ := μ), ← Metric.iUnion_ball_nat a, ae_restrict_iUnion_iff]
  intro n
  obtain ⟨c,_,hb⟩ := h.bound (isCompact_closedBall a (n : ℝ))
  have hq : QuasiMeasurePreserving F (μ.restrict (Metric.closedBall a n)) ν :=
    ⟨(h a).choose_spec.2.2.measurable.aemeasurable, Measure.absolutelyContinuous_of_le_smul hb⟩
  exact ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall (hq.ae hp)

end Cells

/-- A nontrivial periodic solution is nonzero almost everywhere on the torus.
Only local regularity of its lift is assumed. -/
theorem garrigue_local_scalar_ucp_torus
    (hN : 1 ≤ N) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p)
    {v w : Torus3 → ℝ} (hv : MemLp v p lebesgueTorus3) (hw : MemLp w p lebesgueTorus3)
    {lam E : ℝ} {u : Torus3N N → ℂ} (hm : Measurable u)
    (hn : ¬ (∀ᵐ X ∂lebesgueTorus3N N, u X = 0)) (hu : IsLocalH2 N (u ∘ torusCover N))
    (hpde : schrodingerResidual N (v ∘ euclideanToTorus3) (w ∘ euclideanToTorus3)
      lam E (u ∘ torusCover N) =ᵐ[volume] 0) :
    ∀ᵐ X ∂lebesgueTorus3N N, u X ≠ 0 := by
  obtain ⟨s,_,_,hs⟩ := config_cells N 0
  have descend (P : Torus3N N → Prop) (hP : MeasurableSet {X | P X})
      (h : ∀ᵐ X ∂volume, P (torusCover N X)) : ∀ᵐ X ∂lebesgueTorus3N N, P X := by
    rw [← hs.map_eq, ae_map_iff hs.aemeasurable hP]
    exact ae_restrict_of_ae h
  have hzero := measurableSet_eq_fun hm (measurable_const (a := (0 : ℂ)))
  rcases garrigue_local_scalar_ucp hN hp2 (pos_cells.localLp hv) (pos_cells.localLp hw)
    hu hpde with h|h
  · exact (hn (descend _ hzero h)).elim
  · exact descend _ hzero.compl h

/-! ## Convergence of Fourier sums in distributions across period boundaries -/

private def liftSpin (σ : Fin N → Fin q) (z : L2Torus3N N q) : Euclid (3*N) → ℂ :=
  fun x => z (flatCover N x) σ

private theorem liftSpin_local (σ : Fin N → Fin q) (z : L2Torus3N N q) :
    LocallyMemLp (liftSpin σ z) 2 volume := by
  let P : SpinSpace N q →L[ℂ] ℂ := PiLp.proj 2 _ σ
  exact (flat_cells N).localLp (P.comp_memLp z)

private theorem liftSpin_integrable (σ : Fin N → Fin q) (z : L2Torus3N N q) :
    LocallyIntegrable (liftSpin σ z) volume := by
  intro x
  let : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact ⟨_, Metric.ball_mem_nhds x zero_lt_one,
    (liftSpin_local σ z x 1 zero_lt_one).integrable (by norm_num)⟩

/-- On the support of a test function the pullback is a bounded map on L².
Thus we can pair the Fourier series with the test function term by term. -/
private theorem liftSpin_test_sum (σ : Fin N → Fin q) (z : L2Torus3N N q)
    {φ : Euclid (3*N) → ℂ} (hp : Continuous φ) (hs : HasCompactSupport φ) :
    HasSum (fun k => ∫ x, liftSpin σ (spinFourierMode k (physicalFourierCoeff k z)) x * φ x)
      (∫ x, liftSpin σ z x * φ x) := by
  let μ := (volume : Measure (Euclid (3*N))).restrict (tsupport φ)
  let F := flatCover N
  obtain ⟨c,hc,hb⟩ := (flat_cells N).bound hs
  have hF : MeasurePreserving F μ (μ.map F) :=
    ⟨((flat_cells N) 0).choose_spec.2.2.measurable,rfl⟩
  let P : SpinSpace N q →L[ℂ] ℂ := PiLp.proj 2 _ σ
  let A : Lp ℂ 2 (lebesgueTorus3N N) →L[ℝ] Lp ℂ 2 (μ.map F) :=
    Lp.LpToLpOfMeasureLeSMul hc hb
  let B : Lp ℂ 2 (μ.map F) →ₗᵢ[ℝ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ F hF
  have hg : MemLp (conj ∘ φ) 2 μ :=
    ((Complex.continuous_conj.comp hp).memLp_of_hasCompactSupport
      (hs.comp_left (map_zero _)) (μ := volume)).restrict _
  let L := ((innerSL ℂ (hg.toLp _)).restrictScalars ℝ).comp
    (B.toContinuousLinearMap.comp (A.comp ((P.compLpL 2 (lebesgueTorus3N N)).restrictScalars ℝ)))
  have hL (y : L2Torus3N N q) : L y = ∫ x, liftSpin σ y x * φ x := by
    change ⟪hg.toLp _, B (A (P.compLp y))⟫_ℂ = _
    rw [L2.inner_def]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]))
    apply integral_congr_ae
    have ha : ⇑(A (P.compLp y)) =ᵐ[μ.map F] P.compLp y :=
      Lp.coeFn_LpToLpOfMeasureLeSMul hc hb _
    have hi : μ.map F ≪ lebesgueTorus3N N := Measure.absolutelyContinuous_of_le_smul hb
    have he := hF.quasiMeasurePreserving.ae (ha.trans (hi.ae_eq (P.coeFn_compLp y)))
    have he' : ⇑(B (A (P.compLp y))) =ᵐ[μ] liftSpin σ y :=
      (Lp.coeFn_compMeasurePreserving _ hF).trans he
    filter_upwards [he', hg.coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply, hx, hy, Function.comp_apply, starRingEnd_self_apply]
  let U := physicalFourierEquiv N q
  have h := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (U z))
  change HasSum (fun k => spinFourierMode k (physicalFourierCoeff k z)) (U.symm (U z)) at h
  rw [U.symm_apply_apply] at h
  simpa only [hL] using L.hasSum h

private def flatRow (j : Fin N) : Euclid (3*N) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => PiLp.proj 2 _ (configIndex N (j,i))

private def wave (k : TorusMode N) (x : Euclid (3*N)) : ℂ :=
  ∏ j, (char3 (k j) ∘ torusLift) (flatRow j x)

private theorem wave_smooth (k : TorusMode N) : ContDiff ℝ ∞ (wave k) :=
  contDiff_prod fun j _ => (char3_contDiff_lift (k j)).comp (flatRow j).contDiff

private theorem wave_eq (k : TorusMode N) (x : Euclid (3*N)) :
    wave k x = characterN k (flatCover N x) := by
  refine Finset.prod_congr rfl fun j _ => congrArg (char3 (k j)) (congrArg torusLift ?_)
  funext i
  exact (particlePos_configEquivEuclidean_symm j x i).symm

private theorem wave_deriv (k : TorusMode N) (a : Fin N × Fin 3) (x : Euclid (3*N)) :
    coordDeriv (configIndex N a) (wave k) x =
      (Complex.I * (k a.1 a.2 : ℂ)) * wave k x := by
  let f := fun j => (char3 (k j) ∘ torusLift) ∘ flatRow j
  let e : Euclid (3*N) := EuclideanSpace.single (configIndex N a) 1
  have hd (j : Fin N) : DifferentiableAt ℝ (f j) x :=
    ((char3_contDiff_lift (k j)).comp (flatRow j).contDiff).differentiable (by simp) x
  have hf (j : Fin N) : fderiv ℝ (f j) x e =
      fderiv ℝ (char3 (k j) ∘ torusLift) (flatRow j x) (flatRow j e) := by
    unfold f
    rw [fderiv_comp x
      ((char3_contDiff_lift (k j)).differentiable (by simp) (flatRow j x))
      ((flatRow j).differentiableAt), (flatRow j).fderiv]
    rfl
  change fderiv ℝ (fun y => ∏ j, f j y) x e = _ * ∏ j, f j x
  rw [fderiv_finsetProd (fun j _ => hd j), sum_apply,
    Finset.sum_eq_single_of_mem a.1 (Finset.mem_univ _)]
  · have hr : flatRow a.1 e = Pi.single a.2 1 := by
      funext i
      change e (configIndex N (a.1,i)) = _
      simp [e, EuclideanSpace.single, Pi.single_apply, Prod.ext_iff]
    rw [smul_apply, smul_eq_mul, hf, hr, char3_lift_partial,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ a.1)]
    change _ * (_ * f a.1 x) = _ * (_ * f a.1 x)
    ring
  · intro j _ hj
    have hr : flatRow j e = 0 := by
      funext i
      change e (configIndex N (j,i)) = 0
      simp [e, EuclideanSpace.single, Prod.ext_iff, hj]
    rw [smul_apply, hf, hr, map_zero, smul_zero]

private def modeScalar (σ : Fin N → Fin q) (k : TorusMode N) (v : SpinSpace N q)
    (x : Euclid (3*N)) : ℂ :=
  wave k x * (((Real.sqrt (torusVol ^ N))⁻¹ : ℝ) : ℂ) * v σ

private theorem modeScalar_ae (σ : Fin N → Fin q) (k : TorusMode N) (v : SpinSpace N q) :
    liftSpin σ (spinFourierMode k v) =ᵐ[volume] modeScalar σ k v := by
  filter_upwards [(flat_cells N).ae (spinFourierMode_ae k v)] with x hx
  simp only [liftSpin, hx, PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
    modeScalar, wave_eq]
  ring

private theorem modeScalar_weak (σ : Fin N → Fin q) (k : TorusMode N) (v : SpinSpace N q)
    (a : Fin N × Fin 3) :
    HasWeakPartialDerivEuclid (3*N) (liftSpin σ (spinFourierMode k v))
      (liftSpin σ (spinFourierMode k ((Complex.I * (k a.1 a.2 : ℂ)) • v))) (configIndex N a) := by
  have hs : ContDiff ℝ ∞ (modeScalar σ k v) :=
    ((wave_smooth k).mul contDiff_const).mul contDiff_const
  refine (hasWeakPartialDerivEuclid_of_contDiff hs (configIndex N a)).congr
    (modeScalar_ae σ k v).symm ?_
  refine EventuallyEq.trans (Eventually.of_forall fun x => ?_) (modeScalar_ae σ k _).symm
  have hd := (wave_smooth k).differentiable (by simp) x
  unfold coordDeriv modeScalar
  rw [fderiv_mul_const (hd.mul_const _), fderiv_mul_const hd, smul_apply,
    smul_apply, show fderiv ℝ (wave k) x _ = _ from wave_deriv k a x,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The same net of finite Fourier sections converges in the second-order graph norm. -/
private theorem sum_fourier_h2 (u : H2Torus3N N q) :
    HasSum (fun k => spinFourierModeH2 k
      (physicalFourierCoeff k (H2Torus3N.toL2 (N := N) (q := q) u))) u := by
  let A := H2Torus3N.weightedCoeffs (N := N) (q := q)
  let z := H2Torus3N.toL2 (N := N) (q := q) u
  have he (k : TorusMode N) : A (spinFourierModeH2 k (physicalFourierCoeff k z)) =
      lp.single 2 k (A u k) := by
    refine Subtype.ext (funext fun l => ?_)
    change ((1 + torusFreqSq l : ℝ) : ℂ) • physicalFourierCoeff l
      (spinFourierMode k (physicalFourierCoeff k z)) = _
    rw [coeff_spinFourierMode]
    by_cases h : l = k
    · subst l
      rw [ite_eq_left rfl, lp.single_apply_self]
      rfl
    · simp [h]
  apply A.isometry.tendsto_nhds_iff.mpr
  change Tendsto (fun s : Finset (TorusMode N) =>
    A (∑ k ∈ s, spinFourierModeH2 k (physicalFourierCoeff k z))) atTop (𝓝 (A u))
  have ha (s : Finset (TorusMode N)) (g : TorusMode N → H2Torus3N N q) :
      A (∑ k ∈ s, g k) = ∑ k ∈ s, A (g k) := map_sum A.toLinearMap.toAddMonoidHom g s
  simp only [ha, he]
  exact lp.hasSum_single (by norm_num) (A u)

private theorem symmetric_section (s : Finset (TorusMode N)) :
    ∃ t : Finset (TorusMode N), s ⊆ t ∧
      ∀ (π : Equiv.Perm (Fin N)) k, k ∈ t → modePerm π k ∈ t := by
  refine ⟨Finset.univ.biUnion (fun π => s.image (modePerm π)), ?_, ?_⟩
  · intro k hk
    exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, Finset.mem_image.mpr ⟨k,hk,rfl⟩⟩
  · intro π k hk
    obtain ⟨ρ,_,hr⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_biUnion.mpr ⟨π * ρ, Finset.mem_univ _, Finset.mem_image.mpr ⟨l,hl,rfl⟩⟩

private theorem section_antisymmetric (u : H2AsTorus N q) (s : Finset (TorusMode N))
    (hs : ∀ (π : Equiv.Perm (Fin N)) k, k ∈ s → modePerm π k ∈ s) :
    (∑ k ∈ s, spinFourierModeH2 k
      (physicalFourierCoeff k (H2AsTorus.toL2 (N := N) (q := q) u))) ∈
        antisymmetricH2Subspace N q := by
  let z := H2AsTorus.toL2 (N := N) (q := q) u
  change H2Torus3N.toL2 (N := N) (q := q)
    (∑ k ∈ s, spinFourierModeH2 k (physicalFourierCoeff k z)) ∈ antisymmetricL2TorusSubspace ℂ N q
  rw [show ∀ (g : TorusMode N → H2Torus3N N q),
    H2Torus3N.toL2 (N := N) (q := q) (∑ k ∈ s, g k) = ∑ k ∈ s,
      H2Torus3N.toL2 (N := N) (q := q) (g k) from fun g =>
      map_sum (H2Torus3N.toL2 (N := N) (q := q)).toLinearMap.toAddMonoidHom g s]
  change (∑ k ∈ s, spinFourierMode k (physicalFourierCoeff k z)) ∈ antisymmetricL2TorusSubspace ℂ N q
  apply (mem_antisymmetric_iff _).mpr
  intro π
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_nbij' (modePerm π) (modePerm π).symm (hs π) (hs π.symm)
    (fun _ _ => Equiv.symm_apply_apply _ _) (fun _ _ => Equiv.apply_symm_apply _ _) ?_
  intro k _
  have he : physicalFourierCoeff (modePerm π k) (torusPermL2 ℂ π z) =
      spinPerm π (physicalFourierCoeff k z) :=
    fourierCoeff_of_map_modes _ _ (spinPerm π).toContinuousLinearMap (torusPerm_mode π) z k
  rw [(mem_antisymmetric_iff z).mp u.property π, map_smul] at he
  rw [torusPerm_mode, ← he]
  unfold spinFourierMode
  rw [lp.single_smul, map_smul]

private theorem lift_section (s : Finset (TorusMode N)) (c : TorusMode N → SpinSpace N q) :
      ∀ σ : Fin N → Fin q, ∃ f : Euclid (3*N) → ℂ, ContDiff ℝ ∞ f ∧
        (fun x => (∑ k ∈ s, spinFourierMode k (c k))
          (torusCover N ((configEquivEuclidean N).symm x)) σ) =ᵐ[volume] f ∧
        ∀ x, f x = ∑ k ∈ s, characterN k (torusCover N ((configEquivEuclidean N).symm x)) *
          (((Real.sqrt (torusVol ^ N))⁻¹ : ℝ) : ℂ) *
          c k σ := by
  refine fun σ => ⟨fun x => ∑ k ∈ s, modeScalar σ k (c k) x, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun k _ => ((wave_smooth k).mul contDiff_const).mul contDiff_const
  · filter_upwards [(flat_cells N).ae (Lp.coeFn_finsetSum s (fun k => spinFourierMode k (c k))),
      ae_all_iff.mpr (fun k => modeScalar_ae σ k (c k))] with x hx hx'
    let P : SpinSpace N q →L[ℂ] ℂ := PiLp.proj 2 _ σ
    change P ((∑ k ∈ s, spinFourierMode k (c k)) (flatCover N x)) = _
    rw [hx,Finset.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun k _ => hx' k
  · intro x
    simp only [modeScalar, wave_eq, flatCover, Function.comp_apply]

set_option maxHeartbeats 3500000 in
/-- Finite sections can be enlarged by entire permutation orbits, so that
the approximants themselves are antisymmetric. Each lifted spin component
has a globally smooth representative, even across all the cell faces. -/
theorem torusCover_fourier_approx (u : H2AsTorus N q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (TorusMode N)) (v : H2AsTorus N q), dist v.val u.val < ε ∧
      ∀ σ : Fin N → Fin q, ∃ f : Euclid (3*N) → ℂ, ContDiff ℝ ∞ f ∧
        (fun x => H2AsTorus.toL2 (N := N) (q := q) v
          (torusCover N ((configEquivEuclidean N).symm x)) σ) =ᵐ[volume] f ∧
        ∀ x, f x = ∑ k ∈ s, characterN k (torusCover N ((configEquivEuclidean N).symm x)) *
          (((Real.sqrt (torusVol ^ N))⁻¹ : ℝ) : ℂ) *
          (physicalFourierCoeff k (H2AsTorus.toL2 (N := N) (q := q) u)) σ := by
  let z := H2AsTorus.toL2 (N := N) (q := q) u
  let c := fun k => physicalFourierCoeff k z
  have ht : Tendsto (fun s : Finset (TorusMode N) => ∑ k ∈ s, spinFourierModeH2 k (c k))
      atTop (𝓝 u.val) := sum_fourier_h2 u.val
  obtain ⟨s,hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
  obtain ⟨t,hst,ht'⟩ := symmetric_section s
  let v : H2AsTorus N q := ⟨∑ k ∈ t, spinFourierModeH2 k (c k), section_antisymmetric u t ht'⟩
  refine ⟨t,v,hs t hst, ?_⟩
  have hv : H2AsTorus.toL2 (N := N) (q := q) v = ∑ k ∈ t, spinFourierMode k (c k) := by
    change H2Torus3N.toL2 (N := N) (q := q) (∑ k ∈ t, spinFourierModeH2 k (c k)) = _
    exact map_sum (H2Torus3N.toL2 (N := N) (q := q)).toLinearMap.toAddMonoidHom
      (fun k => spinFourierModeH2 k (c k)) t
  rw [hv]
  exact lift_section t c

private def derivL2 (u : H1Torus3N N q) (i : Fin (3*N)) : L2Torus3N N q :=
  let a := (configIndex N).symm i
  H1Torus3N.d1 (q := q) a.1 a.2 u

private def derivH1 (u : H2Torus3N N q) (i : Fin (3*N)) : H1Torus3N N q :=
  let a := (configIndex N).symm i
  H2Torus3N.d1 (q := q) a.1 a.2 u

private theorem liftSpin_weak (σ : Fin N → Fin q) (u : H1Torus3N N q) (i : Fin (3*N)) :
    HasWeakPartialDerivEuclid (3*N) (liftSpin σ (H1Torus3N.toL2 (N := N) (q := q) u))
      (liftSpin σ (derivL2 u i)) i := by
  obtain ⟨a,rfl⟩ := (configIndex N).surjective i
  simp only [derivL2, Equiv.symm_apply_apply]
  refine ⟨(liftSpin_integrable _ _).locallyIntegrableOn _,
    (liftSpin_integrable _ _).locallyIntegrableOn _, ?_⟩
  intro φ hp hs ht
  apply (liftSpin_test_sum σ _ hp.continuous hs).unique
  apply (liftSpin_test_sum σ _ (coordDeriv_contDiff hp (configIndex N a)).continuous.neg
    (coordDeriv_compact hs _).neg).congr_fun
  intro k
  rw [H1Torus3N.fourierCoeff_d1 u a k]
  exact (modeScalar_weak σ k _ a).test φ hp hs ht

private theorem derivH1_toL2 (u : H2Torus3N N q) (i : Fin (3*N)) :
    H1Torus3N.toL2 (N := N) (q := q) (derivH1 u i) =
      derivL2 (H2Torus3N.toH1 (N := N) (q := q) u) i :=
  H2Torus3N.d1_toL2 u ((configIndex N).symm i)

private theorem liftSpin_second (σ : Fin N → Fin q) (u : H2Torus3N N q)
    (i j : Fin (3*N)) :
    HasWeakPartialDerivEuclid (3*N)
      (liftSpin σ (derivL2 (H2Torus3N.toH1 (N := N) (q := q) u) i))
      (liftSpin σ (derivL2 (derivH1 u i) j)) j := by
  rw [← derivH1_toL2]
  exact liftSpin_weak σ _ _

theorem torusCover_isLocalH2 (u : H2Torus3N N q) (σ : Fin N → Fin q) :
    IsLocalH2 N ((fun X => H2Torus3N.toL2 (N := N) (q := q) u X σ) ∘ torusCover N) :=
  IsLocalH2Euclid.of_derivatives (liftSpin_local σ (H2Torus3N.toL2 (N := N) (q := q) u))
    (liftSpin_weak σ (H2Torus3N.toH1 (N := N) (q := q) u)) (liftSpin_second σ u)
    (fun _ => liftSpin_local _ _) (fun _ _ => liftSpin_local _ _)

/-! ## Identification of the kinetic energy and the lifted equation -/

private theorem kinetic_trace (u : H2Torus3N N q)
    (hd : H2Torus3N.toL2 (N := N) (q := q) u ∈ (spinKinetic N q).domain) :
    (∑ i, derivL2 (derivH1 u i) i) = (-2 : ℂ) • spinKinetic N q ⟨_,hd⟩ := by
  apply (physicalFourierEquiv N q).injective
  refine Subtype.ext (funext fun k => ?_)
  change physicalFourierCoeff k (∑ i, derivL2 (derivH1 u i) i) =
    physicalFourierCoeff k ((-2 : ℂ) • spinKinetic N q ⟨_,hd⟩)
  rw [map_sum, map_smul, spinKinetic_fourierCoeff, smul_smul,
    ← (configIndex N).sum_comp]
  let z := physicalFourierCoeff k (H2Torus3N.toL2 (N := N) (q := q) u)
  have hc (a : Fin N × Fin 3) :
      physicalFourierCoeff k (derivL2 (derivH1 u (configIndex N a)) (configIndex N a)) =
        (-(k a.1 a.2 : ℂ)^2) • z := by
    simp only [derivL2, derivH1, Equiv.symm_apply_apply]
    rw [H1Torus3N.fourierCoeff_d1 _ a, H2Torus3N.d1_toL2 u a,
      H1Torus3N.fourierCoeff_d1 _ a, smul_smul,
      show Complex.I * (k a.1 a.2 : ℂ) * (Complex.I * (k a.1 a.2 : ℂ)) =
        -(k a.1 a.2 : ℂ)^2 by rw [← sq, mul_pow, Complex.I_sq, neg_one_mul]]
    rfl
  simp only [hc, ← Finset.sum_smul]
  refine congrArg (fun c : ℂ => c • z) ?_
  rw [Fintype.sum_prod_type, torusFreqSq]
  simp only [freqSq, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.ofReal_intCast, Finset.sum_neg_distrib]
  ring

private theorem kinetic_lift (u : H2Torus3N N q)
    (hd : H2Torus3N.toL2 (N := N) (q := q) u ∈ (spinKinetic N q).domain)
    (σ : Fin N → Fin q) :
    weakLaplacian (3*N) (liftSpin σ (H2Torus3N.toL2 (N := N) (q := q) u)) =ᵐ[volume]
      fun x => (-2 : ℂ) * liftSpin σ (spinKinetic N q ⟨_,hd⟩) x := by
  have ht := hasWeakLaplacian_trace
    (liftSpin_integrable σ (H2Torus3N.toL2 (N := N) (q := q) u))
    (liftSpin_weak σ (H2Torus3N.toH1 (N := N) (q := q) u))
    (fun i => liftSpin_second σ u i i)
  refine ht.eq_weakLaplacian.trans ?_
  let T := spinKinetic N q ⟨_,hd⟩
  have he := Lp.coeFn_finsetSum Finset.univ (fun i => derivL2 (derivH1 u i) i)
  rw [kinetic_trace u hd] at he
  filter_upwards [(flat_cells N).ae (he.symm.trans (Lp.coeFn_smul (-2 : ℂ) T))] with x hx
  let P : SpinSpace N q →L[ℂ] ℂ := PiLp.proj 2 _ σ
  have hv := congrArg P hx
  simp only [Finset.sum_apply, map_sum, Pi.smul_apply, map_smul] at hv
  exact hv

private theorem cover_sub (x y : Pos3) :
    euclideanToTorus3 (x - y) = euclideanToTorus3 x - euclideanToTorus3 y := by
  funext i
  exact AddCircle.coe_sub _ _ _

theorem configurationPotential_one (v w : Torus3 → ℝ) (lam : ℝ) (X : Torus3N 1) :
    configurationPotential v w lam X = v (X 0) := by
  simp [configurationPotential]

theorem h2AsTorus_zero_spin_subsingleton (n : ℕ) : Subsingleton (H2AsTorus (n+1) 0) := by
  refine ⟨fun u v => H2AsTorus.toL2As_injective (n+1) 0 (Subtype.ext ?_)⟩
  apply Lp.ext
  exact Eventually.of_forall fun _ => PiLp.ext fun σ => Fin.elim0 (σ 0)

local instance (priority := 4000) torusL2Add (m q : ℕ) : AddCommGroup (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).normedAddCommGroup.toAddCommGroup

local instance (priority := 4000) torusL2Module (m q : ℕ) : Module ℂ (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).toSubmodule.module

/-- The local scalar equation for each spin component of a periodic eigenstate. -/
theorem torusCover_eigenstate_residual (v w : Torus3 → ℝ) (lam E : ℝ)
    (Ψ : H2AsTorus N q)
    (heig : ∃ h : H2AsTorus.toL2As (N := N) (q := q) Ψ ∈
        (periodicHamiltonianWithPair N q v w lam).domain,
      periodicHamiltonianWithPair N q v w lam ⟨_,h⟩ =
        (E : ℂ) • H2AsTorus.toL2As (N := N) (q := q) Ψ)
    (σ : Fin N → Fin q) :
    schrodingerResidual N (v ∘ euclideanToTorus3) (w ∘ euclideanToTorus3) lam E
      ((fun X => H2AsTorus.toL2 (N := N) (q := q) Ψ X σ) ∘ torusCover N) =ᵐ[volume] 0 := by
  obtain ⟨d,he⟩ := eigenstate_kinetic_ae v w lam E Ψ heig
  let z := H2AsTorus.toL2 (N := N) (q := q) Ψ
  let T := spinKinetic N q ⟨z,d⟩
  filter_upwards [(measurePreserving_configEquivEuclidean N).quasiMeasurePreserving.ae
    (kinetic_lift Ψ.val d σ), (config_cells N).ae he] with X hΔ hT
  change weakLaplacian (3*N) (liftSpin σ z) (configEquivEuclidean N X) =
    (-2 : ℂ) * T (torusCover N ((configEquivEuclidean N).symm (configEquivEuclidean N X))) σ at hΔ
  rw [LinearIsometryEquiv.symm_apply_apply] at hΔ
  change T (torusCover N X) =
    ((E - configurationPotential v w lam (torusCover N X) : ℝ) : ℂ) • z (torusCover N X) at hT
  have hV : (∑ j, v (euclideanToTorus3 (particlePos j X))) +
      lam * ∑ i, ∑ j ∈ Finset.Ioi i, w (euclideanToTorus3 (particlePos i X - particlePos j X)) =
      configurationPotential v w lam (torusCover N X) := by
    simp only [configurationPotential, torusCover, cover_sub]
  change -(1/2 : ℂ) * weakLaplacian (3*N) (liftSpin σ z) (configEquivEuclidean N X) +
    (((∑ j, v (euclideanToTorus3 (particlePos j X))) +
      lam * ∑ i, ∑ j ∈ Finset.Ioi i, w (euclideanToTorus3 (particlePos i X - particlePos j X))
        - E : ℝ) : ℂ) * z (torusCover N X) σ = 0
  rw [hΔ, hT, hV, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_sub]
  ring

theorem hasPeriodicUniqueContinuation_unconditional
    (n q : ℕ) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) :
    FormalChemPDE.Periodic.HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam := by
  intro E Ψ hΨ heig
  by_cases hq : q = 0
  · subst q
    exact (hΨ ((h2AsTorus_zero_spin_subsingleton n).elim Ψ 0)).elim
  let z := H2AsTorus.toL2 (N := n+1) (q := q) Ψ
  have hz : z ≠ 0 := by
    intro h
    apply hΨ
    apply H2AsTorus.toL2As_injective (n+1) q
    exact Subtype.ext h
  obtain ⟨σ,hσ⟩ := exists_nonzero_spin hz
  have hm : Measurable (fun X => z X σ) :=
    (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin (n+1) → Fin q => ℂ) σ).continuous.measurable.comp
      (Lp.stronglyMeasurable z).measurable
  exact ⟨σ, garrigue_local_scalar_ucp_torus (Nat.succ_pos n) hp2 (Lp.memLp v.val)
    (w.pot_memLp (le_trans (by norm_num) hp2.le) hp3) hm hσ
    (torusCover_isLocalH2 Ψ.val σ)
    (torusCover_eigenstate_residual v.val w.pot lam E Ψ heig σ)⟩

end FormalChemPDE.UCP

