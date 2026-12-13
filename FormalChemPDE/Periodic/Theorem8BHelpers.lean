/-
Copyright (c) 2026 FormalChem-PDE Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalChemPDE.Periodic.Theorem8ABounds
public import FormalChemPDE.Periodic.PeriodicDensityIdentity
public import FormalChemPDE.Periodic.PeriodicGibbs
public import FormalChemPDE.Periodic.PeriodicSpectrum
public import FormalChemPDE.Periodic.PeriodicManyBody
public import FormalChemPDE.Periodic.SobolevTorus3
public import FormalChemPDE.Periodic.CalderonZygmundTorus3
public import Mathlib
public import TauCeti
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex
public import TauCeti.MeasureTheory.Function.Lp.Norm
import all FormalChemPDE.Periodic.PeriodicDensityIdentity
import all FormalChemPDE.Periodic.Theorem8A
import all FormalChemPDE.Periodic.PeriodicGibbs
import all FormalChemPDE.Periodic.PeriodicManyBody
import all FormalChemPDE.Periodic.PeriodicSpectrum

@[expose] public section

noncomputable section
namespace FormalChemPDE.Periodic
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 65000

local instance (priority := 4000) l2AsAddGroup (m q : ℕ) : AddCommGroup (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).normedAddCommGroup.toAddCommGroup

local instance (priority := 4000) l2AsModule (m q : ℕ) : Module ℂ (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).toSubmodule.module

/-- Spin-free first marginal, with total mass two on normalized states. -/
def scalarTwoBodyDensity (u : L2ScalarTorus2) (x : Torus3) : ℝ :=
  2 * ∫ Y : Torus3N 1, ‖u ((torusSplit 0).symm (x, Y))‖ ^ 2 ∂lebesgueTorus3N 1

/-- Pillar C deferred hypothesis (discharged in Milestone 3 via Garrigue 3N-dim Carleman UCP):
    every nonzero eigenstate of `H_v^λ` has a spin component nonzero a.e. on `(𝕋³)^{n+1}`. -/
def HasPeriodicUniqueContinuation (n q : ℕ) {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) : Prop :=
  ∀ (E : ℝ) (Ψ : H2AsTorus (n + 1) q), Ψ ≠ 0 →
    (∃ h : (H2AsTorus.toL2As (N := n+1) (q := q) Ψ) ∈ (periodicHamiltonian (n + 1) q (le_of_lt hp2) hp3 v w lam hlam).domain,
      periodicHamiltonian (n + 1) q (le_of_lt hp2) hp3 v w lam hlam ⟨(H2AsTorus.toL2As (N := n+1) (q := q) Ψ), h⟩ =
        (E : ℂ) • (H2AsTorus.toL2As (N := n+1) (q := q) Ψ)) →
    ∃ σ : Fin (n + 1) → Fin q, ∀ᵐ X ∂lebesgueTorus3N (n + 1), (H2AsTorus.toL2 (N := n+1) (q := q) Ψ X) σ ≠ 0

/-- Pillar D deferred hypothesis (discharged in Milestone 4 via 𝕋⁶ Brownian-bridge / Trotter
    Feynman–Kac positivity), stated existentially on the **full scalar two-body Hamiltonian**
    `periodicScalarTwoBodyHamiltonian` on `L²(𝕋⁶; ℂ)`: for every `v ∈ L^p_0`, there exists a
    normalized ground state `Ψ₀ ∈ H²(𝕋⁶; ℂ)` that is unique up to phase, exchange-symmetric
    `Ψ₀(x₂, x₁) = Ψ₀(x₁, x₂)`, and has strictly positive continuous one-body density `ρ_{Ψ₀}`. -/
def HasStrictPositivitySingletGroundState {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam) : Prop :=
  ∀ v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3),
    ∃ (E₀ : ℝ) (Ψ₀ : H2ScalarTorus2),
      ‖(H2ScalarTorus2.toL2 Ψ₀)‖ = 1 ∧
      (∀ x : (periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam).domain,
        E₀ * ‖(x : L2ScalarTorus2)‖ ^ 2 ≤
          (⟪(x : L2ScalarTorus2),
            periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam x⟫_ℂ).re) ∧
      (∃ h : (H2ScalarTorus2.toL2 Ψ₀) ∈ (periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam).domain,
        periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam ⟨(H2ScalarTorus2.toL2 Ψ₀), h⟩ =
          (E₀ : ℂ) • (H2ScalarTorus2.toL2 Ψ₀)) ∧
      (∀ Φ : (periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam).domain,
        periodicScalarTwoBodyHamiltonian (le_of_lt hp2) hp3 v w lam hlam Φ =
          (E₀ : ℂ) • (Φ : L2ScalarTorus2) →
          ∃ c : ℂ, (Φ : L2ScalarTorus2) = c • (H2ScalarTorus2.toL2 Ψ₀)) ∧
      (∀ᵐ X ∂lebesgueTorus3N 2,
        (H2ScalarTorus2.toL2 Ψ₀) (fun i => X (Equiv.swap 0 1 i)) = (H2ScalarTorus2.toL2 Ψ₀) X) ∧
      (∃ ρ₀ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
        scalarTwoBodyDensity (H2ScalarTorus2.toL2 Ψ₀) =ᵐ[lebesgueTorus3] (ρ₀.toLp : Torus3 → ℝ) ∧
        0 < sInf (Set.range (ρ₀.contRep hp2)))

/-- Primal `L²(𝕋³, lebesgueTorus3)` Moreau–Yosida functional in `EReal`:
    `Φ_ε(ρ) := F_Lieb^λ[ρ] + (1 / (2ε)) ‖ρ - ρ_*‖_{L²}²` (attaining `⊤` outside `dom(F_Lieb^λ)`). -/
noncomputable def moreauYosidaFunctional (n q : ℕ) (w : AdmissiblePairInteraction) (lam : ℝ)
    (ρ_star : Lp ℝ 2 lebesgueTorus3) (ε : ℝ) (ρ : Lp ℝ 2 lebesgueTorus3) : EReal :=
  liebFunctional n q w.pot lam ρ + ((1 / (2 * ε)) * ‖ρ - ρ_star‖ ^ 2 : ℝ)


section Proximal
local notation "X" => Lp ℝ 2 lebesgueTorus3

private theorem lieb_real_value {n q : ℕ} {w : AdmissiblePairInteraction} {lam : ℝ}
    (hlam : 0 ≤ lam) {x : X} (hx : liebFunctional n q w.pot lam x ≠ ⊤) :
    ∃ r : ℝ, liebFunctional n q w.pot lam x = r := by
  obtain ⟨b,hb⟩ := liebFunctional_bddBelow n q w hlam
  exact ⟨_, (EReal.coe_toReal hx ((EReal.bot_lt_coe b).trans_le (hb x)).ne').symm⟩

private theorem lieb_mix_le {n q : ℕ} {w : AdmissiblePairInteraction} {lam : ℝ}
    (hlam : 0 ≤ lam) {x y : X} {a b t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : liebFunctional n q w.pot lam x ≤ a) (hy : liebFunctional n q w.pot lam y ≤ b) :
    liebFunctional n q w.pot lam (t • x + (1-t) • y) ≤ ↑(t*a + (1-t)*b) := by
  refine (liebFunctional_convex n q w hlam x y ht ht').trans ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity))

private theorem proximal_lower_bound {n q : ℕ} {w : AdmissiblePairInteraction}
    {lam c m : ℝ} (hlam : 0 ≤ lam) (z : X)
    (hm : ∀ (x : X) (a : ℝ), liebFunctional n q w.pot lam x ≤ ↑a →
      m ≤ a + c * ‖x-z‖^2)
    {x y : X} {a b : ℝ} (hx : liebFunctional n q w.pot lam x ≤ ↑a)
    (hy : liebFunctional n q w.pot lam y ≤ ↑b) :
    c * ‖x-y‖^2 ≤ 2*(a+c*‖x-z‖^2) + 2*(b+c*‖y-z‖^2) - 4*m := by
  have h := hm _ _ (lieb_mix_le hlam (t:=1/2) (by norm_num) (by norm_num) hx hy)
  rw [show (1/2 : ℝ) • x + (1-1/2 : ℝ) • y - z =
      (1/2 : ℝ) • ((x-z)+(y-z)) by module, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  have he := parallelogram_law_with_norm ℝ (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at he
  linarith only [h, congrArg (c * ·) he]


private theorem proximal_exists_unique {n q : ℕ} {w : AdmissiblePairInteraction}
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) {z : X}
    (hz : liebFunctional n q w.pot lam z < ⊤) :
    ∃! x : X, liebFunctional n q w.pot lam x < ⊤ ∧
      ∀ y : X, moreauYosidaFunctional n q w lam z ε x ≤ moreauYosidaFunctional n q w lam z ε y := by
  let c := 1/(2*ε)
  have hc : 0 < c := by unfold c; positivity
  let F := liebFunctional n q w.pot lam
  let S : Set ℝ := {r | ∃ x : X, F x ≤ ↑(r-c*‖x-z‖^2)}
  have hn : S.Nonempty := by
    obtain ⟨a,ha⟩ := lieb_real_value hlam hz.ne
    exact ⟨a,z,by simpa [F] using ha.le⟩
  have hb : BddBelow S := by
    obtain ⟨d,hd⟩ := liebFunctional_bddBelow n q w hlam
    refine ⟨d,?_⟩
    rintro r ⟨x,hx⟩
    exact (EReal.coe_le_coe_iff.mp ((hd x).trans hx)).trans (sub_le_self _ (by positivity))
  let m := sInf S
  have hl (x : X) (a : ℝ) (hx : F x ≤ ↑a) : m ≤ a+c*‖x-z‖^2 :=
    csInf_le hb ⟨x,by rwa [add_sub_cancel_right]⟩
  obtain ⟨r,_,hr,hrS⟩ := exists_seq_tendsto_sInf hn hb
  change Tendsto r atTop (𝓝 m) at hr
  choose x hx using (show ∀ k, ∃ u : X, F u ≤ ↑(r k-c*‖u-z‖^2) from hrS)
  have hC : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.eventually
      (gt_mem_nhds (show m < m+c*δ^2/4 by exact lt_add_of_pos_right _ (by positivity))))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have hu := proximal_lower_bound hlam z hl (hx i) (hx j)
    have hsq : ‖x i-x j‖^2 < δ^2 := by
      apply lt_of_mul_lt_mul_left _ hc.le
      linarith only [hu,hN i hi,hN j hj]
    nlinarith
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hC
  have ht := EReal.tendsto_coe.mpr (hr.sub (((hu.sub_const z).norm.pow 2).const_mul c))
  have hFu : F u ≤ ↑(m-c*‖u-z‖^2) := by
    refine (liebFunctional_weakly_lsc n q w hlam x u
      (((toWeakSpaceCLM ℝ X).continuous.tendsto u).comp hu)).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall hx)).trans_eq ht.liminf_eq
  have hfin := hFu.trans_lt (EReal.coe_lt_top _)
  obtain ⟨a,ha⟩ := lieb_real_value (n:=n) (q:=q) (w:=w) (x:=u) hlam hfin.ne
  have hau := EReal.coe_le_coe_iff.mp (ha.ge.trans hFu)
  have hmin : ∀ y : X, moreauYosidaFunctional n q w lam z ε u ≤
      moreauYosidaFunctional n q w lam z ε y := by
    intro y
    unfold moreauYosidaFunctional
    by_cases hy : liebFunctional n q w.pot lam y = ⊤
    · rw [hy,EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    obtain ⟨b,hb'⟩ := lieb_real_value hlam hy
    rw [ha,hb',← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff]
    exact (le_sub_iff_add_le.mp hau).trans (hl y b hb'.le)
  refine ⟨u,⟨hfin,hmin⟩,?_⟩
  rintro y ⟨hy,hymin⟩
  obtain ⟨b,hb'⟩ := lieb_real_value hlam hy.ne
  specialize hymin u
  unfold moreauYosidaFunctional at hymin
  rw [ha,hb',← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff] at hymin
  change b+c*‖y-z‖^2 ≤ a+c*‖u-z‖^2 at hymin
  have hle := proximal_lower_bound hlam z hl hb'.le ha.le
  by_contra hne
  have hpos := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith only [hau,hymin,hle,hpos]

theorem moreauYosida_exists_unique_minimizer (n q : ℕ) (hq : q = 1 ∨ q = 2)
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1)) :
    ∃! ρ_ε : Lp ℝ 2 lebesgueTorus3,
      liebFunctional n q w.pot lam ρ_ε < ⊤ ∧
      ∀ σ : Lp ℝ 2 lebesgueTorus3,
        moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
          moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ
    := proximal_exists_unique hlam hε (liebFunctional_proper n q (by omega) hp2 hp3 w lam ρ_star hρ)

/-- Optimality of the primal minimizer in the ambient real Hilbert space. -/
theorem moreauYosida_fermat {n q : ℕ} {w : AdmissiblePairInteraction} {lam ε : ℝ}
    (hlam : 0 ≤ lam) (hε : 0 < ε) {z x : X} (hz : liebFunctional n q w.pot lam z < ⊤)
    (hmin : ∀ y : X, moreauYosidaFunctional n q w lam z ε x ≤
      moreauYosidaFunctional n q w lam z ε y) :
    InLiebSubdiff n q w.pot lam x (-(ε⁻¹ • (x-z))) := by
  have hx : liebFunctional n q w.pot lam x ≠ ⊤ := by
    intro ht
    have h := hmin z
    unfold moreauYosidaFunctional at h
    rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
    exact (EReal.add_lt_top hz.ne (EReal.coe_ne_top _)).not_ge h
  refine ⟨hx,fun y => ?_⟩
  change liebFunctional n q w.pot lam x + _ ≤ liebFunctional n q w.pot lam y
  by_cases hy : liebFunctional n q w.pot lam y = ⊤
  · rw [hy]; exact le_top
  obtain ⟨a,ha⟩ := lieb_real_value hlam hx
  obtain ⟨b,hb⟩ := lieb_real_value hlam hy
  rw [ha,hb,← EReal.coe_add,EReal.coe_le_coe_iff,inner_neg_left,real_inner_smul_left]
  let c := 1/(2*ε)
  have hcl : ε⁻¹ = 2*c := by unfold c; field_simp
  rw [hcl]
  have ht : Tendsto (fun t : ℝ => b + t * (c*‖y-x‖^2)) (𝓝[>] 0) (𝓝 b) := by
    simpa using ((tendsto_const_nhds (x:=b)).add
      ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
        (c*‖y-x‖^2)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t (ht0 : 0 < t) (ht1 : t ≤ 1)
  have hm := hmin (t • y + (1-t) • x)
  unfold moreauYosidaFunctional at hm
  rw [ha] at hm
  have hi := hm.trans (add_le_add_left (lieb_mix_le hlam ht0.le ht1 hb.le ha.le) _)
  rw [← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff,
    show t • y + (1-t) • x - z = (x-z) + t • (y-x) by module,
    norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht0.le] at hi
  apply le_of_mul_le_mul_left _ ht0
  dsimp [c]
  linarith only [hi]

/-- The mass constraint automatically imposes the zero-mean gauge. -/
theorem moreauYosida_zero_mean {n q : ℕ} {w : AdmissiblePairInteraction} {lam ε : ℝ}
    (hlam : 0 ≤ lam) (hε : 0 < ε) {z x : X} (hz : liebFunctional n q w.pot lam z < ⊤)
    (hmin : ∀ y : X, moreauYosidaFunctional n q w lam z ε x ≤
      moreauYosidaFunctional n q w lam z ε y) :
    ε⁻¹ • (x-z) ∈ Lp0Submodule 2 (by norm_num) := by
  have hF := (moreauYosida_fermat hlam hε hz hmin).1
  have mass (u : X) (h : liebFunctional n q w.pot lam u ≠ ⊤) :
      integralTorus3CLM 2 (by norm_num) u = ((n+1:ℕ):ℝ) := by
    rw [integralTorus3CLM_apply]
    exact of_not_not fun hn => h (gibbsFreeEnergy_eq_top_of_mass_ne n q w.pot lam 0 u hn)
  change integralTorus3CLM 2 (by norm_num) (ε⁻¹ • (x-z)) = 0
  simp only [map_smul,map_sub,mass x hF,mass z hz.ne,sub_self,smul_zero]


theorem lieb_negative_subdiff_monotone {n q : ℕ} {w : AdmissiblePairInteraction}
    {lam : ℝ} (hlam : 0 ≤ lam) {x z v u : X}
    (hx : InLiebSubdiff n q w.pot lam x (-v))
    (hz : InLiebSubdiff n q w.pot lam z (-u)) :
    ⟪v-u,x-z⟫_ℝ ≤ 0 := by
  obtain ⟨a,ha⟩ := lieb_real_value (w:=w) hlam hx.1
  obtain ⟨b,hb⟩ := lieb_real_value (w:=w) hlam hz.1
  have h := hx.2 z
  have h' := hz.2 x
  unfold liebFunctional at ha hb
  rw [ha,hb,← EReal.coe_add,EReal.coe_le_coe_iff,inner_neg_left,inner_sub_right] at h h'
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  linarith only [h,h']

theorem moreauYosida_L2_bound {n q : ℕ} {w : AdmissiblePairInteraction}
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) {z x u : X}
    (hz : InLiebSubdiff n q w.pot lam z (-u))
    (hmin : ∀ y : X, moreauYosidaFunctional n q w lam z ε x ≤
      moreauYosidaFunctional n q w lam z ε y) :
    ‖ε⁻¹ • (x-z)‖ ≤ ‖u‖ := by
  let v := ε⁻¹ • (x-z)
  have hsub := moreauYosida_fermat hlam hε (lt_top_iff_ne_top.mpr hz.1) hmin
  have hm := lieb_negative_subdiff_monotone hlam hsub hz
  have hv : ⟪v-u,v⟫_ℝ ≤ 0 := by
    change ⟪v-u,ε⁻¹ • (x-z)⟫_ℝ ≤ 0
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hm
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hv
  change ‖v‖ ≤ ‖u‖
  by_contra! h
  exact (mul_lt_mul_of_pos_right h ((norm_nonneg u).trans_lt h)).not_ge
    (by rw [← sq]; exact (sub_nonpos.mp hv).trans (real_inner_le_norm u v))

theorem moreauYosida_L2_bound_of_rep
    {n q : ℕ} {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {w : AdmissiblePairInteraction} {lam ε : ℝ} {hlam : 0 ≤ lam} (hε : 0 < ε)
    {u : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 u w lam hlam)
    {z x : X} (hz : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] z)
    (hmin : ∀ y : X, moreauYosidaFunctional n q w lam z ε x ≤
      moreauYosidaFunctional n q w lam z ε y) :
    ‖ε⁻¹ • (x-z)‖ ≤ ‖toL2Lp u.val hp2‖ :=
  moreauYosida_L2_bound hlam hε (groundEnsemble_inLiebSubdiff Γ z hz) hmin

end Proximal


section SupportingPotential

private theorem eq_of_hasSum_eq {ι : Type*} {f g : ι → ℝ} {s : ℝ}
    (hf : HasSum f s) (hg : HasSum g s) (h : ∀ i, f i ≤ g i) (i : ι) : f i = g i := by
  have hs := hg.sub hf
  have hl := hs.summable.le_tsum i (fun j _ => sub_nonneg.mpr (h j))
  rw [hs.tsum_eq, sub_self] at hl
  exact le_antisymm (h i) (sub_nonpos.mp hl)

private theorem eigen_of_rayleigh_eq {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hs : A.IsFormalAdjoint A) (b : HilbertBasis I ℂ H) (d : I → ℝ)
    (hb : ∀ i, ∃ h : b i ∈ A.domain, A ⟨_,h⟩ = (d i : ℂ) • b i)
    {E : ℝ} (hd : ∀ i, E ≤ d i) (u : A.domain)
    (he : (⟪(u : H),A u⟫_ℂ).re = E * ‖(u:H)‖^2) : A u = (E:ℂ) • (u:H) := by
  have hcoeff (i : I) : ⟪b i,A u⟫_ℂ = (d i : ℂ) * ⟪b i,(u:H)⟫_ℂ := by
    obtain ⟨hi,hi'⟩ := hb i
    have h := hs ⟨b i,hi⟩ u
    simp only [hi',inner_smul_left,Complex.conj_ofReal] at h
    exact h.symm
  have ht (i : I) : (⟪(u:H),b i⟫_ℂ * ⟪b i,A u⟫_ℂ).re = d i * ‖⟪b i,(u:H)⟫_ℂ‖^2 := by
    rw [hcoeff, mul_left_comm, ← inner_conj_symm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum := Complex.hasSum_re (b.hasSum_inner_mul_inner (u:H) (A u))
  simp only [ht,he] at hsum
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hcoeff,inner_smul_right]
  have hi := eq_of_hasSum_eq ((b.hasSum_norm_sq_inner (u:H)).mul_left E) hsum
    (fun j => mul_le_mul_of_nonneg_right (hd j) (sq_nonneg _)) i
  by_cases h : ⟪b i,(u:H)⟫_ℂ = 0
  · rw [h,mul_zero,mul_zero]
  rw [mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)) hi]

/-- At a supporting potential each positive-weight orbital in an optimal
    constrained ensemble attains the Rayleigh minimum. -/
theorem lieb_minimizer_rayleigh_eq {n q : ℕ} {w : AdmissiblePairInteraction}
    {lam : ℝ} (hlam : 0 ≤ lam) {σ V : Lp ℝ 2 lebesgueTorus3}
    {Γ : PeriodicEnsemble n q} (hΓ : IsGibbsConstrainedMinimizer w.pot lam 0 σ Γ)
    (hs : InLiebSubdiff n q w.pot lam σ (-V)) (i : Γ.index) (hi : 0 < Γ.weight i) :
    (periodicForm V w.pot lam (Γ.state i) (Γ.state i)).re =
      periodicGroundEnergy (n+1) q V w.pot lam := by
  let b := ensembleKinetic Γ + lam * ensembleInteraction w.pot Γ
  have hb : (b:EReal) ≤ gibbsFreeEnergy n q w.pot lam 0 σ := by
    simpa only [NNReal.coe_zero,zero_mul,sub_zero] using hΓ.2.le
  let E := b + ⟪V,σ⟫_ℝ
  have lower (z : H1AsTorus (n+1) q) (hz : ‖H1AsTorus.toL2As (N:=n+1) (q:=q) z‖ = 1) :
      E ≤ (periodicForm V w.pot lam z z).re := by
    let m := periodicDensity_H1_memLp z
    let η := m.toLp _
    have he := m.coeFn_toLp.symm
    have h := real_potential_test n q w.pot lam 0 hs hb (gibbsFreeEnergy_le_pure w.pot lam 0 z hz he)
    change b + ⟪-V,η-σ⟫_ℝ ≤ _ at h
    rw [inner_neg_left,inner_sub_right] at h
    rw [form_density_pairing z V w.pot lam he]
    dsimp only [E]
    linarith only [h]
  have hw : HasSum Γ.weight 1 := Γ.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  have hw' := hw.mul_right E
  rw [one_mul] at hw'
  have hi' := eq_of_hasSum_eq hw' (hasSum_ensemble_form Γ V σ hΓ.1 w lam hlam)
    (fun j => mul_le_mul_of_nonneg_left (lower _ (Γ.orthonormal.norm_eq_one j)) (Γ.weight_nonneg j)) i
  apply le_antisymm
  · rw [← mul_left_cancel₀ hi.ne' hi']
    apply le_csInf
    · exact ⟨_,Γ.state i,Γ.orthonormal.norm_eq_one i,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact lower z hz
  exact rayleigh_of_gibbs_subdiff w.pot lam 0 V σ hs hb _ (Γ.orthonormal.norm_eq_one i)


private theorem common_eigenvector_of_support {n q : ℕ} {p r : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3} {hr2 : 2 ≤ r} {hr3 : r < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (u : Lp0Torus3 r (le_trans (by norm_num) hr2) (ne_top_of_lt hr3))
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam)
    {σ : Lp ℝ 2 lebesgueTorus3} (hσ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] σ)
    (hs : InLiebSubdiff n q w.pot lam σ (-toL2Lp u.val hr2))
    (a : Γ.index) (ha : 0 < Γ.weight a) :
    let H := periodicHamiltonian (n+1) q hr2 hr3 u w lam hlam
    let z := H2AsTorus.toL2As (N:=n+1) (q:=q) (Γ.stateH2 a)
    ∃ h : z ∈ H.domain, H ⟨z,h⟩ =
      (periodicGroundEnergy (n+1) q (toL2Lp u.val hr2) w.pot lam : ℂ) • z := by
  intro H z
  have hz : z ∈ H.domain := by
    unfold H
    rw [periodicHamiltonian_domain_eq_H2As hr2 hr3 u w lam hlam]
    exact ⟨Γ.stateH2 a,rfl⟩
  have hmin := groundEnsemble_isConstrainedMinimizer Γ σ hσ
  have he := lieb_minimizer_rayleigh_eq hlam hmin hs a ha
  let s := periodicSpectralDecomp (n+1) q hr2 hr3 u w lam hlam
  refine ⟨hz,eigen_of_rayleigh_eq
    (periodicHamiltonian_isSelfAdjoint hr2 hr3 u w lam hlam (n+1) q).isFormalAdjoint
    s.basis s.eigval s.hasEigenvector (fun j => ?_) ⟨z,hz⟩ ?_⟩
  · rw [periodicGroundEnergy_eq_iInf_eigval (n+1) q hr2 hr3 u w lam hlam]
    exact ciInf_le s.bddBelow j
  · have hn : ‖z‖ = 1 := Γ.orthonormal.norm_eq_one a
    change (⟪z,H ⟨z,hz⟩⟫_ℂ).re = _ * ‖z‖^2
    rw [hn,one_pow,mul_one]
    exact (congrArg Complex.re (periodicHamiltonian_form_eq (n+1) q hr2 hr3 u w lam hlam
      (Γ.toEnsemble.state a) (Γ.stateH2 a))).trans he

private theorem eigen_equation_ae {m q : ℕ} {v w : Torus3 → ℝ} {lam E : ℝ}
    {z : L2AsTorus m q} (h : z ∈ (periodicHamiltonianWithPair m q v w lam).domain)
    (he : periodicHamiltonianWithPair m q v w lam ⟨z,h⟩ = (E:ℂ) • z) :
    ∃ ht : z.val ∈ (spinKinetic m q).domain, ∀ᵐ X ∂lebesgueTorus3N m,
      (E:ℂ) • z.val X = spinKinetic m q ⟨z.val,ht⟩ X +
        (configurationPotential v w lam X : ℂ) • z.val X := by
  let T := spinKinetic m q
  let V := potentialMultiplication (E:=SpinSpace m q) (lebesgueTorus3N m)
    (fun X => (configurationPotential v w lam X : ℂ))
  have hg := (periodicHamiltonianWithPair m q v w lam).mem_graph ⟨z,h⟩
  rw [he] at hg
  change (z,(E:ℂ) • z) ∈ (operatorPart (antisymmetricL2TorusSubspace ℂ m q).toSubmodule (T+V)).graph at hg
  rw [operatorPart_graph] at hg
  have hg' : (z.val,(E:ℂ) • z.val) ∈ (T+V).graph := hg
  have hx := LinearPMap.mem_domain_of_mem_graph hg'
  let t : T.domain := ⟨z.val,hx.1⟩
  let d : V.domain := ⟨z.val,hx.2⟩
  have hEq : (E:ℂ) • z.val = T t + V d :=
    (T+V).mem_graph_snd_inj hg' ((T+V).mem_graph ⟨z.val,hx⟩) rfl
  refine ⟨hx.1,?_⟩
  have ht := Lp.coeFn_smul (E:ℂ) z.val
  rw [hEq] at ht
  filter_upwards [ht,Lp.coeFn_add (T t) (V d),potentialMultiplication_apply_ae _ _ d] with X h1 h2 h3
  exact h1.symm.trans (h2.trans (congrArg (T t X + ·) h3))

private theorem first_coordinate_constant {n : ℕ} (f : Torus3 → ℝ) {c : ℝ}
    (h : ∀ᵐ X ∂lebesgueTorus3N (n+1), ∑ j, f (X j) = c) :
    ∃ d : ℝ, ∀ᵐ x ∂lebesgueTorus3, f x = d := by
  have hn : (ae (lebesgueTorus3N n)).NeBot := by
    rw [ae_neBot,lebesgueTorus3N_eq_smul_haarTorus3N]
    intro hzero
    have hvol := congrArg (fun μ : Measure (Torus3N n) => μ Set.univ) hzero
    simp only [smul_apply,measure_univ,smul_eq_mul,mul_one,FunLike.coe_zero,Pi.zero_apply] at hvol
    exact (pow_ne_zero n (ENNReal.ofReal_ne_zero_iff.mpr torusVol_pos)) hvol
  have hxy := (measurePreserving_torusSplit (n:=n) 0).symm.quasiMeasurePreserving.ae h
  have hyx := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hxy
  obtain ⟨Y,hY⟩ := (Measure.ae_ae_of_ae_prod hyx).exists
  refine ⟨c - ∑ j, f (Y j),?_⟩
  filter_upwards [hY] with x hx
  change ∑ j, f ((torusSplit 0).symm (x,Y) j) = c at hx
  rw [Fin.sum_univ_succ] at hx
  apply eq_sub_iff_add_eq.mpr
  simpa [torusSplit, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero] using hx


private theorem zero_mean_of_constant {f g : Torus3 → ℝ}
    (hf : Integrable f lebesgueTorus3) (hg : Integrable g lebesgueTorus3)
    (hf0 : ∫ x, f x ∂lebesgueTorus3 = 0) (hg0 : ∫ x, g x ∂lebesgueTorus3 = 0)
    {d : ℝ} (hd : ∀ᵐ x ∂lebesgueTorus3, f x - g x = d) :
    f =ᵐ[lebesgueTorus3] g := by
  have hi : (∫ x, f x - g x ∂lebesgueTorus3) = ∫ _x, d ∂lebesgueTorus3 := integral_congr_ae hd
  rw [integral_sub hf hg,hf0,hg0,sub_zero,integral_const,smul_eq_mul,
    show lebesgueTorus3.real Set.univ = torusVol from lebesgueTorus3CZ_real_univ] at hi
  have he := (mul_eq_zero.mp hi.symm).resolve_left torusVol_pos.ne'
  exact hd.mono fun _ h => sub_eq_zero.mp (h.trans he)

theorem representing_potential_unique_of_support {n q : ℕ} {p r : ℝ≥0∞}
    {hp2 : 2 < p} {hp3 : p < 3} {hr2 : 2 ≤ r} {hr3 : r < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)}
    (u : Lp0Torus3 r (le_trans (by norm_num) hr2) (ne_top_of_lt hr3))
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    (hucp : HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam)
    {σ : Lp ℝ 2 lebesgueTorus3} (hσ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] σ)
    (hs : InLiebSubdiff n q w.pot lam σ (-toL2Lp u.val hr2)) :
    ⇑v.val =ᵐ[lebesgueTorus3] ⇑u.val := by
  have hpos : ∃ a, 0 < Γ.weight a := by
    by_contra! h
    have hz : Γ.weight = 0 := funext fun i => le_antisymm (h i) (Γ.weight_nonneg i)
    have hw := Γ.weight_tsum
    simp [hz] at hw
  obtain ⟨a,ha⟩ := hpos
  have hn : Γ.stateH2 a ≠ 0 := by
    intro hz
    have ho := Γ.orthonormal.norm_eq_one a
    rw [hz] at ho
    have hz' : H2AsTorus.toL2As (N:=n+1) (q:=q) (0 : H2AsTorus (n+1) q) = 0 := rfl
    rw [hz',norm_zero] at ho
    exact zero_ne_one ho
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2.le) w.pot lam
  let F := periodicGroundEnergy (n+1) q (toL2Lp u.val hr2) w.pot lam
  let z := H2AsTorus.toL2As (N:=n+1) (q:=q) (Γ.stateH2 a)
  obtain ⟨τ,hτ⟩ := hucp E (Γ.stateH2 a) hn (Γ.is_ground_eigen a)
  obtain ⟨h1,e1⟩ := Γ.is_ground_eigen a
  obtain ⟨h2,e2⟩ := common_eigenvector_of_support (hr2:=hr2) (hr3:=hr3) u Γ hσ hs a ha
  obtain ⟨t1,ht1⟩ := eigen_equation_ae (z:=z) (v:=v.val) (w:=w.pot) (lam:=lam) (E:=E) h1 e1
  obtain ⟨t2,ht2⟩ := eigen_equation_ae (z:=z) (v:=u.val) (w:=w.pot) (lam:=lam) (E:=F) h2 e2
  have he : ∀ᵐ X ∂lebesgueTorus3N (n+1), ∑ j, (v.val (X j) - u.val (X j)) = E-F := by
    filter_upwards [hτ,ht1,ht2] with X hx hX hY
    have hne : z.val X ≠ 0 := fun hh => hx (congrArg (fun s : SpinSpace (n+1) q => s τ) hh)
    have hd := congrArg₂ (· - ·) hX hY
    rw [← sub_smul,add_sub_add_left_eq_sub,← sub_smul] at hd
    have hc := smul_left_injective ℂ hne hd
    rw [← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.ofReal_inj] at hc
    simpa only [configurationPotential,add_sub_add_right_eq_sub,Finset.sum_sub_distrib] using hc.symm
  obtain ⟨d,hd⟩ := first_coordinate_constant (fun x => v.val x - u.val x) he
  have hp : 1 ≤ p := le_trans (by norm_num) hp2.le
  have hr : 1 ≤ r := le_trans (by norm_num) hr2
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ r) := ⟨hr⟩
  refine zero_mean_of_constant ((Lp.memLp v.val).integrable hp) ((Lp.memLp u.val).integrable hr)
    ?_ ?_ hd
  · rw [← integralTorus3CLM_apply p (ne_top_of_lt hp3)]
    exact v.property
  · rw [← integralTorus3CLM_apply r (ne_top_of_lt hr3)]
    exact u.property


theorem representing_potential_unique_of_ucp {n q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 < p} {hp3 : p < 3} {w : AdmissiblePairInteraction}
    {lam : ℝ} {hlam : 0 ≤ lam}
    (hucp : ∀ u, HasPeriodicUniqueContinuation n q hp2 hp3 u w lam hlam)
    {v₁ v₂ : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)}
    (Γ₁ : PeriodicGroundStateEnsemble n q hp2.le hp3 v₁ w lam hlam)
    (Γ₂ : PeriodicGroundStateEnsemble n q hp2.le hp3 v₂ w lam hlam)
    {ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (h₁ : groundEnsembleDensity Γ₁ =ᵐ[lebesgueTorus3] ρ.toLp)
    (h₂ : groundEnsembleDensity Γ₂ =ᵐ[lebesgueTorus3] ρ.toLp) :
    v₁ = v₂ := by
  have hd : ⇑ρ.toLp =ᵐ[lebesgueTorus3] ⇑(toL2Lp ρ.toLp hp2.le) :=
    ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp.symm
  exact Subtype.ext (Lp.ext (representing_potential_unique_of_support (hr2:=hp2.le) (hr3:=hp3)
    v₂ (hucp v₁) Γ₁ (h₁.trans hd) (groundEnsemble_inLiebSubdiff Γ₂ _ (h₂.trans hd))))

end SupportingPotential


section Singlet

local notation "Σ₂" => (Fin 2 → Fin 2)
local notation "μ₂" => lebesgueTorus3N 2

private def spinProjection (σ : Σ₂) : L2Torus3N 2 2 →L[ℂ] L2ScalarTorus2 :=
  (PiLp.proj 2 (fun _ : Σ₂ => ℂ) σ).compLpL 2 μ₂

private theorem spinProjection_ae (σ : Σ₂) (x : L2Torus3N 2 2) :
    ∀ᵐ X ∂μ₂, spinProjection σ x X = x X σ :=
  (PiLp.proj (𝕜:=ℂ) 2 (fun _ : Σ₂ => ℂ) σ).coeFn_compLpL x

private theorem spinProjection_fourier (σ : Σ₂) (x : L2Torus3N 2 2) (k : TorusMode 2) :
    scalarFourierTorus2 (spinProjection σ x) k = physicalFourierCoeff k x σ := by
  let U := physicalFourierEquiv 2 2
  let A := embedScalarWave.comp (spinProjection σ)
  have hm (l : TorusMode 2) (v : SpinSpace 2 2) :
      A (spinFourierMode l v) = spinFourierMode l (scalarSpinMap (v σ)) := by
    apply Lp.ext
    filter_upwards [embedScalarWave_ae (spinProjection σ (spinFourierMode l v)),
      spinProjection_ae σ (spinFourierMode l v),spinFourierMode_ae l v,
      spinFourierMode_ae l (scalarSpinMap (v σ))] with X h1 h2 h3 h4
    rw [ContinuousLinearMap.comp_apply,h1,h2,h3,h4,PiLp.smul_apply,PiLp.smul_apply,
      ← Complex.coe_smul, map_smul,map_smul,Complex.coe_smul]
  have h := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (U x))
  change HasSum (fun l => spinFourierMode l (physicalFourierCoeff l x)) (U.symm (U x)) at h
  rw [U.symm_apply_apply] at h
  apply scalarSpinMap.injective
  rw [← embedScalarWave_coeff]
  apply (((physicalFourierCoeff k).comp A).hasSum h).unique
  apply (hasSum_ite_eq k (scalarSpinMap (physicalFourierCoeff k x σ))).congr_fun
  intro l
  simp only [ContinuousLinearMap.comp_apply,hm,coeff_spinFourierMode]
  by_cases hl : l = k
  · subst l; simp
  · simp [hl,Ne.symm hl]

private theorem spinProjection_kinetic (σ : Σ₂) (x : (spinKinetic 2 2).domain) :
    (spinProjection σ x.val,spinProjection σ (spinKinetic 2 2 x)) ∈ scalarTwoBodyKinetic.graph := by
  let a := spinProjection σ x.val
  let b := spinProjection σ (spinKinetic 2 2 x)
  have he (k : TorusMode 2) : scalarFourierTorus2 b k =
      ((torusFreqSq k / 2 : ℝ) : ℂ) * scalarFourierTorus2 a k := by
    unfold a b
    rw [spinProjection_fourier,spinProjection_fourier,spinKinetic_fourierCoeff]
    rfl
  have ha : a ∈ scalarTwoBodyKinetic.domain := by
    rw [scalarTwoBodyKinetic,LinearPMap.mem_unitaryConj_domain_iff]
    change Memℓp (fun k => ((torusFreqSq k / 2 : ℝ) : ℂ) * scalarFourierTorus2 a k) 2
    simp_rw [← he]
    exact (scalarFourierTorus2 b).property
  refine scalarTwoBodyKinetic.mem_graph_iff.mpr ⟨⟨a,ha⟩,rfl,?_⟩
  apply scalarFourierTorus2.injective
  ext k
  have hh := LinearPMap.unitaryConj_apply scalarFourierTorus2.symm
    (Diagonal.diagOp (fun k : TorusMode 2 => torusFreqSq k / 2)) ⟨a,ha⟩
  have hh' := congrArg (fun y : L2ScalarTorus2 => scalarFourierTorus2 y k) hh
  simp only [scalarFourierTorus2.apply_symm_apply] at hh'
  exact hh'.trans (he k).symm


private theorem graph_add_iff {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T V : U →ₗ.[ℂ] U) (x y : U) :
    (x,y) ∈ (T+V).graph ↔ ∃ a b, (x,a) ∈ T.graph ∧ (x,b) ∈ V.graph ∧ a+b = y := by
  constructor
  · intro h
    have hx := LinearPMap.mem_domain_of_mem_graph h
    refine ⟨_,_,T.mem_graph ⟨x,hx.1⟩,V.mem_graph ⟨x,hx.2⟩,?_⟩
    exact (T+V).mem_graph_snd_inj ((T+V).mem_graph ⟨x,hx⟩) h rfl
  rintro ⟨a,b,ha,hb,rfl⟩
  have h₁ := LinearPMap.mem_domain_of_mem_graph ha
  have h₂ := LinearPMap.mem_domain_of_mem_graph hb
  rw [T.mem_graph_snd_inj ha (T.mem_graph ⟨x,h₁⟩) rfl,V.mem_graph_snd_inj hb (V.mem_graph ⟨x,h₂⟩) rfl]
  exact (T+V).mem_graph ⟨x,h₁,h₂⟩

private theorem spinProjection_graph {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    (σ : Σ₂) {x y : L2AsTorus 2 2}
    (h : (x,y) ∈ (periodicHamiltonian 2 2 hp2 hp3 v w lam hlam).graph) :
    (spinProjection σ x.val,spinProjection σ y.val) ∈
      (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).graph := by
  let W := fun X : Torus3N 2 => (configurationPotential v.val w.pot lam X : ℂ)
  let T := spinKinetic 2 2
  let V := potentialMultiplication (E:=SpinSpace 2 2) μ₂ W
  rw [periodicHamiltonian,periodicHamiltonianWithPair,operatorPart_graph] at h
  obtain ⟨a,b,ha,hb,hadd⟩ := (graph_add_iff T V x.val y.val).mp h
  rw [periodicScalarTwoBodyHamiltonian,graph_add_iff]
  refine ⟨spinProjection σ a,spinProjection σ b,?_,?_,by rw [← map_add,hadd]⟩
  · have hx := LinearPMap.mem_domain_of_mem_graph ha
    rw [T.mem_graph_snd_inj ha (T.mem_graph ⟨x.val,hx⟩) rfl]
    exact spinProjection_kinetic σ ⟨_,hx⟩
  · rw [potentialMultiplication_graph]
    unfold V at hb
    rw [potentialMultiplication_graph] at hb
    change ∀ᵐ X ∂μ₂, spinProjection σ b X = W X • spinProjection σ x.val X
    change ∀ᵐ X ∂μ₂, b X = W X • x.val X at hb
    filter_upwards [hb,spinProjection_ae σ b,spinProjection_ae σ x.val] with X h1 h2 h3
    rw [h2,h1,h3]
    rfl


private def tensorSpin (s : SpinSpace 2 2) : L2ScalarTorus2 →L[ℂ] L2Torus3N 2 2 :=
  (ContinuousLinearMap.toSpanSingleton ℂ s).compLpL 2 μ₂

private theorem tensorSpin_ae (s : SpinSpace 2 2) (u : L2ScalarTorus2) :
    ∀ᵐ X ∂μ₂, tensorSpin s u X = u X • s :=
  (ContinuousLinearMap.toSpanSingleton ℂ s).coeFn_compLpL u

private theorem project_tensorSpin (s : SpinSpace 2 2) (u : L2ScalarTorus2) (σ : Σ₂) :
    spinProjection σ (tensorSpin s u) = s σ • u := by
  apply Lp.ext
  filter_upwards [spinProjection_ae σ (tensorSpin s u),tensorSpin_ae s u,
    Lp.coeFn_smul (s σ) u] with X h1 h2 h3
  simp only [h1,h2,h3,PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

private theorem tensorSpin_fourier (s : SpinSpace 2 2) (u : L2ScalarTorus2) (k : TorusMode 2) :
    physicalFourierCoeff k (tensorSpin s u) = scalarFourierTorus2 u k • s := by
  ext σ
  rw [← spinProjection_fourier,project_tensorSpin,map_smul,lp.coeFn_smul,Pi.smul_apply,
    PiLp.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

private theorem tensorSpin_kinetic (s : SpinSpace 2 2) {x y : L2ScalarTorus2}
    (h : (x,y) ∈ scalarTwoBodyKinetic.graph) :
    (tensorSpin s x,tensorSpin s y) ∈ (spinKinetic 2 2).graph := by
  have hx := LinearPMap.mem_domain_of_mem_graph h
  have hy (k : TorusMode 2) : physicalFourierCoeff k (tensorSpin s y) =
      ((torusFreqSq k / 2 : ℝ) : ℂ) • physicalFourierCoeff k (tensorSpin s x) := by
    have hh := LinearPMap.unitaryConj_apply scalarFourierTorus2.symm
      (Diagonal.diagOp (fun k : TorusMode 2 => torusFreqSq k / 2)) ⟨x,hx⟩
    have h' := congrArg (fun z : L2ScalarTorus2 => scalarFourierTorus2 z k) hh
    simp only [scalarFourierTorus2.apply_symm_apply] at h'
    have hcoeff : scalarFourierTorus2 y k =
        ((torusFreqSq k / 2 : ℝ) : ℂ) * scalarFourierTorus2 x k := by
      rw [scalarTwoBodyKinetic.mem_graph_snd_inj h (scalarTwoBodyKinetic.mem_graph ⟨x,hx⟩) rfl]
      exact h'
    rw [tensorSpin_fourier,tensorSpin_fourier,hcoeff,mul_smul]
  have hx' := (spinKinetic_mem_iff_fourier (tensorSpin s x)).mpr ⟨_,hy⟩
  refine (spinKinetic 2 2).mem_graph_iff.mpr ⟨⟨_,hx'⟩,rfl,?_⟩
  apply (physicalFourierEquiv 2 2).injective
  exact Subtype.ext (funext fun k => (spinKinetic_fourierCoeff ⟨_,hx'⟩ k).trans (hy k).symm)


local notation "τ₂" => (Equiv.swap (0:Fin 2) 1)
private def singletSpin : SpinSpace 2 2 :=
  WithLp.toLp 2 fun σ => if σ = id then ((Real.sqrt 2 : ℂ)⁻¹)
    else if σ = (⇑τ₂ : Σ₂) then -((Real.sqrt 2 : ℂ)⁻¹) else 0

private theorem spin_cases (σ : Σ₂) :
    σ = id ∨ σ = (⇑τ₂ : Σ₂) ∨ σ ∘ τ₂ = σ := by
  revert σ
  decide

private theorem spin_id_ne : (id : Σ₂) ≠ ⇑τ₂ := by decide

private theorem singletSpin_norm : ‖singletSpin‖ = 1 := by
  have h : ‖singletSpin‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    let s : Finset Σ₂ := {id,⇑τ₂}
    rw [← Finset.sum_subset (Finset.subset_univ s) (by
      intro σ _ hσ
      simp only [s,Finset.mem_insert,Finset.mem_singleton,not_or] at hσ
      simp [singletSpin,hσ.1,hσ.2])]
    simp [s,spin_id_ne,Ne.symm spin_id_ne,singletSpin,Real.sq_sqrt, inv_pow]
    norm_num
  nlinarith [norm_nonneg singletSpin]

private theorem singletSpin_flip (σ : Σ₂) : singletSpin (σ ∘ τ₂) = -singletSpin σ := by
  rcases spin_cases σ with rfl|rfl|hf
  · simp [singletSpin,Ne.symm spin_id_ne]
  · rw [show (⇑τ₂ : Σ₂) ∘ τ₂ = id by funext i; simp]
    simp [singletSpin,Ne.symm spin_id_ne]
  · have h1 : σ ≠ id := by rintro rfl; exact spin_id_ne hf.symm
    have h2 : σ ≠ ⇑τ₂ := by
      rintro rfl
      exact spin_id_ne ((show (⇑τ₂ : Σ₂) ∘ τ₂ = id by funext i; simp).symm.trans hf)
    rw [hf]
    simp [singletSpin,h1,h2]

private theorem singletSpin_span (c : Σ₂ → ℂ) (h : ∀ σ, c (σ ∘ τ₂) = -c σ) :
    ∃ a : ℂ, ∀ σ, c σ = a * singletSpin σ := by
  have hh : singletSpin id ≠ 0 := by simp [singletSpin]
  refine ⟨c id / singletSpin id, fun σ => ?_⟩
  rcases spin_cases σ with rfl|rfl|hf
  · exact (div_mul_cancel₀ _ hh).symm
  · change c (id ∘ τ₂) = _ * singletSpin (id ∘ τ₂)
    rw [h,singletSpin_flip,mul_neg,div_mul_cancel₀ _ hh]
  · have h1 := h σ
    have h2 := singletSpin_flip σ
    rw [hf] at h1 h2
    linear_combination h1 / 2 - (c id / singletSpin id) * h2 / 2


private theorem spinProjection_ext {x y : L2Torus3N 2 2}
    (h : ∀ σ, spinProjection σ x = spinProjection σ y) : x = y := by
  apply Lp.ext
  have hc (σ : Σ₂) : ∀ᵐ X ∂μ₂, x X σ = y X σ := by
    have hx := spinProjection_ae σ x
    rw [h] at hx
    filter_upwards [hx,spinProjection_ae σ y] with X h1 h2 using h1.symm.trans h2
  filter_upwards [ae_all_iff.mpr hc] with X hX
  exact PiLp.ext hX

private theorem spinProjection_swap (x : L2Torus3N 2 2) (σ : Σ₂)
    {u : L2ScalarTorus2} (hu : ∀ᵐ X ∂μ₂, u (X ∘ τ₂) = u X)
    {a : ℂ} (ha : spinProjection (σ ∘ τ₂) x = a • u) :
    spinProjection σ (torusPermL2 ℂ τ₂ x) = a • u := by
  have hp := spinProjection_ae (σ ∘ τ₂) x
  rw [ha] at hp
  have hm : MeasurePreserving (fun X : Torus3N 2 => X ∘ τ₂) μ₂ μ₂ := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => Torus3) (τ₂).symm
    have he : (fun X : Torus3N 2 => X ∘ τ₂) = e := by
      funext X l
      simpa only [e,Function.comp_apply,Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => Torus3) (τ₂).symm X (τ₂ l)).symm
    rw [he]
    exact measurePreserving_piCongrLeft (fun _ => lebesgueTorus3) (τ₂).symm
  apply Lp.ext
  filter_upwards [spinProjection_ae σ (torusPermL2 ℂ τ₂ x),
    permute_spin_coordinates_ae x τ₂,hm.quasiMeasurePreserving.ae hp,
    hm.quasiMeasurePreserving.ae (Lp.coeFn_smul a u),hu,Lp.coeFn_smul a u] with X h1 h2 h3 h4 h5 h6
  rw [h1,h2,← h3,h4,h6,Pi.smul_apply,Pi.smul_apply,h5]

private theorem fermion_singlet {u : L2ScalarTorus2}
    (hu : ∀ᵐ X ∂μ₂, u (X ∘ τ₂) = u X) :
    tensorSpin singletSpin u ∈ antisymmetricL2TorusSubspace ℂ 2 2 := by
  apply (mem_antisymmetric_iff _).mpr
  intro π
  have hp : π = 1 ∨ π = τ₂ := by revert π; decide
  rcases hp with rfl|rfl
  · apply Lp.ext
    filter_upwards [permute_spin_coordinates_ae (tensorSpin singletSpin u) 1,
      Lp.coeFn_smul (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ):ℂ)) (tensorSpin singletSpin u)]
      with X h1 h2
    rw [h2]
    ext σ
    simpa using h1 σ
  apply spinProjection_ext
  intro σ
  rw [spinProjection_swap _ σ hu (project_tensorSpin _ _ _),singletSpin_flip,
    map_smul,project_tensorSpin,Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
  simp

private theorem singlet_simple {u : L2ScalarTorus2} (hn : ‖u‖ = 1)
    (hu : ∀ᵐ X ∂μ₂, u (X ∘ τ₂) = u X)
    (x : L2AsTorus 2 2) (hc : ∀ σ, ∃ c : ℂ, spinProjection σ x.val = c • u) :
    ∃ a : ℂ, x.val = a • tensorSpin singletSpin u := by
  choose c h using hc
  have hflip (σ : Σ₂) : c (σ ∘ τ₂) = -c σ := by
    have he := spinProjection_swap x.val σ hu (h _)
    rw [(mem_antisymmetric_iff _).mp x.property, map_smul,h,
      Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)] at he
    apply smul_left_injective ℂ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
    simpa using he.symm
  obtain ⟨a,ha⟩ := singletSpin_span c hflip
  refine ⟨a,spinProjection_ext fun σ => ?_⟩
  rw [h,ha,map_smul,project_tensorSpin,mul_smul]


private theorem singlet_graph {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {u : L2ScalarTorus2} (hu : ∀ᵐ X ∂μ₂, u (X ∘ τ₂) = u X) {E : ℝ}
    (he : (u,(E:ℂ) • u) ∈ (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).graph) :
    let x : L2AsTorus 2 2 := ⟨tensorSpin singletSpin u,fermion_singlet hu⟩
    (x,(E:ℂ) • x) ∈ (periodicHamiltonian 2 2 hp2 hp3 v w lam hlam).graph := by
  intro x
  let W := fun X : Torus3N 2 => (configurationPotential v.val w.pot lam X : ℂ)
  let V := potentialMultiplication (E:=SpinSpace 2 2) μ₂ W
  let J := tensorSpin singletSpin
  rw [periodicScalarTwoBodyHamiltonian,graph_add_iff] at he
  obtain ⟨a,b,ha,hb,hab⟩ := he
  rw [periodicHamiltonian,periodicHamiltonianWithPair,operatorPart_graph]
  change (J u,(E:ℂ) • J u) ∈ (spinKinetic 2 2 + V).graph
  refine (graph_add_iff _ _ _ _).mpr ⟨J a,J b,tensorSpin_kinetic _ ha,?_,by rw [← map_add,hab,map_smul]⟩
  unfold V
  rw [potentialMultiplication_graph] at hb ⊢
  change ∀ᵐ X ∂μ₂, b X = W X • u X at hb
  change ∀ᵐ X ∂μ₂, tensorSpin singletSpin b X = W X • tensorSpin singletSpin u X
  filter_upwards [tensorSpin_ae singletSpin b,tensorSpin_ae singletSpin u,hb] with X h1 h2 h3
  rw [h1,h2,h3,smul_assoc]

private theorem singlet_norm_density {u : L2ScalarTorus2} (hu : ∀ᵐ X ∂μ₂, u (X ∘ τ₂) = u X) :
    let x : L2AsTorus 2 2 := ⟨tensorSpin singletSpin u,fermion_singlet hu⟩
    ‖x‖ = ‖u‖ ∧ periodicDensity (n:=1) (q:=2) x =ᵐ[lebesgueTorus3] scalarTwoBodyDensity u := by
  intro x
  have hn : ∀ᵐ X ∂μ₂, ‖x.val X‖ = ‖u X‖ := by
    filter_upwards [tensorSpin_ae singletSpin u] with X h
    change ‖tensorSpin singletSpin u X‖ = _
    rw [h,norm_smul,singletSpin_norm,mul_one]
  constructor
  · exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (p:=2) (Lp.aestronglyMeasurable x.val)
      (Lp.aestronglyMeasurable u) hn)
  have hf := (measurePreserving_torusSplit (n:=1) 0).symm.quasiMeasurePreserving.ae hn
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with t h
  unfold periodicDensity scalarTwoBodyDensity
  rw [show ((1+1:ℕ):ℝ) = 2 by norm_num]
  exact congrArg (2 * ·) (integral_congr_ae (h.mono fun _ hy => congrArg (· ^ 2) hy))

private theorem scalar_lower_transfer {p : ℝ≥0∞} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam} {E : ℝ}
    (hl : ∀ x : (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).domain,
      E * ‖(x:L2ScalarTorus2)‖^2 ≤
      (⟪(x:L2ScalarTorus2),periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam x⟫_ℂ).re) :
    let H := periodicHamiltonian 2 2 hp2 hp3 v w lam hlam
    ∀ z : H.domain, E * ‖(z:L2AsTorus 2 2)‖^2 ≤ (⟪(z:L2AsTorus 2 2),H z⟫_ℂ).re := by
  intro H z
  let s := periodicSpectralDecomp 2 2 hp2 hp3 v w lam hlam
  have hA := (periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam 2 2).isFormalAdjoint
  refine (hA.mul_norm_sq_le_re_inner_of_hilbertBasis s.basis s.hasEigenvector z
    (fun i hi => ?_)).trans_eq (inner_re_symm ..)
  have hz : s.basis i = 0 := by
    apply Subtype.ext
    apply spinProjection_ext
    intro σ
    obtain ⟨h,he⟩ := s.hasEigenvector i
    have hg := H.mem_graph ⟨s.basis i,h⟩
    rw [he] at hg
    have hs := spinProjection_graph σ hg
    change (spinProjection σ (s.basis i).val,spinProjection σ ((s.eigval i:ℂ) • (s.basis i).val)) ∈
      (periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam).graph at hs
    rw [map_smul] at hs
    let B := periodicScalarTwoBodyHamiltonian hp2 hp3 v w lam hlam
    let a := spinProjection σ (s.basis i).val
    let x : B.domain := ⟨a,LinearPMap.mem_domain_of_mem_graph hs⟩
    have ha : B x = (s.eigval i:ℂ) • a := B.mem_graph_snd_inj (B.mem_graph x) hs rfl
    have hle : E * ‖a‖^2 ≤ (⟪a,B x⟫_ℂ).re := hl x
    rw [ha,inner_smul_right,inner_self_eq_norm_sq_to_K] at hle
    change E * ‖a‖^2 ≤ ((s.eigval i:ℂ)*(‖a‖:ℂ)^2).re at hle
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at hle
    change a = spinProjection σ 0
    rw [map_zero]
    by_contra hne
    exact (mul_lt_mul_of_pos_right hi (sq_pos_of_pos (norm_pos_iff.mpr hne))).not_ge hle
  rw [hz,inner_zero_left]


private theorem singlet_eigenspace {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {u : L2ScalarTorus2} {E : ℝ} (hn : ‖u‖ = 1) (hflip : ∀ᵐ X ∂μ₂, u (X ∘ τ₂) = u X)
    (hs : ∀ y : (periodicScalarTwoBodyHamiltonian hp2.le hp3 v w lam hlam).domain,
      periodicScalarTwoBodyHamiltonian hp2.le hp3 v w lam hlam y =
        (E:ℂ) • (y:L2ScalarTorus2) → ∃ c : ℂ, (y:L2ScalarTorus2) = c • u) :
    let H := periodicHamiltonian 2 2 hp2.le hp3 v w lam hlam
    let x : L2AsTorus 2 2 := ⟨tensorSpin singletSpin u,fermion_singlet (u:=u) hflip⟩
    ∀ z : H.domain, H z = (E:ℂ) • (z:L2AsTorus 2 2) →
      ∃ c : ℂ, (z:L2AsTorus 2 2) = c • x := by
  let B := periodicScalarTwoBodyHamiltonian hp2.le hp3 v w lam hlam
  intro H x z hz
  have hz' := H.mem_graph z
  rw [hz] at hz'
  have hc (σ : Σ₂) : ∃ c : ℂ, spinProjection σ z.val.val = c • u := by
    have h := spinProjection_graph (hp2:=hp2.le) (hp3:=hp3) (v:=v) (w:=w) (lam:=lam) (hlam:=hlam) σ hz'
    change (spinProjection σ z.val.val,spinProjection σ ((E:ℂ) • z.val.val)) ∈ B.graph at h
    rw [map_smul] at h
    let y : B.domain := ⟨_,LinearPMap.mem_domain_of_mem_graph h⟩
    exact hs y (B.mem_graph_snd_inj (B.mem_graph y) h rfl)
  obtain ⟨c,hc'⟩ := singlet_simple (u:=u) hn hflip z.val hc
  exact ⟨c,Subtype.ext hc'⟩

private theorem fermion_density_cone {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3}
    (H : L2AsTorus 2 2 →ₗ.[ℂ] L2AsTorus 2 2)
    (hdom : H.domain = (H2AsTorus.toL2As (N:=2) (q:=2)).toLinearMap.range)
    (x : L2AsTorus 2 2) (hxD : x ∈ H.domain) (E : ℝ)
    (hground : IsGroundEigenstateAt H E ⟨x,hxD⟩)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hd : periodicDensity (n:=1) (q:=2) x =ᵐ[lebesgueTorus3] ρ.toLp)
    (hpos : 0 < sInf (Set.range (ρ.contRep hp2))) :
    ∃ (Ψ_f : H2AsTorus 2 2) (ρ₀ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ‖H2AsTorus.toL2As (N:=2) (q:=2) Ψ_f‖ = 1 ∧ IsGroundEigenstate H Ψ_f ∧
      ρ₀ ∈ DensityConeWPlus p hp2 hp3 2 ∧
      periodicDensity (n:=1) (q:=2) (H2AsTorus.toL2As (N:=2) (q:=2) Ψ_f) =ᵐ[lebesgueTorus3] ρ₀.toLp := by
  have hnorm : ‖x‖ = 1 := hground.1
  have hmass : (∫ t, ρ.toLp t ∂lebesgueTorus3) = ((2:ℕ):ℝ) := by
    rw [← integral_congr_ae hd,periodicDensity_integral]
    change ((1+1:ℕ):ℝ) * ‖x‖^2 = _
    rw [hnorm,one_pow,mul_one]
  have hr : x ∈ (H2AsTorus.toL2As (N:=2) (q:=2)).toLinearMap.range :=
    hdom.le hxD
  obtain ⟨φ,hφ⟩ := hr
  change H2AsTorus.toL2As (N:=2) (q:=2) φ = x at hφ
  refine ⟨φ,ρ,by rw [hφ]; exact hnorm,?_,⟨hmass,hpos⟩,by rw [hφ]; exact hd⟩
  unfold IsGroundEigenstate
  rw [hφ]
  exact ⟨hxD,E,hground⟩


theorem singlet_groundState_is_unique_fermionic_groundState {p : ℝ≥0∞}
    (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hsing : HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam)
    (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) :
    IsNonDegenerateGroundState (periodicHamiltonian 2 2 (le_of_lt hp2) hp3 v w lam hlam) ∧
    ∃ (Ψ_f : H2AsTorus 2 2) (ρ₀ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ‖(H2AsTorus.toL2As (N:=2) (q:=2) Ψ_f)‖ = 1 ∧
      IsGroundEigenstate (periodicHamiltonian 2 2 (le_of_lt hp2) hp3 v w lam hlam) Ψ_f ∧
      ρ₀ ∈ DensityConeWPlus p hp2 hp3 2 ∧
      periodicDensity (n:=1) (q:=2) (H2AsTorus.toL2As (N:=2) (q:=2) Ψ_f) =ᵐ[lebesgueTorus3] (ρ₀.toLp : Torus3 → ℝ) := by
  let E := (hsing v).choose
  let ψ := (hsing v).choose_spec.choose
  have hh := (hsing v).choose_spec.choose_spec
  have hn := hh.1
  have hl := hh.2.1
  have hm := hh.2.2.1.choose
  have he := hh.2.2.1.choose_spec
  have hs := hh.2.2.2.1
  have hflip : ∀ᵐ X ∂μ₂, H2ScalarTorus2.toL2 ψ (X ∘ τ₂) = H2ScalarTorus2.toL2 ψ X := hh.2.2.2.2.1
  let ρ := hh.2.2.2.2.2.choose
  have hρ := hh.2.2.2.2.2.choose_spec.1
  have hpos := hh.2.2.2.2.2.choose_spec.2
  let u := H2ScalarTorus2.toL2 ψ
  let B := periodicScalarTwoBodyHamiltonian hp2.le hp3 v w lam hlam
  let H := periodicHamiltonian 2 2 hp2.le hp3 v w lam hlam
  let x : L2AsTorus 2 2 := ⟨tensorSpin singletSpin u,fermion_singlet (u:=u) hflip⟩
  have hg : (u,(E:ℂ) • u) ∈ B.graph := B.mem_graph_iff.mpr ⟨⟨u,hm⟩,rfl,he⟩
  have hx : (x,(E:ℂ) • x) ∈ H.graph := singlet_graph (hp2:=hp2.le) (hp3:=hp3) (v:=v) (w:=w) (lam:=lam) (hlam:=hlam) (E:=E) (u:=u) hflip hg
  have hxD := LinearPMap.mem_domain_of_mem_graph hx
  have hsd := singlet_norm_density (u:=u) hflip
  have hd := hsd.2
  have hnorm : ‖x‖ = 1 := hsd.1.trans hn
  have hground : IsGroundEigenstateAt H E ⟨x,hxD⟩ :=
    ⟨hnorm,scalar_lower_transfer (hp2:=hp2.le) (hp3:=hp3) (v:=v) (w:=w) (lam:=lam) (hlam:=hlam) (E:=E) hl,H.mem_graph_snd_inj (H.mem_graph ⟨x,hxD⟩) hx rfl⟩
  exact ⟨⟨E,⟨x,hxD⟩,hground,singlet_eigenspace (hp2:=hp2) (hp3:=hp3) (v:=v) (w:=w)
    (lam:=lam) (hlam:=hlam) (u:=u) (E:=E) hn hflip hs⟩,
    fermion_density_cone (hp2:=hp2) (hp3:=hp3) H
      (periodicHamiltonian_domain_eq_H2As hp2.le hp3 v w lam hlam 2 2) x hxD E hground ρ
        (hd.trans hρ) hpos⟩

end Singlet

section HilbertLimit
local notation "X" => Lp ℝ 2 lebesgueTorus3

private theorem proximal_distance_sq {v u : X} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hm : ⟪v-u,t • v-s • u⟫_ℝ ≤ 0) :
    ‖v-u‖^2 ≤ ‖u‖^2-‖v‖^2 := by
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_sub_left,
    inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm v u] at hm
  have hp : ‖v‖^2 ≤ ⟪v,u⟫_ℝ := by
    by_contra! h
    have hd := mul_pos hs (sq_pos_of_pos (norm_pos_iff.mpr
      (show v-u ≠ 0 from sub_ne_zero.mpr fun he => h.ne (he ▸ real_inner_self_eq_norm_sq u))))
    rw [norm_sub_sq_real] at hd
    linarith only [hm,hd,mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h.le)]
  rw [norm_sub_sq_real]
  linarith only [hp]

private theorem proximal_limit {f : ℝ → X} {M : ℝ}
    (hb : ∀ t, 0 < t → ‖f t‖ ≤ M)
    (hm : ∀ s t, 0 < s → 0 < t → ⟪f t-f s,t • f t-s • f s⟫_ℝ ≤ 0) :
    ∃ u, Tendsto f (𝓝[>] 0) (𝓝 u) := by
  let S : Set ℝ := {r | ∃ t : ℝ, 0 < t ∧ ‖f t‖^2 = r}
  have hB : BddAbove S := by
    refine ⟨M^2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
  have hN : S.Nonempty := ⟨_,1,one_pos,rfl⟩
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun δ hδ => ?_⟩
  obtain ⟨_,⟨t,ht,rfl⟩,hval⟩ := exists_lt_of_lt_csSup hN
    (show sSup S - δ^2 < sSup S from sub_lt_self _ (by positivity))
  have hdist (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbt : b ≤ t) : dist (f b) (f a) < δ := by
    have h1 := proximal_distance_sq ha hab (hm a b ha (ha.trans_le hab))
    have h2 := proximal_distance_sq (ha.trans_le hab) hbt (hm b t (ha.trans_le hab) ht)
    have h3 := le_csSup hB (show ‖f a‖^2 ∈ S from ⟨a,ha,rfl⟩)
    rw [dist_eq_norm]
    nlinarith only [h1,h2,h3,hval,sq_nonneg ‖f t-f b‖,hδ]
  refine ⟨f '' Set.Ioo 0 t, image_mem_map (Ioo_mem_nhdsGT ht),?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb',rfl⟩
  rcases le_total a b with h|h
  · rw [dist_comm]
    exact hdist a b ha.1 h hb'.2.le
  exact hdist b a hb'.1 h ha.2.le


/-- Convergence of the entire family in the Hilbert norm.  Monotonicity
    controls distances by differences of squared norms. -/
theorem moreauYosida_L2_converges_of_rep {n q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 < p} {hp3 : p < 3} {w : AdmissiblePairInteraction}
    {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)}
    (hucp : HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam)
    {z : X} (hz : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] z)
    (f : ℝ → X)
    (hf : ∀ t, 0 < t → ∃ x, (∀ y : X, moreauYosidaFunctional n q w lam z t x ≤
      moreauYosidaFunctional n q w lam z t y) ∧ f t = t⁻¹ • (x-z)) :
    Tendsto f (𝓝[>] 0) (𝓝 (toL2Lp v.val hp2.le)) := by
  let V := toL2Lp v.val hp2.le
  have hs := groundEnsemble_inLiebSubdiff Γ z hz
  have hfin := lt_top_iff_ne_top.mpr hs.1
  have hall (t : ℝ) (ht : 0 < t) :
      InLiebSubdiff n q w.pot lam (z + t • f t) (-f t) ∧
      ‖f t‖ ≤ ‖V‖ ∧ integralTorus3CLM 2 (by norm_num) (f t) = 0 := by
    obtain ⟨x,hx,h⟩ := hf t ht
    rw [h,smul_inv_smul₀ ht.ne',add_sub_cancel]
    exact ⟨moreauYosida_fermat hlam ht hfin hx,moreauYosida_L2_bound hlam ht hs hx,
      moreauYosida_zero_mean hlam ht hfin hx⟩
  obtain ⟨u,hu⟩ := proximal_limit (f:=f) (M:=‖V‖) (fun t ht => (hall t ht).2.1)
    (fun s t hs' ht => by
      have h := lieb_negative_subdiff_monotone hlam (hall t ht).1 (hall s hs').1
      rwa [add_sub_add_left_eq_sub] at h)
  have hu0 : integralTorus3CLM 2 (by norm_num) u = 0 := by
    apply tendsto_nhds_unique (((integralTorus3CLM 2 (by norm_num)).continuous.tendsto u).comp hu)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht using (hall t ht).2.2.symm
  let U : Lp0Torus3 2 (by norm_num) (by norm_num) := ⟨u,hu0⟩
  have hx : Tendsto (fun t => z + t • f t) (𝓝[>] 0) (𝓝 z) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_smul,add_zero] using (ht.smul hu).const_add z
  have hsup : InLiebSubdiff n q w.pot lam z (-u) := by
    refine ⟨hs.1,fun y => ?_⟩
    obtain ⟨a,ha⟩ := lieb_real_value (w:=w) hlam hs.1
    unfold liebFunctional at ha
    have ht := (tendsto_const_nhds (x:=a)).add
      ((tendsto_const_nhds (x:=-V)).inner (𝕜:=ℝ) (hx.sub_const z))
    have ht' := ht.add (hu.neg.inner (𝕜:=ℝ) (hx.const_sub y))
    rw [sub_self,inner_zero_right,add_zero] at ht'
    rw [ha,← EReal.coe_add]
    apply le_of_tendsto (EReal.tendsto_coe.mpr ht')
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have h := hs.2 (z + t • f t)
    rw [ha] at h
    rw [EReal.coe_add,EReal.coe_add]
    exact (add_le_add_left h _).trans ((hall t ht0).1.2 y)
  have hU : toL2Lp U.val le_rfl = u := Lp.ext ((Lp.memLp u).mono_exponent le_rfl).coeFn_toLp
  have he := representing_potential_unique_of_support (hr2:=le_rfl) (hr3:=by norm_num)
    U hucp Γ hz (by rw [hU]; exact hsup)
  have he' : toL2Lp v.val hp2.le = u :=
    Lp.ext (((Lp.memLp v.val).mono_exponent hp2.le).coeFn_toLp.trans he)
  rwa [he']

end HilbertLimit


section ConstrainedSearch

/-- Attainment of the constrained search at every density of finite energy. -/
theorem liebFunctional_attained {n q : ℕ} {w : AdmissiblePairInteraction}
    {lam : ℝ} (hlam : 0 ≤ lam) {ρ : Lp ℝ 2 lebesgueTorus3}
    (hfin : liebFunctional n q w.pot lam ρ ≠ ⊤) :
    ∃ Θ : PeriodicEnsemble n q, IsGibbsConstrainedMinimizer w.pot lam 0 ρ Θ := by
  obtain ⟨a,ha⟩ := lieb_real_value hlam hfin
  let S := {r : ℝ | a < r}
  have hn : S.Nonempty := ⟨a+1,by change a < a+1; linarith⟩
  obtain ⟨r,hr,ht,hrS⟩ := exists_seq_tendsto_sInf hn (show BddBelow S from ⟨a,fun _ h => le_of_lt h⟩)
  rw [show S = Set.Ioi a from rfl,csInf_Ioi] at ht
  have hΓ (k) : ∃ Γ : PeriodicEnsemble n q, ensembleDensity Γ =ᵐ[lebesgueTorus3] ρ ∧
      ensembleKinetic Γ + lam*ensembleInteraction w.pot Γ ≤ r k := by
    have hk : liebFunctional n q w.pot lam ρ < ↑(r k) :=
      ha.trans_lt (EReal.coe_lt_coe_iff.mpr (hrS k))
    obtain ⟨_,⟨Γ,hΓ,rfl⟩,hE⟩ := sInf_lt_iff.mp hk
    exact ⟨Γ,hΓ,(EReal.coe_lt_coe_iff.mp (by simpa only [NNReal.coe_zero,zero_mul,sub_zero] using hE)).le⟩
  choose Γ hρ hE using hΓ
  let m := ∑ j : Fin (n+1), ∑ _k ∈ Finset.Ioi j, min w.lowerBound 0
  have hK (k) : ensembleKinetic (Γ k) ≤ r 0-lam*m := by
    have h := mul_le_mul_of_nonneg_left (ensembleInteraction_lower w (Γ k)) hlam
    change lam*m ≤ _ at h
    linarith only [h,hE k,hr (Nat.zero_le k)]
  obtain ⟨Θ,s,hs,H⟩ := ensemble_limit_columns n q Γ hK
  have hlow (A : Set Torus3) (hA : MeasurableSet A) :
      (∫ x in A, ensembleDensity Θ x ∂lebesgueTorus3) ≤ ∫ x in A, ρ x ∂lebesgueTorus3 := by
    obtain ⟨L,hL⟩ := ensemble_set_mass_operator n q A hA
    let N : ℝ := ((n+1:ℕ):ℝ)
    have hNpos : 0 < N := by dsimp [N]; positivity
    let c := (∫ x in A, ρ x ∂lebesgueTorus3)/N
    have he (k) : (∑' i, (Γ (s k)).weight i * ‖L ((Γ (s k)).state i)‖^2) ≤ c := by
      apply (le_div_iff₀ hNpos).mpr
      rw [mul_comm,← hL]
      exact (integral_congr_ae (ae_restrict_of_ae (hρ _))).le
    have h := H _ L (fun _ => c) c tendsto_const_nhds he
    rw [hL]
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hNpos).mp h)
  have hΘ : ensembleDensity Θ =ᵐ[lebesgueTorus3] ρ := by
    have hi := (Lp.memLp ρ).integrable (by norm_num)
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (ensembleDensity_integrable Θ) hi
    intro A hA _
    have h₁ := integral_add_compl hA (ensembleDensity_integrable Θ)
    have h₂ := integral_add_compl hA hi
    rw [ensembleDensity_integral] at h₁
    rw [← integral_congr_ae (hρ 0),ensembleDensity_integral] at h₂
    exact le_antisymm (hlow A hA) (by linarith only [h₁,h₂,hlow Aᶜ hA.compl])
  refine ⟨Θ,hΘ,le_antisymm ?_ (gibbsFreeEnergy_le_trial w.pot lam 0 Θ hΘ)⟩
  obtain ⟨ι,hι,hL⟩ := ensemble_intrinsic_operator n q w hlam
  let := hι
  obtain ⟨L,b,hE'⟩ := hL
  have hb (k) : (∑' i, (Γ (s k)).weight i*‖L ((Γ (s k)).state i)‖^2) ≤ r (s k)-b := by
    have h := hE (s k)
    rw [hE'] at h
    linarith only [h]
  have he := H _ L _ _ ((ht.comp hs.tendsto_atTop).sub_const b) hb
  unfold liebFunctional at ha
  rw [ha,EReal.coe_le_coe_iff,NNReal.coe_zero,zero_mul,sub_zero,hE']
  linarith only [he]


private theorem single_mode_gap {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hs : A.IsFormalAdjoint A) (b : HilbertBasis I ℂ H) (d : I → ℝ)
    (hb : ∀ i, ∃ h : b i ∈ A.domain, A ⟨_,h⟩ = (d i : ℂ) • b i)
    {E : ℝ} (hd : ∀ i, E ≤ d i) (u : A.domain)
    (i : I) :
    (d i - E) * ‖⟪b i,(u:H)⟫_ℂ‖^2 ≤ (⟪(u:H), A u⟫_ℂ).re - E * ‖(u:H)‖^2 := by
  have hcoeff (i : I) : ⟪b i,A u⟫_ℂ = (d i : ℂ) * ⟪b i,(u:H)⟫_ℂ := by
    obtain ⟨hi,hi'⟩ := hb i
    have h := hs ⟨b i,hi⟩ u
    simp only [hi',inner_smul_left,Complex.conj_ofReal] at h
    exact h.symm
  have ht (i : I) : (⟪(u:H),b i⟫_ℂ * ⟪b i,A u⟫_ℂ).re = d i * ‖⟪b i,(u:H)⟫_ℂ‖^2 := by
    rw [hcoeff, mul_left_comm, ← inner_conj_symm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum := Complex.hasSum_re (b.hasSum_inner_mul_inner (u:H) (A u))
  simp only [ht] at hsum
  have hdiff := hsum.sub ((b.hasSum_norm_sq_inner (u:H)).mul_left E)
  have hi := hdiff.summable.le_tsum i (fun j _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (hd j) (sq_nonneg _)))
  rw [hdiff.tsum_eq] at hi
  rw [sub_mul]
  exact hi

set_option maxHeartbeats 800000 in
private theorem ground_graph_of_minimal_form {m q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 ≤ p} {hp3 : p < 3}
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) (lam : ℝ) (hlam : 0 ≤ lam)
    (u : H1AsTorus m q)
    (hn : ‖H1AsTorus.toL2As (N:=m) (q:=q) u‖ = 1)
    (hu : (periodicForm (toL2Lp v.val hp2) w.pot lam u u).re =
      periodicGroundEnergy m q (toL2Lp v.val hp2) w.pot lam) :
    let x := H1AsTorus.toL2As (N:=m) (q:=q) u
    let E := periodicGroundEnergy m q (toL2Lp v.val hp2) w.pot lam
    (x,(E:ℂ) • x) ∈ (periodicHamiltonian m q hp2 hp3 v w lam hlam).graph := by
  intro x E
  let H := periodicHamiltonian m q hp2 hp3 v w lam hlam
  let s := periodicSpectralDecomp m q hp2 hp3 v w lam hlam
  let J := H1AsTorus.toL2As (N:=m) (q:=q)
  let L := H2AsTorus.toH1As (N:=m) (q:=q)
  let Q := fun a : H1AsTorus m q => (periodicForm (toL2Lp v.val hp2) w.pot lam a a).re
  have hH := periodicHamiltonian_isSelfAdjoint hp2 hp3 v w lam hlam m q
  have hd (i) : E ≤ s.eigval i := by
    unfold E
    rw [periodicGroundEnergy_eq_iInf_eigval m q hp2 hp3 v w lam hlam]
    exact ciInf_le s.bddBelow i
  apply graph_of_supported_eigencoefficients hH.isClosed s.basis s.eigval s.hasEigenvector
  intro i hi
  have hgap (a : H1AsTorus m q) :
      (s.eigval i-E) * ‖⟪s.basis i,J a⟫_ℂ‖^2 ≤ Q a - E * ‖J a‖^2 := by
    refine isClosed_property (p:=fun a =>
      (s.eigval i-E) * ‖⟪s.basis i,J a⟫_ℂ‖^2 ≤ Q a - E * ‖J a‖^2)
      (denseRange_H2As_to_H1As m q) ?_ ?_ a
    · have hc : Continuous Q := Complex.continuous_re.comp (continuous_periodicForm_diag m q _ w lam)
      exact isClosed_le (continuous_const.mul ((continuous_const.inner (𝕜:=ℂ) J.continuous).norm.pow 2))
        (hc.sub (continuous_const.mul (J.continuous.norm.pow 2)))
    · intro z
      let J₂ := H2AsTorus.toL2As (N:=m) (q:=q)
      have hz : J₂ z ∈ H.domain :=
        (periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam m q).symm.le
          (show J₂ z ∈ J₂.toLinearMap.range from ⟨z,rfl⟩)
      have hQ : Q (L z) = (⟪J₂ z, H ⟨_,hz⟩⟫_ℂ).re :=
        congrArg Complex.re (periodicHamiltonian_form_eq m q hp2 hp3 v w lam hlam (L z) z).symm
      change (s.eigval i-E) * ‖⟪s.basis i,J₂ z⟫_ℂ‖^2 ≤ Q (L z) - E * ‖J₂ z‖^2
      exact (single_mode_gap hH.isFormalAdjoint s.basis s.eigval s.hasEigenvector hd ⟨J₂ z,hz⟩ i).trans_eq
        (congrArg (fun r : ℝ => r - E * ‖J₂ z‖^2) hQ.symm)
  have hg := hgap u
  rw [show Q u = E from hu,show ‖J u‖ = 1 from hn,one_pow,mul_one,sub_self] at hg
  rw [HilbertBasis.repr_apply_apply] at hi
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_left hg
    (sq_pos_of_pos (norm_pos_iff.mpr hi)))) (hd i)


/-- Inverse of the variational implication, including the endpoint exponent two. -/
theorem groundEnsemble_of_inLiebSubdiff {n q : ℕ} {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp3 : p < 3)
    (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    {ρ : Lp ℝ 2 lebesgueTorus3}
    (hs : InLiebSubdiff n q w.pot lam ρ (-toL2Lp v.val hp2)) :
    ∃ Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ := by
  obtain ⟨Δ,hΔ⟩ := liebFunctional_attained (n:=n) (q:=q) (w:=w) hlam hs.1
  let I := {a // 0 < Δ.weight a}
  let J := H1AsTorus.toL2As (N:=n+1) (q:=q)
  let J₂ := H2AsTorus.toL2As (N:=n+1) (q:=q)
  let H := periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  have hg (i : I) : (J (Δ.state i.val),(E:ℂ) • J (Δ.state i.val)) ∈ H.graph :=
    ground_graph_of_minimal_form (hp2:=hp2) (hp3:=hp3) v w lam hlam (Δ.state i.val)
      (Δ.orthonormal.norm_eq_one _) (lieb_minimizer_rayleigh_eq hlam hΔ hs i.val i.property)
  have he (i : I) : ∃ u, J₂ u = J (Δ.state i.val) := by
    exact (periodicHamiltonian_domain_eq_H2As hp2 hp3 v w lam hlam (n+1) q).le
      (LinearPMap.mem_domain_of_mem_graph (hg i))
  choose u hu using he
  have horth : Orthonormal ℂ (fun i => J₂ (u i)) := by
    simp only [hu]
    exact Δ.orthonormal.comp Subtype.val Subtype.val_injective
  have hw : ∑' i : I, Δ.weight i.val = 1 := by
    simpa only [mul_one] using (tsum_positive_weights Δ.weight Δ.weight_nonneg
      (fun _ => 1)).trans (by simpa only [mul_one] using Δ.weight_tsum)
  have hev (i : I) : ∃ h : J₂ (u i) ∈ H.domain, H ⟨_,h⟩ = (E:ℂ) • J₂ (u i) := by
    rw [hu]
    have hi := hg i
    exact ⟨LinearPMap.mem_domain_of_mem_graph hi,H.mem_graph_snd_inj (H.mem_graph _) hi rfl⟩
  let Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam :=
    { index := I
      countable := by unfold I; infer_instance
      weight := fun i => Δ.weight i.val
      weight_nonneg := fun i => i.property.le
      weight_tsum := hw
      stateH2 := u
      orthonormal := horth
      is_ground_eigen := hev }
  refine ⟨Γ,EventuallyEq.trans (Eventually.of_forall fun x => ?_) hΔ.1⟩
  change (∑' i : I, Δ.weight i.val * periodicDensity (n:=n) (q:=q) (J₂ (u i)) x) = _
  simp only [hu]
  exact tsum_positive_weights Δ.weight Δ.weight_nonneg
    (fun i => periodicDensity (n:=n) (q:=q) (J (Δ.state i)) x)

theorem moreauYosida_groundEnsemble_L2 {n q : ℕ} (w : AdmissiblePairInteraction)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) {z x : Lp ℝ 2 lebesgueTorus3}
    (hz : liebFunctional n q w.pot lam z < ⊤)
    (hmin : ∀ y, moreauYosidaFunctional n q w lam z ε x ≤ moreauYosidaFunctional n q w lam z ε y) :
    ∃ (v : Lp0Torus3 2 (by norm_num) (by norm_num))
      (Γ : PeriodicGroundStateEnsemble n q (p:=2) le_rfl (by norm_num) v w lam hlam),
      v.val = ε⁻¹ • (x-z) ∧ groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] x ∧
      ⇑(groundEnsembleDensityW2p Γ).toLp =ᵐ[lebesgueTorus3] x := by
  let v : Lp0Torus3 2 (by norm_num) (by norm_num) :=
    ⟨ε⁻¹ • (x-z),moreauYosida_zero_mean hlam hε hz hmin⟩
  have hv : toL2Lp v.val le_rfl = v.val := Lp.ext ((Lp.memLp v.val).mono_exponent le_rfl).coeFn_toLp
  obtain ⟨Γ,hΓ⟩ := groundEnsemble_of_inLiebSubdiff (n:=n) (q:=q) le_rfl (by norm_num) v w hlam
    (ρ:=x) (by rw [hv]; exact moreauYosida_fermat hlam hε hz hmin)
  exact ⟨v,Γ,rfl,hΓ,(groundEnsembleDensityW2p_ae_eq Γ).trans hΓ⟩

end ConstrainedSearch


section WeakCompactness

private theorem weak_selection_lp0 {p : ℝ≥0∞} (hp : 1 < p) (ht : p ≠ ⊤)
    (v : ℕ → Lp0Torus3 p hp.le ht) {C : ℝ} (hb : ∀ᶠ k in atTop, ‖v k‖ ≤ C) :
    ∃ (u : Lp0Torus3 p hp.le ht) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ l : StrongDual ℝ (Lp0Torus3 p hp.le ht),
        Tendsto (fun k => l (v (φ k))) atTop (𝓝 (l u)) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let P := Lp0Torus3 p hp.le ht
  let : UniformConvexSpace (Lp ℝ p lebesgueTorus3) := Lp.uniformConvexSpace hp ht
  let : UniformConvexSpace P := by
    constructor
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := exists_forall_sphere_dist_add_le_two_sub (Lp ℝ p lebesgueTorus3) hε
    exact ⟨δ,hδ,fun x hx y hy hxy => h (x:=x.val) hx (y:=y.val) hy hxy⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have hc := TauCeti.isCompact_toWeakSpace_closedBall (𝕜:=ℝ) (E:=P)
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 C
  have hh (k : ℕ) : toWeakSpace ℝ P (v (N+k)) ∈ toWeakSpace ℝ P '' Metric.closedBall 0 C :=
    ⟨_,show v (N+k) ∈ Metric.closedBall 0 C by simpa using hN (N+k) (by omega),rfl⟩
  obtain ⟨_,⟨u,_,rfl⟩,s,hs,hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hc hh
  exact ⟨u,fun k => N+s k,fun _ _ h => Nat.add_lt_add_left (hs h) N,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim⟩

private theorem cone_norm_pos {p : ℝ≥0∞} {hp2 : 2 < p} {hp3 : p < 3} {n : ℕ}
    {ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1)) : 0 < ‖ρ‖ := by
  apply norm_pos_iff.mpr
  intro h
  have h0 : ρ.contRep hp2 = 0 := by
    rw [← PeriodicW2p.contRepCLM_apply, h, map_zero]
  have hpos := hρ.2
  simp [h0] at hpos

theorem theorem_8B3_apriori_bound
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (ρ : ℕ → PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρk : ∀ k, ρ k ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (hρs : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (hconv : Tendsto ρ atTop (𝓝 ρ_star))
    (Γ : ∀ k, PeriodicGroundStateEnsemble n q hp2.le hp3 (v k) w lam hlam)
    (hrep : ∀ k, groundEnsembleDensity (Γ k) =ᵐ[lebesgueTorus3] (ρ k).toLp) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ‖v k‖ +
      Real.sqrt (∑' i, (Γ k).weight i * ‖(Γ k).stateH2 i‖^2) ≤ C := by
  obtain ⟨Φ,_,hmono,_,hb⟩ := theorem_8A_zero_temp n q hq hp2 hp3 w hlam
  let f := ρ_star.contRep hp2
  let m := sInf (Set.range f)
  have hm : 0 < m := hρs.2
  have ht : Tendsto (fun k => (ρ k).contRep hp2) atTop (𝓝 f) := by
    simpa only [Function.comp_def,PeriodicW2p.contRepCLM_apply,f] using
      ((PeriodicW2p.contRepCLM hp2).continuous.tendsto ρ_star).comp hconv
  refine ⟨Φ (‖ρ_star‖+1) (m/2)⁻¹,?_⟩
  filter_upwards [hconv.norm.eventually (gt_mem_nhds (lt_add_one ‖ρ_star‖)),
    (Metric.tendsto_nhds.mp ht) (m/2) (half_pos hm)] with k hk hd
  have hl : m/2 ≤ sInf (Set.range ((ρ k).contRep hp2)) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have hx : m ≤ f x := csInf_le ((isCompact_range f.continuous).bddBelow) ⟨x,rfl⟩
    rw [dist_eq_norm] at hd
    have h := (((ρ k).contRep hp2 - f).norm_coe_le_norm x).trans hd.le
    rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at h
    linarith only [hx,(abs_le.mp h).1]
  exact (hb _ (Γ k) _ (hρk k) (hrep k)).trans
    (hmono _ _ _ _ (cone_norm_pos (hρk k)) hk.le (inv_pos.mpr (hρk k).2)
      (by simpa only [one_div] using one_div_le_one_div_of_le (half_pos hm) hl))


private theorem supporting_limit {n q : ℕ} {w : AdmissiblePairInteraction} {lam : ℝ}
    (hlam : 0 ≤ lam) (x f : ℕ → Lp ℝ 2 lebesgueTorus3) (z g : Lp ℝ 2 lebesgueTorus3)
    (hx : Tendsto x atTop (𝓝 z)) (hz : liebFunctional n q w.pot lam z < ⊤)
    (hb : ∃ B, ∀ᶠ k in atTop, ‖f k‖ ≤ B)
    (hf : ∀ y, Tendsto (fun k => ⟪f k,y⟫_ℝ) atTop (𝓝 ⟪g,y⟫_ℝ))
    (hs : ∀ k, InLiebSubdiff n q w.pot lam (x k) (-f k)) :
    InLiebSubdiff n q w.pot lam z (-g) := by
  obtain ⟨B,hB⟩ := hb
  have ht : Tendsto (fun k => ⟪f k,x k-z⟫_ℝ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun k => B*‖x k-z‖)
    · filter_upwards [hB] with k hk
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    simpa using (hx.sub_const z).norm.const_mul B
  refine ⟨hz.ne,fun y => ?_⟩
  by_cases hy : gibbsFreeEnergy n q w.pot lam 0 y = ⊤
  · rw [hy]; exact le_top
  obtain ⟨a,ha⟩ := lieb_real_value (w:=w) hlam hz.ne
  obtain ⟨b,hb'⟩ := lieb_real_value (w:=w) hlam hy
  have hl := liebFunctional_weakly_lsc n q w hlam x z
    (((toWeakSpaceCLM ℝ _).continuous.tendsto z).comp hx)
  have hh (k) : liebFunctional n q w.pot lam (x k) ≤ ↑(b + (⟪f k,y-z⟫_ℝ - ⟪f k,x k-z⟫_ℝ)) := by
    obtain ⟨c,hc⟩ := lieb_real_value (w:=w) hlam (hs k).1
    have h := real_potential_test n q _ _ 0 (hs k) hc.ge hb'.le
    rw [hc,EReal.coe_le_coe_iff,inner_sub_right,inner_sub_right]
    rw [inner_neg_left,inner_sub_right] at h
    linarith only [h]
  have hlim := EReal.tendsto_coe.mpr (((hf (y-z)).sub ht).const_add b)
  have hle := ha.ge.trans (hl.trans ((liminf_le_liminf (Eventually.of_forall hh)).trans_eq hlim.liminf_eq))
  unfold liebFunctional at ha hb'
  rw [ha,hb',← EReal.coe_add,EReal.coe_le_coe_iff,inner_neg_left]
  linarith only [EReal.coe_le_coe_iff.mp hle]


theorem groundEnsemble_of_weak_potential_limit
    (n q : ℕ) (hq : 0 < q) {p : ℝ≥0∞} (hp2 : 2 < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (u : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (hw : ∀ l : StrongDual ℝ (Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)),
      Tendsto (fun k => l (v k)) atTop (𝓝 (l u)))
    (ρ : ℕ → Lp ℝ 2 lebesgueTorus3)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρs : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (hconv : Tendsto ρ atTop (𝓝 (toL2Lp ρ_star.toLp hp2.le)))
    (hrep : ∀ k, ∃ Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 (v k) w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ k) :
    ∃ Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 u w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ_star.toLp := by
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let P := Lp0Torus3 p hp.le ht
  let J : P →L[ℝ] Lp ℝ 2 lebesgueTorus3 :=
    (Lp.ofExponentLEL ℝ ℝ hp2.le).comp (Lp0Submodule p ht).subtypeL
  have hJ (a : P) : J a = toL2Lp a.val hp2.le := by
    apply Lp.ext
    exact (EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp2.le a.val)).trans
      ((Lp.memLp a.val).mono_exponent hp2.le).coeFn_toLp.symm
  have hs (k) : InLiebSubdiff n q w.pot lam (ρ k) (-J (v k)) := by
    obtain ⟨Γ,hΓ⟩ := hrep k
    rw [hJ]
    exact groundEnsemble_inLiebSubdiff Γ _ hΓ
  have hweak := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto (𝕜:=ℝ)).mpr hw
  obtain ⟨B,_,hB⟩ := hweak.isBounded_range_of_toWeakSpace.exists_pos_norm_le
  have hb : ∃ C, ∀ᶠ k in atTop, ‖J (v k)‖ ≤ C := by
    refine ⟨‖J‖*B,Eventually.of_forall fun k => ?_⟩
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB _ ⟨k,rfl⟩) J.opNorm_nonneg)
  have hf (y : Lp ℝ 2 lebesgueTorus3) :
      Tendsto (fun k => ⟪J (v k),y⟫_ℝ) atTop (𝓝 ⟪J u,y⟫_ℝ) := by
    simp_rw [real_inner_comm y]
    exact hw ((innerSL ℝ y).comp J)
  have h := supporting_limit hlam ρ (fun k => J (v k)) _ (J u) hconv
    (liebFunctional_proper n q hq hp2 hp3 w lam _ hρs) hb hf hs
  rw [hJ] at h
  obtain ⟨Γ,hΓ⟩ := groundEnsemble_of_inLiebSubdiff hp2.le hp3 u w hlam h
  exact ⟨Γ,hΓ.trans ((Lp.memLp ρ_star.toLp).mono_exponent hp2.le).coeFn_toLp⟩


theorem theorem_8B3_weak_subsequence
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (ρ : ℕ → PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρk : ∀ k, ρ k ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (hρs : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (hconv : Filter.Tendsto ρ Filter.atTop (nhds ρ_star))
    (hrep : ∀ k, ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 (v k) w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ((ρ k).toLp : Torus3 → ℝ)) :
    ∃ (φ : ℕ → ℕ) (_hφ : StrictMono φ)
      (u : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
      (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 u w lam hlam),
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ_star.toLp ∧
      ∀ l : StrongDual ℝ (Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)),
        Tendsto (fun k => l (v (φ k))) atTop (𝓝 (l u)) := by
  choose Γ hΓ using hrep
  obtain ⟨C,hC⟩ := theorem_8B3_apriori_bound n q hq hp2 hp3 w hlam v ρ ρ_star hρk hρs hconv Γ hΓ
  have hv : ∀ᶠ k in atTop, ‖v k‖ ≤ C :=
    hC.mono fun _ h => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞) < 2) hp2
  let ht := ne_top_of_lt hp3
  obtain ⟨u,φ,hφ,hw⟩ := weak_selection_lp0 hp ht v hv
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let J := (Lp.ofExponentLEL ℝ ℝ hp2.le).comp
    ((W2pAmbient.valueL p).comp (PeriodicW2pSubmodule p hp ht).subtypeL)
  have hJ (a : PeriodicW2p p hp ht) : ⇑(J a) =ᵐ[lebesgueTorus3] a.toLp :=
    EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp2.le a.toLp)
  have hlim : Tendsto (fun k => J (ρ (φ k))) atTop (𝓝 (toL2Lp ρ_star.toLp hp2.le)) := by
    rw [show toL2Lp ρ_star.toLp hp2.le = J ρ_star from
      Lp.ext (((Lp.memLp ρ_star.toLp).mono_exponent hp2.le).coeFn_toLp.trans (hJ _).symm)]
    exact (J.continuous.tendsto _).comp (hconv.comp hφ.tendsto_atTop)
  obtain ⟨Δ,hΔ⟩ := groundEnsemble_of_weak_potential_limit n q (by omega) hp2 hp3 w hlam
    (v ∘ φ) u hw _ ρ_star hρs hlim (fun k => ⟨Γ (φ k),(hΓ _).trans (hJ _).symm⟩)
  exact ⟨φ,hφ,u,Δ,hΔ,hw⟩

end WeakCompactness


theorem groundEnergy_bounded_on_ball (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    ∃ B : ℝ, ∀ v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3), ‖v‖ ≤ R →
      |periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam| ≤ B := by
  by_contra! h
  choose v hv he using fun k : ℕ => h (k:ℝ)
  obtain ⟨u,φ,hφ,hw⟩ := weak_selection_lp0 (lt_of_lt_of_le (by norm_num) hp2)
    (ne_top_of_lt hp3) v (Eventually.of_forall hv)
  have ht := groundEnergy_tendsto_of_weak_Lp0 n q hp2 hp3 w lam hlam (v ∘ φ) u hw
  obtain ⟨B,hB⟩ := ht.abs.bddAbove_range
  obtain ⟨k,hk⟩ := exists_nat_gt B
  exact (hB (Set.mem_range_self k)).not_gt
    ((hk.trans_le (Nat.cast_le.mpr (hφ.id_le k))).trans (he (φ k)))

theorem groundEnsemble_uniform_H2 (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ‖v‖ ≤ R → ∀ (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) (i : Γ.index),
      ‖Γ.stateH2 i‖ ≤ C := by
  obtain ⟨B,hB⟩ := groundEnergy_bounded_on_ball n q hp2 hp3 w hlam R
  obtain ⟨C,hC,h⟩ := normalized_eigenvector_h2_bound (n+1) q hp2 hp3 w lam hlam
  refine ⟨C*(1+R+B)^8,by positivity,fun v hv Γ i => ?_⟩
  obtain ⟨hi,he⟩ := Γ.is_ground_eigen i
  exact (h v _ _ hi (Γ.orthonormal.norm_eq_one i) he).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (add_le_add_right hv _) (hB v hv)) 8) hC.le)

theorem groundEnsemble_uniform_density_bound (n q : ℕ) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ‖v‖ ≤ R → ∀ Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam,
      ∀ᵐ x ∂lebesgueTorus3, ‖groundEnsembleDensity Γ x‖ ≤ C := by
  obtain ⟨K,_,hK⟩ := groundEnsemble_uniform_H2 n q hp2 hp3 w hlam R
  let C := ((n+1:ℕ):ℝ) * (sliceEmbeddingConstant * K)^2
  refine ⟨C,by unfold C; positivity,fun v hv Γ => ?_⟩
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  filter_upwards [ae_all_iff.mpr (fun i => periodicDensity_ae_bound (Γ.stateH2 i))] with x hx
  have hn : 0 ≤ groundEnsembleDensity Γ x :=
    tsum_nonneg fun i => mul_nonneg (Γ.weight_nonneg i)
      (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  rw [Real.norm_of_nonneg hn,groundEnsembleDensity]
  have hw : HasSum Γ.weight 1 := Γ.toEnsemble.summable_weight.hasSum_iff.mpr Γ.weight_tsum
  have hw' := hw.mul_right C
  rw [one_mul] at hw'
  refine hasSum_le (fun i => mul_le_mul_of_nonneg_left ((hx i).trans ?_) (Γ.weight_nonneg i))
    (hasSum_fintype _).summable.hasSum hw'
  unfold C
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hK v hv Γ i) 2) (sq_nonneg _)) (Nat.cast_nonneg _)


/-- The primal potential belongs to every finite Lᵖ for each positive
    regularization parameter. The constant here is uniform away from zero. -/
theorem moreauYosida_Lp_scaled_bound_of_rep {n q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 < p} {hp3 : p < 3} {w : AdmissiblePairInteraction}
    {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)}
    (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 < ε → ∀ x : Lp ℝ 2 lebesgueTorus3,
      (∀ y, moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε x ≤
        moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε y) →
      ∃ u : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3),
        ⇑u.val =ᵐ[lebesgueTorus3] (fun t => (x t - ρ.toLp t) / ε) ∧ ‖u‖ ≤ C / ε := by
  let z := toL2Lp ρ.toLp hp2.le
  have hz : ⇑z =ᵐ[lebesgueTorus3] ρ.toLp := ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp
  have hs := groundEnsemble_inLiebSubdiff Γ z (hρ.trans hz.symm)
  obtain ⟨C,hC,hD⟩ := groundEnsemble_uniform_density_bound n q (p:=2) le_rfl (by norm_num)
    w hlam ‖toL2Lp v.val hp2.le‖
  let M := C + ‖ρ.contRep hp2‖
  let A : ℝ := (measureUnivNNReal lebesgueTorus3 : ℝ) ^ p.toReal⁻¹
  have hM : 0 ≤ M := add_nonneg hC (norm_nonneg _)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A*M,mul_nonneg hA hM,fun ε hε x hx => ?_⟩
  obtain ⟨b,Δ,hb,hΔ,_⟩ := moreauYosida_groundEnsemble_L2 w hlam hε
    (lt_top_iff_ne_top.mpr hs.1) hx
  have hb' : ‖b‖ ≤ ‖toL2Lp v.val hp2.le‖ := by
    change ‖b.val‖ ≤ _
    rw [hb]
    exact moreauYosida_L2_bound hlam hε hs hx
  have he : ⇑b.val =ᵐ[lebesgueTorus3] (fun t => (x t - ρ.toLp t) / ε) := by
    rw [hb]
    filter_upwards [Lp.coeFn_smul ε⁻¹ (x-z),Lp.coeFn_sub x z,hz] with t h1 h2 h3
    simp only [h1,Pi.smul_apply,smul_eq_mul,h2,Pi.sub_apply,h3,div_eq_inv_mul]
  have hbound : ∀ᵐ t ∂lebesgueTorus3, ‖b.val t‖ ≤ M / ε := by
    filter_upwards [he,hD b hb' Δ,hΔ,ρ.contRep_ae_eq hp2] with t h1 h2 h3 h4
    rw [h1,norm_div,Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
      (by rwa [← h3]) (by rw [← h4]; exact (ρ.contRep hp2).norm_coe_le_norm _))) hε.le
  have hm : MemLp (⇑b.val) p lebesgueTorus3 := MemLp.of_bound (Lp.aestronglyMeasurable _) _ hbound
  let u := hm.toLp _
  have hu : ⇑u =ᵐ[lebesgueTorus3] b.val := hm.coeFn_toLp
  let : Fact (1 ≤ p) := ⟨le_trans (by norm_num) hp2.le⟩
  have hzero : integralTorus3CLM p (ne_top_of_lt hp3) u = 0 := by
    rw [integralTorus3CLM_apply,integral_congr_ae hu,← integralTorus3CLM_apply 2 (by norm_num)]
    exact b.property
  refine ⟨⟨u,hzero⟩,hu.trans he,?_⟩
  change ‖u‖ ≤ A*M / ε
  rw [mul_div_assoc]
  apply Lp.norm_le_of_ae_bound (div_nonneg hM hε.le)
  filter_upwards [hu,hbound] with t h1 h2 using h1.symm ▸ h2


/-- Uniform compactness of the continuous density representatives comes from
    the compact slice embedding and the closed convex hull of its squared norms. -/
theorem groundEnsemble_density_compact (n q : ℕ) {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    ∃ K : Set C(Torus3,ℝ), IsCompact K ∧
      ∀ (v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)),
      ‖v‖ ≤ R → ∀ Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam,
      ∃ d ∈ K, groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ⇑d := by
  obtain ⟨M,_,hM⟩ := groundEnsemble_uniform_H2 n q hp2 hp3 w hlam R
  obtain ⟨S,hS,hsub⟩ := (isCompactOperator_H2_to_C0L2 n q).image_closedBall_subset_compact M
  let D : C(Torus3,SliceL2 n q) → C(Torus3,ℝ) := fun f =>
    ⟨fun x => ((n+1:ℕ):ℝ) * ‖f x‖^2,continuous_const.mul (f.continuous.norm.pow 2)⟩
  have hD : Continuous D := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_const.mul (continuous_eval.norm.pow 2)
  let K := convexHull ℝ (D '' S)
  have hc : IsCompact (closure K) := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(hS.image hD).totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩
  refine ⟨closure K,hc,fun v hv Γ => ?_⟩
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  let d := fun i => D (embedding_H2_C0L2 n q (Γ.stateH2 i).val)
  have hd (i) : d i ∈ K := by
    refine subset_convexHull ℝ _ ⟨_,hsub ⟨(Γ.stateH2 i).val,?_,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hM v hv Γ i
  have hw : ∑ i, Γ.weight i = 1 := by simpa only [tsum_fintype] using Γ.weight_tsum
  refine ⟨∑ i, Γ.weight i • d i,subset_closure ((convex_convexHull ℝ _).sum_mem
    (fun i _ => Γ.weight_nonneg i) hw (fun i _ => hd i)),?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => periodicDensity_ae_sliceH2 (Γ.stateH2 i))] with x hx
  rw [groundEnsembleDensity,tsum_fintype,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (Γ.weight i * ·) (hx i)

private theorem compact_L2_controls_uniform (K : Set C(Torus3,ℝ)) (hK : IsCompact K)
    (z : C(Torus3,ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ d ∈ K,
      ‖ContinuousMap.toLp 2 lebesgueTorus3 ℝ d - ContinuousMap.toLp 2 lebesgueTorus3 ℝ z‖ < η →
        ‖d-z‖ < δ := by
  let : lebesgueTorus3.IsOpenPosMeasure := by
    change lebesgueTorus3CZ.IsOpenPosMeasure
    rw [← volume_eq_lebesgueTorus3CZ]
    infer_instance
  let J := ContinuousMap.toLp (E:=ℝ) 2 lebesgueTorus3 ℝ
  let F := {d : C(Torus3,ℝ) | δ ≤ ‖d-z‖}
  have hc : IsCompact (J '' (K ∩ F)) :=
    (hK.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).image J.continuous
  have hnot : J z ∉ J '' (K ∩ F) := by
    rintro ⟨d,⟨_,hd⟩,h⟩
    have he : d = z := ContinuousMap.toLp_injective lebesgueTorus3 h
    change δ ≤ ‖d-z‖ at hd
    rw [he,sub_self,norm_zero] at hd
    exact hδ.not_ge hd
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨η,hη,fun d hd h => ?_⟩
  by_contra! hh
  exact hball (show J d ∈ Metric.ball (J z) η by rwa [Metric.mem_ball,dist_eq_norm])
    ⟨d,⟨hd,hh⟩,rfl⟩


theorem moreauYosida_uniform_density_of_rep {n q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 < p} {hp3 : p < 3} {w : AdmissiblePairInteraction}
    {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)}
    (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ), 0 < ε → ε < ε₀ → ∀ x : Lp ℝ 2 lebesgueTorus3,
      (∀ y, moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε x ≤
        moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε y) →
      ∃ d : C(Torus3,ℝ), ⇑d =ᵐ[lebesgueTorus3] x ∧ ‖d-ρ.contRep hp2‖ < δ := by
  let z := toL2Lp ρ.toLp hp2.le
  let R := ‖toL2Lp v.val hp2.le‖
  have hR : 0 ≤ R := norm_nonneg _
  have hz : ⇑z =ᵐ[lebesgueTorus3] ρ.toLp := ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp
  have hs := groundEnsemble_inLiebSubdiff Γ z (hρ.trans hz.symm)
  obtain ⟨K,hK,hD⟩ := groundEnsemble_density_compact n q (p:=2) le_rfl (by norm_num) w hlam R
  obtain ⟨η,hη,hu⟩ := compact_L2_controls_uniform K hK (ρ.contRep hp2) hδ
  refine ⟨η/(R+1),by positivity,fun ε hε hsmall x hx => ?_⟩
  obtain ⟨b,Δ,hb,hΔ,_⟩ := moreauYosida_groundEnsemble_L2 w hlam hε
    (lt_top_iff_ne_top.mpr hs.1) hx
  have hb' : ‖b‖ ≤ R := by
    change ‖b.val‖ ≤ _
    rw [hb]
    exact moreauYosida_L2_bound hlam hε hs hx
  obtain ⟨d,hd,he⟩ := hD b hb' Δ
  have hdx := he.symm.trans hΔ
  refine ⟨d,hdx,hu d hd ?_⟩
  have hx' : ContinuousMap.toLp 2 lebesgueTorus3 ℝ d = x :=
    Lp.ext ((ContinuousMap.coeFn_toLp _ _).trans hdx)
  have hz' : ContinuousMap.toLp 2 lebesgueTorus3 ℝ (ρ.contRep hp2) = z :=
    Lp.ext ((ContinuousMap.coeFn_toLp _ _).trans ((ρ.contRep_ae_eq hp2).trans hz.symm))
  rw [hx',hz',show x-z = ε • b.val by rw [hb,smul_inv_smul₀ hε.ne'],norm_smul,
    Real.norm_of_nonneg hε.le]
  exact (mul_lt_mul_of_pos_left (lt_add_of_le_of_pos hb' one_pos) hε).trans
    ((lt_div_iff₀ (by positivity : 0 < R+1)).mp hsmall)


theorem moreauYosida_density_lower_of_rep {n q : ℕ} {p : ℝ≥0∞}
    {hp2 : 2 < p} {hp3 : p < 3} {w : AdmissiblePairInteraction}
    {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)}
    (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 v w lam hlam)
    {ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    (hc : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (hρ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ), 0 < ε → ε < ε₀ → ∀ x : Lp ℝ 2 lebesgueTorus3,
      (∀ y, moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε x ≤
        moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε y) →
      ∃ d : C(Torus3,ℝ), ⇑d =ᵐ[lebesgueTorus3] x ∧
        ∀ t, sInf (Set.range (ρ.contRep hp2))/2 ≤ d t := by
  obtain ⟨ε₀,hε₀,h⟩ := moreauYosida_uniform_density_of_rep Γ ρ hρ (half_pos hc.2)
  refine ⟨ε₀,hε₀,fun ε hε hs x hx => ?_⟩
  obtain ⟨d,hd,hclose⟩ := h ε hε hs x hx
  refine ⟨d,hd,fun t => ?_⟩
  have h1 := ((d-ρ.contRep hp2).norm_coe_le_norm t).trans hclose.le
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at h1
  have h2 : sInf (Set.range (ρ.contRep hp2)) ≤ ρ.contRep hp2 t :=
    csInf_le (isCompact_range (ρ.contRep hp2).continuous).bddBelow ⟨t,rfl⟩
  linarith only [(abs_le.mp h1).1,h2]

theorem moreauYosida_groundEnsemble_Lp {n q : ℕ} {p : ℝ≥0∞}
    (hp2 : 2 < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε)
    (u : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    {ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {x : Lp ℝ 2 lebesgueTorus3}
    (hz : liebFunctional n q w.pot lam (toL2Lp ρ.toLp hp2.le) < ⊤)
    (hx : ∀ y, moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε x ≤
      moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε y)
    (hu : ⇑u.val =ᵐ[lebesgueTorus3] (fun t => (x t - ρ.toLp t) / ε)) :
    ∃ Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 u w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] x ∧
      ∃ U : PeriodicW2p0 p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3), U.val.toLp = u.val := by
  let z := toL2Lp ρ.toLp hp2.le
  have hz' : ⇑z =ᵐ[lebesgueTorus3] ρ.toLp := ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp
  have he : toL2Lp u.val hp2.le = ε⁻¹ • (x-z) := by
    apply Lp.ext
    refine (((Lp.memLp u.val).mono_exponent hp2.le).coeFn_toLp.trans hu).trans ?_
    filter_upwards [Lp.coeFn_smul ε⁻¹ (x-z),Lp.coeFn_sub x z,hz'] with t h1 h2 h3
    simp only [h1,Pi.smul_apply,smul_eq_mul,h2,Pi.sub_apply,h3,div_eq_inv_mul]
  obtain ⟨Γ,hΓ⟩ := groundEnsemble_of_inLiebSubdiff (n:=n) (q:=q) hp2.le hp3 u w hlam (ρ:=x)
    (by rw [he]; exact moreauYosida_fermat hlam hε hz hx)
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let D := groundEnsembleDensityW2p Γ
  let U := ε⁻¹ • (D-ρ)
  have hU : U.toLp = u.val := by
    change ε⁻¹ • (D.toLp-ρ.toLp) = _
    apply Lp.ext
    refine EventuallyEq.trans ?_ hu.symm
    filter_upwards [Lp.coeFn_smul ε⁻¹ (D.toLp-ρ.toLp),Lp.coeFn_sub D.toLp ρ.toLp,
      (groundEnsembleDensityW2p_ae_eq Γ).trans hΓ] with t h1 h2 h3
    change D.toLp t = x t at h3
    simp only [h1,Pi.smul_apply,smul_eq_mul,h2,Pi.sub_apply,h3,div_eq_inv_mul]
  refine ⟨Γ,hΓ,⟨U,?_⟩,hU⟩
  change integralTorus3CLM p ht U.toLp = 0
  rw [hU]
  exact u.property


section DensityEquation
variable {p : ℝ≥0∞} {hp : 1 < p} {ht : p ≠ ⊤}

def densityNegHalfLaplacian (hp : 1 < p) (ht : p ≠ ⊤) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    PeriodicW2p p hp ht →L[ℝ] Lp ℝ p lebesgueTorus3 := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact -(1/2:ℝ) • ∑ i : Fin 3, (W2pAmbient.secondL p i i).comp
    (PeriodicW2pSubmodule p hp ht).subtypeL

theorem densityNegHalfLaplacian_eq (u : PeriodicW2p p hp ht) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    densityNegHalfLaplacian hp ht u = -(1/2:ℝ) • ∑ i : Fin 3, u.d2 i i := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  simp only [densityNegHalfLaplacian,smul_apply,
    sum_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem densityNegHalfLaplacian_congr {u z : PeriodicW2p p hp ht}
    (h : u.toLp = z.toLp) :
    densityNegHalfLaplacian hp ht u = densityNegHalfLaplacian hp ht z := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_physicalFourierMoment hp ht
  intro k
  rw [densityNegHalfLaplacian_eq,densityNegHalfLaplacian_eq,map_sub,map_smul,map_smul,map_sum,map_sum]
  simp_rw [(u.hasDeriv2 _ _).fourierMoment,(z.hasDeriv2 _ _).fourierMoment,
    (u.hasDeriv1 _).fourierMoment,(z.hasDeriv1 _).fourierMoment,h,sub_self]

theorem densityNegHalfLaplacian_reconstruction (g : Lp0Torus3 p hp.le ht) (c : ℝ) :
    densityNegHalfLaplacian hp ht (((negHalfLaplacianCLE hp ht).symm g).val + constW2p c) =
      g.val := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have hc : densityNegHalfLaplacian hp ht (constW2p c) = 0 := by
    rw [densityNegHalfLaplacian_eq]
    have hz (i : Fin 3) : (constW2p (p:=p) (hp1:=hp) (hptop:=ht) c).d2 i i = 0 := rfl
    simp only [hz,Finset.sum_const_zero,smul_zero]
  rw [map_add,hc,add_zero,densityNegHalfLaplacian_eq,← negHalfLaplacianCLE_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem ensemble_density_source_ae {n q : ℕ} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam)
    {ρ : PeriodicW2p p (lt_of_lt_of_le (by norm_num) hp2) (ne_top_of_lt hp3)}
    (hρ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp) :
    let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
    ⇑(densityNegHalfLaplacian _ _ ρ) =ᵐ[lebesgueTorus3]
      (fun x => ∑' a, Γ.weight a * densityIdentityRHS n q hp2 hp3 v w lam hlam E (Γ.stateH2 a) x) := by
  intro E
  let hp := lt_of_lt_of_le (by norm_num : (1:ℝ≥0∞) < 2) hp2
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  let F (a : Γ.index) := eigenstateDensitySource (n:=n) (q:=q) hp2 hp3 v w lam hlam E
    (Γ.stateH2 a) (Γ.is_ground_eigen a)
  let g := ∑' a, Γ.weight a • F a
  have hd : densityNegHalfLaplacian hp ht (groundEnsembleDensityW2p Γ) = g.val :=
    densityNegHalfLaplacian_reconstruction (hp:=hp) g _
  have hr := Lp.ext ((groundEnsembleDensityW2p_ae_eq Γ).trans hρ)
  rw [← densityNegHalfLaplacian_congr hr,hd]
  have hF (a : Γ.index) : ⇑(F a).val =ᵐ[lebesgueTorus3]
      densityIdentityRHS n q hp2 hp3 v w lam hlam E (Γ.stateH2 a) :=
    (densityIdentityRHS_memLp n q hp2 hp3 v w lam hlam E (Γ.stateH2 a)).coeFn_toLp
  have hg : g.val = ∑ a, Γ.weight a • (F a).val := by
    unfold g
    rw [tsum_fintype,Submodule.coe_sum]
    rfl
  rw [hg]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun a => Γ.weight a • (F a).val),
    ae_all_iff.mpr (fun a => Lp.coeFn_smul (Γ.weight a) (F a).val),
    ae_all_iff.mpr hF] with x h1 h2 h3
  rw [h1,Finset.sum_apply,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by rw [h2 i,Pi.smul_apply,smul_eq_mul,h3 i]


end DensityEquation

section Accretivity
open scoped ContDiff

private theorem regularized_power {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ t, deriv F t = (δ+t^2)^a * t) ∧ ∀ t, 0 ≤ deriv (deriv F) t := by
  let b := fun t : ℝ => δ + t^2
  have hb (t : ℝ) : 0 < b t := by unfold b; positivity
  have hd (t : ℝ) : HasDerivAt b (2*t) t := by
    simpa [b] using ((hasDerivAt_id' t).pow 2).const_add δ
  let F := fun t : ℝ => (b t)^(a+1) / (2*(a+1))
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne
      (fun t => (hb t).ne')).div_const _
  have he : deriv F = fun t => (b t)^a * t := by
    funext t
    have h := ((hd t).rpow_const (p:=a+1) (Or.inl (hb t).ne')).div_const (2*(a+1))
    refine h.deriv.trans ?_
    rw [add_sub_cancel_right]
    field_simp
  refine ⟨F,hF,fun t => congrFun he t,fun t => ?_⟩
  rw [he]
  change 0 ≤ deriv ((fun t => b t ^ a) * (fun t : ℝ => t)) t
  rw [(((hd t).rpow_const (p:=a) (Or.inl (hb t).ne')).mul (hasDerivAt_id' t)).deriv]
  have h := hb t
  change 0 ≤ 2*t*a*(b t)^(a-1)*t + (b t)^a * 1
  rw [show 2*t*a*(b t)^(a-1)*t = 2*a*(b t)^(a-1)*t^2 by ring]
  positivity

private theorem smooth_power_test {p : ℝ≥0∞} {hp : 1 < p} {ht : p ≠ ⊤}
    (u : PeriodicW2p p hp ht) (hp2 : 2 < p) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (i : Fin 3) :
    (∫ x, ((δ + (u.contRep hp2 x)^2)^a * u.contRep hp2 x) * u.d2 i i x ∂lebesgueTorus3) ≤ 0 := by
  obtain ⟨F,hF,hF',hF''⟩ := regularized_power ha hδ
  have he := integral_second_chain_periodicW2p u hp2 1 (by exact contDiff_const) F hF i
  have hn : 0 ≤ ∫ x, ((1 : C(Torus3,ℝ)) x * deriv (deriv F) (u.contRep hp2 x)) *
      (u.d1 i x * u.d1 i x) ∂haarTorus3 :=
    integral_nonneg fun x => mul_nonneg (mul_nonneg one_pos.le (hF'' _)) (mul_self_nonneg _)
  have hzero : periodicPartialReal i (1 : C(Torus3,ℝ)) = 0 := by
    funext x
    simp [periodicPartialReal,Function.comp_def]
  rw [hzero] at he
  have hz : periodicPartialReal i 0 = 0 := by
    funext x
    simp [periodicPartialReal,Function.comp_def]
  rw [hz] at he
  simp only [Pi.zero_apply,zero_mul,integral_zero,ContinuousMap.one_apply,one_mul,hF'] at he hn
  rw [lebesgueTorus3,integral_smul_measure,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (by linarith only [he,hn])

private theorem power_test_coord {p : ℝ≥0∞} {hp : 1 < p} {ht : p ≠ ⊤}
    (u : PeriodicW2p p hp ht) (hp2 : 2 < p) {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) :
    (∫ x, (((u.contRep hp2 x)^2)^a * u.contRep hp2 x) * u.d2 i i x ∂lebesgueTorus3) ≤ 0 := by
  let r := u.contRep hp2
  let g := u.d2 i i
  let F := fun δ : ℝ => fun x => ((δ + (r x)^2)^a * r x) * g x
  let M := (1+‖r‖^2)^a * ‖r‖
  have hg := (Lp.memLp g).integrable hp.le
  have htend : Tendsto (fun δ => ∫ x, F δ x ∂lebesgueTorus3) (𝓝[>] 0)
      (𝓝 (∫ x, (((r x)^2)^a * r x) * g x ∂lebesgueTorus3)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖g x‖)
    · exact Eventually.of_forall fun δ =>
        ((((continuous_const.add (r.continuous.pow 2)).rpow_const (fun _ => Or.inr ha)).mul
          r.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
      refine Eventually.of_forall fun x => ?_
      have hδ0 : 0 < δ := hδ.1
      have hδ1 : δ ≤ 1 := hδ.2
      have hx := r.norm_coe_le_norm x
      have hsq : (r x)^2 ≤ ‖r‖^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      unfold F M
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) a)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (Real.rpow_le_rpow (by positivity) (add_le_add hδ1 hsq) ha) hx (norm_nonneg _)
          (by positivity)) (norm_nonneg _)
    · exact hg.norm.const_mul M
    · refine Eventually.of_forall fun x => ?_
      have h : Tendsto (fun δ : ℝ => δ + (r x)^2) (𝓝[>] 0) (𝓝 ((r x)^2)) := by
        simpa using (show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).add_const ((r x)^2)
      exact ((((Real.continuous_rpow_const ha).tendsto _).comp h).mul_const _).mul_const _
  apply le_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with δ hδ using smooth_power_test u hp2 ha hδ i


private theorem power_support {r : ℝ} (hr : 2 < r) (x y : ℝ) :
    ‖x‖^r + r * ((x^2)^((r-2)/2)*x) * (y-x) ≤ ‖y‖^r := by
  have hp : 1 < r := by linarith
  have hc := Real.HolderConjugate.conjExponent hp
  have he : (x^2)^((r-2)/2) = ‖x‖^(r-2) := by
    rw [Real.norm_eq_abs,← sq_abs,← Real.rpow_two,← Real.rpow_mul (abs_nonneg x)]
    ring_nf
  have ht : ‖x‖^(r-2)*x*x = ‖x‖^r := by
    rw [mul_assoc,← sq,← sq_abs,← Real.norm_eq_abs,← Real.rpow_two,
      ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num),sub_add_cancel]
  have hxy : ‖x‖^(r-2)*x*y ≤ ‖y‖ * ‖x‖^(r-1) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),← Real.norm_eq_abs,
      ← Real.norm_eq_abs,mul_comm _ ‖y‖,← Real.rpow_add_one' (norm_nonneg x) (by linarith)]
    exact le_of_eq (by ring_nf)
  have h := Real.young_inequality_of_nonneg (norm_nonneg y)
    (Real.rpow_nonneg (norm_nonneg x) (r-1)) hc
  rw [← Real.rpow_mul (norm_nonneg x),hc.sub_one_mul_conj,div_eq_mul_inv,div_eq_mul_inv,
    show r.conjExponent⁻¹ = 1-r⁻¹ by linarith only [hc.inv_add_inv_eq_one]] at h
  have h' := mul_le_mul_of_nonneg_left (hxy.trans h) (by linarith : 0 ≤ r)
  rw [he]
  have h0 : r ≠ 0 := by linarith
  field_simp at h'
  linarith only [h',congrArg (r * ·) ht]

theorem densityNegHalfLaplacian_accretive {p : ℝ≥0∞} {hp : 1 < p} {ht : p ≠ ⊤}
    (u : PeriodicW2p p hp ht) (hp2 : 2 < p) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ ∫ x, (((u.contRep hp2 x)^2)^a * u.contRep hp2 x) *
      densityNegHalfLaplacian hp ht u x ∂lebesgueTorus3 := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let r := u.contRep hp2
  let f : C(Torus3,ℝ) :=
    ⟨fun x => ((r x)^2)^a * r x,
      ((r.continuous.pow 2).rpow_const (fun _ => Or.inr ha)).mul r.continuous⟩
  have hi (i : Fin 3) : Integrable (fun x => f x * u.d2 i i x) lebesgueTorus3 :=
    ((Lp.memLp (u.d2 i i)).integrable hp.le).bdd_mul f.continuous.aestronglyMeasurable
      (Eventually.of_forall f.norm_coe_le_norm)
  let D := ∑ i : Fin 3, u.d2 i i
  have he : (fun x => f x * densityNegHalfLaplacian hp ht u x) =ᵐ[lebesgueTorus3]
      (fun x => -(1/2:ℝ) * ∑ i : Fin 3, f x * u.d2 i i x) := by
    rw [densityNegHalfLaplacian_eq]
    filter_upwards [Lp.coeFn_smul (-(1/2:ℝ)) D,
      Lp.coeFn_finsetSum Finset.univ (fun i => u.d2 i i)] with x h1 h2
    unfold D at h1
    rw [h1,Pi.smul_apply,smul_eq_mul,h2,Finset.sum_apply,← Finset.mul_sum,mul_left_comm]
  change 0 ≤ ∫ x, f x * densityNegHalfLaplacian hp ht u x ∂lebesgueTorus3
  rw [integral_congr_ae he,integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Finset.sum_nonpos fun i _ => power_test_coord u hp2 ha i)


/-- Coercivity estimate for the regularized equation, with no derivative
    of the coefficient required. -/
theorem elliptic_absorption_Lp {p : ℝ≥0∞} {hp : 1 < p} {ht : p ≠ ⊤}
    (hp2 : 2 < p) (u : PeriodicW2p p hp ht) (F : Lp ℝ p lebesgueTorus3)
    (d : Torus3 → ℝ) {c t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t)
    (hd : ∀ᵐ x ∂lebesgueTorus3, c ≤ d x)
    (he : ∀ᵐ x ∂lebesgueTorus3, t * densityNegHalfLaplacian hp ht u x + d x * u.toLp x = F x) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖u.toLp‖ ≤ c⁻¹ * ‖F‖ := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let r := p.toReal
  have hr : 2 < r := by simpa [r] using ENNReal.toReal_strict_mono ht hp2
  have hr0 : 0 < r := by linarith
  let a := (r-2)/2
  have ha : 0 ≤ a := by unfold a; linarith
  let U := u.contRep hp2
  let Y := c⁻¹ • F
  let A := densityNegHalfLaplacian hp ht u
  let g : C(Torus3,ℝ) := ⟨fun x => ((U x)^2)^a * U x,
    ((U.continuous.pow 2).rpow_const (fun _ => Or.inr ha)).mul U.continuous⟩
  have hi : Integrable (fun x => g x * A x) lebesgueTorus3 :=
    ((Lp.memLp A).integrable hp.le).bdd_mul g.continuous.aestronglyMeasurable
      (Eventually.of_forall g.norm_coe_le_norm)
  have hpoint : ∀ᵐ x ∂lebesgueTorus3, ‖u.toLp x‖^r + (r * (t/c)) * (g x * A x) ≤ ‖Y x‖^r := by
    filter_upwards [hd,he,u.contRep_ae_eq hp2,Lp.coeFn_smul c⁻¹ F] with x h1 h2 h3 h4
    change U x = u.toLp x at h3
    change t*A x + d x*u.toLp x = F x at h2
    have hy : Y x = c⁻¹ * F x := h4
    rw [← h3]
    apply le_trans _ (power_support hr (U x) (Y x))
    change _ ≤ ‖U x‖^r + r*g x*(Y x-U x)
    rw [hy,← h2,← h3]
    have hx : 0 ≤ g x * U x := by
      change 0 ≤ ((U x)^2)^a * U x * U x
      rw [mul_assoc]
      exact mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (mul_self_nonneg _)
    have hpos := mul_nonneg (mul_nonneg hr0.le (sub_nonneg.mpr h1)) hx
    field_simp
    linarith only [hpos]
  have hcmp := integral_mono_ae
    ((Lp.memLp u.toLp).integrable_norm_rpow'.add (hi.const_mul (r*(t/c))))
    (Lp.memLp Y).integrable_norm_rpow' hpoint
  have hp0 := (zero_lt_one.trans hp).ne'
  simp only [Pi.add_apply] at hcmp
  rw [integral_add (Lp.memLp u.toLp).integrable_norm_rpow' (hi.const_mul _),
    integral_const_mul,Lp.integral_norm_rpow_eq_norm_rpow hp0 ht,
    Lp.integral_norm_rpow_eq_norm_rpow hp0 ht] at hcmp
  have hnn : 0 ≤ (r * (t/c)) * ∫ x, g x * A x ∂lebesgueTorus3 :=
    mul_nonneg (by positivity) (densityNegHalfLaplacian_accretive u hp2 ha)
  have hle : ‖u.toLp‖ ≤ ‖Y‖ := (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr0).mp
    ((le_add_of_nonneg_right hnn).trans hcmp)
  unfold Y at hle
  rwa [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hle

end Accretivity


section Residual
local instance : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
variable {p : ℝ≥0∞} {n q : ℕ}

def orbitalResidual (v : Lp ℝ p lebesgueTorus3) (w : AdmissiblePairInteraction)
    (lam E : ℝ) (ψ : H2AsTorus (n+1) q) (x : Torus3) : ℝ :=
  let u := H2AsTorus.toL2As (N:=n+1) (q:=q) ψ
  let P := periodicPairDensity (N:=n+1) (q:=q) u
  2*E*periodicDensity (n:=n) (q:=q) u x - densityKineticTerm ψ x
    - 2 * (∫ y, v y * P (x,y) ∂lebesgueTorus3)
    - 2 * lam * (∫ y, w.pot (x-y) * P (x,y) ∂lebesgueTorus3)
    - 2 * lam * densitySpectatorTerm w ψ x

private theorem orbitalResidual_bound (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (w : AdmissiblePairInteraction) (lam R B K : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (v : Lp ℝ p lebesgueTorus3) (E : ℝ) (ψ : H2AsTorus (n+1) q),
      ‖toL2Lp v hp2‖ ≤ R → |E| ≤ B → ‖ψ‖ ≤ K →
      eLpNorm (orbitalResidual v w lam E ψ) 3 lebesgueTorus3 ≤ M := by
  let V := lebesgueTorus3 Set.univ
  let L := ENNReal.ofReal K
  let N := ((n+1:ℕ):ℝ)
  let W := eLpNorm w.pot (3/2) lebesgueTorus3
  let A := ENNReal.ofReal R * V^(1/(3/2:ℝ)-1/2)
  let P := periodicPairDensityBound (n+1)
  let D := N * sliceEmbeddingConstant^2 * K^2
  let M₁ := V ^ ((3:ℝ)⁻¹) * ENNReal.ofReal (2 * B * D)
  let M₂ := ‖N‖ₑ * ((n+1:ℕ) * (3 * ((4*periodicSobolevL6Constant) * L)^2))
  let M := M₁ + M₂ + ‖(2:ℝ)‖ₑ * (A * (P * L^2)) + ‖2*lam‖ₑ * (W * (P * L^2)) +
    ‖2*lam‖ₑ * (densitySpectatorBound n w * L^2)
  have hV : V ≠ ⊤ := measure_ne_top _ _
  have hW : W ≠ ⊤ := (w.pot_memLp (r:=3/2)
    (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num)
    (by apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp; norm_num)).eLpNorm_lt_top.ne
  have hS : densitySpectatorBound n w ≠ ⊤ := by
    unfold densitySpectatorBound physicalPairMarginalBound pairHaarBound
    change _ * W * _ * _ ≠ ⊤
    finiteness
  refine ⟨M,?_,fun v E ψ hv hE hψ => ?_⟩
  · have hP : P ≠ ⊤ := (periodicPairDensityBound_lt_top _).ne
    have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV)
    unfold M M₁ M₂ L
    finiteness [periodicSobolevL6Constant_lt_top]
  let u := H2AsTorus.toL2As (N:=n+1) (q:=q) ψ
  let ρ := periodicDensity (n:=n) (q:=q) u
  let T := periodicPairDensity (N:=n+1) (q:=q) u
  have hL : ‖ψ‖ₑ ≤ L := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hψ
  have hA : eLpNorm v (3/2) lebesgueTorus3 ≤ A := by
    have h₃₂ : (3/2:ℝ≥0∞) ≤ 2 := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num
    have he : ⇑(toL2Lp v hp2) =ᵐ[lebesgueTorus3] v := ((Lp.memLp v).mono_exponent hp2).coeFn_toLp
    rw [← eLpNorm_congr_ae he]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h₃₂ (Lp.aestronglyMeasurable (toL2Lp v hp2))
    rw [← Lp.eNorm_def,← ofReal_norm,ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_ofNat] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hv) _)
  have hd : eLpNorm (fun x => 2*E*ρ x) 3 lebesgueTorus3 ≤ M₁ := by
    have hρ : MemLp ρ ⊤ lebesgueTorus3 :=
      (periodicDensity_Linfty_bound ψ).trans_lt ENNReal.ofReal_lt_top
    have h := eLpNorm_le_of_ae_bound (p:=3) (hρ.const_mul (2*E)).aestronglyMeasurable
      (C:=2*B*D) (by
        filter_upwards [periodicDensity_ae_bound ψ] with x hx
        have hz : 0 ≤ ρ x := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
        have hl : ρ x ≤ D := by
          apply hx.trans
          unfold D
          rw [mul_pow,← mul_assoc]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hψ 2)
            (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        rw [norm_mul,norm_mul,Real.norm_of_nonneg hz,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
          Real.norm_eq_abs]
        exact mul_le_mul (by gcongr) hl hz (mul_nonneg (by norm_num) ((abs_nonneg _).trans hE)))
    simpa only [M₁,V,ENNReal.toReal_ofNat,one_div] using h
  apply (five_eLpNorm (by norm_num : (1:ℝ≥0∞) ≤ 3) (fun x => 2*E*ρ x) (densityKineticTerm ψ)
    (fun x => ∫ y, v y * T (x,y) ∂lebesgueTorus3)
    (fun x => ∫ y, w.pot (x-y) * T (x,y) ∂lebesgueTorus3) (densitySpectatorTerm w ψ) lam).trans
  refine add_le_add (add_le_add (add_le_add (add_le_add hd ((densityKineticTerm_bound ψ).trans ?_))
    (mul_le_mul_right ((densityExternalPairTerm_bound v ψ).trans ?_) _))
    (mul_le_mul_right ((densityInteractionPairTerm_bound w ψ).trans ?_) _))
    (mul_le_mul_right ((densitySpectatorTerm_bound w ψ).trans ?_) _)
  · unfold M₂ N
    gcongr
  · unfold P
    gcongr
  · unfold P W
    gcongr
  · gcongr


variable {hp2 : 2 ≤ p} {hp3 : p < 3}
    {v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}

theorem orbitalResidual_mem (hp2 : 2 ≤ p) (v : Lp ℝ p lebesgueTorus3)
    (w : AdmissiblePairInteraction) (lam E : ℝ) (ψ : H2AsTorus (n+1) q) :
    MemLp (orbitalResidual v w lam E ψ) 3 lebesgueTorus3 := by
  obtain ⟨M,hM,h⟩ := orbitalResidual_bound n q hp2 w lam ‖toL2Lp v hp2‖ |E| ‖ψ‖
  exact (h v E ψ le_rfl le_rfl le_rfl).trans_lt (lt_top_iff_ne_top.mpr hM)

def groundResidual (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    Lp ℝ 3 lebesgueTorus3 :=
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  ∑' i, Γ.weight i • (orbitalResidual_mem hp2 v.val w lam E (Γ.stateH2 i)).toLp _

private theorem residual_term_algebra (t E v ρ k b w s : ℝ) :
    t*(2*E*ρ-k-b-w-s) = t*(2*(E-v)*ρ-k-b-w-s) + 2*v*(t*ρ) := by ring

theorem groundResidual_ae (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) :
    let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
    ∀ᵐ x ∂lebesgueTorus3, groundResidual Γ x =
      ∑' i, Γ.weight i * orbitalResidual v.val w lam E (Γ.stateH2 i) x := by
  intro E
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  let f (i : Γ.index) := (orbitalResidual_mem hp2 v.val w lam E (Γ.stateH2 i)).toLp _
  have hf (i : Γ.index) : ⇑(f i) =ᵐ[lebesgueTorus3] orbitalResidual v.val w lam E (Γ.stateH2 i) :=
    (orbitalResidual_mem hp2 v.val w lam E (Γ.stateH2 i)).coeFn_toLp
  change ∀ᵐ x ∂lebesgueTorus3, (∑' i, Γ.weight i • f i) x = _
  rw [tsum_fintype]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => Γ.weight i • f i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (Γ.weight i) (f i)),ae_all_iff.mpr hf] with x h3 h4 h5
  rw [h3,Finset.sum_apply,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by rw [h4 i,Pi.smul_apply,smul_eq_mul,h5 i]

private theorem residual_sum {I : Type*} [Fintype I] {a b d : I → ℝ} (v : ℝ)
    (h : ∀ i, a i = b i + 2*v*d i) :
    ∑' i, a i = ∑' i, b i + 2*v*∑' i, d i := by
  rw [tsum_fintype,tsum_fintype,tsum_fintype,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

theorem groundResidual_identity (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam)
    {ρ : PeriodicW2p p (lt_of_lt_of_le (by norm_num) hp2) (ne_top_of_lt hp3)}
    (hρ : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp) :
    ∀ᵐ x ∂lebesgueTorus3, groundResidual Γ x =
      densityNegHalfLaplacian _ _ ρ x + 2*v.val x*ρ.toLp x := by
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  filter_upwards [ensemble_density_source_ae Γ hρ,hρ,groundResidual_ae Γ] with x h1 h2 h3
  refine h3.trans (Eq.trans ?_ (congrArg₂ (· + ·) h1.symm (congrArg (2*v.val x * ·) h2)))
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  exact residual_sum (I:=Γ.index)
    (a:=fun i => Γ.weight i * orbitalResidual v.val w lam E (Γ.stateH2 i) x)
    (b:=fun i => Γ.weight i * densityIdentityRHS n q hp2 hp3 v w lam hlam E (Γ.stateH2 i) x)
    (d:=fun i => Γ.weight i * periodicDensity (n:=n) (q:=q)
      (H2AsTorus.toL2As (N:=n+1) (q:=q) (Γ.stateH2 i)) x)
    (v.val x) (fun i => by
      dsimp only [orbitalResidual,densityIdentityRHS]
      apply residual_term_algebra)

private theorem hamiltonianWithPair_congr_ae (m q : ℕ) {v b : Torus3 → ℝ}
    (h : v =ᵐ[lebesgueTorus3] b) (w : Torus3 → ℝ) (lam : ℝ) :
    periodicHamiltonianWithPair m q v w lam = periodicHamiltonianWithPair m q b w lam := by
  have hc : ∀ᵐ X ∂lebesgueTorus3N m, configurationPotential v w lam X = configurationPotential b w lam X := by
    have ha (j : Fin m) : ∀ᵐ X ∂lebesgueTorus3N m, v (X j) = b (X j) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => lebesgueTorus3) j).ae h
    filter_upwards [ae_all_iff.mpr ha] with X hX
    simp only [configurationPotential,hX]
  have hm : multiplicationGraph (E:=SpinSpace m q) (lebesgueTorus3N m)
        (fun X => (configurationPotential v w lam X : ℂ)) =
      multiplicationGraph (lebesgueTorus3N m) (fun X => (configurationPotential b w lam X : ℂ)) := by
    apply Submodule.ext
    rintro ⟨x,y⟩
    change (∀ᵐ X ∂lebesgueTorus3N m, y X = (configurationPotential v w lam X : ℂ) • x X) ↔
      (∀ᵐ X ∂lebesgueTorus3N m, y X = (configurationPotential b w lam X : ℂ) • x X)
    exact eventually_congr (hc.mono fun X hX => by rw [hX])
  unfold periodicHamiltonianWithPair potentialMultiplication
  rw [hm]

private theorem eigen_transport {X : Type*} [AddCommGroup X] [Module ℂ X]
    {A B : X →ₗ.[ℂ] X} {x : X} {a b : ℝ} (h : B = A) (he : b = a)
    (hx : ∃ h : x ∈ A.domain, A ⟨x,h⟩ = (a:ℂ) • x) :
    ∃ h : x ∈ B.domain, B ⟨x,h⟩ = (b:ℂ) • x := by
  subst B b
  exact hx

private theorem uniform_H2_of_L2_bound (n q : ℕ) (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    ∃ B K : ℝ, ∀ v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      ‖toL2Lp v.val hp2‖ ≤ R →
      |periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam| ≤ B ∧
      ∀ (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam) (i : Γ.index),
        ‖Γ.stateH2 i‖ ≤ K := by
  obtain ⟨B,hB⟩ := groundEnergy_bounded_on_ball n q (p:=2) le_rfl (by norm_num) w hlam R
  obtain ⟨K,_,hK⟩ := groundEnsemble_uniform_H2 n q (p:=2) le_rfl (by norm_num) w hlam R
  refine ⟨B,K,fun v hv => ?_⟩
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let V := toL2Lp v.val hp2
  have hV : integralTorus3CLM 2 (by norm_num) V = 0 := by
    have he : ⇑V =ᵐ[lebesgueTorus3] v.val := ((Lp.memLp v.val).mono_exponent hp2).coeFn_toLp
    rw [integralTorus3CLM_apply,integral_congr_ae he,← integralTorus3CLM_apply p (ne_top_of_lt hp3)]
    exact v.property
  let b : Lp0Torus3 2 (by norm_num) (by norm_num) := ⟨V,hV⟩
  have hb : toL2Lp b.val le_rfl = V := Lp.ext ((Lp.memLp V).mono_exponent le_rfl).coeFn_toLp
  have hE := hB b hv
  rw [hb] at hE
  refine ⟨hE,fun Γ i => ?_⟩
  have he : ⇑v.val =ᵐ[lebesgueTorus3] b.val := ((Lp.memLp v.val).mono_exponent hp2).coeFn_toLp.symm
  have hH : periodicHamiltonian (n+1) q (p:=2) le_rfl (by norm_num) b w lam hlam =
      periodicHamiltonian (n+1) q hp2 hp3 v w lam hlam :=
    hamiltonianWithPair_congr_ae (n+1) q he.symm w.pot lam
  let Δ : PeriodicGroundStateEnsemble n q (p:=2) le_rfl (by norm_num) b w lam hlam :=
    { index := Γ.index
      countable := Γ.countable
      weight := Γ.weight
      weight_nonneg := Γ.weight_nonneg
      weight_tsum := Γ.weight_tsum
      stateH2 := Γ.stateH2
      orthonormal := Γ.orthonormal
      is_ground_eigen := fun j => eigen_transport hH
        (congrArg (fun t => periodicGroundEnergy (n+1) q t w.pot lam) hb) (Γ.is_ground_eigen j) }
  exact hK b hv Δ i

theorem groundResidual_uniform_bound (n q : ℕ) (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      ‖toL2Lp v.val hp2‖ ≤ R →
      ∀ Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam, ‖groundResidual Γ‖ ≤ M := by
  obtain ⟨B,K,h⟩ := uniform_H2_of_L2_bound n q hp2 hp3 w hlam R
  obtain ⟨M,hM,hb⟩ := orbitalResidual_bound n q hp2 w lam R B K
  refine ⟨M.toReal,ENNReal.toReal_nonneg,fun v hv Γ => ?_⟩
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  let F (i : Γ.index) := (orbitalResidual_mem hp2 v.val w lam E (Γ.stateH2 i)).toLp _
  have hF (i) : ‖F i‖ ≤ M.toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae (orbitalResidual_mem hp2 v.val w lam E (Γ.stateH2 i)).coeFn_toLp]
    exact ENNReal.toReal_mono hM (hb _ _ _ hv (h v hv).1 ((h v hv).2 Γ i))
  have hw : ∑ i, Γ.weight i = 1 := by simpa only [tsum_fintype] using Γ.weight_tsum
  change ‖∑' i, Γ.weight i • F i‖ ≤ _
  rw [tsum_fintype]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, Γ.weight i * M.toReal := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_of_nonneg (Γ.weight_nonneg i)]
      exact mul_le_mul_of_nonneg_left (hF i) (Γ.weight_nonneg i)
    _ = _ := by rw [← Finset.sum_mul,hw,one_mul]

end Residual


section PrimalEquation
local instance : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
variable {n q : ℕ} {p : ℝ≥0∞}

theorem moreauYosida_equation (hp2 : 2 < p) (hp3 : p < 3) (w : AdmissiblePairInteraction)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε)
    (u : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    {ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3)}
    {x : Lp ℝ 2 lebesgueTorus3}
    (hz : liebFunctional n q w.pot lam (toL2Lp ρ.toLp hp2.le) < ⊤)
    (hx : ∀ y, moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε x ≤
      moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) ε y)
    (hu : ⇑u.val =ᵐ[lebesgueTorus3] (fun t => (x t - ρ.toLp t) / ε)) :
    let hp := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
    let ht := ne_top_of_lt hp3
    ∃ (Γ : PeriodicGroundStateEnsemble n q hp2.le hp3 u w lam hlam)
      (U : PeriodicW2p0 p hp ht), U.val.toLp = u.val ∧ groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] x ∧
      ∀ᵐ t ∂lebesgueTorus3, ε/2 * densityNegHalfLaplacian hp ht U.val t + x t * u.val t =
        (groundResidual Γ t - densityNegHalfLaplacian hp ht ρ t)/2 := by
  intro hp ht
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨Γ,hΓ,U,hU⟩ := moreauYosida_groundEnsemble_Lp hp2 hp3 w hlam hε u hz hx hu
  let D := ρ + ε • U.val
  have hD : ⇑D.toLp =ᵐ[lebesgueTorus3] x := by
    change ⇑(ρ.toLp + ε • U.val.toLp) =ᵐ[lebesgueTorus3] x
    rw [hU]
    filter_upwards [Lp.coeFn_add ρ.toLp (ε • u.val),Lp.coeFn_smul ε u.val,hu] with t h1 h2 h3
    rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,h3,mul_div_cancel₀ _ hε.ne',add_sub_cancel]
  have hA : densityNegHalfLaplacian hp ht D =
      densityNegHalfLaplacian hp ht ρ + ε • densityNegHalfLaplacian hp ht U.val := by
    unfold D
    rw [map_add,map_smul]
  refine ⟨Γ,U,hU,hΓ,?_⟩
  have hr := groundResidual_identity (ρ:=D) Γ (hΓ.trans hD.symm)
  let A := densityNegHalfLaplacian hp ht
  filter_upwards [hr,hD,Lp.coeFn_add (A ρ) (ε • A U.val),Lp.coeFn_smul ε (A U.val)]
    with t h1 h2 h3 h4
  change groundResidual Γ t = A D t + 2*u.val t*D.toLp t at h1
  change A D = A ρ + ε • A U.val at hA
  rw [h1,h2,hA,h3,Pi.add_apply,h4,Pi.smul_apply,smul_eq_mul]
  unfold A
  ring

private theorem potential_realization_L2 {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (u : Lp0Torus3 p (le_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (z : Lp ℝ p lebesgueTorus3) (x : Lp ℝ 2 lebesgueTorus3) {ε : ℝ}
    (hu : ⇑u.val =ᵐ[lebesgueTorus3] (fun t => (x t - z t) / ε)) :
    toL2Lp u.val hp2 = ε⁻¹ • (x-toL2Lp z hp2) := by
  let y := toL2Lp z hp2
  have hz : ⇑y =ᵐ[lebesgueTorus3] z := ((Lp.memLp z).mono_exponent hp2).coeFn_toLp
  apply Lp.ext
  refine (((Lp.memLp u.val).mono_exponent hp2).coeFn_toLp.trans hu).trans ?_
  filter_upwards [Lp.coeFn_smul ε⁻¹ (x-y),Lp.coeFn_sub x y,hz] with t h1 h2 h3
  change _ = (ε⁻¹ • (x-y)) t
  simp only [h1,Pi.smul_apply,smul_eq_mul,h2,Pi.sub_apply,h3,div_eq_inv_mul]


theorem theorem_8B4_moreau_yosida_bound_of_rep
    (n q : ℕ) (_hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (v_star : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (Γ_star : PeriodicGroundStateEnsemble n q hp2.le hp3 v_star w lam hlam)
    (hrep : groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] ρ_star.toLp) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (_hε : 0 < ε) (ρ_ε : Lp ℝ 2 lebesgueTorus3),
        (∀ σ : Lp ℝ 2 lebesgueTorus3,
          moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
            moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ) →
        ∃ v_ε : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3),
          (v_ε.val : Torus3 → ℝ) =ᵐ[lebesgueTorus3]
            (fun x => ((ρ_ε : Torus3 → ℝ) x - (ρ_star.toLp : Torus3 → ℝ) x) / ε) ∧
          ‖v_ε‖ ≤ C := by
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let J : Lp ℝ 3 lebesgueTorus3 →L[ℝ] Lp ℝ p lebesgueTorus3 := Lp.ofExponentLEL ℝ ℝ hp3.le
  let A := densityNegHalfLaplacian hp ht
  let z := toL2Lp ρ_star.toLp hp2.le
  let R := ‖toL2Lp v_star.val hp2.le‖
  let c := sInf (Set.range (ρ_star.contRep hp2))/2
  have hc : 0 < c := half_pos hρ.2
  have hz : ⇑z =ᵐ[lebesgueTorus3] ρ_star.toLp :=
    ((Lp.memLp ρ_star.toLp).mono_exponent hp2.le).coeFn_toLp
  have hs := groundEnsemble_inLiebSubdiff Γ_star z (hrep.trans hz.symm)
  obtain ⟨C,hC,hScaled⟩ := moreauYosida_Lp_scaled_bound_of_rep (hp2:=hp2) Γ_star ρ_star hrep
  obtain ⟨ε₀,hε₀,hpos⟩ := moreauYosida_density_lower_of_rep Γ_star hρ hrep
  obtain ⟨M,hM,hbound⟩ := groundResidual_uniform_bound n q hp2.le hp3 w hlam R
  refine ⟨max (C/ε₀) (c⁻¹ * (1/2 * (‖J‖*M + ‖A ρ_star‖))),
    le_max_of_le_left (by positivity),fun ε hε x hx => ?_⟩
  obtain ⟨u,hu,hsu⟩ := hScaled ε hε x hx
  refine ⟨u,hu,?_⟩
  rcases le_or_gt ε₀ ε with h|h
  · exact le_max_of_le_left (hsu.trans (div_le_div_of_nonneg_left hC hε₀ h))
  refine le_max_of_le_right ?_
  obtain ⟨d,hd,hdc⟩ := hpos ε hε h x hx
  have hlower : ∀ᵐ t ∂lebesgueTorus3, c ≤ x t := hd.mono fun t ht' => (hdc t).trans_eq ht'
  obtain ⟨Γ,U,hU,_,he⟩ := moreauYosida_equation hp2 hp3 w hlam hε u
    (lt_top_iff_ne_top.mpr hs.1) hx hu
  have hv : ‖toL2Lp u.val hp2.le‖ ≤ R := by
    rw [potential_realization_L2 hp2.le hp3 u ρ_star.toLp x hu]
    exact moreauYosida_L2_bound hlam hε hs hx
  let F := (1/2:ℝ) • (J (groundResidual Γ) - A ρ_star)
  have hF : ‖F‖ ≤ 1/2 * (‖J‖*M + ‖A ρ_star‖) := by
    unfold F
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left
      ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbound u hv Γ) J.opNorm_nonneg)) _))
      (by norm_num)
  change ‖(u.val : Lp ℝ p lebesgueTorus3)‖ ≤ c⁻¹ * (1/2 * (‖J‖*M + ‖A ρ_star‖))
  rw [← hU]
  refine (elliptic_absorption_Lp hp2 U.val F x hc (show 0 ≤ ε/2 by positivity) hlower ?_).trans
    (mul_le_mul_of_nonneg_left hF (by positivity))
  have hJ : ⇑(J (groundResidual Γ)) = ⇑(groundResidual Γ) := Lp.coeFn_ofExponentLEL hp3.le _
  filter_upwards [he,Lp.coeFn_smul (1/2:ℝ) (J (groundResidual Γ)-A ρ_star),
    Lp.coeFn_sub (J (groundResidual Γ)) (A ρ_star)] with t h1 h2 h3
  rw [hU,h1]
  unfold F
  rw [h2,Pi.smul_apply,smul_eq_mul,h3,Pi.sub_apply,hJ]
  unfold A
  ring

end PrimalEquation


section CompactResidual
local instance (priority := 4000) compactResidualSemi (m q : ℕ) :
    SeminormedAddCommGroup (H2AsTorus m q) :=
  (instNormedAddCommGroupH2AsTorus m q).toSeminormedAddCommGroup

local instance (priority := 4000) compactResidualUniform (m q : ℕ) :
    UniformSpace (H2AsTorus m q) :=
  (instNormedAddCommGroupH2AsTorus m q).toUniformSpace

local instance (priority := 4000) compactResidualTopology (m q : ℕ) :
    TopologicalSpace (H2AsTorus m q) :=
  (instNormedAddCommGroupH2AsTorus m q).toUniformSpace.toTopologicalSpace

local instance (priority := 4000) compactResidualAdd (m q : ℕ) :
    AddCommMonoid (H2AsTorus m q) :=
  (instNormedAddCommGroupH2AsTorus m q).toAddCommMonoid

local instance (priority := 4000) compactResidualComplete (m q : ℕ) :
    CompleteSpace (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).isClosed'.completeSpace_coe

local instance (priority := 4000) compactResidualInner (m q : ℕ) : InnerProductSpace ℂ (H2AsTorus m q) :=
  instInnerProductSpaceComplexH2AsTorus m q

local instance (priority := 4000) compactResidualNormedH (m q : ℕ) : NormedSpace ℂ (H2AsTorus m q) :=
  (compactResidualInner m q).toNormedSpace

local instance (priority := 4000) compactResidualModH (m q : ℕ) : Module ℂ (H2AsTorus m q) :=
  (compactResidualNormedH m q).toModule

local instance (priority := 4000) compactResidualCompleteH (m q : ℕ) : CompleteSpace (H2AsTorus m q) :=
  instCompleteSpaceH2AsTorus m q


local instance : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

private theorem lower_exponent_vitali {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp3 : p < 3)
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ k, MemLp (f k) 3 μ)
    (hg : MemLp g 3 μ) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hb : ∀ k, eLpNorm (f k) 3 μ ≤ M)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k => eLpNorm (f k - g) p μ) atTop (𝓝 0) := by
  apply tendsto_Lp_finite_of_tendsto_ae hp (ne_top_of_lt hp3)
    (fun k => (hf k).aestronglyMeasurable) (hg.mono_exponent hp3.le) _ ht
  let r := 1 / p.toReal - 1 / (3:ℝ)
  have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' (ne_top_of_lt hp3)
  have hr : 0 < r := sub_pos.mpr (one_div_lt_one_div_of_lt hp'
    (by simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono (by norm_num) hp3))
  have hlim : Tendsto (fun δ : ℝ≥0∞ => M * δ^r) (𝓝 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.mul (tendsto_const_nhds (x:=M))
      (Or.inr (by rw [ENNReal.zero_rpow_of_pos hr]; exact ENNReal.zero_ne_top))
      ((ENNReal.continuous_rpow_const (y:=r)).tendsto (0:ℝ≥0∞)) (Or.inr hM)
    simpa only [ENNReal.zero_rpow_of_pos hr,mul_zero] using h
  rw [unifIntegrable_iff]
  intro ε hε
  obtain ⟨δ,hδ,hle⟩ := ((ENNReal.tendsto_nhds_zero.mp hlim ε hε).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ≥0∞)))).and
      (show ∀ᶠ δ : ℝ≥0∞ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin) |>.exists
  refine ⟨δ,hle,fun k s hs => ?_⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp3.le ((hf k).aestronglyMeasurable.restrict (s:=s))
  rw [Measure.restrict_apply_univ,ENNReal.toReal_ofNat] at h
  exact h.trans ((mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb k))
    (ENNReal.rpow_le_rpow hs hr.le)).trans hδ)

private theorem slice_subsequence {α β H : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup H] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : ℕ → α × β → H} {g : α × β → H}
    (hf : ∀ k, MemLp (f k) 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (ht : Tendsto (fun k => eLpNorm (f k - g) 2 (μ.prod ν)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun k => eLpNorm (fun y => f (φ k) (x,y) - g (x,y)) 2 ν) atTop (𝓝 0) := by
  let F := fun k x => eLpNorm (fun y => (f k - g) (x,y)) 2 ν
  have hh (k) : AEStronglyMeasurable (F k) μ :=
    ((hf k).sub hg).aestronglyMeasurable.eLpNorm_prod_right
  have hF : Tendsto (fun k => eLpNorm (F k) 2 μ) atTop (𝓝 0) := by
    exact ht.congr fun k => TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm ((hf k).sub hg).aestronglyMeasurable
  let U := fun k x => (F k x).toReal
  have hm (k) : AEStronglyMeasurable (U k) μ := (hh k).aemeasurable.ennreal_toReal.aestronglyMeasurable
  have he (k) : eLpNorm (U k - (0 : α → ℝ)) 2 μ = eLpNorm (F k) 2 μ := by
    rw [sub_zero]
    apply eLpNorm_congr_eNorm_ae (hm k) (hh k)
    filter_upwards [((hf k).sub hg).ae_memLp_prod_right] with x hx
    exact (Real.eNorm_of_nonneg ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hx.eLpNorm_ne_top)
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (μ:=μ) (f:=U) (g:=0)
    (p:=2) (by norm_num) (hF.congr fun k => (he k).symm)).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h,ae_all_iff.mpr (fun k => ((hf k).sub hg).ae_memLp_prod_right)] with x hx hmem
  have h' := ENNReal.tendsto_ofReal hx
  rw [Pi.zero_apply,ENNReal.ofReal_zero] at h'
  exact h'.congr fun k => ENNReal.ofReal_toReal (hmem _).eLpNorm_ne_top


private def SliceConverges {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ, StrictMono ms ∧
    ∀ᵐ x ∂μ, Tendsto (fun k => f (ns (ms k)) x) atTop (𝓝 (g x))

section Slice
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f g : ℕ → α → ℝ} {a b : α → ℝ}

private theorem SliceConverges.binary (hf : SliceConverges μ f a) (hg : SliceConverges μ g b)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    SliceConverges μ (fun k x => F (f k x) (g k x)) (fun x => F (a x) (b x)) := by
  intro ns hn
  obtain ⟨s,hs,h⟩ := hf ns hn
  obtain ⟨t,ht,h'⟩ := hg (ns ∘ s) (hn.comp hs.tendsto_atTop)
  refine ⟨s ∘ t,hs.comp ht,?_⟩
  filter_upwards [h,h'] with x hx hx'
  exact (hF.tendsto (a x,b x)).comp ((hx.comp ht.tendsto_atTop).prodMk_nhds hx')

private theorem SliceConverges.sub (hf : SliceConverges μ f a) (hg : SliceConverges μ g b) :
    SliceConverges μ (fun k x => f k x - g k x) (fun x => a x - b x) :=
  hf.binary hg (F:=fun u v => u-v) (continuous_fst.sub continuous_snd)

private theorem SliceConverges.mul (hf : SliceConverges μ f a) (hg : SliceConverges μ g b) :
    SliceConverges μ (fun k x => f k x * g k x) (fun x => a x * b x) :=
  hf.binary hg (F:=fun u v => u*v) (continuous_fst.mul continuous_snd)

private theorem sliceConst {c : ℕ → ℝ} {d : ℝ} (hc : Tendsto c atTop (𝓝 d)) :
    SliceConverges μ (fun k _ => c k) (fun _ => d) :=
  fun _ hn => ⟨id,strictMono_id,Eventually.of_forall fun _ => hc.comp hn⟩

private theorem sliceSum {ι : Type*} (s : Finset ι) (u : ι → ℕ → α → ℝ) (v : ι → α → ℝ)
    (h : ∀ i ∈ s, SliceConverges μ (u i) (v i)) :
    SliceConverges μ (fun k x => ∑ i ∈ s, u i k x) (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact sliceConst tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).binary (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
      (F:=fun a b => a+b) (continuous_fst.add continuous_snd)

private theorem SliceConverges.strong [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (h : SliceConverges μ f a) (hp : 1 ≤ p) (hp3 : p < 3)
    (hf : ∀ k, MemLp (f k) 3 μ) (hg : MemLp a 3 μ) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ k, eLpNorm (f k) 3 μ ≤ M) :
    Tendsto (fun k => eLpNorm (f k - a) p μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨ms,_,hms⟩ := h ns hn
  exact ⟨ms,lower_exponent_vitali hp hp3 (fun k => hf (ns (ms k))) hg hM (fun _ => hb _) hms⟩

private theorem sliceIntegralSq {β H : Type*} [MeasurableSpace β] [NormedAddCommGroup H]
    {ν : Measure β} [SFinite ν] {U : ℕ → α × β → H} {V : α × β → H}
    (hU : ∀ k, MemLp (U k) 2 (μ.prod ν)) (hV : MemLp V 2 (μ.prod ν))
    (ht : Tendsto (fun k => eLpNorm (U k-V) 2 (μ.prod ν)) atTop (𝓝 0)) :
    SliceConverges μ (fun k x => ∫ y, ‖U k (x,y)‖^2 ∂ν) (fun x => ∫ y, ‖V (x,y)‖^2 ∂ν) := by
  intro ns hn
  obtain ⟨ms,hms,h⟩ := slice_subsequence (fun k => hU (ns k)) hV (ht.comp hn)
  refine ⟨ms,hms,?_⟩
  filter_upwards [h,hV.ae_memLp_prod_right,ae_all_iff.mpr
    (fun i => (hU i).ae_memLp_prod_right)] with x hx hv hu
  exact tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hv (fun k => hu (ns (ms k))) hx

end Slice


private theorem slice_transfer {α β Ω H : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] [NormedAddCommGroup H] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {μ₀ : Measure Ω} {e : α × β → Ω} (he : MeasurePreserving e (μ.prod ν) μ₀)
    {U : ℕ → Lp H 2 μ₀} {V : Lp H 2 μ₀} (ht : Tendsto U atTop (𝓝 V)) :
    SliceConverges μ (fun k x => ∫ y, ‖U k (e (x,y))‖^2 ∂ν) (fun x => ∫ y, ‖V (e (x,y))‖^2 ∂ν) := by
  refine sliceIntegralSq (fun k => (Lp.memLp (U k)).comp_measurePreserving he)
    ((Lp.memLp V).comp_measurePreserving he) ?_
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' U V).mp ht).congr fun k => ?_
  exact (eLpNorm_comp_measurePreserving ((Lp.memLp (U k)).sub (Lp.memLp V)).aestronglyMeasurable he).symm

private theorem slice_density {n q : ℕ} {z : ℕ → L2AsTorus (n+1) q} {u : L2AsTorus (n+1) q}
    (ht : Tendsto (fun k => (z k).val) atTop (𝓝 u.val)) :
    SliceConverges lebesgueTorus3 (fun k => periodicDensity (n:=n) (q:=q) (z k))
      (periodicDensity (n:=n) (q:=q) u) :=
  (sliceConst (tendsto_const_nhds (x:=((n+1:ℕ):ℝ)))).mul
    (slice_transfer (measurePreserving_torusSplit (n:=n) 0).symm ht)

private theorem slice_pair_density {m q : ℕ} {z : ℕ → L2AsTorus m q} {u : L2AsTorus m q}
    (ht : Tendsto (fun k => (z k).val) atTop (𝓝 u.val)) :
    SliceConverges (lebesgueTorus3.prod lebesgueTorus3)
      (fun k => periodicPairDensity (N:=m) (q:=q) (z k))
      (periodicPairDensity (N:=m) (q:=q) u) := by
  match m with
  | 0 | 1 => exact sliceConst (tendsto_const_nhds (x:=(0:ℝ)))
  | n+2 =>
    exact (sliceConst (tendsto_const_nhds (x:=((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)))).mul
      (slice_transfer (measurePreserving_torusSplitPair (n:=n) 0 1 (Ne.symm Fin.zero_ne_one)).symm ht)

private theorem slice_kinetic {n q : ℕ} {z : ℕ → H2AsTorus (n+1) q} {u : H2AsTorus (n+1) q}
    (hw : Tendsto (fun k => toWeakSpace ℂ _ (z k)) atTop (𝓝 (toWeakSpace ℂ _ u))) :
    SliceConverges lebesgueTorus3 (fun k => densityKineticTerm (z k)) (densityKineticTerm u) := by
  let D (j : Fin (n+1)) (i : Fin 3) := (H2Torus3N.d1 (q:=q) j i).comp
    (antisymmetricH2Subspace (n+1) q).toSubmodule.subtypeL
  let d := fun j i (ψ : H2AsTorus (n+1) q) x => ‖firstParticleL6 n q (D j i ψ) x‖^2
  have hd (j i) : SliceConverges lebesgueTorus3 (fun k => d j i (z k)) (d j i u) := by
    let L := (H1Torus3N.toL2 (N:=n+1) (q:=q)).comp (D j i)
    have hc : IsCompactOperator L := (isCompactOperator_H1Torus3N_to_L2 (n+1) q).comp_clm (D j i)
    have ht : Tendsto (fun k => L (z k)) atTop (𝓝 (L u)) :=
      (ContinuousLinearMap.isDunfordPettis_def.mp hc.isDunfordPettis) hw
    intro ns hn
    have h := ((outerWave n q).continuous.tendsto (L u)).comp (ht.comp hn)
    obtain ⟨s,hs,ha⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
    refine ⟨s,hs,?_⟩
    filter_upwards [ha,ae_all_iff.mpr (fun k => firstParticleL6_ae (D j i (z k))),
      firstParticleL6_ae (D j i u)] with x hx h1 h2
    unfold d
    simp only [h1,h2]
    exact hx.norm.pow 2
  refine (sliceConst (tendsto_const_nhds (x:=((n+1:ℕ):ℝ)))).mul ?_
  exact sliceSum Finset.univ (fun j k x => ∑ i, d j i (z k) x)
    (fun j x => ∑ i, d j i u x) fun j _ =>
      sliceSum Finset.univ (fun i k => d j i (z k)) (fun i => d j i u) (fun i _ => hd j i)


private theorem weak_strong_pair {u : ℕ → Lp ℝ 2 lebesgueTorus3} {v : Lp ℝ 2 lebesgueTorus3}
    (hw : ∀ b, Tendsto (fun k => ⟪u k,b⟫_ℝ) atTop (𝓝 ⟪v,b⟫_ℝ))
    {C : ℝ} (hb : ∀ k, ‖u k‖ ≤ C)
    {a : ℕ → Lp ℝ 2 lebesgueTorus3} {b : Lp ℝ 2 lebesgueTorus3} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun k => ⟪u k,a k⟫_ℝ) atTop (𝓝 ⟪v,b⟫_ℝ) := by
  have ht : Tendsto (fun k => ⟪u k,a k-b⟫_ℝ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun k => C*‖a k-b‖)
    · exact fun k => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))
    simpa using (ha.sub_const b).norm.const_mul C
  simpa only [inner_sub_right,sub_add_cancel,zero_add] using ht.add (hw b)

private theorem slice_contraction {K : ℕ → Torus3 × Torus3 → ℝ} {P : Torus3 × Torus3 → ℝ}
    (hK : ∀ k, MemLp (K k) 2 (lebesgueTorus3.prod lebesgueTorus3))
    (hP : MemLp P 2 (lebesgueTorus3.prod lebesgueTorus3))
    (ht : Tendsto (fun k => eLpNorm (K k-P) 2 (lebesgueTorus3.prod lebesgueTorus3)) atTop (𝓝 0))
    (A : ℕ → Torus3 → Lp ℝ 2 lebesgueTorus3) (B : Torus3 → Lp ℝ 2 lebesgueTorus3)
    (hw : ∀ x b, Tendsto (fun k => ⟪A k x,b⟫_ℝ) atTop (𝓝 ⟪B x,b⟫_ℝ))
    (hb : ∀ x, ∃ C, ∀ k, ‖A k x‖ ≤ C)
    (a : ℕ → Torus3 → Torus3 → ℝ) (b : Torus3 → Torus3 → ℝ)
    (ha : ∀ k x, ⇑(A k x) =ᵐ[lebesgueTorus3] a k x)
    (hb' : ∀ x, ⇑(B x) =ᵐ[lebesgueTorus3] b x) :
    SliceConverges lebesgueTorus3 (fun k x => ∫ y, a k x y*K k (x,y) ∂lebesgueTorus3)
      (fun x => ∫ y, b x y*P (x,y) ∂lebesgueTorus3) := by
  intro ns hn
  obtain ⟨ms,hm,h⟩ := slice_subsequence (fun k => hK (ns k)) hP (ht.comp hn)
  refine ⟨ms,hm,?_⟩
  filter_upwards [h,hP.ae_memLp_prod_right,ae_all_iff.mpr (fun i => (hK i).ae_memLp_prod_right)]
    with x hx hp hk
  let κ := fun j => ns (ms j)
  let y := fun i => (hk (κ i)).toLp _
  let z := hp.toLp _
  have hlim : Tendsto y atTop (𝓝 z) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun i => hk (κ i)) _ hp).mpr hx
  obtain ⟨C,hC⟩ := hb x
  have hu := weak_strong_pair (u:=fun i => A (κ i) x) (v:=B x)
    (fun r => (hw x r).comp (hn.comp hm.tendsto_atTop)) (C:=C) (fun i => hC _) hlim
  have he (U : Lp ℝ 2 lebesgueTorus3) (f g : Torus3 → ℝ) (hf : ⇑U =ᵐ[lebesgueTorus3] f)
      (hg : MemLp g 2 lebesgueTorus3) :
      ⟪U,hg.toLp g⟫_ℝ = ∫ t, f t * g t ∂lebesgueTorus3 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf,hg.coeFn_toLp] with t h1 h2
    rw [h1,h2,Real.inner_apply,mul_comm]
  rw [show ⟪B x,z⟫_ℝ = _ from he _ _ _ (hb' x) hp] at hu
  exact hu.congr fun i => he _ _ _ (ha (κ i) x) (hk (κ i))

private theorem slice_pair_strong {m q : ℕ}
    {z : ℕ → H2AsTorus m q} {u : H2AsTorus m q}
    (hw : Tendsto (fun k => toWeakSpace ℂ _ (z k)) atTop (𝓝 (toWeakSpace ℂ _ u))) :
    let K := fun ψ : H2AsTorus m q => periodicPairDensity (N:=m) (q:=q)
      (H2AsTorus.toL2As (N:=m) (q:=q) ψ)
    Tendsto (fun k => eLpNorm (K (z k) - K u) 2 (lebesgueTorus3.prod lebesgueTorus3)) atTop (𝓝 0) := by
  intro K
  let J := H2AsTorus.toL2As (N:=m) (q:=q)
  have ht : Tendsto (fun k => J (z k)) atTop (𝓝 (J u)) :=
    (ContinuousLinearMap.isDunfordPettis_def.mp (isCompactOperator_H2As_to_L2As m q).isDunfordPettis) hw
  obtain ⟨C,_,hC⟩ := hw.isBounded_range_of_toWeakSpace.exists_pos_norm_le
  have hs := slice_pair_density (z:=fun k => J (z k)) (u:=J u) (continuous_subtype_val.tendsto _ |>.comp ht)
  apply hs.strong (by norm_num) (by norm_num) (fun k => (periodicPairDensity_memLp3 (z k)).1)
    (periodicPairDensity_memLp3 u).1 (M:=periodicPairDensityBound m * ENNReal.ofReal C ^ 2)
    (ENNReal.mul_ne_top (periodicPairDensityBound_lt_top m).ne (by finiteness))
  intro k
  refine (periodicPairDensity_memLp3 (z k)).2.trans (mul_le_mul_right (pow_le_pow_left' ?_ 2) _)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC _ ⟨k,rfl⟩)


private theorem pair_multiplier_limit {m q : ℕ} (i j : Fin m) (hij : i ≠ j)
    (w : AdmissiblePairInteraction) {z : ℕ → H2AsTorus m q} {u : H2AsTorus m q}
    (hw : Tendsto (fun k => toWeakSpace ℂ _ (z k)) atTop (𝓝 (toWeakSpace ℂ _ u))) :
    let J := H2AsTorus.toL2 (N:=m) (q:=q)
    ∃ T : H2AsTorus m q → L2Torus3N m q,
      (∀ a, ∀ᵐ X ∂lebesgueTorus3N m, T a X = (w.pot (X i-X j) : ℂ) • J a X) ∧
      Tendsto (fun k => T (z k)) atTop (𝓝 (T u)) := by
  intro J
  let W := complexPairL2 w
  let A := fun a : H2AsTorus m q => fun X : Torus3N m => W (X i-X j) • J a X
  have hA (a) : MemLp (A a) 2 (lebesgueTorus3N m) :=
    (pair_H74 i j hij a.val W zero_lt_one).1
  let T := fun a => (hA a).toLp _
  have he (a) : ⇑(T a) =ᵐ[lebesgueTorus3N m] A a := (hA a).coeFn_toLp
  refine ⟨T,?_,?_⟩
  · intro a
    have hW : ⇑W =ᵐ[lebesgueTorus3] fun r => (w.pot r : ℂ) := by
      let h := w.pot_memLp one_le_two (by norm_num : (2:ℝ≥0∞)<3)
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (h.toLp w.pot),h.coeFn_toLp] with r h1 h2
      exact h1.trans (congrArg Complex.ofReal h2)
    filter_upwards [he a,(quasiMeasurePreserving_pairDifference i j hij).ae hW] with X hx hy
    exact hx.trans (congrArg (· • J a X) hy)
  have hsub (a b) : T a - T b = T (a-b) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (T a) (T b),he a,he b,he (a-b),Lp.coeFn_sub (J a) (J b)]
      with X h1 h2 h3 h4 h5
    have hj : J (a-b) = J a - J b := map_sub J.toLinearMap.toAddMonoidHom a b
    simp only [h1,Pi.sub_apply,h2,h3,h4,A,hj,h5,smul_sub]
  have hc : IsCompactOperator J :=
    (isCompactOperator_H2As_to_L2As m q).clm_comp (L2AsTorus.toL2 (N:=m) (q:=q))
  have ht : Tendsto (fun k => J (z k)) atTop (𝓝 (J u)) :=
    (ContinuousLinearMap.isDunfordPettis_def.mp hc.isDunfordPettis) hw
  obtain ⟨K,hK,hb⟩ := hw.isBounded_range_of_toWeakSpace.exists_pos_norm_le
  let C := H74FourierConstant
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : Tendsto (fun δ : ℝ => C * (δ * (3*(K+‖u‖)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun t:ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
      (3*(K+‖u‖))).const_mul C
  obtain ⟨δ,hδ,hsmall⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hd.eventually (gt_mem_nhds hε))).exists
  have halim : Tendsto (fun k => C*(δ*(3*(K+‖u‖)) + δ⁻¹^7 * ‖W‖^8 * ‖J (z k-u)‖))
      atTop (𝓝 (C*(δ*(3*(K+‖u‖))))) := by
    have hj (a b) : J (a-b) = J a - J b := map_sub J.toLinearMap.toAddMonoidHom a b
    simpa only [hj,sub_self,norm_zero,mul_zero,add_zero] using
      (((ht.sub_const (J u)).norm.const_mul (δ⁻¹^7 * ‖W‖^8)).const_add
        (δ*(3*(K+‖u‖)))).const_mul C
  filter_upwards [halim.eventually (gt_mem_nhds hsmall)] with k hk
  rw [dist_eq_norm,hsub]
  have hle : ‖T (z k-u)‖ ≤ C*(δ*(3*‖z k-u‖)+δ⁻¹^7*‖W‖^8*‖J (z k-u)‖) := by
    exact (congrArg ENNReal.toReal (eLpNorm_congr_ae (p:=2) (he (z k-u)))).le.trans
      (pair_H74 i j hij (z k-u).val W hδ).2
  refine hle.trans_lt (lt_of_le_of_lt ?_ hk)
  have hz : ‖z k-u‖ ≤ K+‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (hb _ ⟨k,rfl⟩) _)
  gcongr

private theorem integral_polarization {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {U V : α → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (r : α → ℝ) (f : α → H)
    (he : ∀ᵐ y ∂μ, U y = (r y : ℂ) • f y + f y ∧ V y = (r y : ℂ) • f y - f y) :
    (∫ y, r y * ‖f y‖^2 ∂μ) = ((∫ y, ‖U y‖^2 ∂μ) - ∫ y, ‖V y‖^2 ∂μ)/4 := by
  rw [← integral_sub ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU)
    ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV),← integral_div]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy.1,hy.2,
    show (r y:ℂ) • f y + f y = ((r y+1:ℝ):ℂ) • f y by push_cast; rw [add_smul,one_smul],
    show (r y:ℂ) • f y - f y = ((r y-1:ℝ):ℂ) • f y by push_cast; rw [sub_smul,one_smul]]
  simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

private theorem slice_spectator {n q : ℕ} (w : AdmissiblePairInteraction)
    {z : ℕ → H2AsTorus (n+1) q} {u : H2AsTorus (n+1) q}
    (hw : Tendsto (fun k => toWeakSpace ℂ _ (z k)) atTop (𝓝 (toWeakSpace ℂ _ u))) :
    SliceConverges lebesgueTorus3 (fun k => densitySpectatorTerm w (z k))
      (densitySpectatorTerm w u) := by
  let J := H2AsTorus.toL2 (N:=n+1) (q:=q)
  let e := (torusSplit (n:=n) 0).symm
  let M (i j : Fin n) (a : H2AsTorus (n+1) q) (x : Torus3) :=
    ∫ Y : Torus3N n, w.pot (Y i-Y j) * ‖J a (e (x,Y))‖^2 ∂lebesgueTorus3N n
  have hc : IsCompactOperator J := (isCompactOperator_H2As_to_L2As (n+1) q).clm_comp
    (L2AsTorus.toL2 (N:=n+1) (q:=q))
  have ht : Tendsto (fun k => J (z k)) atTop (𝓝 (J u)) :=
    (ContinuousLinearMap.isDunfordPettis_def.mp hc.isDunfordPettis) hw
  have hM (i j : Fin n) (hij : i < j) :
      SliceConverges lebesgueTorus3 (fun k => M i j (z k)) (M i j u) := by
    obtain ⟨T,hT,hlim⟩ := pair_multiplier_limit i.succ j.succ (Fin.succ_injective _ |>.ne hij.ne) w hw
    let U (a) := T a + J a
    let V (a) := T a - J a
    let P := fun a x => ∫ y, ‖U a (e (x,y))‖^2 ∂lebesgueTorus3N n
    let Q := fun a x => ∫ y, ‖V a (e (x,y))‖^2 ∂lebesgueTorus3N n
    have hep := (measurePreserving_torusSplit (n:=n) 0).symm
    have hp : SliceConverges lebesgueTorus3 (fun k => P (z k)) (P u) :=
      slice_transfer hep (hlim.add ht)
    have hq : SliceConverges lebesgueTorus3 (fun k => Q (z k)) (Q u) :=
      slice_transfer hep (hlim.sub ht)
    have he (a) : ∀ᵐ x ∂lebesgueTorus3, M i j a x = (P a x - Q a x)/4 := by
      have hu := ((Lp.memLp (U a)).comp_measurePreserving hep).ae_memLp_prod_right
      have hv := ((Lp.memLp (V a)).comp_measurePreserving hep).ae_memLp_prod_right
      have hxy := hep.quasiMeasurePreserving.ae ((hT a).and
        ((Lp.coeFn_add (T a) (J a)).and (Lp.coeFn_sub (T a) (J a))))
      filter_upwards [hu,hv,Measure.ae_ae_of_ae_prod hxy] with x hu' hv' hx
      change MemLp (fun y => U a (e (x,y))) 2 (lebesgueTorus3N n) at hu'
      change MemLp (fun y => V a (e (x,y))) 2 (lebesgueTorus3N n) at hv'
      refine integral_polarization hu' hv' (fun y => w.pot (y i-y j)) (fun y => J a (e (x,y))) ?_
      filter_upwards [hx] with y hy
      obtain ⟨h1,h2,h3⟩ := hy
      change T a (e (x,y)) = (w.pot (e (x,y) i.succ-e (x,y) j.succ) : ℂ) • J a (e (x,y)) at h1
      have es (l : Fin n) : e (x,y) l.succ = y l :=
        (congrFun (split_zero_cons x y) l.succ).trans (Fin.cons_succ _ _ _)
      have h1' : T a (e (x,y)) = (w.pot (y i-y j) : ℂ) • J a (e (x,y)) :=
        h1.trans (congrArg (fun z => (w.pot z : ℂ) • J a (e (x,y))) (congrArg₂ (· - ·) (es i) (es j)))
      unfold U V
      change (T a + J a) (e (x,y)) = (⇑(T a)+⇑(J a)) (e (x,y)) at h2
      change (T a - J a) (e (x,y)) = (⇑(T a)-⇑(J a)) (e (x,y)) at h3
      exact ⟨h2.trans (congrArg (· + J a (e (x,y))) h1'),
        h3.trans (congrArg (· - J a (e (x,y))) h1')⟩
    intro ns hn
    obtain ⟨s,hs,h⟩ := (hp.sub hq) ns hn
    refine ⟨s,hs,?_⟩
    filter_upwards [h,he u,ae_all_iff.mpr (fun k => he (z k))] with x hx h1 h2
    simp only [h1,h2]
    exact hx.div_const _
  refine (sliceConst (tendsto_const_nhds (x:=((n+1:ℕ):ℝ)))).mul ?_
  exact sliceSum Finset.univ (fun i k x => ∑ j ∈ Finset.Ioi i, M i j (z k) x)
    (fun i x => ∑ j ∈ Finset.Ioi i, M i j u x) fun i _ => sliceSum (Finset.Ioi i)
      (fun j k => M i j (z k)) (fun j => M i j u) fun j hj => hM i j (Finset.mem_Ioi.mp hj)


private theorem orbitalResidual_converges {n q : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam : ℝ)
    {v : ℕ → Lp ℝ p lebesgueTorus3} {b : Lp ℝ p lebesgueTorus3}
    (hv : ∀ f, Tendsto (fun k => ⟪toL2Lp (v k) hp2,f⟫_ℝ) atTop (𝓝 ⟪toL2Lp b hp2,f⟫_ℝ))
    {R : ℝ} (hb : ∀ k, ‖toL2Lp (v k) hp2‖ ≤ R) {E : ℕ → ℝ} {e : ℝ} (he : Tendsto E atTop (𝓝 e))
    {z : ℕ → H2AsTorus (n+1) q} {u : H2AsTorus (n+1) q}
    (hw : Tendsto (fun k => toWeakSpace ℂ _ (z k)) atTop (𝓝 (toWeakSpace ℂ _ u))) :
    Tendsto (fun k => eLpNorm (orbitalResidual (v k) w lam (E k) (z k) -
      orbitalResidual b w lam e u) p lebesgueTorus3) atTop (𝓝 0) := by
  let J := H2AsTorus.toL2As (N:=n+1) (q:=q)
  let P := fun ψ => periodicPairDensity (N:=n+1) (q:=q) (J ψ)
  have ht : Tendsto (fun k => J (z k)) atTop (𝓝 (J u)) :=
    (ContinuousLinearMap.isDunfordPettis_def.mp (isCompactOperator_H2As_to_L2As (n+1) q).isDunfordPettis) hw
  have hD := slice_density (z:=fun k => J (z k)) (u:=J u) ((continuous_subtype_val.tendsto _).comp ht)
  have hP (ψ) : MemLp (P ψ) 2 (lebesgueTorus3.prod lebesgueTorus3) :=
    (periodicPairDensity_memLp3 ψ).1.mono_exponent (by norm_num)
  have hpair := slice_pair_strong hw
  have hvK := slice_contraction (fun k => hP (z k)) (hP u) hpair
    (fun k _ => toL2Lp (v k) hp2) (fun _ => toL2Lp b hp2) (fun _ => hv) (fun _ => ⟨R,hb⟩)
    (fun k _ => ⇑(v k)) (fun _ => ⇑b)
    (fun k _ => ((Lp.memLp (v k)).mono_exponent hp2).coeFn_toLp)
    (fun _ => ((Lp.memLp b).mono_exponent hp2).coeFn_toLp)
  have hW (x : Torus3) : MemLp (fun y => w.pot (x-y)) 2 lebesgueTorus3 := by
    let : lebesgueTorus3CZ.IsAddRightInvariant := by rw [← volume_eq_lebesgueTorus3CZ]; infer_instance
    have hm := (w.pot_memLp one_le_two (by norm_num : (2:ℝ≥0∞)<3)).comp_measurePreserving
      (measurePreserving_sub_right lebesgueTorus3CZ x)
    exact hm.ae_eq (Eventually.of_forall fun y => by
      change w.pot (y-x) = w.pot (x-y)
      rw [← w.even (y-x),neg_sub])
  let W := fun x => (hW x).toLp _
  have hwK := slice_contraction (fun k => hP (z k)) (hP u) hpair (fun _ => W) W
    (fun _ _ => tendsto_const_nhds) (fun x => ⟨‖W x‖,fun _ => le_rfl⟩)
    (fun _ x y => w.pot (x-y)) (fun x y => w.pot (x-y))
    (fun _ x => (hW x).coeFn_toLp) (fun x => (hW x).coeFn_toLp)
  have h2 := sliceConst (μ:=lebesgueTorus3) (tendsto_const_nhds (x:=(2:ℝ)))
  have hLam := sliceConst (μ:=lebesgueTorus3) (tendsto_const_nhds (x:=2*lam))
  have h := (((((h2.mul (sliceConst he)).mul hD).sub (slice_kinetic hw)).sub
    (h2.mul hvK)).sub (hLam.mul hwK)).sub (hLam.mul (slice_spectator w hw))
  obtain ⟨K,_,hK⟩ := hw.isBounded_range_of_toWeakSpace.exists_pos_norm_le
  obtain ⟨B,hB⟩ := he.abs.bddAbove_range
  obtain ⟨M,hM,hb'⟩ := orbitalResidual_bound n q hp2 w lam R B K
  exact h.strong (one_le_two.trans hp2) hp3
    (fun k => orbitalResidual_mem hp2 (v k) w lam (E k) (z k))
    (orbitalResidual_mem hp2 b w lam e u) hM
    (fun k => hb' _ _ _ (hb k) (hB ⟨k,rfl⟩) (hK _ ⟨k,rfl⟩))


private theorem compact_orbital_residuals (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) (lam R B K : ℝ) :
    letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
    ∃ S : Set (Lp ℝ p lebesgueTorus3), IsCompact S ∧
      ∀ (v : Lp ℝ p lebesgueTorus3) (E : ℝ) (ψ : H2AsTorus (n+1) q),
        ‖v‖ ≤ R → |E| ≤ B → ‖ψ‖ ≤ K →
        ((orbitalResidual_mem hp2 v w lam E ψ).mono_exponent hp3.le).toLp _ ∈ S := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  let V := Lp ℝ p lebesgueTorus3
  let H := H2AsTorus (n+1) q
  let T := fun (v : V) E (ψ : H) =>
    ((orbitalResidual_mem hp2 v w lam E ψ).mono_exponent hp3.le).toLp _
  let S : Set V := {f | ∃ v E ψ, ‖v‖ ≤ R ∧ |E| ≤ B ∧ ‖ψ‖ ≤ K ∧ f = T v E ψ}
  refine ⟨S,IsSeqCompact.isCompact ?_,fun v E ψ hv he hψ => ⟨v,E,ψ,hv,he,hψ,rfl⟩⟩
  intro f hf
  choose v E ψ hv he hψ hfe using (show ∀ i, ∃ v E ψ, ‖v‖ ≤ R ∧ |E| ≤ B ∧ ‖ψ‖ ≤ K ∧
    f i = T v E ψ from hf)
  have hc := TauCeti.isCompact_toWeakSpace_closedBall (𝕜:=ℝ) (E:=V)
    (Lp.surjective_inclusionInDoubleDual (lt_of_lt_of_le (by norm_num) hp2) (ne_top_of_lt hp3)) 0 R
  have hv' (i) : toWeakSpace ℝ V (v i) ∈ toWeakSpace ℝ V '' Metric.closedBall 0 R :=
    ⟨v i,by simpa using hv i,rfl⟩
  obtain ⟨_,⟨b,hb,rfl⟩,s,hs,hvs⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hc hv'
  obtain ⟨e,he',t,ht,het⟩ := (isCompact_Icc (a:=-B) (b:=B)).tendsto_subseq
    (x:=E ∘ s) (fun i => abs_le.mp (he (s i)))
  let l := s ∘ t
  have hcH : IsCompact (toWeakSpace ℂ H '' Metric.closedBall (0:H) K) := by
    let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    exact TauCeti.isCompact_toWeakSpace_closedBall (𝕜:=ℂ) (E:=H)
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 K
  have hψ' (i) : toWeakSpace ℂ H (ψ (l i)) ∈ toWeakSpace ℂ H '' Metric.closedBall 0 K :=
    ⟨_,by simpa using hψ (l i),rfl⟩
  obtain ⟨_,⟨u,hu,rfl⟩,r,hr,hu'⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcH hψ'
  let φ := l ∘ r
  refine ⟨T b e u,⟨b,e,u,by simpa using hb,abs_le.mpr he',by simpa using hu,rfl⟩,
    φ,(hs.comp ht).comp hr,?_⟩
  have hvw : ∀ L : StrongDual ℝ V, Tendsto (fun i => L (v (φ i))) atTop (𝓝 (L b)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hvs.comp (ht.comp hr).tendsto_atTop)
  let J := Lp.ofExponentLEL (ν:=lebesgueTorus3) ℝ ℝ hp2
  have hJ (a : V) : J a = toL2Lp a hp2 :=
    Lp.ext ((EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp2 a)).trans
      ((Lp.memLp a).mono_exponent hp2).coeFn_toLp.symm)
  have hp (g : Lp ℝ 2 lebesgueTorus3) :
      Tendsto (fun i => ⟪toL2Lp (v (φ i)) hp2,g⟫_ℝ) atTop (𝓝 ⟪toL2Lp b hp2,g⟫_ℝ) := by
    simp_rw [← hJ,real_inner_comm g]
    exact hvw ((innerSL ℝ g).comp J)
  have hvb (i) : ‖toL2Lp (v (φ i)) hp2‖ ≤ ‖J‖*R := by
    rw [← hJ]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv _) J.opNorm_nonneg)
  have hlim := orbitalResidual_converges (n:=n) (q:=q) hp2 hp3 w lam
    (v:=v ∘ φ) (b:=b) hp hvb (E:=E ∘ φ) (het.comp hr.tendsto_atTop) (z:=ψ ∘ φ) (u:=u) hu'
  have htend : Tendsto (fun i => T (v (φ i)) (E (φ i)) (ψ (φ i))) atTop (𝓝 (T b e u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr hlim
  exact htend.congr (fun i => (hfe (φ i)).symm)


/-- A compact set containing the right-hand sides after the local product
    with the potential has been moved to the left of the density equation. -/
theorem groundResidual_compact (n q : ℕ) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
    ∃ K : Set (Lp ℝ p lebesgueTorus3), IsCompact K ∧
      ∀ (v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)), ‖v‖ ≤ R →
      ∀ (Γ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam),
        Lp.ofExponentLEL ℝ ℝ hp3.le (groundResidual Γ) ∈ K := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  obtain ⟨B,hB⟩ := groundEnergy_bounded_on_ball n q hp2 hp3 w hlam R
  obtain ⟨D,_,hD⟩ := groundEnsemble_uniform_H2 n q hp2 hp3 w hlam R
  obtain ⟨S,hS,hs⟩ := compact_orbital_residuals n q hp2 hp3 w lam R B D
  let K := convexHull ℝ S
  have hc : IsCompact (closure K) := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hS.totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩
  refine ⟨closure K,hc,fun v hv Γ => ?_⟩
  let := Γ.finite_index
  let := Fintype.ofFinite Γ.index
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val hp2) w.pot lam
  let J := Lp.ofExponentLEL (ν:=lebesgueTorus3) ℝ ℝ hp3.le
  let f i := (orbitalResidual_mem hp2 v.val w lam E (Γ.stateH2 i)).toLp _
  have hf (i) : J (f i) ∈ K := by
    have hm := orbitalResidual_mem hp2 v.val w lam E (Γ.stateH2 i)
    have he : J (f i) = (hm.mono_exponent hp3.le).toLp _ := by
      apply Lp.ext
      exact (EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp3.le (f i))).trans
        (hm.coeFn_toLp.trans (hm.mono_exponent hp3.le).coeFn_toLp.symm)
    rw [he]
    exact subset_convexHull ℝ _ (hs _ _ _ hv (hB v hv) (hD v hv Γ i))
  have hw : ∑ i, Γ.weight i = 1 := by simpa only [tsum_fintype] using Γ.weight_tsum
  change J (∑' i, Γ.weight i • f i) ∈ closure K
  rw [tsum_fintype,map_sum]
  simp_rw [map_smul]
  exact subset_closure ((convex_convexHull ℝ S).sum_mem (fun i _ => Γ.weight_nonneg i)
    hw (fun i _ => hf i))

end CompactResidual


section StrongLimit
variable {p : ℝ≥0∞}

private theorem dense_W2p_toLp (hp : 1 < p) (ht : p ≠ ⊤) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    DenseRange (fun u : PeriodicW2p p hp ht => u.toLp) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let J := (W2pAmbient.valueL p).comp (PeriodicW2pSubmodule p hp ht).subtypeL
  let L := Complex.reCLM.compLpL p lebesgueTorus3CZ
  have hs (f : Lp ℂ p lebesgueTorus3) : L f ∈ closure (Set.range J) := by
    refine isClosed_property (p:=fun a => L a ∈ closure (Set.range J))
      (denseRange_weightedCharPolyLp_one p ht) ?_ ?_ f
    · exact isClosed_closure.preimage L.continuous
    intro c
    apply subset_closure
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0,by simp⟩
    | add a b ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      exact ⟨u+v,by rw [map_add,hu,hv,map_add,map_add]⟩
    | single k z =>
      rw [weightedCharPolyLp_single,Pi.one_apply,mul_one]
      let a := fun i : Fin 3 => Complex.I * (k i:ℂ)
      let U : PeriodicW2p p hp ht :=
        ⟨WithLp.toLp 2 (physicalRealMode p k z,
          WithLp.toLp 2 (fun i => physicalRealMode p k (a i*z)),
          WithLp.toLp 2 (fun i j => physicalRealMode p k (a j*(a i*z)))),by
          change _ ∈ periodicW2pClosed p
          simp only [periodicW2pClosed,ClosedSubmodule.mem_inf,ClosedSubmodule.mem_iInf,mem_periodicWeakGraph]
          exact ⟨fun i => hasWeakPeriodicDerivLp_physicalRealMode p k z i,
            fun i j => hasWeakPeriodicDerivLp_physicalRealMode p k (a i*z) j⟩⟩
      exact ⟨U,rfl⟩
  intro y
  have he : L (Complex.ofRealCLM.compLp y) = y := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp y),
      Complex.ofRealCLM.coeFn_compLp y] with t h1 h2
    exact h1.trans (congrArg Complex.re h2)
  exact he ▸ hs (Complex.ofRealCLM.compLp y)

private def timesContinuous (d : C(Torus3,ℝ)) (v : Lp ℝ p lebesgueTorus3) :
    Lp ℝ p lebesgueTorus3 :=
  let hm : MemLp (⇑d) ⊤ lebesgueTorus3 := memLp_top_of_bound
    d.continuous.aestronglyMeasurable ‖d‖ (Eventually.of_forall d.norm_coe_le_norm)
  (hm.fun_mul (Lp.memLp v) (r:=p)).toLp _

private theorem timesContinuous_ae (d : C(Torus3,ℝ)) (v : Lp ℝ p lebesgueTorus3) :
    ⇑(timesContinuous d v) =ᵐ[lebesgueTorus3] (fun x => d x * v x) := by
  unfold timesContinuous
  exact MemLp.coeFn_toLp _

private theorem timesContinuous_sub_bound [Fact (1 ≤ p)]
    (d e : C(Torus3,ℝ)) (v u : Lp ℝ p lebesgueTorus3) :
    ‖timesContinuous d v - timesContinuous e u‖ ≤ ‖d-e‖ * ‖v‖ + ‖e‖ * ‖v-u‖ := by
  refine Lp.norm_le_add_of_ae_norm_le (norm_nonneg _) (norm_nonneg _) ?_
  filter_upwards [Lp.coeFn_sub (timesContinuous d v) (timesContinuous e u),
    timesContinuous_ae d v,timesContinuous_ae e u,Lp.coeFn_sub v u] with t h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,Pi.sub_apply,h2,h3,
    show d t * v t - e t * u t = (d-e) t * v t + e t * (v t-u t) by rw [ContinuousMap.sub_apply]; ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right ((d-e).norm_coe_le_norm t) (norm_nonneg _)))
    ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (e.norm_coe_le_norm t) (norm_nonneg _))))

private theorem timesContinuous_tendsto [Fact (1 ≤ p)] {d : ℕ → C(Torus3,ℝ)}
    {e : C(Torus3,ℝ)} (hd : Tendsto d atTop (𝓝 e)) (v : Lp ℝ p lebesgueTorus3) :
    Tendsto (fun k => timesContinuous (d k) v) atTop (𝓝 (timesContinuous e v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => timesContinuous_sub_bound (d k) e v v) ?_
  simpa using (((hd.sub_const e).norm.mul_const ‖v‖).add_const (‖e‖*‖v-v‖))


private theorem divideContinuous {d : C(Torus3,ℝ)} {c : ℝ} (hc : 0 < c) (hd : ∀ x, c ≤ d x)
    (F : Lp ℝ p lebesgueTorus3) : ∃ v, timesContinuous d v = F := by
  have hn (x) : d x ≠ 0 := (hc.trans_le (hd x)).ne'
  let b : C(Torus3,ℝ) := ⟨fun x => (d x)⁻¹,d.continuous.inv₀ hn⟩
  refine ⟨timesContinuous b F,Lp.ext ?_⟩
  filter_upwards [timesContinuous_ae d (timesContinuous b F),timesContinuous_ae b F] with x h1 h2
  rw [h1,h2]
  exact mul_inv_cancel_left₀ (hn x) (F x)

private theorem coerce_product [Fact (1 ≤ p)] (v u : Lp ℝ p lebesgueTorus3)
    {d : C(Torus3,ℝ)} {c : ℝ} (hc : 0 < c) (hd : ∀ x, c ≤ d x) :
    ‖v-u‖ ≤ c⁻¹ * ‖timesContinuous d v - timesContinuous d u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub v u,Lp.coeFn_sub (timesContinuous d v) (timesContinuous d u),
    timesContinuous_ae d v,timesContinuous_ae d u] with x h1 h2 h3 h4
  rw [h1,h2,Pi.sub_apply,Pi.sub_apply,h3,h4,← mul_sub,norm_mul,
    Real.norm_of_nonneg (hc.le.trans (hd x)),← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv_mul₀ hc).mpr (hd x))

private theorem elliptic_shift_bound {hp : 1 < p} {ht : p ≠ ⊤} (hp2 : 2 < p)
    {t c : ℝ} (ht0 : 0 ≤ t) (hc : 0 < c) (d : C(Torus3,ℝ)) (hd : ∀ x, c ≤ d x)
    (U W : PeriodicW2p p hp ht) (F : Lp ℝ p lebesgueTorus3)
    (he : ∀ᵐ x ∂lebesgueTorus3, t*densityNegHalfLaplacian hp ht U x + d x*U.toLp x = F x) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖U.toLp-W.toLp‖ ≤ c⁻¹ *
      ‖F - t • densityNegHalfLaplacian hp ht W - timesContinuous d W.toLp‖ := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let A := densityNegHalfLaplacian hp ht
  refine elliptic_absorption_Lp hp2 (U-W) (F-t • A W-timesContinuous d W.toLp) d hc ht0
    (Eventually.of_forall hd) ?_
  filter_upwards [he,Lp.coeFn_sub (F-t • A W) (timesContinuous d W.toLp),
    Lp.coeFn_sub F (t • A W),Lp.coeFn_smul t (A W),timesContinuous_ae d W.toLp,
    Lp.coeFn_sub (A U) (A W),Lp.coeFn_sub U.toLp W.toLp] with x h1 h2 h3 h4 h5 h6 h7
  change t * A (U-W) x + d x*(U.toLp-W.toLp) x = _
  change t * A U x + d x*U.toLp x = F x at h1
  rw [map_sub,h2,h6,h7,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,h3,h5,
    Pi.sub_apply,h4,Pi.smul_apply,smul_eq_mul,← h1]
  ring

private theorem absorption_limit {hp : 1 < p} {ht : p ≠ ⊤} (hp2 : 2 < p)
    {v : ℕ → Lp ℝ p lebesgueTorus3} {t : ℕ → ℝ} (ht0 : Tendsto t atTop (𝓝 0))
    {d : ℕ → C(Torus3,ℝ)} {e : C(Torus3,ℝ)} (hd : Tendsto d atTop (𝓝 e))
    {c : ℝ} (hc : 0 < c) (he : ∀ x, c ≤ e x)
    {F : ℕ → Lp ℝ p lebesgueTorus3} {G : Lp ℝ p lebesgueTorus3}
    (hF : letI : Fact (1 ≤ p) := ⟨hp.le⟩; Tendsto F atTop (𝓝 G))
    (heq : ∀ᶠ k in atTop, 0 ≤ t k ∧ (∀ x, c ≤ d k x) ∧
      ∃ U : PeriodicW2p p hp ht, U.toLp = v k ∧
        ∀ᵐ x ∂lebesgueTorus3, t k*densityNegHalfLaplacian hp ht U x + d k x*U.toLp x = F k x) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ∃ u, timesContinuous e u = G ∧ Tendsto v atTop (𝓝 u) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨u,hu⟩ := divideContinuous hc he G
  refine ⟨u,hu,Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  let B := 1 + c⁻¹ * ‖e‖
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨_,⟨W,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp (dense_W2p_toLp hp ht u) (δ/B)
    (div_pos hδ hB)
  change dist u W.toLp < _ at hw
  rw [dist_comm,dist_eq_norm,lt_div_iff₀ hB] at hw
  have hb : c⁻¹ * ‖G-timesContinuous e W.toLp‖ + ‖W.toLp-u‖ < δ := by
    rw [← hu]
    have h := timesContinuous_sub_bound e e u W.toLp
    rw [sub_self,norm_zero,zero_mul,zero_add,norm_sub_rev u] at h
    unfold B at hw
    linarith only [hw,mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)]
  let A := densityNegHalfLaplacian hp ht
  have hlim := (((hF.sub (ht0.smul (tendsto_const_nhds (x:=A W)))).sub
    (timesContinuous_tendsto hd W.toLp)).norm.const_mul c⁻¹).add_const ‖W.toLp-u‖
  rw [zero_smul,sub_zero] at hlim
  filter_upwards [heq,hlim.eventually (gt_mem_nhds hb)] with k hk hlt
  obtain ⟨htk,hdk,U,hU,h⟩ := hk
  rw [dist_eq_norm,← hU]
  exact (norm_sub_le_norm_sub_add_norm_sub _ W.toLp _).trans_lt
    ((add_le_add_left (elliptic_shift_bound hp2 htk hc (d k) hdk U W (F k) h) _).trans_lt hlt)


private theorem product_limit [Fact (1 ≤ p)] {v : ℕ → Lp ℝ p lebesgueTorus3}
    {d : ℕ → C(Torus3,ℝ)} {e : C(Torus3,ℝ)} (hd : Tendsto d atTop (𝓝 e))
    {c : ℝ} (hc : 0 < c) (he : ∀ x, c ≤ e x)
    {G : Lp ℝ p lebesgueTorus3} (hf : Tendsto (fun k => timesContinuous (d k) (v k)) atTop (𝓝 G)) :
    ∃ u, Tendsto v atTop (𝓝 u) := by
  obtain ⟨u,hu⟩ := divideContinuous hc he G
  refine ⟨u,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 := (hf.sub (timesContinuous_tendsto hd u)).norm.const_mul (c/2)⁻¹
  rw [hu,sub_self,norm_zero,mul_zero] at h0
  apply squeeze_zero_norm' _ h0
  filter_upwards [Metric.tendsto_nhds.mp hd (c/2) (half_pos hc)] with k hk
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  apply coerce_product _ _ (half_pos hc)
  intro x
  rw [dist_eq_norm] at hk
  have h := ((d k-e).norm_coe_le_norm x).trans hk.le
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs] at h
  linarith only [(abs_le.mp h).1,he x]

private theorem potential_limit {hp : 1 < p} {ht : p ≠ ⊤}
    (v : ℕ → Lp0Torus3 p hp.le ht) {u : Lp ℝ p lebesgueTorus3}
    (hv : letI : Fact (1 ≤ p) := ⟨hp.le⟩; Tendsto (fun i => (v i).val) atTop (𝓝 u)) :
    ∃ b, Tendsto v atTop (𝓝 b) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have h0 : integralTorus3CLM p ht u = 0 := tendsto_nhds_unique
    (((integralTorus3CLM p ht).continuous.tendsto u).comp hv)
    (tendsto_const_nhds.congr (fun i => Eq.symm (show integralTorus3CLM p ht (v i).val = 0 from
      (v i).property)))
  exact ⟨⟨u,h0⟩,tendsto_subtype_rng.mpr hv⟩


private theorem strong_rep_subsequence
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (ρ : ℕ → PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρk : ∀ k, ρ k ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (hρs : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (hconv : Filter.Tendsto ρ Filter.atTop (nhds ρ_star))
    (hrep : ∀ k, ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 (v k) w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ((ρ k).toLp : Torus3 → ℝ)) :
    (∃ (φ : ℕ → ℕ) (_hφ : StrictMono φ)
        (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
        groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) ∧
        Filter.Tendsto (v ∘ φ) Filter.atTop (nhds v_star)) := by
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  choose Γ hΓ using hrep
  obtain ⟨C,hC⟩ := theorem_8B3_apriori_bound n q hq hp2 hp3 w hlam v ρ ρ_star hρk hρs hconv Γ hΓ
  obtain ⟨K,hK,hres⟩ := groundResidual_compact n q hp2.le hp3 w hlam C
  let J := Lp.ofExponentLEL (ν:=lebesgueTorus3) ℝ ℝ hp3.le
  let A := densityNegHalfLaplacian hp ht
  let f := fun k => J (groundResidual (Γ k))
  have hf : ∀ᶠ k in atTop, f k ∈ K :=
    hC.mono fun k hk => hres _ ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hk) (Γ k)
  obtain ⟨G,_,s,hs,hG⟩ := hK.tendsto_subseq' hf.frequently
  let d := fun k => (ρ k).contRep hp2
  let e := ρ_star.contRep hp2
  have hd : Tendsto d atTop (𝓝 e) := by
    simpa only [Function.comp_def,PeriodicW2p.contRepCLM_apply,d,e] using
      ((PeriodicW2p.contRepCLM hp2).continuous.tendsto ρ_star).comp hconv
  have hprod (k) : (1/2:ℝ) • (f k-A (ρ k)) = timesContinuous (d k) (v k).val := by
    apply Lp.ext
    have hj : ⇑(f k) = ⇑(groundResidual (Γ k)) := Lp.coeFn_ofExponentLEL hp3.le _
    filter_upwards [groundResidual_identity (ρ:=ρ k) (Γ k) (hΓ k),
      timesContinuous_ae (d k) (v k).val,(ρ k).contRep_ae_eq hp2,
      Lp.coeFn_smul (1/2:ℝ) (f k - A (ρ k)),Lp.coeFn_sub (f k) (A (ρ k))]
      with x h1 h2 h3 h4 h5
    change groundResidual (Γ k) x = A (ρ k) x + 2*(v k).val x*(ρ k).toLp x at h1
    change d k x = (ρ k).toLp x at h3
    rw [h4,Pi.smul_apply,smul_eq_mul,h5,Pi.sub_apply,hj,h1,h2,h3]
    ring
  have hlim : Tendsto (fun k => timesContinuous (d (s k)) (v (s k)).val)
      atTop (𝓝 ((1/2:ℝ) • (G - A ρ_star))) :=
    ((hG.sub ((A.continuous.tendsto _).comp (hconv.comp hs.tendsto_atTop))).const_smul
      (1/2:ℝ)).congr (fun k => hprod (s k))
  have hmin : ∀ x, sInf (Set.range e) ≤ e x :=
    fun x => csInf_le (isCompact_range e.continuous).bddBelow ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := product_limit (v:=fun k => (v (s k)).val)
    (hd.comp hs.tendsto_atTop) hρs.2 hmin hlim
  obtain ⟨b,hb⟩ := potential_limit (hp:=hp) (ht:=ht) (v ∘ s) hu
  let L := (Lp.ofExponentLEL ℝ ℝ hp2.le).comp
    ((W2pAmbient.valueL p).comp (PeriodicW2pSubmodule p hp ht).subtypeL)
  have hL (a : PeriodicW2p p hp ht) : ⇑(L a) =ᵐ[lebesgueTorus3] a.toLp :=
    EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp2.le a.toLp)
  have hr : Tendsto (fun k => L (ρ (s k))) atTop (𝓝 (toL2Lp ρ_star.toLp hp2.le)) := by
    rw [show toL2Lp ρ_star.toLp hp2.le = L ρ_star from
      Lp.ext (((Lp.memLp ρ_star.toLp).mono_exponent hp2.le).coeFn_toLp.trans (hL _).symm)]
    exact (L.continuous.tendsto _).comp (hconv.comp hs.tendsto_atTop)
  obtain ⟨Δ,hΔ⟩ := groundEnsemble_of_weak_potential_limit n q (by omega) hp2 hp3 w hlam
    (v ∘ s) b (fun l => (l.continuous.tendsto _).comp hb) _ ρ_star hρs hr
    (fun k => ⟨Γ (s k),(hΓ _).trans (hL _).symm⟩)
  exact ⟨s,hs,b,Δ,hΔ,hb⟩


theorem theorem_8B3_sequential_compactness
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : ℕ → Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
    (ρ : ℕ → PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρk : ∀ k, ρ k ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (hρs : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (hconv : Filter.Tendsto ρ Filter.atTop (nhds ρ_star))
    (hrep : ∀ k, ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 (v k) w lam hlam,
      groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ((ρ k).toLp : Torus3 → ℝ)) :
    (∃ (φ : ℕ → ℕ) (_hφ : StrictMono φ)
        (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
        groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) ∧
        Filter.Tendsto (v ∘ φ) Filter.atTop (nhds v_star)) ∧
    ((∀ u, HasPeriodicUniqueContinuation n q hp2 hp3 u w lam hlam) →
      ∃ (v_star : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3))
        (Γ_star : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v_star w lam hlam),
        groundEnsembleDensity Γ_star =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ) ∧
        Filter.Tendsto v Filter.atTop (nhds v_star)) := by
  have h := strong_rep_subsequence n q hq hp2 hp3 w hlam v ρ ρ_star hρk hρs hconv hrep
  refine ⟨h,fun hucp => ?_⟩
  obtain ⟨_,_,u,Γ,hΓ,_⟩ := h
  refine ⟨u,Γ,hΓ,tendsto_of_subseq_tendsto fun s hs => ?_⟩
  obtain ⟨t,_,b,Δ,hΔ,hb⟩ := strong_rep_subsequence n q hq hp2 hp3 w hlam
    (v ∘ s) (ρ ∘ s) ρ_star (fun k => hρk _) hρs (hconv.comp hs) (fun k => hrep _)
  have he := representing_potential_unique_of_ucp (ρ:=ρ_star) hucp Δ Γ hΔ hΓ
  exact ⟨t,he ▸ hb⟩


private theorem groundResidual_congr {n q : ℕ} {hp2 : 2 ≤ p} {hp3 : p < 3}
    {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}
    {v : Lp0Torus3 p (one_le_two.trans hp2) (ne_top_of_lt hp3)}
    (Γ Δ : PeriodicGroundStateEnsemble n q hp2 hp3 v w lam hlam)
    (h : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] groundEnsembleDensity Δ) :
    groundResidual Γ = groundResidual Δ := by
  let D := groundEnsembleDensityW2p Δ
  have hd : groundEnsembleDensity Δ =ᵐ[lebesgueTorus3] D.toLp :=
    (groundEnsembleDensityW2p_ae_eq Δ).symm
  apply Lp.ext
  filter_upwards [groundResidual_identity (ρ:=D) Γ (h.trans hd),
    groundResidual_identity (ρ:=D) Δ hd] with x h1 h2 using h1.trans h2.symm

private theorem strong_proximal_subsequence
    (n q : ℕ) (hp2 : (2:ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (b : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (Δ : PeriodicGroundStateEnsemble n q hp2.le hp3 b w lam hlam)
    (hΔ : groundEnsembleDensity Δ =ᵐ[lebesgueTorus3] ρ.toLp)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (htε : Tendsto ε atTop (𝓝 0))
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (x : ℕ → Lp ℝ 2 lebesgueTorus3)
    (hx : ∀ k y, moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) (ε k) (x k) ≤
      moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) (ε k) y)
    (hv : ∀ k, ⇑(v k).val =ᵐ[lebesgueTorus3] (fun t => (x k t - ρ.toLp t) / ε k))
    {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C)
    (htv : Tendsto (fun k => toL2Lp (v k).val hp2.le) atTop (𝓝 (toL2Lp b.val hp2.le))) :
    letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
    letI : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 b) ∧
      ∀ (Θ : ∀ k, PeriodicGroundStateEnsemble n q hp2.le hp3 (v k) w lam hlam),
        (∀ k, groundEnsembleDensity (Θ k) =ᵐ[lebesgueTorus3] x k) →
        Tendsto (fun k => (1/2:ℝ) • (Lp.ofExponentLEL ℝ ℝ hp3.le (groundResidual (Θ (s k))) -
          densityNegHalfLaplacian _ _ ρ)) atTop (𝓝 (timesContinuous (ρ.contRep hp2) b.val)) := by
  let hp := lt_trans (by norm_num : (1:ℝ≥0∞)<2) hp2
  let ht := ne_top_of_lt hp3
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let J := Lp.ofExponentLEL (ν:=lebesgueTorus3) ℝ ℝ hp3.le
  let A := densityNegHalfLaplacian hp ht
  let e := ρ.contRep hp2
  let c := sInf (Set.range e)/2
  have hc : 0 < c := half_pos hρ.2
  have he (t) : c ≤ e t := (half_le_self hρ.2.le).trans
    (csInf_le (isCompact_range e.continuous).bddBelow ⟨t,rfl⟩)
  have hz := groundEnsemble_inLiebSubdiff Δ (toL2Lp ρ.toLp hp2.le)
    (hΔ.trans ((Lp.memLp ρ.toLp).mono_exponent hp2.le).coeFn_toLp.symm)
  choose Γ U hU hΓ hEq using fun k => moreauYosida_equation (ρ:=ρ) hp2 hp3 w hlam (hε k)
    (v k) (lt_top_iff_ne_top.mpr hz.1) (hx k) (hv k)
  let d := fun k => (groundEnsembleDensityW2p (Γ k)).contRep hp2
  have hd (k) : ⇑(d k) =ᵐ[lebesgueTorus3] x k :=
    ((groundEnsembleDensityW2p (Γ k)).contRep_ae_eq hp2).trans
      ((groundEnsembleDensityW2p_ae_eq (Γ k)).trans (hΓ k))
  let : lebesgueTorus3.IsOpenPosMeasure := by
    change lebesgueTorus3CZ.IsOpenPosMeasure
    rw [← volume_eq_lebesgueTorus3CZ]
    infer_instance
  have hde (k) (a : C(Torus3,ℝ)) (ha : ⇑a =ᵐ[lebesgueTorus3] x k) : d k = a :=
    ContinuousMap.ext fun t => congrFun (Measure.eq_of_ae_eq ((hd k).trans ha.symm)
      (d k).continuous a.continuous) t
  have hdt : Tendsto d atTop (𝓝 e) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨η,hη,h⟩ := moreauYosida_uniform_density_of_rep (hp2:=hp2) Δ ρ hΔ hδ
    filter_upwards [htε.eventually (gt_mem_nhds hη)] with k hk
    obtain ⟨a,ha,hda⟩ := h _ (hε k) hk _ (hx k)
    rw [hde k a ha,dist_eq_norm]
    exact hda
  obtain ⟨η,hη,hfloor⟩ := moreauYosida_density_lower_of_rep Δ hρ hΔ
  have hlow : ∀ᶠ k in atTop, ∀ t, c ≤ d k t := by
    filter_upwards [htε.eventually (gt_mem_nhds hη)] with k hk
    obtain ⟨a,ha,hda⟩ := hfloor _ (hε k) hk _ (hx k)
    rw [hde k a ha]
    exact hda
  obtain ⟨K,hK,hres⟩ := groundResidual_compact n q hp2.le hp3 w hlam C
  let f := fun k => J (groundResidual (Γ k))
  obtain ⟨G,_,s,hs,hG⟩ := hK.tendsto_subseq (x:=f) (fun k => hres _ (hC k) (Γ k))
  let F := fun k => (1/2:ℝ) • (f k - A ρ)
  have hF : Tendsto (F ∘ s) atTop (𝓝 ((1/2:ℝ) • (G - A ρ))) :=
    (hG.sub_const _).const_smul _
  have htime : Tendsto (fun k => ε (s k)/2) atTop (𝓝 0) := by
    simpa using (htε.comp hs.tendsto_atTop).div_const 2
  have hlim := absorption_limit (hp:=hp) (ht:=ht) hp2 (v:=fun k => (v (s k)).val)
    htime (hdt.comp hs.tendsto_atTop) hc he hF
  have hsol : ∃ u, timesContinuous e u = (1/2:ℝ) • (G-A ρ) ∧
        Tendsto (fun k => (v (s k)).val) atTop (𝓝 u) := by
    apply hlim
    filter_upwards [hs.tendsto_atTop.eventually hlow] with k hk
    refine ⟨half_pos (hε _)|>.le,hk,U (s k),hU _,?_⟩
    change ∀ᵐ t ∂lebesgueTorus3, ε (s k)/2 * A (U (s k)).val t +
      d (s k) t * (U (s k)).val.toLp t = F (s k) t
    have hj : ⇑(f (s k)) = ⇑(groundResidual (Γ (s k))) := Lp.coeFn_ofExponentLEL hp3.le _
    filter_upwards [hEq (s k),hd (s k),Lp.coeFn_smul (1/2:ℝ) (f (s k)-A ρ),
      Lp.coeFn_sub (f (s k)) (A ρ)] with t h1 h2 h3 h4
    unfold F
    rw [hU,h2,h3,Pi.smul_apply,smul_eq_mul,h4,Pi.sub_apply,hj]
    exact h1.trans (by unfold A; ring)
  obtain ⟨u,hprod,hu⟩ := hsol
  obtain ⟨a,ha⟩ := potential_limit (hp:=hp) (ht:=ht) (v ∘ s) hu
  let L := Lp.ofExponentLEL (ν:=lebesgueTorus3) ℝ ℝ hp2.le
  have hL (b' : Lp ℝ p lebesgueTorus3) : L b' = toL2Lp b' hp2.le :=
    Lp.ext ((EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL hp2.le b')).trans
      ((Lp.memLp b').mono_exponent hp2.le).coeFn_toLp.symm)
  have htL : Tendsto (fun k => L (v (s k)).val) atTop (𝓝 (L b.val)) := by
    simp_rw [hL]
    exact htv.comp hs.tendsto_atTop
  have heq : L a.val = L b.val :=
    tendsto_nhds_unique ((L.continuous.tendsto _).comp (tendsto_subtype_rng.mp ha)) htL
  have hab : a = b := by
    apply Subtype.ext
    apply Lp.ext
    have he' := congrArg (fun y : Lp ℝ 2 lebesgueTorus3 => (y : Torus3 → ℝ)) heq
    simp only [L,Lp.coeFn_ofExponentLEL] at he'
    exact EventuallyEq.of_eq he'
  have hb : Tendsto (v ∘ s) atTop (𝓝 b) := hab ▸ ha
  refine ⟨s,hs,hb,fun Θ hΘ => ?_⟩
  have hub : b.val = u := tendsto_nhds_unique (tendsto_subtype_rng.mp hb) hu
  change Tendsto _ atTop (𝓝 (timesContinuous e b.val))
  rw [hub,hprod]
  refine hF.congr fun k => ?_
  change (1/2:ℝ) • (J (groundResidual (Γ (s k))) - A ρ) = _
  rw [groundResidual_congr (Γ (s k)) (Θ (s k)) ((hΓ _).trans (hΘ _).symm)]


theorem moreauYosida_rhs_converges_of_rep
    (n q : ℕ) (hp2 : (2:ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ ∈ DensityConeWPlus p hp2 hp3 (n+1))
    (b : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (Δ : PeriodicGroundStateEnsemble n q hp2.le hp3 b w lam hlam)
    (hΔ : groundEnsembleDensity Δ =ᵐ[lebesgueTorus3] ρ.toLp)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (htε : Tendsto ε atTop (𝓝 0))
    (v : ℕ → Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (x : ℕ → Lp ℝ 2 lebesgueTorus3)
    (hx : ∀ k y, moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) (ε k) (x k) ≤
      moreauYosidaFunctional n q w lam (toL2Lp ρ.toLp hp2.le) (ε k) y)
    (hv : ∀ k, ⇑(v k).val =ᵐ[lebesgueTorus3] (fun t => (x k t - ρ.toLp t) / ε k))
    {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C)
    (htv : Tendsto (fun k => toL2Lp (v k).val hp2.le) atTop (𝓝 (toL2Lp b.val hp2.le)))
    (Θ : ∀ k, PeriodicGroundStateEnsemble n q hp2.le hp3 (v k) w lam hlam)
    (hΘ : ∀ k, groundEnsembleDensity (Θ k) =ᵐ[lebesgueTorus3] x k) :
    letI : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
    letI : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ g : Lp ℝ p lebesgueTorus3, (⇑g =ᵐ[lebesgueTorus3] fun t => ρ.toLp t * b.val t) ∧
      Tendsto (fun k => (1/2:ℝ) • (Lp.ofExponentLEL ℝ ℝ hp3.le (groundResidual (Θ k)) -
        densityNegHalfLaplacian _ _ ρ)) atTop (𝓝 g) := by
  let : Fact (1 ≤ p) := ⟨one_le_two.trans hp2.le⟩
  let : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  refine ⟨timesContinuous (ρ.contRep hp2) b.val,?_,tendsto_of_subseq_tendsto fun l hl => ?_⟩
  · filter_upwards [timesContinuous_ae (ρ.contRep hp2) b.val,ρ.contRep_ae_eq hp2] with t h1 h2
    rw [h1,h2]
  obtain ⟨s,_,_,hs⟩ := strong_proximal_subsequence n q hp2 hp3 w hlam ρ hρ b Δ hΔ
    (ε ∘ l) (fun k => hε _) (htε.comp hl) (v ∘ l) (x ∘ l) (fun k => hx _) (fun k => hv _)
    (C:=C) (fun k => hC _) (htv.comp hl)
  exact ⟨s,hs (fun k => Θ (l k)) (fun k => hΘ _)⟩

theorem theorem_8B4_moreau_yosida_converges_of_rep
    (n q : ℕ) (hq : q = 1 ∨ q = 2) {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam)
    (hucp : ∀ v, HasPeriodicUniqueContinuation n q hp2 hp3 v w lam hlam)
    (ρ_star : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3))
    (hρ : ρ_star ∈ DensityConeWPlus p hp2 hp3 (n + 1))
    (v₀ : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3))
    (Γ₀ : PeriodicGroundStateEnsemble n q hp2.le hp3 v₀ w lam hlam)
    (hrep : groundEnsembleDensity Γ₀ =ᵐ[lebesgueTorus3] ρ_star.toLp) :
    let Represents (v : Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)) : Prop :=
      ∃ Γ : PeriodicGroundStateEnsemble n q (le_of_lt hp2) hp3 v w lam hlam,
        groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] (ρ_star.toLp : Torus3 → ℝ)
    (∃! v_star, Represents v_star) ∧
    ∀ v_star, Represents v_star →
      ∀ (v_of_ε : ∀ ε : ℝ, 0 < ε →
          Lp0Torus3 p (le_of_lt (lt_trans (by norm_num) hp2)) (ne_top_of_lt hp3)),
        (∀ ε (hε : 0 < ε), ∃ ρ_ε : Lp ℝ 2 lebesgueTorus3,
          (∀ σ, moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε ρ_ε ≤
            moreauYosidaFunctional n q w lam (toL2Lp ρ_star.toLp) ε σ) ∧
          ((v_of_ε ε hε).val : Torus3 → ℝ) =ᵐ[lebesgueTorus3]
            (fun x => ((ρ_ε : Torus3 → ℝ) x - (ρ_star.toLp : Torus3 → ℝ) x) / ε)) →
        Filter.Tendsto
          (fun ε : ℝ => if hε : 0 < ε then v_of_ε ε hε else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v_star) := by
  intro Represents
  refine ⟨⟨v₀,⟨Γ₀,hrep⟩,?_⟩,?_⟩
  · rintro v ⟨Γ,hΓ⟩
    exact representing_potential_unique_of_ucp (ρ:=ρ_star) hucp Γ Γ₀ hΓ hrep
  rintro b ⟨Δ,hΔ⟩ v hv
  choose x hx hu using hv
  let V := fun ε => if h : 0 < ε then v ε h else 0
  let f := fun ε => toL2Lp (V ε).val hp2.le
  have hz : ⇑(toL2Lp ρ_star.toLp hp2.le) =ᵐ[lebesgueTorus3] ρ_star.toLp :=
    ((Lp.memLp ρ_star.toLp).mono_exponent hp2.le).coeFn_toLp
  have ht := moreauYosida_L2_converges_of_rep (hucp b) Δ (hΔ.trans hz.symm) f (by
    intro ε h
    refine ⟨x ε h,hx ε h,?_⟩
    unfold f V
    rw [dite_eq_left h]
    exact potential_realization_L2 hp2.le hp3 _ ρ_star.toLp _ (hu ε h))
  obtain ⟨C,_,hC⟩ := theorem_8B4_moreau_yosida_bound_of_rep n q hq hp2 hp3 w hlam ρ_star
    hρ b Δ hΔ
  have hb (ε : ℝ) (h : 0 < ε) : ‖v ε h‖ ≤ C := by
    obtain ⟨u,he,hb'⟩ := hC ε h (x ε h) (hx ε h)
    have hEq : v ε h = u := Subtype.ext (Lp.ext ((hu ε h).trans he.symm))
    rwa [hEq]
  change Tendsto V (𝓝[>] 0) (𝓝 b)
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hn.eventually self_mem_nhdsWithin)
  let s := fun k => N+k
  let t := ns ∘ s
  have hpos (k) : 0 < t k := hN _ (Nat.le_add_right N k)
  have hs : Tendsto s atTop atTop := (show StrictMono s from
    fun _ _ h => Nat.add_lt_add_left h N).tendsto_atTop
  have ht' : Tendsto t atTop (𝓝 0) := (hn.comp hs).mono_right nhdsWithin_le_nhds
  have hl : Tendsto (fun k => toL2Lp (v (t k) (hpos k)).val hp2.le) atTop
      (𝓝 (toL2Lp b.val hp2.le)) := by
    refine (ht.comp (hn.comp hs)).congr fun k => ?_
    change toL2Lp (V (t k)).val hp2.le = _
    unfold V
    rw [dite_eq_left (hpos k)]
  obtain ⟨φ,_,hφ,_⟩ := strong_proximal_subsequence n q hp2 hp3 w hlam ρ_star hρ b Δ hΔ t hpos ht'
    (fun k => v (t k) (hpos k)) (fun k => x (t k) (hpos k))
    (fun k => hx _ _) (fun k => hu _ _) (C:=C) (fun k => hb _ _) hl
  refine ⟨s ∘ φ,hφ.congr fun k => ?_⟩
  change v (t (φ k)) (hpos (φ k)) = V (t (φ k))
  unfold V
  rw [dite_eq_left (hpos _)]

end StrongLimit

section EndpointRegularity
local instance : Fact ((1:ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- The endpoint estimate is independent of any higher potential norm. -/
theorem groundEnsemble_uniform_density_H2 (n q : ℕ) (w : AdmissiblePairInteraction)
    {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    ∃ C : ℝ, ∀ (v : Lp0Torus3 2 (by norm_num) (by norm_num)), ‖v‖ ≤ R →
      ∀ Γ : PeriodicGroundStateEnsemble n q (p:=2) le_rfl (by norm_num) v w lam hlam,
        ‖groundEnsembleDensityW2p Γ‖ ≤ C := by
  let hp : (1:ℝ≥0∞)<2 := by norm_num
  let ht : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  let hp3 : (2:ℝ≥0∞)<3 := by norm_num
  let L := negHalfLaplacianCLE hp ht
  let J := Lp.ofExponentLEL (ν:=lebesgueTorus3) ℝ ℝ hp3.le
  let c : PeriodicW2p 2 hp ht := constW2p (((n+1:ℕ):ℝ)/torusVol)
  obtain ⟨M,_,hM⟩ := groundResidual_uniform_bound n q le_rfl hp3 w hlam R
  obtain ⟨B,hB,hD⟩ := groundEnsemble_uniform_density_bound n q le_rfl hp3 w hlam R
  refine ⟨‖L.symm.toContinuousLinearMap‖*(‖J‖*M+2*B*R) + ‖c‖,fun v hv Γ => ?_⟩
  let ρ := groundEnsembleDensityW2p Γ
  let A := densityNegHalfLaplacian hp ht
  have hd : groundEnsembleDensity Γ =ᵐ[lebesgueTorus3] ρ.toLp :=
    (groundEnsembleDensityW2p_ae_eq Γ).symm
  have hV : toL2Lp v.val le_rfl = v.val := Lp.ext ((Lp.memLp v.val).mono_exponent le_rfl).coeFn_toLp
  have hA : ‖A ρ‖ ≤ ‖J‖ * M + 2*B*R := by
    have hT : ‖A ρ‖ ≤ 1*‖J (groundResidual Γ)‖ + (2*B)*‖v.val‖ := by
      refine Lp.norm_le_add_of_ae_norm_le zero_le_one (by positivity) ?_
      have hj : ⇑(J (groundResidual Γ)) = ⇑(groundResidual Γ) := Lp.coeFn_ofExponentLEL hp3.le _
      filter_upwards [groundResidual_identity Γ hd,hd,hD v hv Γ] with x he hx hb
      change groundResidual Γ x = A ρ x + 2*v.val x * ρ.toLp x at he
      rw [hj,one_mul,show A ρ x = groundResidual Γ x - 2*v.val x * ρ.toLp x by linarith only [he]]
      refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← hx,mul_right_comm]
      gcongr
    rw [one_mul] at hT
    exact hT.trans (add_le_add ((J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM v (by rw [hV]; exact hv) Γ) J.opNorm_nonneg))
        (mul_le_mul_of_nonneg_left hv (by positivity)))
  let E := periodicGroundEnergy (n+1) q (toL2Lp v.val le_rfl) w.pot lam
  let g := ∑' i, Γ.weight i • eigenstateDensitySource (n:=n) (q:=q) le_rfl hp3 v w lam hlam
    E (Γ.stateH2 i) (Γ.is_ground_eigen i)
  have ha : A ρ = g.val := densityNegHalfLaplacian_reconstruction (hp:=hp) g _
  change ‖(L.symm g).val + c‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add_left
    ((L.symm.toContinuousLinearMap.le_opNorm g).trans
      (mul_le_mul_of_nonneg_left (show ‖g.val‖ ≤ _ from (congrArg norm ha.symm).le.trans hA) (norm_nonneg _))) _)

end EndpointRegularity

end FormalChemPDE.Periodic
