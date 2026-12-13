module

public import FormalChemPDE.FeynmanKac.TrotterSemigroupLimit
public import FormalChemPDE.Periodic.Theorem8BHelpers
import all FormalChemPDE.Periodic.Theorem8BHelpers
import all FormalChemPDE.Periodic.PeriodicManyBody
import all FormalChemPDE.Periodic.Theorem8A

@[expose] public section

noncomputable section
namespace FormalChemPDE.FeynmanKac

open FormalChemPDE.Periodic MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

set_option maxHeartbeats 1200000

local notation "Ω" => Torus3N 2
local notation "μ" => lebesgueTorus3N 2
local notation "𝓗" => L2ScalarTorus2
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)

/-! The real cone of the scalar space and the Perron–Frobenius argument. -/

private def InCone (f : 𝓗) : Prop :=
  ∀ᵐ X ∂μ, (f X).im = 0 ∧ 0 ≤ (f X).re

private def mass (f : 𝓗) : ℝ := ∫ X, (f X).re ∂μ

private theorem mass_pos {f : 𝓗} (hf : InCone f) (hne : f ≠ 0) : 0 < mass f := by
  have h : (0 : Ω → ℝ) ≤ᵐ[μ] fun X => (f X).re := hf.mono fun _ hx => hx.2
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) fun he => hne ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae h
    ((Lp.memLp f).integrable (by norm_num)).re).mp he.symm
  apply Lp.ext
  filter_upwards [hf,hz,Lp.coeFn_zero ℂ 2 μ] with X hx hr h0
  rw [h0]
  exact Complex.ext hr hx.1

private theorem split_sign {u : 𝓗} (hu : ∀ᵐ X ∂μ, (u X).im = 0) :
    ∃ a b : 𝓗, InCone a ∧ InCone b ∧ u = a - b ∧ ‖a + b‖ = ‖u‖ := by
  let s := {X | 0 ≤ (u X).re}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (Complex.measurable_re.comp (Lp.stronglyMeasurable u).measurable)
  have ha := (Lp.memLp u).indicator hs.nullMeasurableSet
  have hb := (Lp.memLp u).neg.indicator hs.compl.nullMeasurableSet
  let a := ha.toLp _
  let b := hb.toLp _
  have h : ∀ᵐ X ∂μ, (a X = u X ∧ b X = 0 ∧ 0 ≤ (u X).re) ∨
      (a X = 0 ∧ b X = -u X ∧ (u X).re ≤ 0) := by
    filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with X h1 h2
    by_cases hx : X ∈ s
    · exact Or.inl ⟨h1.trans (Set.indicator_of_mem hx _),
        h2.trans (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx) _),hx⟩
    · exact Or.inr ⟨h1.trans (Set.indicator_of_notMem hx _),
        h2.trans (Set.indicator_of_mem (Set.mem_compl hx) _),le_of_not_ge hx⟩
  refine ⟨a,b,?_,?_,Lp.ext ?_,?_⟩
  · filter_upwards [h,hu] with X hx hi
    rcases hx with ⟨h1,_,h3⟩ | ⟨h1,_,_⟩
    · simp [h1,hi,h3]
    · simp [h1]
  · filter_upwards [h,hu] with X hx hi
    rcases hx with ⟨_,h2,_⟩ | ⟨_,h2,h3⟩
    · simp [h2]
    · simp [h2,hi,h3]
  · filter_upwards [h,Lp.coeFn_sub a b] with X hx he
    rw [he]
    rcases hx with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩ <;> simp [h1,h2]
  · apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (a+b)) (Lp.aestronglyMeasurable u)
    filter_upwards [h,Lp.coeFn_add a b] with X hx he
    rw [he]
    rcases hx with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩ <;> simp [h1,h2]

section Perron

variable {S : 𝓗 →L[ℂ] 𝓗} {r c : ℝ}

private def Improves (S : 𝓗 →L[ℂ] 𝓗) (c : ℝ) : Prop :=
  ∀ f g : 𝓗, InCone f → InCone g → c * mass g * mass f ≤ (⟪g,S f⟫_ℂ).re

private theorem fixed_sign (hs : IsSelfAdjoint S) (hc : 0 < c) (hi : Improves S c)
    (hr : ∀ f : 𝓗, (⟪f,S f⟫_ℂ).re ≤ r * ‖f‖^2)
    {u : 𝓗} (hu : ∀ᵐ X ∂μ, (u X).im = 0) (he : S u = (r : ℂ) • u) :
    InCone u ∨ InCone (-u) := by
  obtain ⟨a,b,ha,hb,hsub,hn⟩ := split_sign hu
  have eq : (⟪u,S u⟫_ℂ).re = r * ‖u‖^2 := by
    rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change ((r : ℂ) * (↑‖u‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have hle := hr (a+b)
  rw [hn,← eq,hsub] at hle
  have hsym : (⟪b,S a⟫_ℂ).re = (⟪a,S b⟫_ℂ).re := by
    have e : ⟪S a,b⟫_ℂ = ⟪a,S b⟫_ℂ := hs.isSymmetric a b
    rw [← e]
    exact inner_re_symm (𝕜 := ℂ) b (S a)
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re,hsym] at hle
  by_cases h₁ : a = 0
  · right
    simpa [hsub,h₁] using hb
  by_cases h₂ : b = 0
  · left
    simpa [hsub,h₂] using ha
  have hpos := (mul_pos (mul_pos hc (mass_pos ha h₁)) (mass_pos hb h₂)).trans_le (hi b a hb ha)
  linarith only [hle,hpos]

private theorem cone_lower (hi : Improves S c) {u : 𝓗} (hu : InCone u) :
    ∀ᵐ X ∂μ, c * mass u ≤ (S u X).re := by
  have hInt := (Lp.memLp (S u)).integrable (by norm_num)
  refine ae_le_of_forall_setIntegral_le (integrable_const _) hInt.re ?_
  intro s hs hfin
  let g : 𝓗 := indicatorConstLp 2 hs hfin.ne (1 : ℂ)
  have hg : ⇑g =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hcone : InCone g := by
    filter_upwards [hg] with X hx
    by_cases h : X ∈ s <;> simp [hx,h]
  have hmass : mass g = (μ).real s := by
    calc
      _ = ∫ X, s.indicator (fun _ => (1 : ℝ)) X ∂μ := by
        apply integral_congr_ae
        filter_upwards [hg] with X hx
        by_cases h : X ∈ s <;> simp [hx,h]
      _ = _ := by rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  have h := hi u g hu hcone
  rw [hmass,L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ (S u) hs 1 hfin.ne] at h
  simp only [RCLike.inner_apply,map_one,mul_one] at h
  have er : (∫ X in s, (S u X).re ∂μ) = (∫ X in s, S u X ∂μ).re :=
    integral_re hInt.integrableOn
  rw [setIntegral_const,smul_eq_mul,er]
  exact (by ring : (μ).real s * (c * mass u) = c * (μ).real s * mass u).trans_le h

private theorem real_parts (hs : ∀ x, S (star x) = star (S x))
    {x : 𝓗} (hx : S x = (r : ℂ) • x) :
    ∃ a b : 𝓗, x = a + Complex.I • b ∧
      (∀ᵐ X ∂μ, (a X).im = 0) ∧ (∀ᵐ X ∂μ, (b X).im = 0) ∧
      S a = (r : ℂ) • a ∧ S b = (r : ℂ) • b := by
  let a := (2 : ℂ)⁻¹ • (x + star x)
  let b := (-Complex.I / 2) • (x - star x)
  have hxs : S (star x) = (r : ℂ) • star x := by
    rw [hs,hx]
    apply Lp.ext
    filter_upwards [Lp.coeFn_star ((r : ℂ) • x),Lp.coeFn_smul (r : ℂ) x,
      Lp.coeFn_smul (r : ℂ) (star x),Lp.coeFn_star x] with X h1 h2 h3 h4
    rw [h1,h3,Pi.star_apply,Pi.smul_apply,h2,h4,Pi.smul_apply,Pi.star_apply]
    simp
  refine ⟨a,b,?_,?_,?_,?_,?_⟩
  · unfold a b
    rw [smul_smul,mul_div_assoc',mul_neg,Complex.I_mul_I]
    module
  · filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (x + star x),Lp.coeFn_add x (star x),
      Lp.coeFn_star x] with X h1 h2 h3
    rw [h1,Pi.smul_apply,h2,Pi.add_apply,h3,Pi.star_apply]
    norm_num [Complex.star_def]
  · filter_upwards [Lp.coeFn_smul (-Complex.I / 2) (x - star x),Lp.coeFn_sub x (star x),
      Lp.coeFn_star x] with X h1 h2 h3
    rw [h1,Pi.smul_apply,h2,Pi.sub_apply,h3,Pi.star_apply]
    norm_num [Complex.star_def]
  · simp only [a,map_smul,map_add,hx,hxs]
    module
  · simp only [b,map_smul,map_sub,hx,hxs]
    module

private theorem positive_vector (hs : IsSelfAdjoint S) (hc : 0 < c) (hi : Improves S c)
    (hr : ∀ f : 𝓗, (⟪f,S f⟫_ℂ).re ≤ r * ‖f‖^2)
    (hstar : ∀ x, S (star x) = star (S x))
    {x : 𝓗} (hn : ‖x‖ = 1) (hx : S x = (r : ℂ) • x) :
    ∃ u : 𝓗, ‖u‖ = 1 ∧ InCone u ∧ S u = (r : ℂ) • u := by
  obtain ⟨a,b,hab,ha,hb,ea,eb⟩ := real_parts hstar hx
  obtain ⟨y,hy,hnz,ey⟩ : ∃ y : 𝓗, (∀ᵐ X ∂μ, (y X).im = 0) ∧ y ≠ 0 ∧ S y = (r : ℂ) • y := by
    by_cases h : a = 0
    · refine ⟨b,hb,?_,eb⟩
      intro h'
      simp [hab,h,h'] at hn
    exact ⟨a,ha,h,ea⟩
  let t := (↑‖y‖ : ℂ)⁻¹
  have hu : ∀ᵐ X ∂μ, ((t • y : 𝓗) X).im = 0 := by
    filter_upwards [hy,Lp.coeFn_smul t y] with X h1 h2
    rw [h2,Pi.smul_apply,smul_eq_mul]
    simp [t,← Complex.ofReal_inv,h1]
  have en : ‖t • y‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]
  have eu : S (t • y) = (r : ℂ) • (t • y) := by rw [map_smul,ey,smul_comm]
  rcases fixed_sign hs hc hi hr hu eu with h | h
  · exact ⟨_,en,h,eu⟩
  · exact ⟨_,(norm_neg _).trans en,h,by rw [map_neg,eu,smul_neg]⟩

/-- Project off the positive vector in the real Hilbert space. Either sign of a
nonzero residual would pair strictly positively with the heat flow of that vector. -/
private theorem simple_real (hs : IsSelfAdjoint S) (hc : 0 < c) (hi : Improves S c)
    (hr : ∀ f : 𝓗, (⟪f,S f⟫_ℂ).re ≤ r * ‖f‖^2)
    {u : 𝓗} (hn : ‖u‖ = 1) (hu : InCone u) (eu : S u = (r : ℂ) • u)
    {x : 𝓗} (hx : ∀ᵐ X ∂μ, (x X).im = 0) (ex : S x = (r : ℂ) • x) :
    ∃ z : ℂ, x = z • u := by
  let t := (⟪u,x⟫_ℂ).re
  let y := x - (t : ℂ) • u
  have hy : ∀ᵐ X ∂μ, (y X).im = 0 := by
    filter_upwards [hx,hu,Lp.coeFn_sub x ((t : ℂ) • u),Lp.coeFn_smul (t : ℂ) u]
      with X h1 h2 h3 h4
    rw [h3,Pi.sub_apply,h4,Pi.smul_apply,smul_eq_mul]
    simp [h1,h2.1]
  have ey : S y = (r : ℂ) • y := by
    unfold y
    rw [map_sub,map_smul,eu,ex,smul_sub,smul_comm (t : ℂ)]
  have ho : (⟪y,S u⟫_ℂ).re = 0 := by
    have h : (⟪y,u⟫_ℂ).re = 0 := by
      refine (inner_re_symm (𝕜 := ℂ) y u).trans ?_
      rw [show ⟪u,y⟫_ℂ = ⟪u,x⟫_ℂ - (t : ℂ) * ⟪u,u⟫_ℂ by
        rw [show y = x - (t : ℂ) • u from rfl,inner_sub_right,inner_smul_right],
        inner_self_eq_norm_sq_to_K,hn]
      simp [t]
    rw [eu,inner_smul_right,Complex.mul_re,h]
    simp
  have hmass := mass_pos hu (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hzero (z : 𝓗) (hz : InCone z) (he : (⟪z,S u⟫_ℂ).re = 0) : z = 0 := by
    by_contra hne
    exact ((mul_pos (mul_pos hc (mass_pos hz hne)) hmass).trans_le (hi u z hu hz)).ne he.symm
  refine ⟨t,sub_eq_zero.mp ?_⟩
  rcases fixed_sign hs hc hi hr hy ey with h | h
  · exact hzero y h ho
  · exact neg_eq_zero.mp (hzero (-y) h (by rw [inner_neg_left,Complex.neg_re,ho,neg_zero]))

private theorem simple_complex (hs : IsSelfAdjoint S) (hc : 0 < c) (hi : Improves S c)
    (hr : ∀ f : 𝓗, (⟪f,S f⟫_ℂ).re ≤ r * ‖f‖^2)
    (hstar : ∀ x, S (star x) = star (S x))
    {u : 𝓗} (hn : ‖u‖ = 1) (hu : InCone u) (eu : S u = (r : ℂ) • u)
    {x : 𝓗} (hx : S x = (r : ℂ) • x) : ∃ z : ℂ, x = z • u := by
  obtain ⟨a,b,hab,ha,hb,ea,eb⟩ := real_parts hstar hx
  obtain ⟨s,hsa⟩ := simple_real hs hc hi hr hn hu eu ha ea
  obtain ⟨t,htb⟩ := simple_real hs hc hi hr hn hu eu hb eb
  exact ⟨s + Complex.I * t,by rw [hab,hsa,htb,add_smul,mul_smul]⟩

end Perron

/-! Exchange symmetry. The kinetic graph is transported through a constant
spin tensor, so the spin permutation theorem applies without any spin sign. -/

private def exchange : Ω ≃ᵐ Ω :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => Torus3) (τ).symm

private theorem exchange_apply (X : Ω) : exchange X = X ∘ τ := by
  funext i
  simpa only [exchange,Function.comp_apply,Equiv.symm_apply_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Torus3) (τ).symm X (τ i)

private theorem exchange_preserving : MeasurePreserving exchange μ μ :=
  measurePreserving_piCongrLeft (fun _ => lebesgueTorus3) (τ).symm

private def swapL2 : 𝓗 →ₗᵢ[ℂ] 𝓗 :=
  Lp.compMeasurePreservingₗᵢ ℂ exchange exchange_preserving

private theorem swapL2_ae (u : 𝓗) : ∀ᵐ X ∂μ, swapL2 u X = u (exchange X) :=
  Lp.coeFn_compMeasurePreserving u exchange_preserving

private theorem swap_kinetic {x y : 𝓗} (h : (x,y) ∈ scalarTwoBodyKinetic.graph) :
    (swapL2 x,swapL2 y) ∈ scalarTwoBodyKinetic.graph := by
  let s : SpinSpace 2 2 := WithLp.toLp 2 fun _ => (1 : ℂ)
  let P := torusPermL2 ℂ (q := 2) τ
  have eq (u : 𝓗) : spinProjection id (P (tensorSpin s u)) = swapL2 u := by
    apply Lp.ext
    filter_upwards [spinProjection_ae id (P (tensorSpin s u)),
      permute_spin_coordinates_ae (tensorSpin s u) τ,
      exchange_preserving.quasiMeasurePreserving.ae (tensorSpin_ae s u),
      swapL2_ae u] with X h1 h2 h3 h4
    rw [h1,h2,h4,← exchange_apply,h3,PiLp.smul_apply]
    exact mul_one _
  rw [← eq,← eq]
  have hg := tensorSpin_kinetic s h
  let T := spinKinetic 2 2
  let z : T.domain := ⟨_,LinearPMap.mem_domain_of_mem_graph hg⟩
  have hz : T z = tensorSpin s y := T.mem_graph_snd_inj (T.mem_graph z) hg rfl
  have hp : (P (tensorSpin s x),P (tensorSpin s y)) ∈ T.graph := by
    rw [← hz]
    exact spinKinetic_perm_graph τ z
  let t : T.domain := ⟨_,LinearPMap.mem_domain_of_mem_graph hp⟩
  have ht : T t = P (tensorSpin s y) := T.mem_graph_snd_inj (T.mem_graph t) hp rfl
  rw [← ht]
  exact spinProjection_kinetic id t

section Hamiltonian

variable {p : ℝ≥0∞} {hp2 : (2 : ℝ≥0∞) < p} {hp3 : p < 3}
  {v : Lp0Torus3 p (le_trans (by norm_num) hp2.le) (ne_top_of_lt hp3)}
  {w : AdmissiblePairInteraction} {lam : ℝ} {hlam : 0 ≤ lam}

private theorem swap_graph {x y : 𝓗}
    (h : (x,y) ∈ (periodicScalarTwoBodyHamiltonian hp2.le hp3 v w lam hlam).graph) :
    (swapL2 x,swapL2 y) ∈ (periodicScalarTwoBodyHamiltonian hp2.le hp3 v w lam hlam).graph := by
  rw [periodicScalarTwoBodyHamiltonian,graph_add_iff] at h ⊢
  obtain ⟨a,b,ha,hb,hab⟩ := h
  refine ⟨swapL2 a,swapL2 b,swap_kinetic ha,?_,by rw [← map_add,hab]⟩
  rw [potentialMultiplication_graph] at hb ⊢
  filter_upwards [swapL2_ae b,swapL2_ae x,exchange_preserving.quasiMeasurePreserving.ae hb]
    with X h1 h2 h3
  rw [h1,h2,h3,exchange_apply,configurationPotential_perm _ _ w.even]

/-- The nonzero integral fixes the phase of a simple eigenvector under exchange. -/
private theorem exchange_invariant {u : 𝓗} (hu : InCone u) (hne : u ≠ 0)
    {z : ℂ} (hz : swapL2 u = z • u) : ∀ᵐ X ∂μ, u (X ∘ τ) = u X := by
  have hInt := (Lp.memLp u).integrable (by norm_num)
  have hne' : (∫ X, u X ∂μ) ≠ 0 := by
    have h : mass u = (∫ X, u X ∂μ).re := integral_re hInt
    intro he
    have hpos := mass_pos hu hne
    rw [h,he,Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have h : (∫ X, u X ∂μ) = z * ∫ X, u X ∂μ := by
    calc
      _ = ∫ X, u (exchange X) ∂μ := (exchange_preserving.integral_comp' u).symm
      _ = ∫ X, z * u X ∂μ := by
        apply integral_congr_ae
        have hswap := swapL2_ae u
        rw [hz] at hswap
        filter_upwards [hswap,Lp.coeFn_smul z u] with X h1 h2 using h1.symm.trans h2
      _ = _ := integral_const_mul _ _
  have hz1 : z = 1 := mul_right_cancel₀ hne' (h.symm.trans (one_mul _).symm)
  rw [hz1,one_smul] at hz
  filter_upwards [swapL2_ae u] with X hX
  rw [hz,exchange_apply] at hX
  exact hX.symm

/-! Density regularity and a uniform lower bound on the continuous representative. -/

private theorem marginal_lower {u : 𝓗} {η : ℝ} (hη : 0 < η)
    (hu : ∀ᵐ X ∂μ, η ≤ (u X).re) :
    ∀ᵐ x ∂lebesgueTorus3, 2 * torusVol * η^2 ≤ scalarTwoBodyDensity u x := by
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hm := (measurePreserving_torusSplit (n := 1) 0).symm
  have hvol : (lebesgueTorus3N 1).real Set.univ = torusVol := by
    simp [measureReal_def,lebesgueTorus3N_eq_smul_haarTorus3N,torusVol_pos.le]
  filter_upwards [Measure.ae_ae_of_ae_prod (hm.quasiMeasurePreserving.ae hu),
    (hm.integrable_comp_of_integrable hsq).prod_right_ae] with x hx hInt
  rw [scalarTwoBodyDensity,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = ∫ _ : Torus3N 1, η^2 ∂lebesgueTorus3N 1 := by
      rw [integral_const,hvol,smul_eq_mul]
    _ ≤ _ := integral_mono_ae (integrable_const _) hInt (by
      filter_upwards [hx] with Y hY
      exact pow_le_pow_left₀ hη.le (hY.trans (Complex.re_le_norm _)) 2)

private theorem continuous_lower {d : C(Torus3,ℝ)} {b : ℝ}
    (h : ∀ᵐ x ∂lebesgueTorus3, b ≤ d x) : b ≤ sInf (Set.range d) := by
  let : lebesgueTorus3.IsOpenPosMeasure := by
    change lebesgueTorus3CZ.IsOpenPosMeasure
    rw [← volume_eq_lebesgueTorus3CZ]
    infer_instance
  have hc : IsClosed {x | b ≤ d x} := isClosed_le continuous_const d.continuous
  have he : {x | b ≤ d x} = Set.univ := by
    apply (hc.ae_eq_univ_iff_eq («μ» := lebesgueTorus3)).mp
    filter_upwards [h] with x hx
    exact ⟨fun _ => Set.mem_univ _,fun _ => hx⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x,rfl⟩
  exact Set.eq_univ_iff_forall.mp he x

local instance (priority := 4000) l2AsAddGroup (m q : ℕ) : AddCommGroup (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).normedAddCommGroup.toAddCommGroup

local instance (priority := 4000) l2AsModule (m q : ℕ) : Module ℂ (L2AsTorus m q) :=
  (antisymmetricL2TorusSubspace ℂ m q).toSubmodule.module

private theorem graph_density {n q : ℕ} {x : L2AsTorus (n+1) q} {E : ℝ}
    (hx : (x,(E : ℂ) • x) ∈ (periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam).graph) :
    ∃ ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      (ρ.toLp : Torus3 → ℝ) =ᵐ[lebesgueTorus3] periodicDensity (n := n) (q := q) x := by
  let H := periodicHamiltonian (n+1) q hp2.le hp3 v w lam hlam
  have hxD := LinearPMap.mem_domain_of_mem_graph hx
  have hr : x ∈ (H2AsTorus.toL2As (N := n+1) (q := q)).toLinearMap.range :=
    (periodicHamiltonian_domain_eq_H2As hp2.le hp3 v w lam hlam (n+1) q).le hxD
  obtain ⟨φ,hφ⟩ := hr
  change H2AsTorus.toL2As (N := n+1) (q := q) φ = x at hφ
  subst x
  exact eigenstate_density_mem_PeriodicW2p (n := n) (q := q) hp2.le hp3 v w lam hlam E φ
    ⟨hxD,H.mem_graph_snd_inj (H.mem_graph ⟨_,hxD⟩) hx rfl⟩

private theorem singlet_density {u : 𝓗} {E η : ℝ} (hη : 0 < η)
    (hu : ∀ᵐ X ∂μ, η ≤ (u X).re) (hf : ∀ᵐ X ∂μ, u (X ∘ τ) = u X)
    (hg : (u,(E : ℂ) • u) ∈ (periodicScalarTwoBodyHamiltonian hp2.le hp3 v w lam hlam).graph) :
    ∃ ρ : PeriodicW2p p (lt_trans (by norm_num) hp2) (ne_top_of_lt hp3),
      scalarTwoBodyDensity u =ᵐ[lebesgueTorus3] (ρ.toLp : Torus3 → ℝ) ∧
      0 < sInf (Set.range (ρ.contRep hp2)) := by
  have hx := singlet_graph (hp2 := hp2.le) (hp3 := hp3) (v := v) (w := w) (lam := lam)
    (hlam := hlam) (u := u) (E := E) hf hg
  obtain ⟨ρ,hρ⟩ := graph_density (hp2 := hp2) (hp3 := hp3) (v := v) (w := w)
    (lam := lam) (hlam := hlam) (n := 1) (q := 2) (E := E) hx
  have hd := hρ.trans (singlet_norm_density (u := u) hf).2
  refine ⟨ρ,hd.symm,lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) torusVol_pos) (sq_pos_of_pos hη))
    (continuous_lower ?_)⟩
  filter_upwards [(ρ.contRep_ae_eq hp2).trans hd,marginal_lower hη hu] with t ht hb
  exact hb.trans_eq ht.symm

end Hamiltonian

/-- The two-body scalar ground state is simple, exchange invariant and has
strictly positive continuous density for every admissible interaction. -/
theorem hasStrictPositivitySingletGroundState_unconditional
    {p : ℝ≥0∞} (hp2 : (2 : ℝ≥0∞) < p) (hp3 : p < 3)
    (w : AdmissiblePairInteraction) {lam : ℝ} (hlam : 0 ≤ lam) :
    FormalChemPDE.Periodic.HasStrictPositivitySingletGroundState hp2 hp3 w lam hlam := by
  intro v
  let A := periodicScalarTwoBodyHamiltonian hp2.le hp3 v w lam hlam
  let S := scalarTwoBodySemigroup hp2.le hp3 v w lam hlam 1
  obtain ⟨E,x,⟨hn,hl,ex⟩,hbound,_⟩ := scalarTwoBodySemigroup_ground hp2.le hp3 v w lam hlam
  have eig := scalarTwoBodySemigroup_eigen hp2.le hp3 v w lam hlam
  have hs : IsSelfAdjoint S := (scalarSpectralDecomp hp2.le hp3 v w lam hlam).semigroup_selfAdjoint 1
  have hstar := scalarTwoBodySemigroup_star hp2.le hp3 v w lam hlam
  obtain ⟨c,hc,hi⟩ := scalarTwoBodySemigroup_positivity_improving hp2 hp3 v w hlam
  have hx : S (x : 𝓗) = (Real.exp (-E) : ℂ) • (x : 𝓗) :=
    (eig _ E).mpr (A.mem_graph_iff.mpr ⟨x,rfl,ex⟩)
  obtain ⟨u,hnorm,hu,eu⟩ := positive_vector hs hc hi hbound hstar hn hx
  have hg := (eig u E).mp eu
  have hne := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hsimple (y : 𝓗) (hy : (y,(E : ℂ) • y) ∈ A.graph) : ∃ z : ℂ, y = z • u :=
    simple_complex hs hc hi hbound hstar hnorm hu eu ((eig y E).mpr hy)
  have hswap := swap_graph (hp2 := hp2) (hp3 := hp3) (v := v) (w := w)
    (lam := lam) (hlam := hlam) hg
  rw [map_smul] at hswap
  obtain ⟨z,hz⟩ := hsimple _ hswap
  have hf := exchange_invariant hu hne hz
  let η := c * mass u / Real.exp (-E)
  have hη : 0 < η := div_pos (mul_pos hc (mass_pos hu hne)) (Real.exp_pos _)
  have huη : ∀ᵐ X ∂μ, η ≤ (u X).re := by
    have hlow := cone_lower (S := S) (c := c) hi hu
    rw [eu] at hlow
    filter_upwards [hlow,Lp.coeFn_smul (Real.exp (-E) : ℂ) u] with X he hsm
    rw [hsm,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,mul_comm (Real.exp (-E))] at he
    exact (div_le_iff₀ (Real.exp_pos _)).mpr he
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  obtain ⟨ψ,hψ⟩ := (periodicScalarTwoBodyHamiltonian_domain_eq_H2 hp2.le hp3 v w lam hlam u).mp hd
  refine ⟨E,ψ,?_⟩
  rw [hψ]
  refine ⟨hnorm,hl,⟨hd,A.mem_graph_snd_inj (A.mem_graph ⟨u,hd⟩) hg rfl⟩,?_,hf,?_⟩
  · intro y hy
    exact hsimple y (A.mem_graph_iff.mpr ⟨y,rfl,hy⟩)
  · exact singlet_density (hp2 := hp2) (hp3 := hp3) (v := v) (w := w)
      (lam := lam) (hlam := hlam) (E := E) hη huη hf hg

end FormalChemPDE.FeynmanKac
