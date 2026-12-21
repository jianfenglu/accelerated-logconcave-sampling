import ColdStartV13.GainSkewUniform
import ColdStartV13.GainFrozenParameter

/-! The exact source scalar skew clock, now jointly C¹ and Borel
in the external center and both Gaussian starting coordinates. -/
namespace ColdStartV13.GainJointSkewFlow

open ColdStartV13.GainTriangularC1 ColdStartV13.GainSkewUniform ColdStartV13.GainFrozenParameter
open ColdStartV13.GainActualForwardClock ColdStartV13.GainSkewFlow
open ColdStartV13.GainSkewScalar ColdStartV13.GainSkewRegularity
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution ColdStartV13.CurvatureBridge ColdStartV13.GainFieldLipschitz
open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal

open private trajectories_eq from ColdStartV13.GainGlobal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smul_lipschitz {D : Type*} [PseudoMetricSpace D] {f : D→E} {K : NNReal}
    (h : LipschitzWith K f) (c : ℝ) : LipschitzWith (‖c‖₊*K) (fun x => c • f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,← smul_sub,norm_smul,NNReal.coe_mul,mul_assoc]
  have hh := h.dist_le_mul x y
  rw [dist_eq_norm] at hh
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg c)

private theorem static_meanForce_contDiff {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (ℓ : ℝ) (hℓ : 0<ℓ) :
    let F := scaledPotential U a
    ContDiff ℝ 1 (meanForce (gibbs F) F ℓ) := by
  intro F
  let μ := gibbs F
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hF : ContDiff ℝ 1 F := hU.comp ((contDiff_const (c:=Real.sqrt a)).smul contDiff_id)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let a₀ : NNReal := ⟨a,ha.le⟩
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have he : meanForce μ F ℓ = gradient (smoothedPotential μ ℓ) :=
    funext (meanForce_eq_gradient_smoothed hF hFL hZ hℓ)
  rw [he]
  change ContDiff ℝ 1 ((toDual ℝ E).symm ∘ fderiv ℝ (smoothedPotential μ ℓ))
  exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    ((smoothedPotential_contDiff μ hℓ).fderiv_right (m:=1) (by norm_num))

set_option maxHeartbeats 1000000 in
/-- Original normalized C¹,¹ prior, actual scalar gain and actual skew
velocity. The external center is passed as a frozen state through a
single deterministic autonomous flow; the Gaussian law remains
preserved at every fiber, with no measurable-choice assumption. -/
theorem v13_joint_scalar_skew_flow {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (δ : ℝ) (hδ : 0<δ) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ A : E×E→ℝ→E, ∃ φ : E→E≃E,
      (∀ x w, φ x w=A (x,w) s) ∧
      (∀ p, A p 0=p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      let V := fun y : E×(E×E) => δ • (jointM φ (y.1,y.2.1) y.2.2,
        meanForce μ F r y.1-axisForce μ F r y.1 s (φ y.1 y.2.1))
      ∃ Ψ : ℝ→E→(E×E)→(E×E),
        (∀ x z, Ψ 0 x z=z) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ x z, HasDerivAt (fun u => Ψ u x z) (V (x,Ψ t x z)) t) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ContDiff ℝ 1 (Function.uncurry (Ψ t))) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ x, Measure.map (Ψ t x) Γ=Γ) := by
  intro F μ Γ
  obtain ⟨A,hA,hAC,⟨K,hK⟩,hFiber⟩ :=
    v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  have hS : s∈Icc 0 s := right_mem_Icc.mpr hs.le
  choose φ hφ _ hφinv _ _ _ using hFiber s hS
  have hPalm : ContDiff ℝ 2 (fun y : E×E => φ y.1 y.2) := by
    simpa only [hφ] using hAC s hS
  have hAL : LipschitzWith K (fun y : E×E => φ y.1 y.2) := by
    simpa only [hφ] using hK s hS
  have hInvD (x : E) : Differentiable ℝ (φ x).symm := (hφinv x).differentiable (by norm_num)
  refine ⟨A,φ,hφ,hA,?_⟩
  let Q₀ := meanForce μ F r
  let ρ := fun t => r*Real.sqrt (1-t^2)
  have hwidth (t : ℝ) (ht : t∈Icc 0 s) : 0<ρ t ∧ ρ t≤1 := by
    have ht1 := ht.2.trans_lt hs1
    have hR : 0<1-t^2 := by
      nlinarith [mul_pos (sub_pos.mpr ht1) (show 0 < 1+t by linarith [ht.1])]
    exact ⟨mul_pos hr (Real.sqrt_pos.mpr hR),
      (mul_le_of_le_one_right hr.le (Real.sqrt_le_one.mpr (by nlinarith))).trans hr1⟩
  let J : NNReal := ⟨a,ha.le⟩
  have hForce (ℓ : ℝ) (hℓ : 0<ℓ) (hℓ1 : ℓ≤1) :
      LipschitzWith J (meanForce μ F ℓ) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode ℓ hℓ hℓ1
  let T := fun x t w => -r • axisForce μ F r x t w
  let Kvel : NNReal := ‖-r‖₊ * (J * ⟨r*s,mul_nonneg hr.le hs.le⟩)
  have hVel (x : E) (t : ℝ) (ht : t∈Icc 0 s) : LipschitzWith Kvel (T x t) := by
    obtain ⟨hρ,hρ'⟩ := hwidth t ht
    have hX : LipschitzWith ‖r*t‖₊ (fun w : E => x+(r*t) • w) := by
      refine LipschitzWith.of_dist_le_mul fun u v => ?_
      simp only [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul]
      exact le_rfl
    have hh := smul_lipschitz ((hForce (ρ t) hρ hρ').comp hX) (-r)
    apply hh.weaken
    simp only [Kvel]
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply mul_le_mul_of_nonneg_left _ zero_le
    change ‖r*t‖ ≤ r*s
    rw [Real.norm_of_nonneg (mul_nonneg hr.le ht.1)]
    exact mul_le_mul_of_nonneg_left ht.2 hr.le
  let L : NNReal := ⟨Real.exp ((Kvel:ℝ)*s),(Real.exp_pos _).le⟩
  have hInvL : ∀ x, LipschitzWith L (φ x).symm :=
    uniform_fiber_inverse T hs Kvel hVel A hA φ hφ
  let Z := fun p : E×E => p.1+(r*s) • φ p.1 p.2
  let S := fun p : E×E => axisForce μ F r p.1 s (φ p.1 p.2)-Q₀ p.1
  let V := fun y : E×(E×E) => δ • (jointM φ (y.1,y.2.1) y.2.2,-S (y.1,y.2.1))
  have hZ : LipschitzWith (1+‖r*s‖₊*K) Z :=
    (LipschitzWith.prod_fst (α:=E) (β:=E)).add (smul_lipschitz hAL (r*s))
  have hS0 := (hForce r hr hr1).comp (LipschitzWith.prod_fst (α:=E) (β:=E))
  have hS1 := (hForce (ρ s) (hwidth s hS).1 (hwidth s hS).2).comp hZ
  have hSL : LipschitzWith (J*(1+‖r*s‖₊*K)+J*1) S := hS1.sub hS0
  obtain ⟨C,B,hGrowth⟩ := skew_linear_growth φ K L hAL hInvL hPalm hInvD S _ hSL δ
  have hMeanD (ℓ : ℝ) (hℓ : 0<ℓ) : ContDiff ℝ 1 (meanForce μ F ℓ) :=
    static_meanForce_contDiff hk ha hU hsc hLip x₀ hmode ℓ hℓ
  have hZD : ContDiff ℝ 1 Z :=
    contDiff_fst.add (contDiff_const.smul (hPalm.of_le (by norm_num)))
  have hSD : ContDiff ℝ 1 S :=
    ((hMeanD (ρ s) (hwidth s hS).1).comp hZD).sub ((hMeanD r hr).comp contDiff_fst)
  have hV : ContDiff ℝ 1 V := by
    let X := fun y : E×(E×E) => (y.1,y.2.1)
    have hX : ContDiff ℝ 1 X := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact (contDiff_const (c:=δ)).smul ((((jointM_contDiff φ hPalm hInvD).comp hX).clm_apply
      (contDiff_snd.comp contDiff_snd)).prodMk (hSD.comp hX).neg)
  have hVFib (x : E) : ∃ Ψ : ℝ→(E×E)→(E×E),
      (∀ z, Ψ 0 z=z) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ z, HasDerivAt (fun u => Ψ u z) (V (x,Ψ t z)) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Measure.map (Ψ t) Γ=Γ := by
    obtain ⟨A',φ',hφ',hA',Ψ,h0,hΨ,hLaw,_⟩ :=
      v13_scalar_skew_gaussian_flow hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ hδ
    have hEnd (p : E×E) : A' p s = A p s :=
      trajectories_eq (hVel p.1) (hA' p).2 (hA p).2
        ((hA' p).1.trans (hA p).1.symm) hS
    have hφSame : φ'=φ x := Equiv.ext (fun w => (hφ' w).trans ((hEnd (x,w)).trans (hφ x w).symm))
    have hASame (w : E) : (fun b => A' (b,w) s) = (fun b => φ b w) :=
      funext fun b => (hEnd (b,w)).trans (hφ b w).symm
    refine ⟨Ψ,h0,fun t ht z => ?_,hLaw⟩
    have hh := hΨ t ht z
    dsimp only at hh
    rw [hφSame,hASame] at hh
    simpa only [V,S,neg_sub,jointM_eq_scalar φ hPalm hInvD] using hh
  simpa only [V,S,neg_sub] using frozen_preserving_characteristics Γ V hV C B hGrowth hVFib

end
end ColdStartV13.GainJointSkewFlow
