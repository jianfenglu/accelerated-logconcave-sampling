import ColdStartV13.ClockActualIdealJointBanks
import ColdStartV13.VisitExactAxisCurvatureMixing

/-! The literal normalized Volterra quadratic used by the fitted skew
bank is averaged over the same fresh raw W as the sampler. Its ODE solution
is identified by uniqueness with the Gaussian-posterior transport. -/
namespace ColdStartV13.ClockActualAxisMeanPrice
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitExactAxisCurvatureMixing ColdStartV13.PosteriorHessianContinuity
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainForwardClock
open ColdStartV13.GainActualForwardClock ColdStartV13.ClockActualAxisWeightedWitness
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.V13PosteriorForce
open scoped ContDiff NNReal
noncomputable section
variable {ι : Type} [Fintype ι]
local notation "E" => V ι

set_option maxHeartbeats 1800000 in
theorem actual_axis_quadratic_mean {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (S : (E×E)→ℝ→E) (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x : E) (v : ι→ℝ) :
    let μ := gibbs (scaledPotential U a)
    let V₀ : E := WithLp.toLp 2 v
    Integrable (fun w => actualAxisQuadratic (U:=U) a r s S x w v) (stdGaussian E) ∧
    (∫ w, actualAxisQuadratic (U:=U) a r s S x w v ∂stdGaussian E) ≤
      (1+a*r^2)*smoothHessian μ r x V₀ V₀/a := by
  intro μ V₀
  let F := scaledPotential U a
  let f := meanForce μ F
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hK (q : ℝ) (hq : 0<q) (hqR : q≤r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqR.trans hr1)
  obtain ⟨e,b,he,hb,A,hAC,hA₀,_,hPos,hDt⟩ := smooth_even_angle_flow hr hs hs1 f hf K hK
  let B := fun (p : E×E) (t : ℝ) => A t 0 p.1 p.2
  have hB (p : E×E) : B p 0=p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (B p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • B p t)) (Icc 0 s) t := by
    refine ⟨hA₀ 0 p.1 p.2, fun t ht => ?_⟩
    have hh := hDt t ⟨by linarith [ht.1],ht.2.trans_lt hb⟩ 0
      (show |(0:ℝ)| ≤ e by simpa using he.le) p.1 p.2
    simpa [B] using hh.hasDerivWithinAt (s:=Icc 0 s)
  let u := projIcc (0:ℝ) 1 zero_le_one
  let τ := fun t : ℝ => s*(u t:ℝ)
  have hτ (t : ℝ) : τ t ∈ Icc 0 s :=
    ⟨mul_nonneg hs.le (u t).2.1,mul_le_of_le_one_right hs.le (u t).2.2⟩
  have hcτ : Continuous τ :=
    continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)
  have hτI (t : ℝ) : τ t ∈ Ioo (-b) b :=
    ⟨by linarith [(hτ t).1],(hτ t).2.trans_lt hb⟩
  have hAgree (w : E) (t : ℝ) : S (x,w) (τ t) = A (τ t) 0 x w :=
    axis_paths_agree S B f hr hs hs1 K hK hS hB (x,w) (τ t) (hτ t)
  let γ := stdGaussian E
  let z := fun (p : E×ℝ) => x+(r*τ p.2) • A (τ p.2) 0 x p.1
  let rr := fun t : ℝ => r*Real.sqrt (1-(τ t)^2)
  let k := fun p : E×ℝ => smoothHessian μ (rr p.2) (z p) V₀ V₀/a
  let g := fun w : E => actualAxisQuadratic (U:=U) a r s S x w v
  have hkrep (w : E) : g w = ∫ t, k (w,t) ∂pathMeasure := by
    unfold g actualAxisQuadratic
    apply integral_congr_ae
    apply ae_of_all
    intro t
    change observationHessian F (rr t) (x+(r*s*(u t:ℝ)) • S (x,w) (τ t)) V₀/a=_
    rw [hAgree]
    dsimp only [k,z]
    rw [show r*s*(u t:ℝ)=r*τ t by unfold τ; ring]
    rfl
  have hRR (t : ℝ) : 0<rr t ∧ rr t≤1 := by
    have h := radius_bounds hr hr1 hs hs1 (u t)
    exact ⟨h.1.trans_le h.2.1,h.2.2⟩
  let _ : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
  have hCA : Continuous (fun p : E×ℝ => A (τ p.2) 0 x p.1) := by
    let ι' : E×ℝ→AngleState E := fun p => (τ p.2,(0:ℝ),x,p.1)
    have hc : Continuous ι' :=
      (hcτ.comp continuous_snd).prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_fst))
    have hm : MapsTo ι' univ (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))) :=
      fun p _ => ⟨hτI p.2,mem_univ _⟩
    exact continuousOn_univ.mp (hAC.continuousOn.comp hc.continuousOn hm)
  have hRcont : Continuous rr := continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.sub (hcτ.pow 2)))
  have hz : Continuous z := continuous_const.add
    ((continuous_const.mul (hcτ.comp continuous_snd)).smul hCA)
  have hkcont : Continuous k := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hh := smoothed_hessian_continuousAt μ (rr p.2,z p) (hRR p.2).1
    let zz : E×ℝ → ℝ×E := fun q => (rr q.2,z q)
    have hzz : Continuous zz := (hRcont.comp continuous_snd).prodMk hz
    have hcomp := hh.comp (f:=zz) (x:=p) hzz.continuousAt
    exact ((hcomp.clm_apply continuousAt_const).clm_apply continuousAt_const).div_const a
  let _ : IsProbabilityMeasure pathMeasure := ⟨by simp [pathMeasure,Real.volume_Icc]⟩
  have hint : Integrable k (γ.prod pathMeasure) := by
    refine (integrable_const (‖V₀‖^2)).mono' hkcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hH := (v13_normalized_posterior_curvature hk ha (hRR p.2).1 (hRR p.2).2 hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (z p) V₀
    have h0 : 0≤smoothHessian μ (rr p.2) (z p) V₀ V₀ :=
      (by positivity : 0≤a/(κ+a)*‖V₀‖^2).trans hH.1
    rw [Real.norm_of_nonneg (div_nonneg h0 ha.le)]
    exact (div_le_iff₀ ha).mpr (hH.2.trans_eq (mul_comm _ _))
  let C := (1+a*r^2)*smoothHessian μ r x V₀ V₀/a
  change Integrable g γ ∧ (∫ w,g w ∂γ) ≤ C
  rw [funext hkrep]
  refine ⟨hint.integral_prod_left,?_⟩
  rw [integral_integral_swap hint]
  calc
    _ ≤ ∫ _ : ℝ, C ∂pathMeasure := by
      apply integral_mono hint.integral_prod_right (integrable_const _)
      intro t
      change (∫ w, smoothHessian μ (rr t) (z (w,t)) V₀ V₀/a ∂γ)≤C
      rw [integral_div]
      apply div_le_div_of_nonneg_right _ ha.le
      exact v13_axis_hessian_average_le hk ha hr hr1 hU hsc hLip x₀ hmode hs hb he x V₀
        A hA₀ hAC hPos hDt (τ t) (hτ t)
    _ = _ := by simp

/-- After the history, the center and every tested direction are fixed before
the fresh W row.  Taking the direction index to be Option (Fin d) prices
z and every column of Q in one bank without a dimension loss. -/
theorem actual_axis_history_bank {J H : Type*} [Fintype J] [MeasurableSpace H]
    (ν : Measure H) {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (S : (E×E)→ℝ→E) (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (X : H→E) (Vb : H→J→ι→ℝ) :
    let μ := gibbs (scaledPotential U a)
    (∫⁻ y, ∫⁻ w, ∑ j, ENNReal.ofReal (actualAxisQuadratic (U:=U) a r s S (X y) w (Vb y j))
        ∂stdGaussian E ∂ν) ≤
    ∫⁻ y, ∑ j, ENNReal.ofReal ((1+a*r^2)*smoothHessian μ r (X y)
      (WithLp.toLp 2 (Vb y j)) (WithLp.toLp 2 (Vb y j))/a) ∂ν := by
  classical
  intro μ
  apply lintegral_mono
  intro y
  let g := fun (j : J) (w : E) => actualAxisQuadratic (U:=U) a r s S (X y) w (Vb y j)
  have hj (j : J) := actual_axis_quadratic_mean hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
    S hS (X y) (Vb y j)
  have hn (j : J) : 0 ≤ᵐ[stdGaussian E] g j := ae_of_all _ fun w =>
    ColdStartV13.ClockActualIdealJointBanks.actualAxisQuadratic_nonneg hk ha hr hr1 hU hsc hLip
      x₀ hmode hs hs1 S (X y) w (Vb y j)
  change (∫⁻ w, ∑ j, ENNReal.ofReal (g j w) ∂stdGaussian E) ≤ _
  rw [lintegral_finsetSum' (f:=fun j w => ENNReal.ofReal (g j w)) Finset.univ
    (fun j _ => ENNReal.measurable_ofReal.comp_aemeasurable (hj j).1.aemeasurable)]
  apply Finset.sum_le_sum
  intro j _
  rw [←ofReal_integral_eq_lintegral_ofReal (hj j).1 (hn j)]
  exact ENNReal.ofReal_le_ofReal (hj j).2

end
end ColdStartV13.ClockActualAxisMeanPrice
