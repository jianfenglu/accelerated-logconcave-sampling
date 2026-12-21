import ColdStartV13.GainHeatScalarLaw
import ColdStartV13.GainHeatCurvatureMixing
import ColdStartV13.PosteriorHessianContinuity

/-! Curvature mixing at the genuine scalar-axis output, starting from the
independent raw W row, not a Gaussian proxy for the transported row. -/
namespace ColdStartV13.VisitExactAxisCurvatureMixing
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.PosteriorHessianContinuity ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ForceMixing ColdStartV13.GaussianObservation ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianConvolution ColdStartV13.GainAngleFlow
open ColdStartV13.GainHeatCurvatureMixing ColdStartV13.GainHeatScalarLaw
open scoped Topology NNReal
noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "E" => V ι

theorem v13_axis_hessian_average_le {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hbs : s < b)
    (he : 0 < e) (x v : E)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hAC : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (Set.univ : Set (ℝ×(E×E)))))
    (hPos : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-u^2-θ^2)
    (hDt : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ y w,
      HasDerivAt (fun z => A z θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-u^2-θ^2)) (y+(r*u) • A u θ y w)) u)
    (t : ℝ) (ht : t ∈ Icc 0 s) :
    let μ := gibbs (scaledPotential U a)
    (∫ w, smoothHessian μ (r*Real.sqrt (1-t^2))
      (shiftedCenter x r t (A t 0 x w)) v v ∂stdGaussian E) ≤
      (1+a*r^2)*smoothHessian μ r x v v := by
  intro μ
  let _ : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
  let c := Real.sqrt (1-t^2)
  have hb : 0 < b := hs.trans hbs
  have htI : t ∈ Ioo (-b) b := ⟨by linarith [ht.1],ht.2.trans_lt hbs⟩
  have htPos : 0 < 1-t^2 := by simpa using hPos t htI 0 (by simpa using he.le)
  have hc : 0<c := Real.sqrt_pos.mpr htPos
  have hvar : c^2+t^2=1 := by dsimp [c]; rw [Real.sq_sqrt htPos.le]; ring
  have hAcont : Continuous (A t 0 x) := by
    have hEmb : ContDiff ℝ 1 (fun w : E => (t,(0:ℝ),x,w) : E→AngleState E) := by fun_prop
    have hM : MapsTo (fun w : E => (t,(0:ℝ),x,w)) Set.univ
        (Ioo (-b) b ×ˢ (Set.univ : Set (ℝ×(E×E)))) := fun _ _ => ⟨htI,mem_univ _⟩
    exact (contDiffOn_univ.mp (hAC.comp hEmb.contDiffOn hM)).continuous
  let f := fun z : E => smoothHessian μ (r*c) (shiftedCenter x r t z) v v
  have hSm : ContDiff ℝ (1+1) (smoothedPotential μ (r*c)) :=
    smoothedPotential_contDiff _ (mul_pos hr hc)
  have hDf := (contDiff_succ_iff_fderiv.mp hSm).2.2
  have hHc : Continuous (fun y => smoothHessian μ (r*c) y v v) := by
    unfold smoothHessian
    exact ((hDf.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const
  have hf : Continuous f := hHc.comp (by unfold shiftedCenter; fun_prop)
  have hmap := v13_axis_observation_map hk ha hr hr1 hU hsc hLip x₀ hmode hs hbs he x A hA₀ hAC hPos hDt t ht
  have hAvg := v13_gain_average_hessian_le hk ha hr hr1 hc hvar hU hsc hLip x₀ hmode x v
  change (∫ w, f (A t 0 x w) ∂stdGaussian E) ≤ _
  rw [← integral_map hAcont.measurable.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable,
    hmap]
  exact hAvg


/-- The entire genuine scalar axis can be integrated, with dimension-free
coefficient and no extra integrability premise for the path Hessian. -/
theorem v13_axis_hessian_integrated_le {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hbs : s < b)
    (he : 0 < e) (x v : E)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hAC : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (Set.univ : Set (ℝ×(E×E)))))
    (hPos : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-u^2-θ^2)
    (hDt : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ y w,
      HasDerivAt (fun z => A z θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-u^2-θ^2)) (y+(r*u) • A u θ y w)) u)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδs : δ ≤ s) :
    let μ := gibbs (scaledPotential U a)
    (∫ t in Icc (0:ℝ) δ, ∫ w, smoothHessian μ (r*Real.sqrt (1-t^2))
      (shiftedCenter x r t (A t 0 x w)) v v ∂stdGaussian E) ≤
      δ*((1+a*r^2)*smoothHessian μ r x v v) := by
  intro μ
  let _ : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
  let ρ := (volume : Measure ℝ).restrict (Icc 0 δ)
  let γ := stdGaussian E
  let T := Icc (0:ℝ) δ ×ˢ (Set.univ : Set E)
  let B := fun q : ℝ × E => (r*Real.sqrt (1-q.1^2), shiftedCenter x r q.1 (A q.1 0 x q.2))
  let f := fun q : ℝ × E => smoothHessian μ (B q).1 (B q).2 v v
  have htI (t : ℝ) (ht : t ∈ Icc 0 δ) : t ∈ Ioo (-b) b :=
    ⟨by linarith [ht.1,hs.trans hbs], (ht.2.trans hδs).trans_lt hbs⟩
  have hRad (q : ℝ × E) (hq : q∈T) : 0 < (B q).1 := by
    apply mul_pos hr (Real.sqrt_pos.mpr _)
    simpa using hPos q.1 (htI q.1 hq.1) 0 (by simpa using he.le)
  have hBA : ContinuousOn (fun q : ℝ × E => A q.1 0 x q.2) T := by
    let V : ℝ × E → AngleState E := fun q => (q.1,(0:ℝ),x,q.2)
    have hV : Continuous V := by unfold V; fun_prop
    have hM : MapsTo V T (Ioo (-b) b ×ˢ (Set.univ : Set (ℝ×(E×E)))) :=
      fun q hq => ⟨htI q.1 hq.1,mem_univ _⟩
    exact (hAC.continuousOn.comp hV.continuousOn hM)
  have hB : ContinuousOn B T := by
    have hRadC : Continuous (fun q : ℝ × E => r*Real.sqrt (1-q.1^2)) := by fun_prop
    have hCenter : ContinuousOn (fun q : ℝ × E => shiftedCenter x r q.1 (A q.1 0 x q.2)) T := by
      unfold shiftedCenter
      exact continuousOn_const.add ((continuous_const.mul continuous_fst).continuousOn.smul hBA)
    exact hRadC.continuousOn.prodMk hCenter
  have hf : ContinuousOn f T := by
    intro q hq
    have hC := smoothed_hessian_continuousAt μ (B q) (hRad q hq)
    exact ((hC.comp_continuousWithinAt (hB q hq)).clm_apply continuousWithinAt_const).clm_apply
      continuousWithinAt_const
  have hMeas : AEStronglyMeasurable f (ρ.prod γ) := by
    rw [show ρ.prod γ = ((volume : Measure ℝ).prod γ).restrict T from
      Measure.restrict_prod_eq_prod_univ _]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hI : Integrable f (ρ.prod γ) := by
    refine (integrable_const (a*‖v‖^2)).mono' hMeas ?_
    have hsupp : ∀ᵐ q ∂ρ.prod γ, q∈T := by
      rw [show ρ.prod γ = ((volume : Measure ℝ).prod γ).restrict T from
        Measure.restrict_prod_eq_prod_univ _]
      exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
    filter_upwards [hsupp] with q hq
    have hr' : (B q).1 ≤ 1 := by
      have hc : Real.sqrt (1-q.1^2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg q.1])
      exact (mul_le_mul_of_nonneg_left hc hr.le).trans_eq (mul_one r) |>.trans hr1
    have hH := (v13_normalized_posterior_curvature hk ha (hRad q hq) hr' hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (B q).2 v
    have hF : 0≤f q := (show 0≤a/(κ+a)*‖v‖^2 by positivity).trans hH.1
    rw [Real.norm_of_nonneg hF]
    exact hH.2
  let C := (1+a*r^2)*smoothHessian μ r x v v
  change (∫ t, ∫ w, f (t,w) ∂γ ∂ρ) ≤ δ*C
  have hbnd : (∫ t, ∫ w, f (t,w) ∂γ ∂ρ) ≤ ∫ _ : ℝ, C ∂ρ := by
    refine integral_mono_ae hI.integral_prod_left (integrable_const _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) δ))] with t ht
    exact v13_axis_hessian_average_le hk ha hr hr1 hU hsc hLip x₀ hmode hs hbs he x v A hA₀
      hAC hPos hDt t ⟨ht.1,ht.2.trans hδs⟩
  convert hbnd using 1
  simp [ρ, Measure.real_def, hδ, smul_eq_mul]


end
end ColdStartV13.VisitExactAxisCurvatureMixing
