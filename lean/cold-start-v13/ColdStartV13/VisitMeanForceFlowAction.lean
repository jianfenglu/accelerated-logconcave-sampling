import ColdStartV13.QuadratureFit
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Pathwise and integrated transport action on the genuine time interval.
The nonnegative integral formulation permits intermediate infinite costs;
no moment of a selected trajectory or endpoint is presupposed. -/
namespace ColdStartV13.VisitMeanForceFlowAction
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem scalar_integral_sq {s:ℝ} (hs:0≤s) (f:ℝ→ℝ)
    (hf:ContinuousOn f (Icc 0 s)):
    (∫t in (0:ℝ)..s,f t)^2≤s*(∫t in (0:ℝ)..s,f t^2):=by
  let clip:=fun t:ℝ=>max 0 (min t s)
  have hc:Continuous clip:=continuous_const.max (continuous_id.min continuous_const)
  have hMap:MapsTo clip univ (Icc 0 s):=fun _ _=>⟨le_max_left _ _,max_le hs (min_le_right _ _)⟩
  have hId (t:ℝ) (ht:t∈Icc 0 s):clip t=t:=by
    simp only [clip,min_eq_left ht.2,max_eq_right ht.1]
  have hExt:Continuous (f∘clip):=continuousOn_univ.mp (hf.comp hc.continuousOn hMap)
  have h₁:(∫t in (0:ℝ)..s,f t)=(∫t in (0:ℝ)..s,(f∘clip) t):=
    intervalIntegral.integral_congr (fun t ht=>by
      rw [uIcc_of_le hs] at ht
      simp only [Function.comp_apply,hId t ht])
  have h₂:(∫t in (0:ℝ)..s,f t^2)=(∫t in (0:ℝ)..s,((f∘clip) t)^2):=
    intervalIntegral.integral_congr (fun t ht=>by
      rw [uIcc_of_le hs] at ht
      simp only [Function.comp_apply,hId t ht])
  rw [h₁,h₂]
  exact ColdStartV13.QuadratureFit.integral_sq_le_length_mul_integral_sq _ hExt hs

theorem trajectory {s:ℝ} (hs:0≤s) (F V:ℝ→E)
    (hF:ContinuousOn F (Icc 0 s))
    (hD:∀t∈Ioo 0 s,HasDerivAt F (V t) t)
    (hV:ContinuousOn V (Icc 0 s)):
    ENNReal.ofReal (‖F s-F 0‖^2)≤
      ENNReal.ofReal s*(∫⁻t in Ioc 0 s,ENNReal.ofReal (‖V t‖^2)):=by
  have hI:IntervalIntegrable V (volume : Measure ℝ) 0 s:=hV.intervalIntegrable_of_Icc hs
  have hCalc:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF hD hI
  have hN:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=V) hs
  have hC:‖F s-F 0‖^2≤s*(∫t in (0:ℝ)..s,‖V t‖^2):=by
    rw [←hCalc]
    exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hN)).2 hN).trans
      (scalar_integral_sq hs (fun t=>‖V t‖) hV.norm)
  have hI₂:IntervalIntegrable (fun t=>‖V t‖^2) (volume : Measure ℝ) 0 s :=
    (hV.norm.pow 2).intervalIntegrable_of_Icc hs
  apply (ENNReal.ofReal_le_ofReal hC).trans_eq
  rw [ENNReal.ofReal_mul hs,intervalIntegral.integral_of_le hs,
    ofReal_integral_eq_lintegral_ofReal hI₂.1 (ae_of_all _ fun _=>sq_nonneg _)]

variable {Y:Type*} [MeasurableSpace Y]

theorem same_law {s:ℝ} (hs:0≤s) (ρ:ℝ→Measure Y) [SFinite (ρ 0)]
    (Φ:Y→E) (T:ℝ→Y→Y) (V:ℝ→Y→E)
    [MeasurableSpace E] [BorelSpace E]
    (hT:∀t∈Icc 0 s,Measurable (T t))
    (hV:Measurable (fun q:ℝ×Y=>V q.1 q.2))
    (hT₀:∀y,T 0 y=y) (hρ:∀t∈Icc 0 s,Measure.map (T t) (ρ 0)=ρ t)
    (hC:∀y, ContinuousOn (fun t=>Φ (T t y)) (Icc 0 s))
    (hCV:∀y,ContinuousOn (fun t=>V t (T t y)) (Icc 0 s))
    (hD:∀y t,t∈Ioo 0 s→HasDerivAt (fun q=>Φ (T q y)) (V t (T t y)) t)
    (hJoint:Measurable (fun q:ℝ×Y=>V q.1 (T q.1 q.2))):
    (∫⁻y, ENNReal.ofReal (‖Φ (T s y)-Φ y‖^2) ∂(ρ 0)) ≤
      ENNReal.ofReal s*(∫⁻t in Ioc 0 s, ∫⁻y, ENNReal.ofReal (‖V t y‖^2) ∂(ρ t)):=by
  let η:Measure ℝ:=volume.restrict (Ioc 0 s)
  let J:=fun (y:Y) t=>ENNReal.ofReal (‖V t (T t y)‖^2)
  have hM:Measurable (Function.uncurry J):=
    (hJoint.comp (measurable_snd.prodMk measurable_fst)).norm.pow_const 2 |>.ennreal_ofReal
  calc
    _ ≤ ∫⁻y, ENNReal.ofReal s*(∫⁻t,J y t ∂η) ∂(ρ 0) := by
      apply lintegral_mono
      intro y
      have ht:=trajectory hs (fun t=>Φ (T t y)) (fun t=>V t (T t y))
        (hC y) (fun t ht=>hD y t ht) (hCV y)
      simpa only [hT₀,η,J] using ht
    _ = ENNReal.ofReal s*(∫⁻y,∫⁻t,J y t ∂η ∂(ρ 0)):=
      lintegral_const_mul _ (hM.lintegral_prod_right')
    _ = ENNReal.ofReal s*(∫⁻t,∫⁻y,J y t ∂(ρ 0) ∂η):=by
      rw [lintegral_lintegral_swap hM.aemeasurable]
    _ = _ := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht':t∈Icc 0 s:=Ioc_subset_Icc_self ht
      have hEval:Measurable (fun y:Y=>(t,y)):=measurable_const.prodMk measurable_id
      have hM':Measurable (fun y:Y=>ENNReal.ofReal (‖V t y‖^2)):=
        ((hV.comp hEval).norm.pow_const 2).ennreal_ofReal
      rw [←hρ t ht']
      exact (lintegral_map hM' (hT t ht')).symm


end
end ColdStartV13.VisitMeanForceFlowAction
#print axioms ColdStartV13.VisitMeanForceFlowAction.trajectory
#print axioms ColdStartV13.VisitMeanForceFlowAction.same_law
