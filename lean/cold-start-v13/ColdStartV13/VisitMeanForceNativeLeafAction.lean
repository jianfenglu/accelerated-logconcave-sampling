import ColdStartV13.VisitMeanForceNativeTransport
import ColdStartV13.VisitMeanForceFlowAction

/-! Actual endpoint coupling on the original chronological leaf and
finite-p raw tape, with exact nonnegative transport action.  No
measurable choice of an optimal coupling over histories is required. -/
namespace ColdStartV13.VisitMeanForceNativeLeafAction
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitMeanForceSourceWeak ColdStartV13.VisitMeanForceNativeSmoothPath
open ColdStartV13.VisitMeanForcePaddedRead ColdStartV13.VisitMeanForceTraceRestriction
open ColdStartV13.VisitMeanForcePhysicalWeak (actual_gain_bounds)
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare Total)
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitGrid
open scoped Topology ENNReal
noncomputable section
variable {p k d:ℕ}
local notation "X"=>Space d
local notation "Y"=>ArraySpace (Total p (k+1)+1) d

theorem actual (hp:1≤p) (ζ:Reduction p (k+1)) (μ:Measure X) [IsProbabilityMeasure μ]
    {prec S:ℝ} (hv:10≤prec) (hS:S∈Icc (0:ℝ) (1/16))
    (i:Root p) (l:List (Clock p)) (hl:l.length≤k)
    (P:Program X l.length) (hP:smooth 1 P) (Q:X→X) (hQ:ContDiff ℝ 1 Q) (ξ:ℝ) (x:X):
    let β:=gain prec
    let e:=fun s=>full β (retained p (k+1) ζ s)
    let b:=fun s=>tangent β (retained p (k+1) ζ s) (bare p (k+1) ζ)
    let ρ:=fun s=>rawLaw μ β (e s)
    let G:=paddedRead i l hl P Q ξ x
    ∃ T:Y≃Y, Measurable T ∧ Measure.map T (ρ 0)=ρ S ∧
      (∫⁻y,ENNReal.ofReal (‖G (T y)-G y‖^2) ∂(ρ 0))≤ENNReal.ofReal S*
        (∫⁻t in Ioc 0 S,∫⁻y,ENNReal.ofReal
          (‖fderiv ℝ G y (velocity μ β (e t) (b t) y)‖^2) ∂(ρ t)):=by
  intro β e b ρ G
  obtain ⟨T,h₀,hD,hT,hρ⟩:=VisitMeanForceNativeTransport.actual hp ζ μ hv hS
  obtain ⟨_,hβ,hh⟩:=actual_gain_bounds hv
  let clip:=fun t:ℝ=>max 0 (min t S)
  have hCl:Continuous clip:=continuous_const.max (continuous_id.min continuous_const)
  have hClR (t:ℝ):clip t∈Icc 0 S:=⟨le_max_left _ _,max_le hS.1 (min_le_right _ _)⟩
  have hClI (t:ℝ):clip t∈Ioo (-1/14:ℝ) (1/14):=
    ⟨by linarith [(hClR t).1],by linarith [(hClR t).2,hS.2]⟩
  have hClid (t:ℝ) (ht:t∈Icc 0 S):clip t=t:=by
    simp only [clip,min_eq_left ht.2,max_eq_right ht.1]
  let U:=fun t y=>T (clip t) y
  have hUc:Continuous (fun q:ℝ×Y=>U q.1 q.2):=
    continuousOn_univ.mp (hT.continuousOn.comp
      ((hCl.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun q _=>⟨hClI q.1,trivial⟩))
  have hUs (t:ℝ):Continuous (U t):=hUc.comp (continuous_const.prodMk continuous_id)
  have hUρ (t:ℝ) (ht:t∈Icc 0 S):Measure.map (U t) (ρ 0)=ρ t:=by
    simpa only [U,hClid t ht] using hρ t ht
  have hU₀ (y:Y):U 0 y=y:=by
    rw [show U 0 y=T (clip 0) y from rfl,hClid 0 (left_mem_Icc.mpr hS.1),h₀]
  have hF:=velocity_C1 μ hβ _ _ (coefficient_C1 hp ζ hh).1 (coefficient_C1 hp ζ hh).2
  have hG:ContDiff ℝ 1 G:=(leaf_force_smooth P hP Q hQ ξ x).comp (traceLift i l hl).contDiff
  let V:=fun t y=>fderiv ℝ G y (velocity μ β (weights β ζ t) (rates β ζ t) y)
  have hVC:Continuous (fun q:ℝ×Y=>V q.1 q.2):=
    (((hG.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply hF.continuous)
  have hVJ:Continuous (fun q:ℝ×Y=>V q.1 (U q.1 q.2)):=
    hVC.comp (continuous_fst.prodMk hUc)
  have hVel (t:ℝ) (ht:t∈Icc 0 S) (y:Y):
      V t y=fderiv ℝ G y (velocity μ β (e t) (b t) y):=by
    have hcut:=timeCut_eq t (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2,hS.2]⟩)
    simp only [V,weights,rates,e,b,hcut]
  have hUD (y:Y) (t:ℝ) (ht:t∈Ioo 0 S):
      HasDerivAt (fun s=>G (U s y)) (V t (U t y)) t:=by
    have ht':t∈Icc 0 S:=Ioo_subset_Icc_self ht
    have hGd:HasFDerivAt G (fderiv ℝ G (T t y)) (T t y):=
      (hG.differentiable one_ne_zero _).hasFDerivAt
    have hD':HasDerivAt (fun s=>G (T s y)) (V t (U t y)) t:=by
      rw [hVel t ht', show U t y = T t y from by simp only [U, hClid t ht']]
      exact hGd.comp_hasDerivAt t (hD t ht' y)
    apply hD'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [U,hClid s (Ioo_subset_Icc_self hs)]
  let :IsProbabilityMeasure (ρ 0):=VisitImpulseLocalRawMoments.probability μ β (e 0)
  have hC (y:Y):ContinuousOn (fun t=>G (U t y)) (Icc 0 S):=
    (hG.continuous.comp (hUc.comp (continuous_id.prodMk continuous_const))).continuousOn
  have hCV (y:Y):ContinuousOn (fun t=>V t (U t y)) (Icc 0 S):=
    (hVJ.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hAct:=VisitMeanForceFlowAction.same_law hS.1 ρ G U V (fun t _=>(hUs t).measurable)
    hVC.measurable hU₀ hUρ hC hCV hUD hVJ.measurable
  have hFinal:S∈Icc 0 S:=right_mem_Icc.mpr hS.1
  refine ⟨T S,by simpa only [U,hClid S hFinal] using (hUs S).measurable,hρ S hFinal,?_⟩
  rw [show U S=(T S:Y→Y) from by funext y; simp only [U,hClid S hFinal]] at hAct
  apply hAct.trans_eq
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [hVel t (Ioc_subset_Icc_self ht)]

end
end ColdStartV13.VisitMeanForceNativeLeafAction
#print axioms ColdStartV13.VisitMeanForceNativeLeafAction.actual
