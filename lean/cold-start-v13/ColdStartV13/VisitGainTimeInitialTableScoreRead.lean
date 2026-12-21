import ColdStartV13.VisitGainTimeScoreOnlyFrame
import ColdStartV13.VisitGainTimeInitialFrameSquare
import ColdStartV13.VisitCoefficientScheduledBank

/-! The exact raw K_* on the original window is C.Z at the continuous
initial address, not the combined score-plus-Hessian charge C.bank. -/
namespace ColdStartV13.VisitGainTimeInitialTableScoreRead
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockActualSurvivalRows
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitActualSpareFibreEntropy (standardizedBayes)
open ColdStartV13.ClockScheduledPathRenderer (render_continuous amplitude amplitude_bound)
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice (gain vector)
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientScheduledBank (physical_vector)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitInitialEntropyProductParams (Param β e s)
open ColdStartV13.VisitGainTimeInitialWindowFields (render render_meas)
open ColdStartV13.VisitGainTimeInitialWindowCurvature (score)
open ColdStartV13.VisitGainTimeInitialDirectBorel (HessRoot)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem point (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {r : ℝ} (hr : r∈Icc (0:ℝ) (1/16)) :
    (∫⁻ x,∫⁻ p,let q : Param d := ((r,x),p)
      ∫⁻ y,ENNReal.ofReal (‖score C (render C Λ ζ ((t,q),y))‖^2)
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst
      ∂bracketMeasure C.L ∂Λ.fst) = C.Z ht u Λ ζ none r := by
  unfold Data.Z phasePrices
  apply lintegral_congr; intro x
  let μ := Λ.condKernel x
  let v := direction C.p C.H ζ
  let b := amplitude (normFactor C.p C.H ζ) r
  let F : ArraySpace (Total C.p C.H) d→Fin (C.w t u none).size→X := C.obs t u none x
  let W := (C.w t u none).d
  let H : ArraySpace (Total C.p C.H) d→(X→L[ℝ]X) := pathFrame C.U C.a W (C.reg ht u none) x F
  let J := embedding (d:=d) C.p C.H ζ
  let K := standardizedBayes μ J b
  let ρ := (sourceRetainedJoint μ J b).fst
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  have hF (j : Fin (C.w t u none).size) : Measurable (fun y=>F y j) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hH : Measurable H := (path_frame_actual_facts C.hk C.pars.1 (C.gain ht u none)
    C.hU C.hsc C.hlip C.x₀ C.hmode x F hF).1
  change _ = ∫⁻ p,∫⁻ A,∑ i,directionalMarkPrice K (b^2) (adjointFrame H i) p A ∂ρ ∂bracketMeasure C.L
  apply lintegral_congr
  intro p
  let q : Param d := ((r,x),p)
  let P := max 10 p
  let b₁ := gain P
  let e₁ := full b₁ (retained C.p C.H ζ r)
  let N := (sourceRetainedJoint μ (axis b₁ e₁) b₁).fst
  have hP : 10≤P := le_max_left _ _
  have hp₀ : 0<P := lt_of_lt_of_le (by norm_num) hP
  have hp₁ : 0<1+P := add_pos zero_lt_one hp₀
  have hβ₀ : 0<b₁ := Real.sqrt_pos.mpr (div_pos hp₀ hp₁)
  have hβ : b₁^2=P/(1+P) := Real.sq_sqrt (div_nonneg hp₀.le hp₁.le)
  have hVec : vector v b P=e₁ := physical_vector C.p1 ζ hr hP
  have hC := (VisitGainTimeScoreOnlyFrame.actual μ v (normalized_unit C.p1 _ ζ)
    (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 r) hP hβ₀ hβ H hH)
  have hRoute : (∫⁻ y,ENNReal.ofReal (‖H (keep y) (z μ b₁ (normalizedRead b₁ (vector v b P) y))‖^2)
      ∂(sourceRetainedJoint μ (axis b₁ (vector v b P)) b₁).fst)=
        ∫⁻ A,∑ i,directionalMarkPrice K (b^2) (adjointFrame H i) P A ∂ρ := hC
  rw [hVec] at hRoute
  have he : e C ζ q=e₁ := by
    change full b₁ (retained C.p C.H ζ (VisitTerminalCharts.clip (1/16) r))=e₁
    rw [clip_eq hr]
  change (∫⁻ y,ENNReal.ofReal (‖score C (render C Λ ζ ((t,q),y))‖^2)
      ∂(sourceRetainedJoint μ (axis b₁ (e C ζ q)) b₁).fst) = _
  rw [he]
  calc
    _ = ∫⁻ y,ENNReal.ofReal (‖H (keep y) (z μ b₁ (normalizedRead b₁ e₁ y))‖^2) ∂N := by
      apply lintegral_congr; intro y
      let Z := z μ b₁ (normalizedRead b₁ e₁ y)
      have h := VisitGainTimeInitialFrameSquare.actual C ht u r x Z y
      unfold score render
      change ENNReal.ofReal (‖HessRoot C
          (t,((s q,x),(ComparisonPhysicalDraws.readBlock ((0:Fin (Total C.p C.H)).castSucc) y,
            z μ b₁ (normalizedRead b₁ (e C ζ q) y)))) (z μ b₁ (normalizedRead b₁ (e C ζ q) y))‖^2)=_
      rw [he,show s q=r from clip_eq hr]
      exact congrArg ENNReal.ofReal h.symm
    _ = _ := hRoute.trans (lintegral_congr (fun A=>by
      simp only [directionalMarkPrice,P,← max_assoc,max_self]))

#print axioms point
end
end ColdStartV13.VisitGainTimeInitialTableScoreRead
