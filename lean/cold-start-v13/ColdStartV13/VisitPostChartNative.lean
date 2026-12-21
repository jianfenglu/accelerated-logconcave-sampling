import ColdStartV13.VisitPostChartTaggedFourth
import ColdStartV13.VisitPostChartFourthTransport
namespace ColdStartV13.VisitPostChartNative
open MeasureTheory ProbabilityTheory Set Module
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 900000
theorem reindexed {d n m : ℕ} (hh:n=m) (μ:Measure (State d n)) [IsProbabilityMeasure μ]
    {Q:ℝ≥0∞} (hμ:∃f,μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ (∀z,0<f z) ∧ fourth μ f≤Q)
    (C:State d m≃State d m) (hC:ContDiff ℝ 3 C) (hI:ContDiff ℝ 3 C.symm)
    {L H : ℝ} (hL:0≤L) (hH:0≤H) (hInv:∀x,‖fderiv ℝ C.symm (C x)‖≤L)
    (hJet:∀x,‖fderiv ℝ (fderiv ℝ C) x‖≤H) :
    let ν:= (reindex hh μ).map C
    ∃g,ν=densityLaw (vol d m) g ∧ ContDiff ℝ 2 g ∧ (∀x,0<g x) ∧
      fourth ν g≤price (finrank ℝ (Space d)+finrank ℝ (ArraySpace m d)) L H Q := by
  subst m
  obtain ⟨f,hf,hd,hp,hq⟩ := hμ
  let : (vol d n).IsAddHaarMeasure := by unfold vol;infer_instance
  have hg := positive_C2_density_of_chart (vol d n) C hC hI f hd hp
  have ht := transport μ C (hC.of_le (by norm_num)) (hI.differentiable (by norm_num)) f
    (hd.differentiable (by norm_num)) (fun x=>(hp x).ne') hL hH hInv hJet
  refine ⟨obs C f,?_,hg.2.1,hg.2.2,ht.trans ?_⟩
  · change μ.map C = _
    rw [hf];exact hg.1
  · unfold price; exact mul_le_mul_right (add_le_add_left hq _) _
end
end ColdStartV13.VisitPostChartNative
#print axioms ColdStartV13.VisitPostChartNative.reindexed

