import ColdStartV13.VisitGainTimeInitialL2Window
import ColdStartV13.VisitGainTimeInitialDirectGeometry
import ColdStartV13.VisitInitialWeightedTimePrice

/-! The initial H_* curvature score needs its unweighted time
window, although the manuscript B_* retains the sampled length.
The true sampled law is supported in [S/2,S], so this costs 32. -/
namespace ColdStartV13.VisitGainTimeInitialWindowCurvature
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitInitialEntropyProductParams
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialL2Window (Shared)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialWindowFields (render render_meas)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitInitialWeightedTimePrice (left_support)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitLengthDensity (hi)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => TestParam d

def score (C : Data d) (q : A) : X := HessRoot C q q.2.2.2

theorem score_meas (C : Data d) : Measurable (score C) :=
  ((HessRoot_cont C).clm_apply continuous_snd.snd.snd).measurable

def curvatureSq (C : Data d) (q : A) := ENNReal.ofReal (‖score C q‖^2)

def lengthSq (C : Data d) (q : A) := ENNReal.ofReal (q.2.1.1*‖score C q‖^2)

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    (∫⁻ y,curvatureSq C (render C Λ ζ y) ∂M)≤32*(∫⁻ y,lengthSq C (render C Λ ζ y) ∂M) := by
  let F := fun y=>curvatureSq C (render C Λ ζ y)
  let G := fun y=>lengthSq C (render C Λ ζ y)
  let R := render C Λ ζ
  have hR : Measurable R := render_meas C Λ ζ
  have hV : Measurable (fun q : A=>‖score C q‖^2) := (score_meas C).norm.pow_const 2
  have hF : Measurable F := hV.ennreal_ofReal.comp hR
  have hG : Measurable G := (measurable_snd.fst.fst.mul hV).ennreal_ofReal.comp hR
  change (∫⁻ y,F y ∂M)≤32*(∫⁻ y,G y ∂M)
  rw [←lintegral_const_mul 32 hG,hM F hF,hM (fun y=>32*G y) (measurable_const.mul hG)]
  apply lintegral_mono; intro t
  apply lintegral_mono_ae
  filter_upwards [length_support d step,left_support d step] with r hr hrr
  have hLen : hi/2≤r := hrr
  have hr' : (1:ℝ)/32≤r := by simpa only [hi,show (1/16:ℝ)/2=1/32 by norm_num] using hLen
  apply lintegral_mono; intro x
  apply lintegral_mono; intro p
  apply lintegral_mono; intro y
  let P := render C Λ ζ ((t,((r,x),p)),y)
  have hP : P.2.1.1=r := clip_eq hr
  let k : ℝ := ‖score C P‖^2
  have hk : 0 ≤ k := sq_nonneg _
  have hk₃₂ : k ≤ 32*(r*k) := by
    rw [←mul_assoc]
    exact le_mul_of_one_le_left hk (by linarith only [hr'])
  change ENNReal.ofReal k ≤ (32:ℝ≥0∞)*ENNReal.ofReal (P.2.1.1*k)
  calc
    _ ≤ ENNReal.ofReal (32*(r*k)) := ENNReal.ofReal_le_ofReal hk₃₂
    _ = ENNReal.ofReal (32:ℝ)*ENNReal.ofReal (r*k) := ENNReal.ofReal_mul (by norm_num)
    _ = _ := by rw [hP]; norm_num

#print axioms score_meas
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialWindowCurvature
