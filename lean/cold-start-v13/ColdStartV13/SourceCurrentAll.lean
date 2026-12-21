import ColdStartV13.SourceScheduledShiftedCurrent
import ColdStartV13.SourceSeedShiftedCurrent

/-! Fully source-oriented shifted-position entropy bound with the
joint position Fisher and actual momentum defect. -/
namespace ColdStartV13.SourceCurrentAll
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.SourceScheduledShiftedCurrent ColdStartV13.SourceSeedShiftedCurrent
open ColdStartV13.ShiftedSlopeRegression ColdStartV13.ActualMeanSlope ColdStartV13.PastShiftedPlane
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatPosteriorUpper
open ColdStartV13.GibbsCurvature ColdStartV13.ScoreAlgebra
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {p d : ℕ} {q L : ℝ}

theorem source_shifted_current_jointFisher (F : Frame p q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (history : ℕ→ℝ×ℝ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) {v : ℝ} (hv : 0 < v)
    (hwindow : 2*ξ*v ≤ 1) {dB : Space d→Space d}
    (hdB : MemLp dB 2 (heatLaw
      (pastPosition F depth ξ j (pastLengths j history)) v)) :
    let μ := pastPosition F depth ξ j (pastLengths j history)
    let Λ := phaseLaw F depth ξ history j
    let ρ := slopeJoint F depth ξ history j
    let G := meanSlope F depth ξ history j
    ∃ R : Space d×Space d→ℝ, llr Λ ((gibbs V).prod (stdGaussian (Space d))) =ᵐ[Λ] R ∧
      Integrable (fun z : Space d×Space d => ‖gradient (fun y => R (y,z.2)) z.1‖^2) Λ ∧
      (klDiv μ (gibbs V)).toReal -
          (∫ x, forceGap V x (gradient V x) (G x) ξ ∂μ) -
          v*(∫ z : Space d×Space d, ‖gradient (fun y => R (y,z.2)) z.1‖^2 ∂Λ) ≤
        (∫ y, Real.log (density μ v y/density (gibbs V) v (y-dB y)) ∂(heatLaw μ v)) +
          ∫ z : (Space d×Space d)×Space d,
            inner ℝ z.1.2 (dB (z.1.1+Real.sqrt v • z.2)) ∂(ρ.prod (stdGaussian (Space d))) := by
  cases j with
  | zero =>
    exact seed_shifted_current_jointFisher F depth hξ history hV hIV hm hSC hLip hv hwindow hdB
  | succ j =>
    exact scheduled_shifted_current_jointFisher F depth hξ j history hV hIV hm hSC hLip hv hwindow hdB

end
end ColdStartV13.SourceCurrentAll
