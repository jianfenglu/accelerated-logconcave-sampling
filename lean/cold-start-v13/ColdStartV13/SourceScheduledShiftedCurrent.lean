import ColdStartV13.SourceScheduledFisher
import ColdStartV13.ShiftedSlopeRegression

/-! Fully source-oriented shifted-position entropy bound with the
joint position Fisher and actual momentum defect. -/
namespace ColdStartV13.SourceScheduledShiftedCurrent
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.SourceScheduledFisher ColdStartV13.SourcePhaseFisher
open ColdStartV13.ShiftedSlopeRegression ColdStartV13.ActualMeanSlope ColdStartV13.PastShiftedPlane
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatPosteriorUpper
open ColdStartV13.GibbsCurvature ColdStartV13.ScoreAlgebra
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {p d : ℕ} {q L : ℝ}

theorem scheduled_shifted_current_jointFisher (F : Frame p q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (history : ℕ→ℝ×ℝ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) {v : ℝ} (hv : 0 < v)
    (hwindow : 2*ξ*v ≤ 1) {dB : Space d→Space d}
    (hdB : MemLp dB 2 (heatLaw
      (pastPosition F depth ξ (j+1) (pastLengths (j+1) history)) v)) :
    let μ := pastPosition F depth ξ (j+1) (pastLengths (j+1) history)
    let Λ := phaseLaw F depth ξ history (j+1)
    let ρ := slopeJoint F depth ξ history (j+1)
    let G := meanSlope F depth ξ history (j+1)
    ∃ R : Space d×Space d→ℝ, llr Λ ((gibbs V).prod (stdGaussian (Space d))) =ᵐ[Λ] R ∧
      Integrable (fun z : Space d×Space d => ‖gradient (fun y => R (y,z.2)) z.1‖^2) Λ ∧
      (klDiv μ (gibbs V)).toReal -
          (∫ x, forceGap V x (gradient V x) (G x) ξ ∂μ) -
          v*(∫ z : Space d×Space d, ‖gradient (fun y => R (y,z.2)) z.1‖^2 ∂Λ) ≤
        (∫ y, Real.log (density μ v y/density (gibbs V) v (y-dB y)) ∂(heatLaw μ v)) +
          ∫ z : (Space d×Space d)×Space d,
            inner ℝ z.1.2 (dB (z.1.1+Real.sqrt v • z.2)) ∂(ρ.prod (stdGaussian (Space d))) := by
  intro μ Λ ρ G
  obtain ⟨U,hU,hIU,hEq,_,_,_,hPlane⟩ :=
    actual_shifted_current_defect F depth hξ (j+1) history hV hIV hm hSC hLip hv hwindow hdB
  have hμ : μ = Λ.fst := by
    unfold μ pastPosition Measure.fst
    rw [pastKernel_eq_frozenPhase F depth ξ (j+1) history]
  have hUeq : gibbs U = Λ.fst := hEq.trans hμ
  obtain ⟨hS,hFi,R,hR,hDer⟩ := scheduled_source_positionFisher F depth hξ history j
    hU.continuous hV hIU hIV hUeq hLip
  have he : (fun z : Space d×Space d => ‖gradient (fun y => R (y,z.2)) z.1‖^2) =ᵐ[Λ]
      (fun z => ‖retainedPositionScore (scheduledPreNoise F depth ξ history j)
        (length (history j).1 (history j).2) ξ V z‖^2) :=
    hDer.mono fun z hz => congrArg (fun e : Space d => ‖e‖^2) (hz z.1)
  have hS' := hS.congr he.symm
  refine ⟨R,hR,hS',?_⟩
  have hFi' := hFi
  rw [← hμ,← integral_congr_ae he] at hFi'
  have hScale := mul_le_mul_of_nonneg_left hFi' hv.le
  linarith only [hPlane,hScale]

end
end ColdStartV13.SourceScheduledShiftedCurrent
