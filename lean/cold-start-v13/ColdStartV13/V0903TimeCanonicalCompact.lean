import ColdStartV13.V0903TimeOriginalCompact
import ColdStartV13.V0903ChartUniqueness
namespace ColdStartV13.V0903TimeCanonicalCompact
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitSubarrayCoordinates (spareCompletion)
open ScheduledComparisonLaw (phaseLaw)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitEdropNativeImpulseMap (chartMap)
open VisitActualTraceSlots (physicalCount)
open V0903TimeOriginalFamily (fill)
open V0903TimePhysicalKL (kept moved)
open HeatTail (heatLaw)
open GibbsCurvature (gibbs scaledPotential)
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- Closed-clock integration for the unique physical chart itself, not
for an independently selected witness. In particular a different
likelihood selected to differentiate along time need not be identified:
at this stage the scalar entropy only uses its actual sampled law. -/
theorem actual (D:Data d) (hist:ℕ→ℝ×ℝ) (step:ℕ)
    (ζ:Reduction D.p ((D.H-1)+1)){β:ℝ}(hb:β^2<1):
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let m:=physicalCount D.p h+Wn D.p h
    let i:Fin m:=⟨0,by
      change 0<physicalCount D.p h+Wn D.p h
      have:0<physicalCount D.p h:=Nat.zero_lt_succ _;omega⟩
    let η:=physicalCoeffs ζ
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let μ:=fun s=>(fill Λ (spareCompletion (η s))).map (chartMap D.frame 0 0)
    let prior:=gibbs (scaledPotential D.U D.a)
    let γ:=stdGaussian X
    let r:=sqrt (1-(1/2:ℝ)^2)
    let Q:=((heatLaw prior (r^2)).prod γ).prod γ
    let R:=(heatLaw prior 1).prod γ
    let F:=fun s=>(klDiv (moved μ η i β s) Q).toReal-(klDiv (kept μ η i β s) R).toReal
    ContinuousOn F (Icc (1/32:ℝ) (1/16)) ∧ IntervalIntegrable (deriv F) volume (1/32) (1/16) := by
  intro h ξ m i η Λ μ prior γ r Q R F
  obtain ⟨C,⟨E,e⟩,rows,_,all⟩:=V0903TimeOriginalCompact.actual D
  have eq:=V0903SelectedChart.actual D.frame D.p1 0 0 C E e (rows 0 0)
  have fin:=all hist step ζ β hb
  simpa only [F,μ,η,Λ,i,m,h,ξ,Q,R,prior,γ,r,eq,Pi.sub_def] using fin
end
end ColdStartV13.V0903TimeCanonicalCompact
#assert_standard_axioms ColdStartV13.V0903TimeCanonicalCompact.actual
