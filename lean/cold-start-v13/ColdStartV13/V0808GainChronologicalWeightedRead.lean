import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedWindowRead
import ColdStartV13.V0808GainNativeHighCostSplit

/-! The leading and auxiliary chronological directions have the same
literal high curvature read. The unaugmented normal cost occurs once
per lane, and only the second lane includes the held derivative square.
This does not use a uniform-angle direction for the length path. -/
namespace ColdStartV13.V0808GainChronologicalWeightedRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitMomentumCurvatureContraction (weightedScore)
open VisitClockCurvatureInput (weighted_momScore_eq)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open VisitPositionMixedScore (momScore)
open VisitPositionAugmentedHessian (hNRoot hNRoot_budget)
open VisitPositionHessianRoot (hessianRoot)
open VisitNativeAugmentedTest (intoN measured_budget)
open VisitGramGeometry (hsSq)
open VisitActualMatrixAdjoint (std)
open V0808GainNativeHighCostSplit (fixedMultiplier fixedMultiplier_smooth)
open V0808GainChronologicalSideFrames (testedVector radial)
open ClockScheduledRetainedColumn (Reduction Total)
open ClockScheduledHstarPrice (Data)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitJointPhaseWhite (Joint)
open VisitNativeBracketNormalization (fibreMap)
open VisitSparePhysical (precisionGain)
open scoped ENNReal ContDiff BigOperators RealInnerProductSpace
noncomputable section
variable {d n h : ℕ}
local notation "X" => Space d
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n
local notation "Y" => X×X
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

/-- Weighted upper score for the first lane is exactly baseline
curvature. The identity test has derivative zero. -/
theorem unaugmented (κ : Kernel X X) [IsMarkovKernel κ] (A₀ J : X→ℝ)
    (hJ : ContDiff ℝ 2 J) (hPSD : ∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (q : Y) (β : ℝ)
    (hU : DifferentiableAt ℝ (Function.uncurry (relativeJointLog κ A₀ β)) q) :
    ‖weightedScore (κ q.1) (hNRoot J hJ (fun _=>ContinuousLinearMap.id ℝ X) q.1) β q.2‖^2=
      ‖hessianRoot J hJ q.1 (momScore (Function.uncurry (relativeJointLog κ A₀ β)) q)‖^2 := by
  let idField : X → X →L[ℝ] X := fun _ => ContinuousLinearMap.id ℝ X
  have htest := hNRoot_budget J hJ hPSD idField q.1
    (momScore (Function.uncurry (relativeJointLog κ A₀ β)) q)
  change ‖weightedScore (κ q.1) (hNRoot J hJ idField q.1) β q.2‖^2 = _
  rw [←weighted_momScore_eq κ A₀ β (hNRoot J hJ idField) q hU]
  simpa [idField] using htest

/-- Both fields have the original normalized mark α·Z in the same high
law. For the second field the mark is held fixed during the spatial
derivative, which is precisely the paid native Book B2 operator. -/
theorem actual (C : Data d) (ζ : Reduction C.p (h+1))
    (u : Fin (Total C.p (h+1))→ℝ) (s p : ℝ) (k : Joint X→ℝ)
    (E : S (M C.p h)≃S (M C.p h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (κ : Kernel X X) [IsMarkovKernel κ] (A₀ J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (β : ℝ) (a : A (M C.p h)) (q : Y) :
    let j := Fin.last (N C)
    let b := column (height:=h) ζ s p
    let α := precisionGain p*b j
    let z := observedMark k p b E (fibreMap j a q)
    let R := (radial (h:=h) C).toContinuousLinearMap
    let W := fixedMultiplier E R a (testedVector C u)
    let U := Function.uncurry (relativeJointLog κ A₀ β)
    DifferentiableAt ℝ U q →
    momScore U q=α • z →
    ‖weightedScore (κ q.1) (hNRoot J hJ (fun _=>ContinuousLinearMap.id ℝ X) q.1) β q.2‖^2+
    ‖weightedScore (κ q.1) (hNRoot J hJ (intoN W) q.1) β q.2‖^2 =
      2*‖hessianRoot J hJ q.1 (α • z)‖^2+
        hsSq (std (I:=Fin d)) (fderiv ℝ (fun x : X=>W x (α • z)) q.1) := by
  intro j b α z R W U hU hz
  have h₁ := unaugmented κ A₀ J hJ hPSD q β hU
  change _=‖hessianRoot J hJ q.1 (momScore U q)‖^2 at h₁
  have hW : DifferentiableAt ℝ W q.1 :=
    (fixedMultiplier_smooth E hE hI R a (testedVector C u)).differentiable (by norm_num) _
  have h₂ :
      ‖weightedScore (κ q.1) (hNRoot J hJ (intoN W) q.1) β q.2‖^2 =
        ‖hessianRoot J hJ q.1 (α • z)‖^2+
          hsSq (std (I:=Fin d)) (fderiv ℝ (fun x : X=>W x (α • z)) q.1) :=
    measured_budget κ A₀ J hJ hPSD W q (α • z) (r:=1) hW hU (by simpa only [one_smul] using hz)
      |>.trans (by rw [one_pow,one_mul])
  rw [h₁,hz,h₂]
  ring

#assert_standard_axioms ColdStartV13.V0808GainChronologicalWeightedRead.unaugmented
#assert_standard_axioms ColdStartV13.V0808GainChronologicalWeightedRead.actual
end
end ColdStartV13.V0808GainChronologicalWeightedRead
