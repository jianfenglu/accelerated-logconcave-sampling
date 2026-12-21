import ColdStartV13.VisitTerminalRoughZCE
import ColdStartV13.VisitTerminalOriginalPhaseVectors

namespace ColdStartV13.VisitStackAuxiliaryBPActualUpperMoments
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack equiv)
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitTerminalNativeUpperScores (read)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitTerminalRowMarkMoments (idFour)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)
local notation "B" => Block d n

/-- The entire same original noisy observation has finite fourth
moment; its retained position, physical bank and actual spare are
read together by one continuous linear map. This provides the
reference-direction integrability for U and F₀ without new scores. -/
theorem actual (μ : Measure S) [IsProbabilityMeasure μ] (hm : HasMoment μ)
    (η : Fin n→ℝ) (p : ℝ) :
    let O := hi (fun x : S=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
    MemLp O 4 (μ.prod (stdGaussian X)) := by
  intro O
  let σ := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
  let τ := Real.sqrt (1-σ^2)
  let P : (S×X)→L[ℝ](B×X) :=
    (((equiv d n).toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ S X)).prod
      (ContinuousLinearMap.snd ℝ S X)
  let D : (S×X)→L[ℝ]B := (read σ τ).comp P
  change MemLp (⇑D) 4 (μ.prod (stdGaussian X))
  exact (idFour (prod_hasMoment hm (std_hasMoment (E:=X)))).continuousLinearMap_comp D

end
end ColdStartV13.VisitStackAuxiliaryBPActualUpperMoments
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualUpperMoments.actual
