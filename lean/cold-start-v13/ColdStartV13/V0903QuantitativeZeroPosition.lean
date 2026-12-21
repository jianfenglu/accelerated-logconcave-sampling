import ColdStartV13.V0903QuantitativeFirstCoordinate
import ColdStartV13.V0903QuantitativeZeroRegression
import ColdStartV13.V0903TimeProjectedSign
import ColdStartV13.VisitTerminalNativeUpperScores

/-! The Y member of C₀: shift the literal old Y coordinate while leaving
both new Gaussian draws unchanged. The reference force is measurable
from T. The source and observed laws below are the actual Haar densities. -/
namespace ColdStartV13.V0903QuantitativeZeroPosition
open MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalOriginalPhaseVectors (position)
open VisitTerminalOriginalMarks (pos bx_eq)
open VisitComplementDensity (pairDensity stdDensity_pos pairDensity_contDiff)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeScoreCoordinates (mark mark_apply Domain)
open V0903TimeProjectedSign (yinj)
open V0903TimePhysicalKL (fullRead fullRead_apply)
open scoped MeasureTheory Gradient
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "A" => (X×X)×X
local notation "γ" => stdGaussian X
theorem actual (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)
    (df:ContDiff ℝ 2 f)(pf:∀x,0<f x)(η:Fin m→ℝ)(i:Fin m)(β:ℝ)
    (F:A→ℝ)(J r:X→ℝ)(dj:Differentiable ℝ J){K:NNReal}(lj:LipschitzWith K (gradient J))
    (er:∀x,r x=exp (-J x))(iu:MemLp (position f J) 2 μ):
    let T:=fullRead (d:=d) η i β
    let P:=(μ.prod γ).prod γ
    let V:=((volume:Measure X).prod volume).prod (volume:Measure X)
    let g:=pairDensity (E:=X) (pairDensity (E:=X) r)
    let u:=mark (logRatio F g) yinj
    P.map T=densityLaw V F → Domain («X»:=X) V F g →
    P[(fun z:Z=>position f J z.1.1)|MeasurableSpace.comap T inferInstance]=ᵐ[P] u ∘ T:=by
  intro T P V g u lv dom
  apply V0903QuantitativeZeroRegression.actual μ f lf df pf η i β F J r dj lj er (position f J) iu _ lv dom
  intro z q
  rw [VisitTerminalOriginalPhaseVectors.position_test]
  unfold pos
  rw [bx_eq]
  rfl
end
end ColdStartV13.V0903QuantitativeZeroPosition
#assert_standard_axioms ColdStartV13.V0903QuantitativeZeroPosition.actual
