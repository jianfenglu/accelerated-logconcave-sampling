import ColdStartV13.V0903TimeBorelPair
import ColdStartV13.V0903TimeBorelEntropy
namespace ColdStartV13.V0903TimeWindowObservables
open MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning (Space)
open V0903TimeScoreCoordinates (Domain mark continuous_mark)
open RelativeDeBruijn (densityLaw logRatio)
noncomputable section
variable {B Z E:Type*}[MeasurableSpace B][MeasurableSpace Z][NormedAddCommGroup E][NormedSpace ℝ E]
    [FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
    [MeasurableSpace.CountableOrCountablyGenerated B E] {d:ℕ}
local notation "X" => Space d

/-- For one authentic physical read: both the entropy on the observed
law and the normalized signed pairing back on the physical tape are
Borel jointly in the parameters. No kernel on the old time-varying
tapes and no jointly chosen conditional score are prerequisites. -/
theorem actual (P:B→Measure Z)(prob:∀b,IsProbabilityMeasure (P b))(T:B→Z→E)(mt:∀b,Measurable (T b))
    (ν:Measure E)[SFinite ν](R:Measure E)[IsFiniteMeasure R](F:B→E→ℝ)(mF:Measurable F.uncurry)
    (g:E→ℝ)(mg:Measurable g)(L O:X→L[ℝ]E)(β:B→ℝ)(mb:Measurable β)
    (law:∀b,(P b).map (T b)=densityLaw ν (F b) ∧ Domain («X»:=X) ν (F b) g):
    Measurable (fun b=>(klDiv ((P b).map (T b)) R).toReal) ∧
    Measurable (fun b=>(∫z,inner ℝ (mark (logRatio (F b) g) L (T b z)) (mark (logRatio (F b) g) O (T b z)) ∂P b)/β b) := by
  have ret (b):IsProbabilityMeasure (densityLaw ν (F b)):=by
    let :IsProbabilityMeasure (P b):=prob b
    rw [←(law b).1]
    exact (Measure.isProbabilityMeasure_map_iff (mt b).aemeasurable).2 inferInstance
  have H:=V0903TimeBorelEntropy.entropy ν F mF ret R
  have eq (b):(P b).map (T b)=densityLaw ν (F b):=(law b).1
  constructor
  · simpa only [eq] using H
  have J:=V0903TimeBorelPair.actual ν F mF (fun b=>(law b).2.1) g mg
    (fun b=>(law b).2.2.2.1.differentiable (by norm_num)) L O
  have same(b): (∫z,inner ℝ (mark (logRatio (F b) g) L (T b z)) (mark (logRatio (F b) g) O (T b z)) ∂P b)=
      ∫y,inner ℝ (mark (logRatio (F b) g) L y) (mark (logRatio (F b) g) O y) ∂densityLaw ν (F b):=by
    rw [←eq b,integral_map (mt b).aemeasurable (((continuous_mark _ (law b).2.2.2.1 L).inner
      (continuous_mark _ (law b).2.2.2.1 O)).aestronglyMeasurable)]
  simp only [same]
  exact J.div mb
end
end ColdStartV13.V0903TimeWindowObservables
#assert_standard_axioms ColdStartV13.V0903TimeWindowObservables.actual
