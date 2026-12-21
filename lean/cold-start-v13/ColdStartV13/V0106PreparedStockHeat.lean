import ColdStartV13.V0106PreparedAdapters
import ColdStartV13.V0106SourceHeat
import ColdStartV13.V0106SharpAverage

/-! The bridge to the just-checked genuine V0106SourceHeat donor and
the remaining original sharp-averaging source. Do not replay the legacy
full import closures in the isolated proof lane. -/
namespace ColdStartV13.V0106PreparedStockHeat
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open VisitArrayConditioning ClockScheduledHstarPrice KineticLengthHistoryLaw
open V0106PrefixReceiver V0106PreparedAdapters RandomLengthDisintegration
open VisitImpulseNativeRootAvLog V0106NativeSourceEntropy
noncomputable section
variable {d : ℕ} [Nontrivial (Space d)]

/-- Direct consumer of the exact signed Gaussian heat-drop receipts. -/
theorem heat (C : Data d) [IsProbabilityMeasure (prior C)] (hist : Hist) (j : ℕ) :
    let k := pastLengths j hist
    pre C j k ≠ ⊤ → PointHeat C j k ∧ Integrable (nextReg C j k) lengthScalarLaw := by
  intro k hf
  constructor
  · filter_upwards [KineticSourceHistoryParam.fresh_scalar_supported] with s hs
    exact V0106SourceHeat.retained C (n C) (theta_nonneg C) hist j hs
  · exact (V0106SourceHeat.averaged C (n C) (theta_nonneg C) hist j hf).1

/-- Canonical score pairing (not an alternative vector observable). -/
theorem average (C : Data d) [IsProbabilityMeasure (prior C)]
    (h0 : C.U 0 = 0) (hmode : ∀ x, C.U 0 ≤ C.U x) (hist : Hist) (j : ℕ) :
    let k := pastLengths j hist
    pre C j k ≠ ⊤ →
    (∫s,S C (j+1) (nextKey j k s) ∂lengthScalarLaw) =
      ScoreAlgebra.sharp (∫s,(postAt C j k s).toReal ∂lengthScalarLaw)
        (rNext C j k) (alpha C) (pNext C j k) := by
  intro k hf
  exact (V0106SharpAverage.actual C h0 hmode hist j hf).2.2

end
end ColdStartV13.V0106PreparedStockHeat
#assert_standard_axioms ColdStartV13.V0106PreparedStockHeat.heat
#assert_standard_axioms ColdStartV13.V0106PreparedStockHeat.average

#print axioms ColdStartV13.V0106PreparedStockHeat.heat
#print axioms ColdStartV13.V0106PreparedStockHeat.average
