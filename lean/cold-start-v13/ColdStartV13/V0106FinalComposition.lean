import ColdStartV13.V0106OriginalTerminalProjection
import ColdStartV13.V0106OuterPhysical
import ColdStartV13.V0106IndependentKinetic
import ColdStartV13.StandardAxiomAudit

/-! Composition of the verified original projection, kinetic implication,
and physical output proof. The remaining signed-input stock and gain/time
ports are ordinary theorem arguments on the very same record and prices. -/
namespace ColdStartV13.V0106FinalComposition
open ClockScheduledHstarPrice (Data)
open V0106EndToEndReceiver (ReadsOf PricesOf Prepared GainTime)
noncomputable section

/-- `W` supplies the root-clock read. The native force and measured terminal
pair are fixed by their original providers. Both remaining ports use the
same projection-coefficient witness, and keep the requested gain/time price. -/
theorem native_of_remaining (W : ReadsOf)
    (gainTime : ∀ {d : ℕ}, Data d → ℝ) :
    let nativeReads : ReadsOf := fun C => { W C with F := V0106IndependentKinetic.force C }
    let W' : ReadsOf := V0106OriginalTerminalProjection.reads nativeReads
    ∃ B₀ : ℕ,
      let E : PricesOf := V0106OriginalTerminalProjection.prices B₀ gainTime
      Prepared W' E → GainTime W' E →
      ∃ A : ℕ, 0 < ColdStartV13.ConditionDispatch.finalConstant A ∧
        ∀ d : ℕ, ColdStartV13.V0107Main.NativeMain A d := by
  intro nativeReads W'
  obtain ⟨B₀, proj⟩ := V0106OriginalTerminalProjection.actual nativeReads gainTime
  refine ⟨B₀, ?_⟩
  intro E ready gain
  exact V0106OuterPhysical.native_of_kinetic ready proj gain
    (V0106IndependentKinetic.actual W' (by intro d C j k; rfl))

end
end ColdStartV13.V0106FinalComposition

#assert_standard_axioms ColdStartV13.V0106FinalComposition.native_of_remaining
#print axioms ColdStartV13.V0106FinalComposition.native_of_remaining
