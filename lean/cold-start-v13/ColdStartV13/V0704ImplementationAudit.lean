import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0704DriverKernel

/-! Separate strict consumer for Lemma (implementation). Both the literal
fixed-length theorem and its inputs to the driver telescope are checked. -/

#assert_standard_axioms ColdStartV13.V0704NativeImplementation.implementation
#assert_standard_axioms ColdStartV13.V0704DriverKernel.fixed_length
#assert_standard_axioms ColdStartV13.V0704DriverKernel.estimates
