import ColdStartV13.V0903TimeObservedKL
import ColdStartV13.V0903TimeTape
import ColdStartV13.V0903TimeLogPayment
import ColdStartV13.V0903TimeKeptScore
import ColdStartV13.V0903TimeCompactDerivative

/-! Kernel checks for the actual two-window entropy derivative, weak tape
identity, and compact time calculus. This is not the terminal KL bound. -/

#assert_standard_axioms ColdStartV13.V0903TimeWindowLaw.both
#assert_standard_axioms ColdStartV13.V0903TimeObservedKL.actual
#assert_standard_axioms ColdStartV13.V0903TimeTape.actual
#assert_standard_axioms ColdStartV13.V0903TimeLogPayment.actual
#assert_standard_axioms ColdStartV13.V0903TimeKeptScore.actual
#assert_standard_axioms ColdStartV13.V0903TimeCompactDerivative.integrable
