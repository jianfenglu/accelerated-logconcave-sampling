import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.FixedHistoryKernel

namespace ColdStartV13.VisitMeanForceZeroGainFittedStep
open MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitGrid ComparisonTableTree ComparisonTableTree.Frame
open ClockScheduledHstarPrice ImplicitRowMap FixedHistoryKernel ComparisonImpulseGrowth
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Ω" => E×E
local notation "Γ" => (Measure.prod (stdGaussian E) (stdGaussian E))

def localChild (C : Data d) (i j : Clock C.p) (l : List (Clock C.p)) (u : E×Ω) : E :=
  let r := radius C.q i l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
  C.frame.localSolve r hr.1 hr.2 u.1 u.2.1 u.2.2 (outIndex j)

theorem localChild_measurable (C : Data d) (i j : Clock C.p) (l : List (Clock C.p)) :
    Measurable (localChild C i j l) := by
  let r := radius C.q i l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
  obtain ⟨_,h⟩ := Frame.localRight_lipschitz (D:=E×Ω) C.p C.q C.L r
    (LipschitzWith.prod_fst (α:=E) (β:=Ω))
    ((LipschitzWith.prod_fst (α:=E) (β:=E)).comp (LipschitzWith.prod_snd (α:=E) (β:=Ω)))
    ((LipschitzWith.prod_snd (α:=E) (β:=E)).comp (LipschitzWith.prod_snd (α:=E) (β:=Ω)))
  have hSol := solve_lipschitz _ _ (C.frame.local_force_lip hr.1 hr.2)
    (C.frame.local_row r hr.1 hr.2) C.frame.local_contract
  exact ((Frame.pi_eval_lipschitz (outIndex j)).comp (hSol.comp h)).continuous.measurable

def kernel (C : Data d) (i j : Clock C.p) (l : List (Clock C.p)) : Kernel E E :=
  frozenKernel Γ (localChild C i j l) (localChild_measurable C i j l)

instance kernel_markov (C : Data d) (i j : Clock C.p) (l : List (Clock C.p)) :
    IsMarkovKernel (kernel C i j l) := by unfold kernel; infer_instance

end
end ColdStartV13.VisitMeanForceZeroGainFittedStep
#print axioms ColdStartV13.VisitMeanForceZeroGainFittedStep.kernel_markov
