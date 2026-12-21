import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.V0704PhysicalPrice

/-! Apply the already checked same-tape TV price to the exact selected
physical schedule and a measured impulse marginal. This module only
handles the analytic price/law conversion; the actual native RMS and law
are supplied by Step74 itself in V0704CanonicalPhysical. -/
namespace ColdStartV13.V0704SelectedPhysicalPrice
open MeasureTheory ProbabilityTheory ClockScheduledHstarPrice
open VisitArrayConditioning VisitGaussianSupply VisitOuterArithmetic
open V0704PhysicalPrice V0704PhaseArithmetic TVTransfer
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

theorem actual (C : Data d) (X P : E) (u v : ℝ) (f g : Realization d→E)
    (ν : Measure E) (hLaw : HasLaw g ν μ) (hF : AEMeasurable f μ)
    (hI : Integrable (fun w=>‖f w-g w‖^2) μ) :
    let b := (1/2)*sampleLength (1/16) u v
    let e := Precision.ε₀ C.A C.k
    let ξ := Precision.ξ C.A C.k C.κ
    (∫ w,‖f w-g w‖^2 ∂μ)≤(|b| * e^3*(1+‖X‖+‖P‖+Real.sqrt (d:ℝ)))^2 →
    eventTV (tapeRead μ f X b ξ) (phaseRead X b ξ ν)≤e^2*(1+‖X‖+‖P‖) := by
  intro b e ξ hCost
  have h := from_same_tape C.A C.cutoff C.eps C.κ C.hA
    (zero_le_one.trans C.hk) C.hku μ f g hF hLaw.aemeasurable X P u v
    C.pars.2.2 hI hCost
  change eventTV (tapeRead μ f X b ξ) (tapeRead μ g X b ξ)≤e^2*(1+‖X‖+‖P‖) at h
  have hRead : tapeRead μ g X b ξ=phaseRead X b ξ ν :=
    V0704PhaseArithmetic.read_of_law μ hLaw X b ξ
  exact hRead ▸ h

end
end ColdStartV13.V0704SelectedPhysicalPrice
#print axioms ColdStartV13.V0704SelectedPhysicalPrice.actual
