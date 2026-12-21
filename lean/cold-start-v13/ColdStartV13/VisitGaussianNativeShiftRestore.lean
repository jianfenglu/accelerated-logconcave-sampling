import ColdStartV13.VisitGaussianOffTreeCompareVisit

namespace ColdStartV13.VisitGaussianPhysicalReplayW
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeSolve
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- The normalized W, together with the old genuinely known tables,
recovers the actual comparison shift. This removes *all* already
consumed private auxiliary primitives from any future physical entry
history; only their emitted W marks survive. -/
def restore (C : Data d) (s : State C.p d) (w : E) : E :=
  readCorrection s+(s.cfg.row.radius*VisitShift.endpoint (radiusRatio C s)) • w

theorem restore_normalized (C : Data d) (s : State C.p d)
    (h : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed) (S : E) :
    restore C s (normalizedW C s S)=S := by
  have hω : 0<VisitShift.endpoint (radiusRatio C s) := by
    unfold VisitShift.endpoint
    apply Real.sqrt_pos.2
    nlinarith [pow_le_pow_left₀ (ratio_pos C h).le h.ratio_hi 2]
  have hr := (mul_pos (radius_pos C h) hω).ne'
  simp only [restore,normalizedW,smul_smul,mul_inv_cancel₀ hr,one_smul]
  abel

end
end ColdStartV13.VisitGaussianPhysicalReplayW
#print axioms ColdStartV13.VisitGaussianPhysicalReplayW.restore_normalized
