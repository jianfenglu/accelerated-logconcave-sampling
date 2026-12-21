import ColdStartV13.VisitPhysicalFibreReadout
import ColdStartV13.V0704PhaseArithmetic

/-! The actual fixed-length transition uses the original runtime addressed
physical impulses and its two separately addressed independent Gaussian
slots, with the exact position gain and momentum normalization. -/
namespace ColdStartV13.V0704PhysicalFibreLaw
open MeasureTheory ProbabilityTheory VisitArrayConditioning VisitGaussianSupply
open VisitController VisitDriverTape VisitPhysicalFibreReadout V0704PhaseArithmetic
noncomputable section
variable {p d : ℕ}
local notation "E" => Space d

theorem actual (q L ξ : ℝ) (hξ : 0<ξ) (n : ℕ) {g : Vec d→Vec d} (hg : Measurable g)
    (t : ℕ) (w : E×E) (s : ℝ) :
    let f := fun ω=>fixedImpulse (p:=p) q L n g t w (s,ω)
    let m := baseMeasure d
    let γ := stdGaussian E
    blockKernel (fixedRead (p:=p) q L ξ n g t w) s =
      ((m.prod γ).prod γ).map (fun z=>observe w.1 (s/2) ξ ((f z.1.1,z.1.2),z.2)) := by
  intro f m γ
  have hf : Measurable f := (fixedImpulse_measurable _ _ _ hg t w).comp
    (measurable_const.prodMk measurable_id)
  rw [actual_fixed_length_whitened _ _ _ hξ _ hg]
  exact ModeratePhysicalReadout.physical_pair_realized m f hf hξ w.1 (s/2)

end
end ColdStartV13.V0704PhysicalFibreLaw
#print axioms ColdStartV13.V0704PhysicalFibreLaw.actual
