import ColdStartV13.VisitGaussianV0704Step27AuxiliaryPair

namespace ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeSolve
open WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

structure Step (d : ℕ) where
  S : V (Fin d)
  W : V (Fin d)
  G : V (Fin d)

/-- Exactly the physical branch of CompareVisit: comparison returns
of the native reference subtrees, the actual same Gaussian shift N,
and the original existing G of this native path. -/
def step (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (k : ℕ) (s : State C.p d) : Step d :=
  let G : E := toLp 2 (readGain n s.cfg)
  let N : E := toLp 2 (n s.cfg.path .shift)
  let ref := fun a=>((reference s a).map (visit C B n k)).getD ⟨0,none,[]⟩
  let S := rawShift C s k (((activeRefs s.cfg.row).map (fun a=>a.2 • (ref a.1).ret)).sum) N
  ⟨S,normalizedW C s S,G⟩

def advance (C : Data d) (s : State C.p d)
    (h : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed)
    (v : Step d) (i : Clock C.p) : State C.p d :=
  let x := center s
  let Q := forceFit C h x (normalizedW C s v.S,v.G)
  let T := gridRows C.q C.L s.cfg (fun j=>v.S j) (fun j=>v.G j)
  output s T Q i

/-- The exact physical W law refers to the actual W field of this
native step, not another innovation with the same distribution. -/
theorem step_mark (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (k : ℕ) (s : State C.p d) :
    (step C B n k s).W=VisitGaussianV0704Step03PhysicalPacket.readMark C B k s n := rfl

/-- The same two native fields consumed by the actual auxiliary price. -/
theorem step_pair (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (k : ℕ) (s : State C.p d) :
    ((step C B n k s).W,(step C B n k s).G)=
      VisitGaussianV0704Step27AuxiliaryPair.pairedRead C B k s n := rfl

end
end ColdStartV13.VisitGaussianPhysicalBranch
#print axioms ColdStartV13.VisitGaussianPhysicalBranch.step_mark
#print axioms ColdStartV13.VisitGaussianPhysicalBranch.step_pair
