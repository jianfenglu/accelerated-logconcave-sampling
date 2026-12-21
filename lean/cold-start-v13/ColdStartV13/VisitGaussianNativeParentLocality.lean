import ColdStartV13.VisitGaussianNativeParentPorts
import ColdStartV13.VisitGaussianNativeParentRefs

namespace ColdStartV13.VisitGaussianV0704Step30ParentReplay
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests
open WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
attribute [local irreducible] VisitGaussianOffTreeCompareVisit.visit

/-- The exact native step can depend only on already-read reference
returns, the old cache and the current paid Gaussian ports. -/
theorem same_step_here (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (k : ℕ) (s : State C.p d)
    (hCache : ∀ p,n p .physical=n' p .physical)
    (h : ∀ a∈paidHere C k s.cfg,n a.1 a.2=n' a.1 a.2) :
    step C B n k s=step C B n' k s := by
  obtain ⟨hN,hG⟩ := ports C n n' k s hCache h
  let rows : Noise C.p d→List E := fun m=>
    (activeRefs s.cfg.row).map (fun a=>a.2 •
      (((reference s a.1).map (visit C B m k)).getD ⟨0,none,[]⟩).ret)
  have hRows : rows n=rows n' := by
    apply List.map_congr_left
    intro a ha
    exact congrArg (fun r : Option (VisitGaussianOffTreeCompareVisit.Result C.p d)=>
      a.2 • (r.getD ⟨0,none,[]⟩).ret) (same_ref_return C B n n' k s hCache h a ha)
  let shift : Noise C.p d→E := fun m=>rawShift C s k (rows m).sum (toLp 2 (m s.cfg.path .shift))
  have hShift : shift n=shift n' :=
    congrArg₂ (fun (xs : List E) (N : Vec d)=>rawShift C s k xs.sum (toLp 2 N)) hRows hN
  exact congrArg₂ (fun (S : E) (G : Vec d)=>(⟨S,normalizedW C s S,toLp 2 G⟩ : Step d))
    hShift hG

end
end ColdStartV13.VisitGaussianV0704Step30ParentReplay
#print axioms ColdStartV13.VisitGaussianV0704Step30ParentReplay.same_step_here
