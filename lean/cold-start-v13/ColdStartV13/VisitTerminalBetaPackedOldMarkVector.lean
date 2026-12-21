import ColdStartV13.VisitTerminalBetaPackedOldMarks
import ColdStartV13.VisitTerminalBetaFlatWeakVectorField

namespace ColdStartV13.VisitTerminalBetaPackedOldMarkVector
open Real InnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (X S)
open ColdStartV13.VisitTerminalBetaPackedOldMarks (old)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field inner_eq)
open ColdStartV13.VisitComplementDensity (pairDensity)
noncomputable section

/-- The same literal original β-unit old physical row as a vector:
adding G₀ and moving to the original padded basis changes neither
this old relative score nor its law. -/
theorem actual {m d : ℕ} (f : S m d→ℝ) (hf : ContDiff ℝ 1 f) (hf₀ : ∀x,0<f x)
    {c : ℝ} (hc : 0<c) (z : S m d×X d) (G : X d)
    (r : vec (Option (Fin (m+1)))) :
    let P := ColdStartV13.VisitTerminalBetaFullNativeB0Law.pack m d
    let g := fun x : X d×New m d=>pairDensity f (P.symm x)*c
    field g (P z,G) r=field f z (old r) := by
  intro P g
  apply ext_inner_left ℝ
  intro q
  rw [inner_eq,inner_eq]
  exact VisitTerminalBetaPackedOldMarks.actual f hf hf₀ hc z G r q

end
end ColdStartV13.VisitTerminalBetaPackedOldMarkVector
#print axioms ColdStartV13.VisitTerminalBetaPackedOldMarkVector.actual
