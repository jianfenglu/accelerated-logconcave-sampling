import ColdStartV13.FreshCubeResidual
import ColdStartV13.GainAngleRead

/-! Exact signed assembly of the six true pathwise primitives. -/
namespace ColdStartV13.FreshIdealRow
open Set MeasureTheory InnerProductSpace
open ColdStartV13.GainAngleRead ColdStartV13.FreshCubeResidual ColdStartV13.FreshReadoutLoss
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Connecting the true first-clock and second-clock identities with
the two exact ordered gain legs. d₁ and dᵥ occur with opposite signs. -/
theorem signed_row_algebra (r t θ δ ψ : ℝ)
    (X W₀ G₀ W G C horizontal vertical : E) (D : Primitives E)
    (hAxis : C=W-r • D.d₁)
    (hClock : C=W₀-r • D.d₀-(δ/ψ) • D.du)
    (hSkew : G=G₀+δ • D.gd)
    (hHor : horizontal=W-r • D.dv)
    (hVer : vertical=G+(r*ψ) • D.zv) :
    (X+(r*θ) • vertical)+(r*t) • horizontal =
      centerFromPrim r t θ δ ψ X W₀ G₀ D := by
  have hW : W=C+r • D.d₁ := eq_add_of_sub_eq hAxis.symm
  rw [hHor,hVer,hW,hClock,hSkew]
  unfold centerFromPrim localRead
  simp only [smul_sub,smul_add]
  abel

/-- The exact force at the signed row is the original ordered gain
force, with no alteration of the radius or center. -/
theorem exact_force_at_ordered_read (r t θ : ℝ) (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E) (x w g : E) :
    f (r*Real.sqrt (1-t^2-θ^2))
      (x+(r*θ) • A θ 0 x g + (r*t) • orderedRead A r x w g t θ) =
      orderedForce A f r x w g t θ := rfl

end
end ColdStartV13.FreshIdealRow

#print axioms ColdStartV13.FreshIdealRow.signed_row_algebra
#print axioms ColdStartV13.FreshIdealRow.exact_force_at_ordered_read
