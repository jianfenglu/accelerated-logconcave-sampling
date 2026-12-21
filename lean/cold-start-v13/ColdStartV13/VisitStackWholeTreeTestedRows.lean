import ColdStartV13.VisitNativeChronologicalBridge

namespace ColdStartV13.VisitStackWholeTreeTestedRows
open Set Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitGramGeometry (hsSq)
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- The full Hilbert–Schmidt bill is an exact sum over physical
output blocks, never a dimension-times-operator-norm estimate. -/
theorem hs_rows {J : Type*} [Fintype J] (basis : OrthonormalBasis J ℝ X)
    (D : X→L[ℝ]A) :
    hsSq basis D=∑ k : Fin m,hsSq basis ((readBlock k).comp D) := by
  unfold hsSq
  simp only [ContinuousLinearMap.comp_apply]
  simp_rw [full_energy]
  rw [Finset.sum_comm]

private theorem row_derivative (C : S≃S) (hC : Differentiable ℝ C)
    (k : Fin m) (y : S) :
    fderiv ℝ (fun a : A=>readBlock k (C (y.1,a)).2) y.2=
      (readBlock k).comp (dArray C y) := by
  have h := (((ContinuousLinearMap.snd ℝ X A).hasFDerivAt).comp y.2
    ((hC y).hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)))
  have hr : HasFDerivAt (fun a : A=>(C (y.1,a)).2) (dArray C y) y.2 := h
  exact ((readBlock k).hasFDerivAt.comp y.2 hr).fderiv

/-- If the physical tagged output row of the whole tree is the same
as its chronological endpoint row, their W rows agree at the same raw
input. The chronological chart's inverse does not appear. -/
theorem row_test (C D : S≃S) (hC : Differentiable ℝ C) (hD : Differentiable ℝ D)
    (k : Fin m) (hRow : ∀ y,readBlock k (C y).2=readBlock k (D y).2)
    (y : S) (b : Fin m→ℝ) (z : X) :
    readBlock k (dArray C y (lift b z)-lift b z)=
      readBlock k (dArray D y (lift b z)-lift b z) := by
  have he : (fun a : A=>readBlock k (C (y.1,a)).2) =
      (fun a : A=>readBlock k (D (y.1,a)).2) :=
    funext (fun a=>hRow (y.1,a))
  have h := congrArg (fun f : A→X=>fderiv ℝ f y.2) he
  rw [row_derivative C hC k y,row_derivative D hD k y] at h
  simp only [map_sub]
  exact congrArg (fun T : A→L[ℝ]X=>T (lift b z)-readBlock k (lift b z)) h

/-- The positional derivative of the same tested row keeps the
entire observed full tree fixed, using the inverse of C on BOTH sides. -/
theorem frozen_rows (C D : S≃S) (hC : Differentiable ℝ C) (hD : Differentiable ℝ D)
    (k : Fin m) (hRow : ∀ y,readBlock k (C y).2=readBlock k (D y).2)
    (a' : A) (b : Fin m→ℝ) (z : X) (ω : ℝ) (x : X) :
    fderiv ℝ (fun u : X=>ω • readBlock k
      (dArray C (C.symm (u,a')) (lift b z)-lift b z)) x=
    fderiv ℝ (fun u : X=>ω • readBlock k
      (dArray D (C.symm (u,a')) (lift b z)-lift b z)) x := by
  have h : (fun u : X=>ω • readBlock k
      (dArray C (C.symm (u,a')) (lift b z)-lift b z)) =
    (fun u : X=>ω • readBlock k (dArray D (C.symm (u,a')) (lift b z)-lift b z)) :=
    funext (fun u=>congrArg (ω • ·) (row_test C D hC hD k hRow (C.symm (u,a')) b z))
  rw [h]

end
end ColdStartV13.VisitStackWholeTreeTestedRows
#print axioms ColdStartV13.VisitStackWholeTreeTestedRows.hs_rows
#print axioms ColdStartV13.VisitStackWholeTreeTestedRows.row_test
#print axioms ColdStartV13.VisitStackWholeTreeTestedRows.frozen_rows
