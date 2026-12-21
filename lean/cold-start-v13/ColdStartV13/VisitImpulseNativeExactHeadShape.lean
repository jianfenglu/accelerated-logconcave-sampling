import ColdStartV13.VisitImpulseNativeStaticRootPack

namespace ColdStartV13.VisitImpulseNativeExactHead
open MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.InitialBlockCoordinates
open ColdStartV13.HeatTail ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitImpulseInitialBlockRN ColdStartV13.VisitImpulseNativeStaticRootPack
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitRankOneGaussian
noncomputable section
variable {d n p : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "E" => State d n

def formula (F : Frame p q L X) (J : X→L[ℝ]A) (y : E) : E :=
  let z := J.adjoint y.2
  let B := initialBlock F (y.1,z)
  (y.1+(1/2:ℝ) • B,y.2+J (B-z))

/-- The exact complement, root read and position read determine every
output coordinate of the original initial shear. This separate
algebraic port does not unfold a probability law or relative density. -/
theorem shape (F : Frame p q L X) (J : X→L[ℝ]A)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) (H : E→E)
    (hRead : ∀ y,(H y).1=y.1+(1/2:ℝ) • initialBlock F (y.1,J.adjoint y.2) ∧
      remComp J hJ (H y).2=remComp J hJ y.2 ∧
      J.adjoint (H y).2=initialBlock F (y.1,J.adjoint y.2)) :
    H=formula F J := by
  funext y
  obtain ⟨hX,hr,hB⟩ := hRead y
  apply Prod.ext hX
  have hr' := congrArg (fun x : Complement J=>(x:A)) hr
  simp only [remComp_apply_coe] at hr'
  change (H y).2-J (J.adjoint (H y).2)=y.2-J (J.adjoint y.2) at hr'
  rw [hB] at hr'
  change (H y).2=y.2+J (initialBlock F (y.1,J.adjoint y.2)-J.adjoint y.2)
  rw [map_sub]
  exact (sub_eq_iff_eq_add.mp hr').trans (by abel)

end
end ColdStartV13.VisitImpulseNativeExactHead
#print axioms ColdStartV13.VisitImpulseNativeExactHead.shape
