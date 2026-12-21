import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import ColdStartV13.VisitDerivativePriceAssembly
namespace ColdStartV13.VisitProjectedAffinePrice
open Set Filter MeasureTheory
noncomputable section
variable {X E F : Type*} [m₀ : MeasurableSpace X] (m : MeasurableSpace X) (μ : @Measure X m₀)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
set_option maxHeartbeats 700000
/-- If a coefficient and offset depend on retained data only, an affine
mark in the genuine momentum conditional score is projected at exactly
the same precision change. No boundedness is needed for the pull-out,
beyond the displayed true L¹ tests. -/
theorem affine {z Z : X→E} (hZ : μ[Z|m]=ᵐ[μ] z)
    (hm : m≤m₀) [SigmaFinite (μ.trim hm)] (A : X→E→L[ℝ]F) (c : X→F)
    (hA : StronglyMeasurable[m] A) (hc : StronglyMeasurable[m] c) (hcI : Integrable c μ)
    (hI : Integrable Z μ) (hAI : Integrable (fun x=>A x (Z x)) μ) :
    μ[fun x=>A x (Z x)+c x|m]=ᵐ[μ] fun x=>A x (z x)+c x := by
  let P := (ContinuousLinearMap.apply ℝ F (E:=E)).flip
  have h := condExp_bilin_of_stronglyMeasurable_left P hA hAI hI
  have h' := condExp_add hAI hcI m
  have h'' : μ[c|m]=ᵐ[μ] c := Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hc hcI)
  filter_upwards [h',h,h'',hZ] with x ha hb hc hz
  change μ[(fun y=>A y (Z y))+c|m] x=_
  change μ[(fun y=>A y (Z y))+c|m] x=μ[fun y=>A y (Z y)|m] x+μ[c|m] x at ha
  change μ[fun y=>A y (Z y)|m] x=A x (μ[Z|m] x) at hb
  rw [ha,hb,hc,hz]
end
end ColdStartV13.VisitProjectedAffinePrice
#print axioms ColdStartV13.VisitProjectedAffinePrice.affine
