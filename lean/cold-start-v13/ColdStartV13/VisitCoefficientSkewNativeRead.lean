import ColdStartV13.VisitCoefficientSkewCoordinates
import ColdStartV13.VisitCoefficientOrbitMatrix
import ColdStartV13.VisitCoefficientActualAngular
namespace ColdStartV13.VisitCoefficientSkewNativeRead
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir partialD divergence)
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitCoefficientSkewCoordinates
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientOrbitMatrix
open ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitCoefficientActualAngular
open ColdStartV13.VisitCoefficientActualAngular
open ColdStartV13.VisitCoefficientActualAngular
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => V ι
local notation "Z" => V (Bool×ι)
local notation "W" => V (Option Bool×ι)

omit [DecidableEq ι] in
theorem readof (e : W→W) (he : Differentiable ℝ e) (b : W) (k : Option Bool×ι)
    (y : Z) (v : Z) :
    let f := fun z:Z=>e (b+twoBlocks z) k
    fderiv ℝ f y v=(fderiv ℝ e (b+twoBlocks y) (twoBlocks v)) k := by
  intro f
  let pr : W→L[ℝ]ℝ := EuclideanSpace.proj k
  have hh := pr.hasFDerivAt.comp y ((he (b+twoBlocks y)).hasFDerivAt.comp y (twoBlocks.hasFDerivAt.const_add b))
  exact congrArg (fun L:Z→L[ℝ]ℝ => L v) hh.fderiv

theorem df_times_columns (P : W→W) (hp : Differentiable ℝ P) (K : W→W→L[ℝ]W)
    (b : W) (δ : ℝ) (k : Option Bool×ι) (S : (Bool×ι)→(Bool×ι)→Z→ℝ)
    (hK : ∀i z,δ • K (b+twoBlocks z) (twoBlocks (basisDir i))=
      ∑ j,S j i z • twoBlocks (basisDir j)) (i : Bool×ι) (z : Z) :
    let f := fun t : Z=>(b+twoBlocks t+P (b+twoBlocks t)) k
    corrected δ P K (b+twoBlocks z) (twoBlocks (basisDir i)) k=∑ j,partialD j f z*S j i z := by
  intro f
  let T := b+twoBlocks z
  let e := fun v:W=>v+P v
  let D := fderiv ℝ e T
  let pr : W→L[ℝ]ℝ := EuclideanSpace.proj k
  change pr (δ • D (K T (twoBlocks (basisDir i))))=_
  rw [←map_smul,hK,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  change S j i z*(D (twoBlocks (basisDir j))) k=fderiv ℝ f z (basisDir j)*_
  rw [readof e (differentiable_id.add hp) b k]
  ring

-- Original C¹ stationary pair field, no analytic residual or divergence hypothesis.
theorem gaussian_velocity (M : X→X→L[ℝ]X) (b : X→X) (v : X×X→X×X)
    (hv : ContDiff ℝ 1 v) (he : ∀z,v z=(M z.1 z.2,b z.1))
    (stat : ∀ f : X×X→ℝ,ContDiff ℝ 1 f→HasCompactSupport f→
      ∫ z,fderiv ℝ f z (v z) ∂SignedAngularProductDiv.γ₂ ι=0) (z : Z) :
    join (v (cut z))=∑ j,divergence (skew M j) z • basisDir j := by
  exact actual_velocity M b v hv he stat z
end
end ColdStartV13.VisitCoefficientSkewNativeRead
#print axioms ColdStartV13.VisitCoefficientSkewNativeRead.gaussian_velocity

