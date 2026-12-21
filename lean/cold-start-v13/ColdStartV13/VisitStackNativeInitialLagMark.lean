import ColdStartV13.VisitImpulseNativeLagFixture
import ColdStartV13.VisitCoefficientInitialNativeLagRow
import ColdStartV13.VisitCoefficientInitialEndpoint

namespace ColdStartV13.VisitStackNativeInitialLagMark
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.VisitCoefficientInitialNativeLag
open ColdStartV13.VisitCoefficientInitialPiolaLift ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitCoefficientInitialZeroFibre ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitController
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitFreshOutputEnergy
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)

/-- Actual initial lag on the two tested blocks, source array input
at the literal root slot, while keeping the true nonzero p_A. -/
theorem row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d) (k : Bool×Fin d)
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) :
    let β := VisitCoefficientJointHessianPrice.gain p
    let e := full β (retained C.p C.H ζ s)
    let j := (0:Fin (Total C.p C.H)).castSucc
    let z := readBlock j y
    let v := split (basisDir k)
    let ψ := fun w : X×X=>θ w.1 w.2
    let pA := (innerSL ℝ (lift e (VisitCoefficientReadJets.z μ β (normalizedRead β e y)))).comp (port j)
    VisitCoefficientMaterialAdjoint.residual μ β e (bareScore C t x k) (scoreN C t x k) y =
      ((fderiv ℝ (logChart C t θ) (x,z)).comp (liftMap ψ (x,z))) v+
        pA ((liftMap ψ (x,z) v).2-v.2) := by
  intro β e j z v ψ pA
  let P := initialP C.p C.H d
  let T := initialT C.p C.H d x
  let F := VisitCoefficientConcreteInitial.matrix C t
  let B₀ := bareScore C t x k
  have hT : T y=twoBlock (x,z) := rfl
  have hP : P y=includeBlock true z := rfl
  have hD : HasFDerivAt T P y :=
    P.hasFDerivAt.const_add (includeBlock false x)
  have hCl : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint := by rw [hD.fderiv]
  have hF : ContDiff ℝ 2 F := (VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)
  have hC := VisitImpulseNativeNonzeroAdjoint.compressed μ (physical_gain hp).2.2 e B₀ T P F k y
    hD.differentiableAt hF hCl
  have hPx : P.adjoint=(port j).comp (projectBlock true) := by
    change ((includeBlock true).comp (readBlock j)).adjoint=_
    rw [ContinuousLinearMap.adjoint_comp,←port_adj,ContinuousLinearMap.adjoint_adjoint,inc_adj]
  have hTape : VisitCoefficientInitialPiola.tape F k x z=(liftMap ψ (x,z) v).2-v.2 := by
    rw [liftMap_apply]
    exact tape_eq C ht hθ k x z
  have hPa : inner ℝ (lift e (VisitCoefficientReadJets.z μ β (normalizedRead β e y))) (Nrow T P F k y)=
    pA ((liftMap ψ (x,z) v).2-v.2) := by
    change inner ℝ (lift e (VisitCoefficientReadJets.z μ β (normalizedRead β e y)))
      (P.adjoint (phi F k (T y)))=_
    rw [hPx,hT]
    change pA (VisitCoefficientInitialPiola.tape F k x z)=_
    rw [hTape]
  have hMark := VisitCoefficientInitialNativeLag.row C ht hθ k x z
  change residual μ β e B₀ (Nrow T P F k) y=_
  rw [hC,hPa,hT,hP,←hMark]
  rfl
end
end ColdStartV13.VisitStackNativeInitialLagMark
#print axioms ColdStartV13.VisitStackNativeInitialLagMark.row
