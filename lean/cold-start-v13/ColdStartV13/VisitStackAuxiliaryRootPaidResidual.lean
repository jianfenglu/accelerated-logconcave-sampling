import ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint
import ColdStartV13.VisitCoefficientInitialNativeLagRow
import ColdStartV13.VisitStackBookAtoms

namespace ColdStartV13.VisitStackAuxiliaryRootPaidResidual
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowBlockLift (projectBlock)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientInitialMaterial ColdStartV13.VisitCoefficientInitialBareMotion
open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientInitialZeroFibre ColdStartV13.VisitCoefficientInitialBareRows
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitCoefficientInitialPiola
open ColdStartV13.VisitCoefficientInitialPiolaLift ColdStartV13.VisitCoefficientConcreteInitial
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitStackBookSourceSmooth ColdStartV13.VisitFreshPullback
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint ColdStartV13.VisitStackLocalLagLift
open ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficientFreshRefresh
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)

/-- Exact actual relative-array covector restricted to the original
root port, without treating that port as fresh. -/
def rootCov (C : Data d) (μ : Measure X) (β : ℝ) (e : Fin (Total C.p C.H+1)→ℝ)
    (y : ArraySpace (Total C.p C.H+1) d) : X→L[ℝ]ℝ :=
  (innerSL ℝ (lift e (z μ β (normalizedRead β e y)))).comp
    (port ((0 : Fin (Total C.p C.H)).castSucc))

theorem root_adjoint (C : Data d) :
    (initialP C.p C.H d).adjoint =
      (port ((0 : Fin (Total C.p C.H)).castSucc)).comp (projectBlock (ι:=Fin d) true) := by
  unfold initialP
  rw [ContinuousLinearMap.adjoint_comp,VisitCoefficientInitialPiola.inc_adj,←port_adj,
    ContinuousLinearMap.adjoint_adjoint]

/-- The actual coefficient rough root score is exactly the finite-p
marked covector of the original thermal Book. This attaches the
already proved unit-window scoreEnergy bounds to that same chart. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (θ : X→X≃ᵐX)
    (hθ : Matches C t θ) (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β^2<1) (e : Fin (Total C.p C.H+1)→ℝ)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (k : Bool×Fin d) :
    let a := zslot C y
    let ν := gibbs (scaledPotential C.U C.a)
    residual μ β e (bareScore C t x k) (scoreN C t x k) y =
      VisitStackLocalLagLift.mark (fun x=>(θ x).toEquiv) (rootLog ν t θ) (x,a)
        (rootCov C μ β e y) (split (basisDir k)) := by
  intro a ν
  let P := initialP C.p C.H d
  let T := initialT C.p C.H d x
  let F := VisitCoefficientConcreteInitial.matrix C t
  let g := lift e (z μ β (normalizedRead β e y))
  have hT : HasFDerivAt T P y := P.hasFDerivAt.const_add _
  have hF : ContDiff ℝ 2 F := (VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)
  have hc := VisitStackAuxiliaryNonzeroAdjoint.compressed μ hβ e (bareScore C t x k) T P F k y hT.differentiableAt hF (by rw [hT.fderiv])
  have hc₀ : bareScore C t x k y-gauss F P k (T y) (P y)=gaussianScore C t x a k := rfl
  have hg : inner ℝ g (Nrow T P F k y)=rootCov C μ β e y (tape F k x a) := by
    change inner ℝ g (P.adjoint (phi F k (T y)))=_
    rw [show P.adjoint=_ from root_adjoint C]
    rfl
  have hbase := VisitCoefficientInitialNativeLag.row C ht hθ k x a
  have hdir := tape_eq C ht hθ k x a
  have hS : scoreN C t x k=Nrow T P F k := rfl
  have hC : residual μ β e (bareScore C t x k) (scoreN C t x k) y=
      gaussianScore C t x a k+rootCov C μ β e y (tape F k x a) := by
    rw [hS,hc,hc₀]
    change _+inner ℝ g (Nrow T P F k y)=_
    rw [hg]
  rw [hC,hbase,hdir]
  rfl
end
end ColdStartV13.VisitStackAuxiliaryRootPaidResidual
#print axioms ColdStartV13.VisitStackAuxiliaryRootPaidResidual.actual
