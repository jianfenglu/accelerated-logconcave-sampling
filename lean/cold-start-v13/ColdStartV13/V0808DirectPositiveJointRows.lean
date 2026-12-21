import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPhysicalRows
import ColdStartV13.VisitFreshPhysicalSplit
import ColdStartV13.V0808DirectPositiveClockInverse
import ColdStartV13.V0808DirectPositiveClockForce
import ColdStartV13.VisitPricedGainFlux

namespace ColdStartV13.V0808DirectPositiveJointRows
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.V0808DirectPositiveClockInverse ColdStartV13.V0808DirectPositiveClockForce
open ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.V0808DirectPhysicalRows (tape gaussian)
open ColdStartV13.V0808DirectPositiveCompression ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitPricedGainFlux (tr)
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Op" => W→L[ℝ]W
local notation "I" => Icc (0:ℝ) (1/2)
local notation "U" => Set.prod I (univ : Set W)
local notation "J" => Set.prod I (univ : Set (X×X))

def phiJoint (C₀ : Data d) (i : Fin d) (a : ℝ×W) : W :=
  (inverseRow C₀ a).adjoint (basisDir (true,i))

theorem phiJoint_smoothAt (C₀ : Data d) (i : Fin d) {a : ℝ×W} (ha : a.1∈I) :
    ContDiffAt ℝ 2 (phiJoint C₀ i) a := by
  let E := (ContinuousLinearMap.apply ℝ W (basisDir (true,i))).comp
    (ContinuousLinearMap.adjoint : Op≃ₗᵢ[ℝ]Op).toContinuousLinearEquiv.toContinuousLinearMap
  exact E.contDiff.contDiffAt.comp a (inverseRow_smoothAt C₀ ha)

theorem phiJoint_contOn (C₀ : Data d) (i : Fin d) :
    ContinuousOn (phiJoint C₀ i) U := by
  intro a ha
  exact (phiJoint_smoothAt C₀ i ha.1).continuousAt.continuousWithinAt

theorem phiJoint_slice (C₀ : Data d) (i : Fin d) (t : ℝ) :
    phi (VisitCoefficientConcreteInitial.matrix C₀ t) (true,i)=fun y=>phiJoint C₀ i (t,y) := by
  funext y
  unfold phi phiJoint
  rw [V0808DirectPositiveClockInverse.slice]

theorem phiJoint_sliceJac (C₀ : Data d) (i : Fin d) (t : ℝ) (ht : t∈I) (y : W) :
    fderiv ℝ (phi (VisitCoefficientConcreteInitial.matrix C₀ t) (true,i)) y=
      jac (phiJoint C₀ i) t y := by
  rw [phiJoint_slice]
  exact (((phiJoint_smoothAt C₀ i (a:=(t,y)) ht).differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right _ _)).fderiv

theorem phiJoint_jac_contOn (C₀ : Data d) (i : Fin d) :
    ContinuousOn (fun a : ℝ×W=>jac (phiJoint C₀ i) a.1 a.2) U := by
  intro a ha
  let T := (ContinuousLinearMap.compL ℝ W (ℝ×W) W).flip (ContinuousLinearMap.inr ℝ ℝ W)
  have h : ContinuousAt (fderiv ℝ (phiJoint C₀ i)) a :=
    ((phiJoint_smoothAt C₀ i ha.1).fderiv_right (m:=1) (by norm_num)).continuousAt
  change ContinuousWithinAt (T ∘ fderiv ℝ (phiJoint C₀ i)) U a
  exact (T.continuous.continuousAt.comp h).continuousWithinAt

theorem tape_cont (C₀ : Data d) (i : Fin d) :
    ContinuousOn (fun a : ℝ×(X×X)=>tape C₀ a.1 a.2.1 a.2.2 (true,i)) J := by
  let T : ℝ×(X×X)→ℝ×W := fun a=>(a.1,twoBlock a.2)
  have hT : Continuous T := continuous_fst.prodMk (twoBlock.continuous.comp continuous_snd)
  have hP : ContinuousOn (fun a=>projectBlock true (phiJoint C₀ i (T a))) J :=
    (projectBlock true).continuous.comp_continuousOn
      ((phiJoint_contOn C₀ i).comp hT.continuousOn (fun a ha=>⟨ha.1,mem_univ _⟩))
  have he : (fun a : ℝ×(X×X)=>tape C₀ a.1 a.2.1 a.2.2 (true,i))=fun a=>projectBlock true (phiJoint C₀ i (T a)) := by
    funext a
    unfold tape
    rw [phiJoint_slice]
    simp [T,twoBlock]
  rwa [he]

/-- The actual initial Gaussian residual has a time-continuous native
coefficient formula. The divergence trace uses precisely the same
partial spatial fderiv as the original fixed-clock score. -/
theorem gaussian_cont (C₀ : Data d) (i : Fin d) :
    ContinuousOn (fun a : ℝ×(X×X)=>gaussian C₀ a.1 a.2.1 a.2.2 (true,i)) J := by
  let T : ℝ×(X×X)→ℝ×W := fun a=>(a.1,twoBlock a.2)
  let S := initialP C₀.p C₀.H d
  let L := fun a : ℝ×(X×X)=>includeBlock true a.2.2
  let M := fun a : ℝ×(X×X)=>phiJoint C₀ i (T a)
  let D := fun a : ℝ×(X×X)=>jac (phiJoint C₀ i) (T a).1 (T a).2
  let G := fun a : ℝ×(X×X)=>inner ℝ (L a) (M a)-tr ((D a).comp (S.comp S.adjoint))
  have hT : Continuous T := continuous_fst.prodMk (twoBlock.continuous.comp continuous_snd)
  have hmaps : MapsTo T J U := fun a ha=>⟨ha.1,mem_univ _⟩
  have hM : ContinuousOn M J := (phiJoint_contOn C₀ i).comp hT.continuousOn hmaps
  have hD : ContinuousOn D J := (phiJoint_jac_contOn C₀ i).comp hT.continuousOn hmaps
  have hL : Continuous L := (includeBlock true).continuous.comp continuous_snd.snd
  have hD' : ContinuousOn (fun a=>(D a).comp (S.comp S.adjoint)) J := hD.clm_comp continuousOn_const
  have hG : ContinuousOn G J :=
    (hL.continuousOn.inner hM).sub (tr.continuous.comp_continuousOn hD')
  have hA : ContinuousOn (fun a : ℝ×(X×X)=>(mark C₀.frame a.1 a.2.1 a.2.2 .array) i) J :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (array_cont C₀)
  apply (hA.sub hG).congr
  intro a ha
  change gaussian C₀ a.1 a.2.1 a.2.2 (true,i)=
    (mark C₀.frame a.1 a.2.1 a.2.2 .array) i-(inner ℝ (L a) (M a)-tr ((D a).comp (S.comp S.adjoint)))
  unfold gaussian gauss
  change (mark C₀.frame a.1 a.2.1 a.2.2 .array) i-
      (inner ℝ (L a) (phi (VisitCoefficientConcreteInitial.matrix C₀ a.1) (true,i) (twoBlock a.2))-
        tr ((fderiv ℝ (phi (VisitCoefficientConcreteInitial.matrix C₀ a.1) (true,i)) (twoBlock a.2)).comp
          (S.comp S.adjoint)))=
    (mark C₀.frame a.1 a.2.1 a.2.2 .array) i-(inner ℝ (L a) (M a)-tr ((D a).comp (S.comp S.adjoint)))
  have hphi : phi (VisitCoefficientConcreteInitial.matrix C₀ a.1) (true,i) (twoBlock a.2)=M a :=
    congrFun (phiJoint_slice C₀ i a.1) (twoBlock a.2)
  have hjac : fderiv ℝ (phi (VisitCoefficientConcreteInitial.matrix C₀ a.1) (true,i))
      (twoBlock a.2)=D a := phiJoint_sliceJac C₀ i a.1 ha.1 (twoBlock a.2)
  rw [hphi,hjac]

#print axioms phiJoint_smoothAt
#print axioms tape_cont
#print axioms gaussian_cont
end
end ColdStartV13.V0808DirectPositiveJointRows

#assert_standard_axioms ColdStartV13.V0808DirectPositiveJointRows.phiJoint_smoothAt
#assert_standard_axioms ColdStartV13.V0808DirectPositiveJointRows.tape_cont
#assert_standard_axioms ColdStartV13.V0808DirectPositiveJointRows.gaussian_cont
