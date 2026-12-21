import ColdStartV13.VisitCoefficientInitialZeroFibre
import ColdStartV13.VisitFreshScheduledLag
import ColdStartV13.VisitFreshPhysicalSplit
namespace ColdStartV13.VisitCoefficientInitialPiola
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitFreshPhysicalSplit
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Y" => X×X

theorem inc_adj {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] (b : B) :
    (includeBlock (ι:=ι) b).adjoint=projectBlock b := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro u v
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  simp [projectBlock,includeBlock_apply,ite_mul]

def tape (F : W→W→L[ℝ]W) (k : Bool×Fin d) (x : X) (z : X) :=
  projectBlock true (phi F k (twoBlock (x,z)))

theorem compressed (C : Data d) (F : W→W→L[ℝ]W) (hF : ContDiff ℝ 2 F) (k : Bool×Fin d) (x z : X) :
    gauss F (initialP C.p C.H d) k (twoBlock (x,z)) (includeBlock true z)=
      inner ℝ z (tape F k x z)-LinearMap.trace ℝ X (fderiv ℝ (tape F k x) z).toLinearMap := by
  let I := includeBlock (ι:=Fin d) true
  let R := projectBlock (ι:=Fin d) true
  let j := (0:Fin (Total C.p C.H)).castSucc
  let A := readBlock (d:=d) j
  have haa : A.comp A.adjoint=ContinuousLinearMap.id ℝ X := by
    change (readBlock j).comp (readBlock (d:=d) j).adjoint=_
    rw [←port_adj,ContinuousLinearMap.adjoint_adjoint,port_iso]
  have hp : (initialP C.p C.H d).comp (initialP C.p C.H d).adjoint=I.comp R := by
    change (I.comp A).comp (I.comp A).adjoint=_
    rw [ContinuousLinearMap.adjoint_comp]
    calc _=I.comp ((A.comp A.adjoint).comp I.adjoint) := rfl
         _=I.comp R := by rw [haa,ContinuousLinearMap.id_comp];rw [show I.adjoint=R from inc_adj true]
  let y := twoBlock (x,z)
  let D := fderiv ℝ (phi F k) y
  have hd : fderiv ℝ (tape F k x) z=R.comp (D.comp I) := by
    have hj := ((phi_smooth F hF k).differentiable (by decide) y).hasFDerivAt
    exact (R.hasFDerivAt.comp z (hj.comp z (I.hasFDerivAt.const_add (includeBlock false x)))).fderiv
  have hi : inner ℝ (I z) (phi F k y)=inner ℝ z (tape F k x z) := by
    rw [←I.adjoint_inner_right,show I.adjoint=R from inc_adj true]
    rfl
  unfold gauss
  rw [hp,hd]
  change inner ℝ (I z) (phi F k y)-LinearMap.trace ℝ W ((D.comp I).toLinearMap.comp R.toLinearMap)=_
  rw [hi,LinearMap.trace_comp_comm']
  rfl

end
end ColdStartV13.VisitCoefficientInitialPiola
#print axioms ColdStartV13.VisitCoefficientInitialPiola.compressed

