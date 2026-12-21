import ColdStartV13.VisitImpulseNativeLagFixture
import ColdStartV13.VisitCoefficientLocalZeroVelocity

namespace ColdStartV13.VisitImpulseNativeDeltaRow
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientLocalZeroVelocity ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.ImplicitRowBlockLift
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

/-- No zero-coefficient replacement is made. On the full physical
array the velocity residual equals the literal clock velocity minus
the Gaussian current plus the one native score correction. -/
theorem corrected_row (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p)
    (y : ArraySpace (Total C.p C.H+1) d) (k : Option Bool×Fin d) :
    let l := List.ofFn a.2
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s 1)
    let α := center C.frame x i.val l y
    let w := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let m := (s*reduced C.p C.H ζ j) • includeBlock (some true) (z μ β (normalizedRead β e y))
    residual μ β e (nativeBare C u i a term .vel x k) (localN C u x i a term .vel k) y =
      (k.1.elim 0 (fun b=>Δ C u i a term b α w k.2))+
      (mtx C u i a term .vel (localT C x i a y) m) k := by
  intro l j β e α w m
  let r := radius C.q i.val l
  let T := localT C x i a
  let P := localP (d:=d) j
  let F := mtx C u i a term .vel
  let B := nativeBare C u i a term .vel x k
  let v := lift e (z μ β (normalizedRead β e y))
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j
    (slot_at C i a) ζ β s 1
  have hCl : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint := ContinuousLinearMap.ext (hclosed y)
  have hR := VisitImpulseNativeNonzeroAdjoint.compressed μ (physical_gain hp).2.2 e B T P F k y
    (hT.differentiable (by simp) y) (regular C u i a term .vel) hCl
  have hv : P v=m := by
    simpa only [P,v,m,e,one_mul] using (local_actual ζ j β s 1 (z μ β (normalizedRead β e y))).1
  have hFix : inner ℝ v (Nrow T P F k y)=(F (T y) m) k := by
    change inner ℝ v (P.adjoint ((F (T y)).adjoint (basisDir k)))=_
    rw [P.adjoint_inner_right,hv,(F (T y)).adjoint_inner_right]
    simp [basisDir,EuclideanSpace.inner_single_right]
  have hP : P y=slots w.1 w.2 := by
    simp only [P,localP,add_apply,ContinuousLinearMap.comp_apply,w,slots]
  have hTy : T y=Y0 r α w.1 w.2 := by
    change includeBlock none (r⁻¹ • α)+P y=_
    exact congrArg (fun q : W=>includeBlock none (r⁻¹ • α)+q) hP
  change residual μ β e B (Nrow T P F k) y=_
  have hn := hR.trans (congrArg (fun v : ℝ=>B y-gauss F P k (T y) (P y)+v) hFix)
  refine hn.trans ?_
  apply congrArg (fun z : ℝ=>z+(F (T y) m) k)
  change bareField C u i a term .vel α (marksCLM d (T y)) k-gauss F P k (T y) (P y)=_
  rw [hTy,hP]
  exact signed C u i a term α w k

end
end ColdStartV13.VisitImpulseNativeDeltaRow
#print axioms ColdStartV13.VisitImpulseNativeDeltaRow.corrected_row
