import ColdStartV13.VisitCoefficientLocalNativeLag
import ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint
import ColdStartV13.VisitStackAuxiliaryRefreshRow

namespace ColdStartV13.VisitStackAuxiliaryOriginalLocalResidual
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitSparePhysical
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalBareDirection (marksCLM)
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientPairPiola
open ColdStartV13.VisitCoefficientLocalPiolaLift ColdStartV13.VisitCoefficientLocalPiolaChart
open ColdStartV13.VisitCoefficientLocalNativeLag ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint
open ColdStartV13.VisitStackAuxiliaryRefreshRow (direction_eq)
open ColdStartV13.VisitStackAuxiliaryPaidCoordinates ColdStartV13.VisitStackLocalLagLift
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.VisitStackActualGainLag ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

/-- Actual coefficient-energy residual equals the identical physical
radius-paid lag mark, not a new B/matrix chosen at zero coefficient.
Works in both manuscript charts; the relative raw momentum is retained. -/
theorem actual (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p)
    (θ : X→B≃ᵐB) (y : ArraySpace (Total C.p C.H+1) d) (k : Option Bool×Fin d) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let a₀ := (center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let g := VisitLocalLagTableEnergy.gain term C.q
    Matches C hr.1 hr.2 term (u i a) θ →
    residual μ β e (nativeBare C u i a term .lag x k) (localN C u x i a term .lag k) y=
      pairPaid r (pairMark (gibbs (scaledPotential C.U C.a)) r g 0 θ a₀ (pA μ β e j y)) k.1 k.2 := by
  intro l r hr j β e a₀ g hθ
  let T := localT C x i a
  let P := localP (d:=d) j
  let F := mtx C u i a term .lag
  let N := localN C u x i a term .lag k
  let α := a₀.1
  let w := a₀.2.1
  let G := a₀.2.2
  let φ := fun z : X×B=>θ z.1 z.2
  let v := direction r (basisDir k)
  have hβ := (physical_gain hp).2.2
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j
    (slot_at C i a) ζ β s 1
  have hcl : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint := ContinuousLinearMap.ext (hclosed y)
  have hc := VisitStackAuxiliaryNonzeroAdjoint.compressed μ hβ e (nativeBare C u i a term .lag x k) T P F k y
    (hT.differentiable (by simp) y) (regular C u i a term .lag) hcl
  have hP : P y=slots w G := rfl
  have hTy : T y=Y0 r α w G := rfl
  have hB :
      nativeBare C u i a term .lag x k y-gauss F P k (T y) (P y)=
        gaussianE C u i a term .lag α w G k := by
    change bareField C u i a term .lag α (marksCLM d (T y)) k-gauss F P k (T y) (P y)=_
    rw [hTy,hP]
    rfl
  have hG : gaussianE C u i a term .lag α w G k=
      ((fderiv ℝ (logChart C r term θ) a₀).comp (liftMap φ a₀)) v :=
    VisitCoefficientLocalNativeLag.row C u i a term θ α (w,G) k hθ
  have hA := pair_contraction μ β e j T F k y
  change inner ℝ (lift e (VisitCoefficientReadJets.z μ β (VisitCoefficientReadJets.normalizedRead β e y))) (N y)=
    pA μ β e j y (VisitCoefficientPairPiola.R d (phi F k (T y))) at hA
  have hTape :
      VisitCoefficientPairPiola.R d (phi F k (Y0 r α w G))=
        (VisitFreshPiola.lift φ a₀ v).2-v.2 :=
    VisitCoefficientLocalPiolaChart.tape_eq C term hr.1 hr.2 (u i a) θ hθ k α (w,G)
  have hLog : logChart C r term θ=pairLog (gibbs (scaledPotential C.U C.a)) r g 0 θ := rfl
  have hc' : residual μ β e (nativeBare C u i a term .lag x k) N y=
      (nativeBare C u i a term .lag x k y-gauss F P k (T y) (P y))+
        inner ℝ (lift e (VisitCoefficientReadJets.z μ β (VisitCoefficientReadJets.normalizedRead β e y))) (N y) := hc
  change residual μ β e (nativeBare C u i a term .lag x k) N y=_
  rw [hc',hB,hA,hTy,hTape,hG,hLog]
  have hMark :
      pairMark (gibbs (scaledPotential C.U C.a)) r g 0 θ a₀ (pA μ β e j y) v=
      ((fderiv ℝ (pairLog (gibbs (scaledPotential C.U C.a)) r g 0 θ) a₀).comp
        (liftMap φ a₀)) v+pA μ β e j y ((VisitFreshPiola.lift φ a₀ v).2-v.2) := rfl
  rw [←hMark,show v=testDirection r k from direction_eq r k]
  exact VisitStackAuxiliaryPaidCoordinates.coordinate hr.1.ne' _ k

end
end ColdStartV13.VisitStackAuxiliaryOriginalLocalResidual
#print axioms ColdStartV13.VisitStackAuxiliaryOriginalLocalResidual.actual
