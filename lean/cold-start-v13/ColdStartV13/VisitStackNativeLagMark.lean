import ColdStartV13.VisitImpulseNativeLagFixture
import ColdStartV13.VisitCoefficientLocalNativeLag

namespace ColdStartV13.VisitStackNativeLagMark
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientResidualMotion
open ColdStartV13.VisitCoefficientLocalNativeLag ColdStartV13.VisitCoefficientPairPiola
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.VisitCoefficientLocalBareRetained
open ColdStartV13.VisitLocalLagTableEnergy ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitCoefficientTableSelection
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalZeroResidual
open ColdStartV13.VisitCoefficientLocalPiolaLift ColdStartV13.VisitCoefficientLocalPiolaChart
open ColdStartV13.VisitCoefficientBareOutputs ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitFreshPiola
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

/-- The actual local lag mark on all of its charged position, W
and G coordinates, not only the two fixed-center array coordinates.
Both original zero-gain and nonzero terminal observations use
the same p_A from the shared retained source. -/
theorem row (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d)
    (term : Bool) (k : Option Bool×Fin d) (θ : X→B≃ᵐB) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := VisitCoefficientJointHessianPrice.gain p
    let e := full β (localRetained ζ j s 1)
    let α := center C.frame x i.val l y
    let z := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let v := direction r (basisDir k)
    let ψ := fun w : X×B=>θ w.1 w.2
    Matches C hr.1 hr.2 term (u i a) θ →
      residual μ β e (nativeBare C u i a term .lag x k) (localN C u x i a term .lag k) y =
        ((fderiv ℝ (logChart C r term θ) (α,z)).comp (liftMap ψ (α,z))) v+
          pA μ β e j y ((liftMap ψ (α,z) v).2-v.2) := by
  intro l r hr j β e α z v ψ hθ
  let P := localP (d:=d) j
  let T := localT C x i a
  let F := mtx C u i a term .lag
  let B₀ := nativeBare C u i a term .lag x k
  have hP : P y=slots z.1 z.2 := by simp only [P,localP,add_apply,ContinuousLinearMap.comp_apply,z,slots]
  have hTy : T y=Y0 r α z.1 z.2 := by
    change includeBlock none (r⁻¹ • α)+P y=_
    exact congrArg (fun q : W=>includeBlock none (r⁻¹ • α)+q) hP
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j
    (slot_at C i a) ζ β s 1
  have hCl : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint := ContinuousLinearMap.ext (hclosed y)
  have hC := VisitImpulseNativeNonzeroAdjoint.compressed μ (physical_gain hp).2.2 e B₀ T P F k y
    (hT.differentiable (by simp) y) (regular C u i a term .lag) hCl
  have hTape : VisitCoefficientPairPiola.tape F k r α z=(liftMap ψ (α,z) v).2-v.2 := by
    rw [liftMap_apply]
    exact VisitCoefficientLocalPiolaChart.tape_eq C term hr.1 hr.2 (u i a) θ hθ k α z
  have hPa : inner ℝ (lift e (VisitCoefficientReadJets.z μ β (normalizedRead β e y)))
        (Nrow T P F k y) =
        pA μ β e j y ((liftMap ψ (α,z) v).2-v.2) := by
    rw [VisitImpulseNativeNonzeroAdjoint.pair_contraction μ β e j T F k y,hTy]
    change pA μ β e j y (VisitCoefficientPairPiola.tape F k r α z)=_
    rw [hTape]
  have hMark := VisitCoefficientLocalNativeLag.row C u i a term θ α z k hθ
  change residual μ β e B₀ (Nrow T P F k) y=_
  rw [hC,hPa,hTy,hP,←hMark]
  rfl
end
end ColdStartV13.VisitStackNativeLagMark
#print axioms ColdStartV13.VisitStackNativeLagMark.row
