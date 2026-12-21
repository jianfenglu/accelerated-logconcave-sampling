import ColdStartV13.VisitCoefficientLocalEndpoint
import ColdStartV13.VisitCoefficientLocalBarePoint

namespace ColdStartV13.VisitCoefficientLocalJointBorel
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total reads)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitController
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitCoefficientBlockExtraction (localP)
open ColdStartV13.VisitCoefficientQuietDirections (chart)
open ColdStartV13.VisitCoefficientLocalBareDirection (marksCLM)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field nativeBare bareField)
open ColdStartV13.VisitCoefficientLocalBareSmooth (actual_three)
open ColdStartV13.VisitCoefficientBareOutputs (lagPack marksPack)
open ColdStartV13.VisitCoefficientNativeTwoFields (Nrow rowMap)
open ColdStartV13.VisitCoefficientLocalEndpoint (localN localT)
open ColdStartV13.VisitCoefficientLocalNativePrice (mtx regular)
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalLagTableEnergy
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.LocalResidualNodes
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

theorem center_joint (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    Continuous (fun z : X×(A C)=>center C.frame z.1 i.val (List.ofFn a.2) z.2) := by
  let R := reads C.p C.H d
  let P : X×(A C)→L[ℝ]ArraySpace (Total C.p C.H) d :=
    keep.comp (ContinuousLinearMap.snd ℝ X (A C))
  have hX : LipschitzWith 1 (Prod.fst : X×(A C)→X) := LipschitzWith.prod_fst
  obtain ⟨_,h⟩:=C.frame.physicalCenter_lipschitz hX
    (R.Z.lipschitzWith.comp P.lipschitzWith)
    (fun j=>⟨_,(R.W j).lipschitzWith.comp P.lipschitzWith⟩)
    (fun j=>⟨_,(R.G j).lipschitzWith.comp P.lipschitzWith⟩) i.val (List.ofFn a.2)
  exact h.continuous

/-- The B and N used in the original θ=1 source energy, jointly in its
actual entering position and full Gaussian array. Applies to all three
original marks, not only to the finite-terminal lag. -/
theorem actual (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (f : Field) (k : Option Bool×Fin d) :
    Continuous (fun z : X×(A C)=>nativeBare C u i a term f z.1 k z.2) ∧
      Continuous (fun z : X×(A C)=>localN C u z.1 i a term f k z.2) := by
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let j := nodeSlot C i a
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let α : X×(A C)→X := fun z=>center C.frame z.1 i.val l z.2
  let T : X×(A C)→W := fun z=>chart C.frame r z.1 i.val l j z.2
  have hα : Continuous α := center_joint C i a
  have hT : Continuous T :=
    ((includeBlock none : X→L[ℝ]W).continuous.comp (hα.const_smul r⁻¹)).add
      ((localP j).continuous.comp continuous_snd)
  have hN : Continuous (fun z : X×(A C)=>localN C u z.1 i a term f k z.2) :=
    (rowMap (localP j) k).continuous.comp ((regular C u i a term f).continuous.comp hT)
  have h90 : 90≤C.A := by have hA:=C.hA; omega
  obtain ⟨hLag,hVel,hResidual⟩ := actual_three h90 C.k16 (s:=C.s) rfl C.cut C.hk hr.1 hr.2
    C.hU C.hsc C.hlip C.x₀ C.hmode term (u i a)
  let Q : X×(A C)→X×Marks X := fun z=>(α z,marksCLM d (T z))
  have hQ : Continuous Q := hα.prodMk ((marksCLM d).continuous.comp hT)
  have hp : Continuous (fun v : W=>v k) := (EuclideanSpace.proj k : W→L[ℝ]ℝ).continuous
  refine ⟨?_,hN⟩
  cases f
  · exact hp.comp ((lagPack d).continuous.comp (hLag.continuous.comp hQ))
  · exact hp.comp ((marksPack d).continuous.comp (hVel.continuous.comp hQ))
  · let fR : X×Marks X→X := fun z=>localResidual C.frame hr.1 hr.2 (u i a) (z.1,WithLp.ofLp z.2)
    have hR : Continuous fR := hResidual.continuous
    let K : X→L[ℝ]W := includeBlock (some true)
    have hG : Continuous (fun z : X×(A C)=>K (fR (Q z))) :=
      K.continuous.comp (hR.comp hQ)
    change Continuous (fun z : X×(A C)=>(K (fR (Q z))) k)
    exact hp.comp hG

end
end ColdStartV13.VisitCoefficientLocalJointBorel
#print axioms ColdStartV13.VisitCoefficientLocalJointBorel.center_joint
#print axioms ColdStartV13.VisitCoefficientLocalJointBorel.actual
