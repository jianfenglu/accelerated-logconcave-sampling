import ColdStartV13.VisitImpulseLocalClockOriginOmega
import ColdStartV13.VisitImpulseLocalSkewTest

/-! Literal opening scalar and its original coefficient-one source tape.
Keeping these values named avoids expanding the physical frame in each
of the continuity, finite-moment, and same-source transport arguments. -/
namespace ColdStartV13.VisitImpulseNativeOpeningRead
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitImpulseLocalSkewTest ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitImpulseLocalClockOriginDefect ColdStartV13.VisitImpulseLocalClockOriginOmega
open ColdStartV13.ComparisonPhysicalDraws
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

def source (C:Data d) (μ:Measure E) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) (s p:ℝ):Measure (Tape C):=
  let β:=gain p
  let e:=full β (localRetained ζ (nodeSlot C i a) s 1)
  (sourceRetainedJoint μ (axis β e) β).fst

def read (C:Data d) (μ:Measure E) (x:E) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) (s p:ℝ) (y:Tape C):ℝ:=
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let β:=gain p
  let e:=full β (localRetained ζ j s 1)
  let X:=center C.frame x i.val l
  let S:=fun z'=>(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e z')
  inner ℝ (S y) (defect C hr.1 hr.2 (X y) (readBlock (noise j).castSucc y))

theorem source_eq (C:Data d) (μ:Measure E) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) (s p:ℝ):
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    source C μ i a ζ s p=(sourceRetainedJoint μ (axis β e) β).fst :=by
  have he:localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s:=by
    funext k
    simp [localRetained]
  unfold source
  rw [he]

theorem opening_eq (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ):
    (∫⁻y,ENNReal.ofReal |read C (Λ.condKernel x) x i a ζ s p y| ∂source C (Λ.condKernel x) i a ζ s p)=
      opening C Λ i a ζ s x p:=rfl

set_option maxHeartbeats 350000 in
theorem read_cont (C:Data d) (μ:Measure E) [IsProbabilityMeasure μ] (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ) (hp:10≤p):
    Continuous (read C μ x i a ζ s p):=by
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let β:=gain p
  let e:=full β (localRetained ζ j s 1)
  let X:Tape C→E:=center C.frame x i.val l
  let W:Tape C→L[ℝ]E:=readBlock (noise j).castSucc
  let G:E×E→E:=fun v=>defect C hr.1 hr.2 v.1 v.2
  let H:Tape C→L[ℝ]E:=normalizedRead β e
  let S:Tape C→E:=fun y=>(s*reduced C.p C.H ζ j) • z μ β (H y)
  have hX:Continuous X:=center_cont C.frame x i.val l
  have hG:Continuous G:=VisitImpulseLocalOriginJoint.joint_cont C hr.1 hr.2
  have hD:Continuous (fun y:Tape C=>G (X y,W y)):=hG.comp (hX.prodMk W.continuous)
  have hS:Continuous S:=((VisitCoefficientScoreMotion.z_C2 μ (physical_gain hp).2.2).continuous.comp
    H.continuous).const_smul (s*reduced C.p C.H ζ j)
  exact continuous_inner.comp (hS.prodMk hD)

end
end ColdStartV13.VisitImpulseNativeOpeningRead
#print axioms ColdStartV13.VisitImpulseNativeOpeningRead.source_eq
#print axioms ColdStartV13.VisitImpulseNativeOpeningRead.opening_eq
#print axioms ColdStartV13.VisitImpulseNativeOpeningRead.read_cont
