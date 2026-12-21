import ColdStartV13.VisitImpulseLocalClockRawFubini
import ColdStartV13.VisitImpulseLocalClockFibreMoments
import ColdStartV13.VisitImpulseLocalClockNativeTestDefinitions
import ColdStartV13.VisitImpulseLocalSignedClockQuadrature

/-! Signed time/tape interchange on the actual full conditional source;
the entering center and transported corrected current are frozen in time
along each tape, and every native prefix uses the same law. -/
namespace ColdStartV13.VisitImpulseLocalClockFibreFubini
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseLocalClockNativeParameters
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

set_option maxHeartbeats 350000 in
theorem actual (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (x:E) (hKL:klDiv (Λ.condKernel x) (stdGaussian E)≠⊤)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s p:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (u:ℝ) (hu:u≤1):
    let μ:=Λ.condKernel x
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let F:=fun y t=>test C i a μ x ζ s p t y
    Integrable (fun y=>∫t in Ioc (0:ℝ) u,F y t) law ∧
    IntegrableOn (signed C Λ i a ζ s x p) (Ioc (0:ℝ) u) ∧
    (∫y,(∫t in Ioc (0:ℝ) u,F y t) ∂law)=∫t in Ioc (0:ℝ) u,signed C Λ i a ζ s x p t :=by
  intro μ β e law F
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let XW:=fun y:Tape C=>(center C.frame x i.val l y,VisitImpulseFullArrayPair.pair (d:=d) j y)
  let S:=fun y:Tape C=>(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  let J:=fun y:Tape C=>velocity C (XW y).1 hr.1 hr.2 (XW y).2-
    skewScore C hr.1 hr.2 (XW y).1 (XW y).2 (S y)
  let : IsProbabilityMeasure law:=VisitImpulseLocalRawMoments.probability μ β e
  obtain ⟨hX,hS,hJ⟩:=VisitImpulseLocalClockFibreMoments.actual C μ hKL x i a ζ hs hp
  have h:=VisitImpulseLocalClockRawFubini.actual C hr.1 hr.2 law XW S J hX hS hJ u hu
  change Integrable (Function.uncurry F) (law.prod (volume.restrict (Ioc (0:ℝ) u))) at h
  refine ⟨h.integral_prod_left,?_,VisitImpulseLocalSignedClockQuadrature.prefix_swap law u F h⟩
  exact h.integral_prod_right

end
end ColdStartV13.VisitImpulseLocalClockFibreFubini
#print axioms ColdStartV13.VisitImpulseLocalClockFibreFubini.actual
