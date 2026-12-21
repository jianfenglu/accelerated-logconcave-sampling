import ColdStartV13.VisitImpulseNativeOpeningIntegrable
import ColdStartV13.VisitImpulseLocalClockSignedRule
import ColdStartV13.VisitImpulseLocalClockFibreFubini
import ColdStartV13.VisitImpulseFibreQuadratureCombine
import ColdStartV13.VisitImpulseLocalClockOriginOmega

/-! Original local clock conditional signed contribution, reduced to the
already priced physical W opening and signed time prefixes. No lifted law
with independent G and no extra conditioned law enter this equality. -/
namespace ColdStartV13.VisitImpulseNativeLocalRuleFibre
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseLocalClockNativeParameters ColdStartV13.VisitImpulseLocalClockOriginDefect
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalClockOriginOmega
open ColdStartV13.VisitImpulseLocalClockFibreMoments ColdStartV13.ComparisonPhysicalDraws
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 450000 in
theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (x:V (Fin d)) (_hKL:klDiv (Λ.condKernel x) (stdGaussian (V (Fin d)))≠⊤)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s p:ℝ} (_hs:s∈Icc (0:ℝ) (1/16)) (_hp:10≤p),
    let μ:=Λ.condKernel x
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let W:=VisitImpulseFullArrayPair.pair (d:=d) j
    let X:=VisitCoefficientFreshPhysicalCenter.center C.frame x i.val l
    let S:=fun y=>(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
    let J:=fun y=>velocity C (X y) hr.1 hr.2 (W y)-skewScore C hr.1 hr.2 (X y) (W y) (S y)
    let Z:=fun y=>inner ℝ (S y) (∫t in (0:ℝ)..1,delta C hr.1 hr.2 (X y) true t (W y) (J y))
    ENNReal.ofReal |∫y,Z y ∂law|≤opening C Λ i a ζ s x p+
      ∑k:Clock C.p,ENNReal.ofReal (clenshawCurtis (gridN C.p) k) *
        ENNReal.ofReal |∫t in Ioc (0:ℝ) (node ((2^C.p)^2) k),signed C Λ i a ζ s x p t|:=by
  obtain ⟨Amin,HA⟩:=VisitImpulseNativeOpeningRead.integrable
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ x hKL i a ζ s p hs hp μ β e law l hr j W X S J Z
  let O:=fun y:Tape C=>inner ℝ (S y) (defect C hr.1 hr.2 (X y) (W y).1)
  let P:=fun (k:Clock C.p) (y:Tape C)=>
    ∫t in Ioc (0:ℝ) (node ((2^C.p)^2) k),test C i a μ x ζ s p t y
  have he:localRetained ζ j s 1=retained C.p C.H ζ s:=by
    funext k
    simp [localRetained]
  let A:=VisitImpulseNativeOpeningRead.read C μ x i a ζ s p
  let ρ:=VisitImpulseNativeOpeningRead.source C μ i a ζ s p
  have hρ:ρ=law:=VisitImpulseNativeOpeningRead.source_eq C μ i a ζ s p
  have hA₀:A=O:=by
    funext y
    exact congrArg (fun f : Fin (Total C.p C.H)→ℝ=>
      inner ℝ ((s*reduced C.p C.H ζ j) • z μ β (normalizedRead β (full β f) y))
        (defect C hr.1 hr.2 (X y) (W y).1)) he
  have hO:Integrable O law:=by
    rw [←hA₀,←hρ]
    exact HA C hA μ hKL x i a ζ hs hp
  have hOp:(∫⁻y,ENNReal.ofReal |O y| ∂law)=opening C Λ i a ζ s x p:=by
    rw [←hA₀,←hρ]
    exact VisitImpulseNativeOpeningRead.opening_eq C Λ x i a ζ s p
  have hf(k:Clock C.p):Integrable (P k) law ∧
      (∫y,P k y ∂law)=∫t in Ioc (0:ℝ) (node ((2^C.p)^2) k),signed C Λ i a ζ s x p t:=by
    have hh:=VisitImpulseLocalClockFibreFubini.actual C Λ x hKL i a ζ hs hp
      (node ((2^C.p)^2) k) (ColdStartV13.QuadratureError.node_mem_unitInterval ((2^C.p)^2) k).2
    exact ⟨hh.1,hh.2.2⟩
  have hz(y:Tape C):Z y=∑k:Clock C.p,clenshawCurtis (gridN C.p) k*(O y+P k y):=
    VisitImpulseLocalClockSignedRule.pointwise C hr.1 hr.2 (X y) (W y) (S y)
  have hB:=VisitImpulseFibreQuadratureCombine.actual law C.p C.p1 Z O hO P (fun k=>(hf k).1) hz
  rw [hOp] at hB
  simpa only [(hf _).2] using hB

end
end ColdStartV13.VisitImpulseNativeLocalRuleFibre
#print axioms ColdStartV13.VisitImpulseNativeLocalRuleFibre.actual
