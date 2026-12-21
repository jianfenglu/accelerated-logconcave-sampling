import ColdStartV13.VisitImpulseLocalInputSquareFixture
/-! The actual full array law sees the input tested operator and center
unchanged on an independent W refresh. The active G remains native. -/
namespace ColdStartV13.VisitImpulseLocalInputSquareLaw
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientNativeLawCost ColdStartV13.VisitCoefficientPricedTests
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalOriginJoint
open ColdStartV13.VisitShift ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

set_option maxHeartbeats 350000 in
theorem actual (C:Data d) (μ:Measure E) [IsProbabilityMeasure μ] (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s p:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p):
    let l:=List.ofFn a.2
    let r:=radius C.q i.val l
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (localRetained ζ j s 1)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let W:=readBlock (d:=d) (noise j).castSucc
    let S:=fun y=>Q μ β (normalizedRead β e y)
    let g:=s*reduced C.p C.H ζ j
    let M:=gibbs (scaledPotential C.U C.a)
    let b:=stdOrthonormalBasis ℝ E
    (∫⁻y,ENNReal.ofReal (‖g^2 • S y ((1/2:ℝ) • driftV C (xₐ y) hr.1 hr.2 (W y))‖^2) ∂law)≤
      ENNReal.ofReal ((g^4/4)*(C.a*r^2))*
        (∫⁻ y,ENNReal.ofReal (∑k,smoothHessian M r (xₐ y) (S y (b k)) (S y (b k))) ∂law):=by
  intro l r hr j β e law xₐ W S g M b
  let A := ArraySpace (Total C.p C.H+1) d
  let ii : Fin (Total C.p C.H+1) := (noise j).castSucc
  obtain ⟨hβ,hβp,hβ1⟩:=physical_gain hp
  have hβ2:(1/2:ℝ)≤β^2:=by
    rw [show β^2=p/(1+p) from hβp]
    apply (le_div_iff₀ (by linarith only [hp])).2
    linarith only [hp]
  have he:mass e=β^2:=(local_path C.p1 ζ j hs (show (1:ℝ)∈Icc 0 1 by norm_num) hβ2).1
  have he₀:e ii=0:=zero_W ζ j s 1 β
  exact VisitImpulseLocalInputSquareFixture.use_fixture C hr.1 hr.2 μ hβ hβ1 e he ii he₀ xₐ
    (center_cont C.frame x i.val l)
    (fun (w:E) (y:A)=>refresh_center C.frame x i.val l j (slot_at C i a) w y) g
end
end ColdStartV13.VisitImpulseLocalInputSquareLaw
#print axioms ColdStartV13.VisitImpulseLocalInputSquareLaw.actual

