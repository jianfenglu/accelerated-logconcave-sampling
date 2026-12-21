import ColdStartV13.VisitStackHstarNative
import ColdStartV13.VisitActualStackFullWitness
import ColdStartV13.VisitStackHstarNumerics
import ColdStartV13.VisitStackInitialWeightConnector
import ColdStartV13.VisitStackSameFibre

open Set MeasureTheory Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal BigOperators
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitScheduledAccuracy ColdStartV13.VisitGramGeometry ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGrid ColdStartV13.VisitInitialFejerSupport ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackInitialOnlyAdjoint
open ColdStartV13.VisitStackActualRootJacobian ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackWholeNativeDerivative
open ColdStartV13.VisitStackScheduleNativeProbe ColdStartV13.VisitPositionFixedStackChart
open ColdStartV13.VisitStackSameFibre ColdStartV13.VisitStackAmbientCurvature
open ColdStartV13.VisitStackDiscreteAmbientMatch ColdStartV13.VisitStackAmbientCount
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackAmbientExtension
open ColdStartV13.VisitStackHstarActive ColdStartV13.VisitStackHstarNumerics
open ColdStartV13.VisitStackInitialWeightConnector
open ColdStartV13.VisitStackHstarNative ColdStartV13.VisitActualStackFullWitness
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitController
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.QuadratureError ColdStartV13.GainActualForwardClock ColdStartV13.Quadrature
namespace ColdStartV13.VisitStackHstarPhysical
noncomputable section
variable {d n:ℕ}
local notation "E"=>V (Fin d)
local notation "A"=>Array E n

/-- The common original completed H_* tested operator family of the
native fixed-observation chart, retaining the exact root support. -/
def Price {p:ℕ} {q a L:ℝ} (U:E→ℝ) (F:Frame p q L E) (R:Radii n) (P:Program E n):Prop:=
    ∃ (c:E×A≃E×A) (hc:∀y,(c y).1=y.1) (he:ContDiff ℝ 1 c) (hi:ContDiff ℝ 1 c.symm)
      (H:Reads E n→E→ℝ), (∀y,(c y).2=observedArray P y) ∧ DiscreteH F (gibbs (scaledPotential U a)) R H ∧
      ∀ (x:E) (a':A), ∃ (root:Clock (p)→Point d) (rows:Fin n→Cube (p)→Point d),
        let α:=fun y=>input c y a'
        let ρ:=nativeRead R P (x,α x)
        let Q:=projectBlock (ι:=Fin d) (rootIdx n)
        let j:=fun y=>fullJacobian c hc he hi y (α y)
        ∀(C:Completion d n), let T:=complete C root rows
          (∀i (w:E),IntervalIntegrable (fun t=>energy U a (T.flow i t) w) volume 0 (T.duration i)) →
          (∀z,H ρ z=discreteEnergy U a T (activeRoots (p)) z) ∧
          ∀{I:Type} [Fintype I] (e:OrthonormalBasis I ℝ E) (w:Array ℝ n) (z:E),
            let W:=fun y=>liftField P (colArray w z) (y,α y)
            let N:=fun y=>(j y).symm.toContinuousLinearMap.adjoint (Q.adjoint z)-Q.adjoint z
            let y₀:=Q ((j x).symm.toContinuousLinearMap.adjoint (Q.adjoint z))
            let V:=Hstar U a T
            ((j x).symm.toContinuousLinearMap.adjoint (Q.adjoint z)=Q.adjoint y₀) ∧
            ‖flatten (d:=d) (W x)‖^2≤commonPrice q a*‖w‖^2*V z ∧
            hsSq e ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W x)))≤
              commonPrice q a*‖w‖^2*V z ∧
            hsSq e (fderiv ℝ N x)≤commonPrice q a*V z ∧
            V y₀≤4*V z

/-- The original triangular ancestral programme, not an assumed
derivative witness, realizes the H_* estimates on the same raw trace. -/
theorem ancestral {B K s:ℕ} (hB:90≤B) (hK:16≤K) (hdy:K=2^s) (hCut:B^2≤K)
    {U:E→ℝ} {κ:ℝ} (hk:1≤κ) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (depth:ℕ) (i:Clock (s*B)) (l:List (Clock (s*B))) (hl:l.length≤depth) (hn:l.length≤K):
    let F:=posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp:=(scheduled_row_inputs hB hK hdy hCut).1
    ∃ R:Radii l.length,∃ P:Program E l.length,Price (a:=Precision.a B K) U F R P ∧
      ∀g₁ g₂ (z:Input (s*B) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l)=obsTrace F hp g₁ g₂ i z l hl:=by
  intro F hp
  obtain ⟨R,P,hP,hFib,hs,hR,hw,hb,hm,hTrace⟩:=
    actual_ancestral_fibre hB hK hdy hCut hk hsc hU hLip x₀ hmode depth i l hl
  exact ⟨R,P,actual_tested hB hK hdy hCut hn hk hU hsc hLip x₀ hmode R P hs hP hFib hR hw hb hm,
    fun g₁ g₂ z=>(hTrace g₁ g₂ z).1⟩

/-- The same native H_* prices for the actual complete stack with
its original continuous last output and the original tagged W/G. -/
theorem endpoint {B K s:ℕ} (hB:90≤B) (hK:16≤K) (hdy:K=2^s) (hCut:B^2≤K)
    {U:E→ℝ} {κ:ℝ} (hk:1≤κ) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (depth:ℕ) (i:Clock (s*B)) (l:List (Clock (s*B))) (hl:l.length≤depth) (hn:l.length+1≤K) (u:ColdStartV13.VisitLocalReadoutGrowth.UBox):
    let F:=posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp:=(scheduled_row_inputs hB hK hdy hCut).1
    let w:=rayAt i l hl
    ∃ R:Radii (l.length+1),∃ P:Program E (l.length+1),Price (a:=Precision.a B K) U F R P ∧
      ∀g₁ g₂ (z:Input (s*B) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace F hp g₁ g₂ i z l hl,actualLocalReadout F g₁ g₂ w u z):=by
  intro F hp w
  obtain ⟨R,P,hP,hFib,hs,hR,hw,hb,hm,hTrace⟩:=
    actual_endpoint_fibre hB hK hdy hCut hk hsc hU hLip x₀ hmode depth i l hl u
  exact ⟨R,P,actual_tested hB hK hdy hCut hn hk hU hsc hLip x₀ hmode R P hs hP hFib hR hw hb hm,hTrace⟩
end
end ColdStartV13.VisitStackHstarPhysical
#print axioms ColdStartV13.VisitStackHstarPhysical.ancestral
#print axioms ColdStartV13.VisitStackHstarPhysical.endpoint
