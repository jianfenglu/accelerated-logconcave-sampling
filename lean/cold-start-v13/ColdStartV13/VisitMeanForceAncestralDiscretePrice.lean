import ColdStartV13.VisitMeanForceAncestralLiteralChronology
import ColdStartV13.VisitStackSameFibre

/-! The direct pressure direction is priced by the *discrete* native
ancestral bank before increasing to H_*. The leaf output Hessian can
then be attached as the single actual marked output, not fabricated
through an arbitrary completion of unused continuous-flow rows. -/
namespace ColdStartV13.VisitMeanForceAncestralDiscretePrice
open Set MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitMeanForceLeafDirection
open ColdStartV13.VisitActualStackFullWitness ColdStartV13.VisitMeanForceAncestralRead
open ColdStartV13.VisitStackSameFibre ColdStartV13.VisitStackPureGlobalFirst
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackWholeNativeDerivative ColdStartV13.VisitPositionFixedStackChart
open ColdStartV13.GibbsCurvature
noncomputable section
variable {d depth:ℕ}
local notation "E" => V (Fin d)

theorem actual {B K s:ℕ} (hB:90≤B) (hK:16≤K) (hdy:K=2^s) (hCut:B^2≤K)
    {U:E→ℝ} {κ:ℝ} (hk:1≤κ) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (i:Clock (s*B)) (l:List (Clock (s*B))) (hl:l.length≤depth) (hn:l.length≤K):
    let F:=posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let a:=Precision.a B K
    let q:=Precision.q B K
    ∃ R:Radii l.length,∃ P:Program E l.length,∃ H:Reads E l.length→E→ℝ,
      smooth 3 P ∧ unitRadii R ∧ weightsOk (scaled R P) ∧ pureOutput P ∧
      rootTime P=node ((2^(s*B))^2) i/2 ∧
      DiscreteH F (gibbs (scaledPotential U a)) R H ∧
      LiteralChronology (depth:=depth) F i l R P ∧
      (∀g₁ g₂ (z:Input (s*B) (depth+1) d),
        leafCenter P z.1.1 (unpack (rawTrace g₁ g₂ i z l))=rawCenter F g₁ g₂ i l z) ∧
      ∀(x:E) (v:Array E l.length) (w:Array ℝ l.length) (z:E),
        ‖flatten (d:=d) (liftField P (colArray w z) (x,v))‖^2≤
          firstC q a l.length*‖w‖^2*H (nativeRead R P (x,v)) z:=by
  intro F a q
  let hp:=(scheduled_row_inputs hB hK hdy hCut).1
  obtain ⟨R,P,hReal,hFib,hS,hR,hw,hb,hm,hPure,hTime,hTag,hTrace⟩:=
    actual_ancestral_fibre_with_literal_chronology hB hK hdy hCut hk hsc hU hLip x₀ hmode depth i l hl
  obtain ⟨c,hc,_,_,H,hObs,hDisc,hPrice⟩:=
    shared_prices hB hK hdy hCut hn hk hU hsc hLip x₀ hmode R P hS hReal hFib hR hw hb hm
  refine ⟨R,P,H,hS,hR,hw,hPure,hTime,hDisc,hTag,?_,?_⟩
  · intro g₁ g₂ z
    exact leaf_actual F hp l hl P i g₁ g₂ z (hTrace g₁ g₂ z).1 (hTrace g₁ g₂ z).2
  · intro x v w z
    have hIn:input c x (observedArray P (x,v))=v:=by
      rw [←hObs (x,v)]
      exact input_output c hc x v
    have hTest:=
      (hPrice (stdOrthonormalBasis ℝ E) x (observedArray P (x,v)) w z).1
    exact (by simpa only [hIn] using hTest)

end
end ColdStartV13.VisitMeanForceAncestralDiscretePrice
#print axioms ColdStartV13.VisitMeanForceAncestralDiscretePrice.actual
