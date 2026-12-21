import ColdStartV13.VisitCoefficientMatrixTests
import ColdStartV13.VisitScheduledMarkTable
/-! Literal four-term HS contraction budget on every scheduled physical score
and on the actual ODE-selected skew row, including continuous initial times. -/
namespace ColdStartV13.VisitCoefficientActualMatrixCharges
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitLocalAugmentedClockRows
open scoped ContDiff
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockActualIdealJointBanks
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.GainAxisInverseOperator
open ColdStartV13.ClockPhysicalFittedSkewTable ColdStartV13.ClockSkewScalarCap
open ColdStartV13.GainSkewRegularity ColdStartV13.GainSkewScalar
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.VisitCoefficientMatrixTests ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitLiteralSkewMark
noncomputable section
theorem actual_local  {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun (z : Joint (Fin d)) w => ∑ j : Cube p,smoothHessian μ (R (.inl j)) (Y z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := fittedCorrection terminal F hr hr1 x u
    let N := physicalN none r P
    let c := 12*priceC q*a
    ∀ w, fourCost N Z w ≤ 4*c^2*(Wt Z w)^2 := by
  intro p a q L F μ R Y H Wt P N c w
  obtain ⟨_,_,_,h0,h1,h2⟩ := scheduled_local_physical_score hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z
  exact all_four_charges N Z w (Wt Z) c c h0 h1 h2

theorem actual_initial  {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Z : VisitInitialMarkedClock.Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun (z : VisitInitialMarkedClock.Joint (Fin d)) w=>∑ j : Clock p,
      smoothHessian μ (rootRadius p j) (F.rootSolve (projectBlock false z) (projectBlock true z) j)
        (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := includeBlock true ∘ VisitInitialPhysicalMarks.read F t false
    let N := physicalN false 1 P
    let c := 12*priceC q*a
    ∀ w, fourCost N Z w ≤ 4*c^2*(Wt Z w)^2 := by
  intro p a q F μ H Wt P N c w
  obtain ⟨_,_,_,h0,h1,h2⟩ := scheduled_initial_physical_score hB hK hdy hCut hk hU hsc hLip x₀ hmode ht Z
  exact all_four_charges N Z w (Wt Z) c c h0 h1 h2

theorem actual_skew  {B K depth d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^depth) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) :
    let p := depth*B
    let a := Precision.a B K
    let q := Precision.q B K
    let gain := endpoint (q^2)
    let δ := (1/2:ℝ)
    let L := (Precision.bits B K depth:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let D := fun v => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    let _s₀ := r*(q^2/2)
    let X := x+r • projectBlock none Z
    let w := projectBlock (some false) Z
    ∃ S : (V (Fin d)×V (Fin d))→ℝ→V (Fin d), ∃ φ : V (Fin d)≃V (Fin d),
    (∀ w,φ w=S (X,w) gain) ∧
    (∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 gain, HasDerivWithinAt (S p)
      (-r • meanForce μ (scaledPotential U a) (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 gain) t) ∧
    let I := actualAxisQuadratic (U:=U) a r gain S X w
    let H := fun v : Option Bool×Fin d→ℝ =>
      Real.sqrt (blockReference (fun t=>D t/a) v+
        (I (fun k=>v (some false,k))+I (fun k=>v (some true,k))))
    let P := fittedCorrection terminal F hr hr1 x u
    let A := fun p : V (Fin d)×V (Fin d)=>S p gain
    let M := fun y=>-((fderiv ℝ φ.symm (φ y)).comp (centerJac A X y))
    let J := jointSkew M
    let Θ := fun y : Joint (Fin d)=>y+P y
    let N := fun y=>δ • ((fderiv ℝ Θ y).comp (J y))

    let c := VisitSkewMarkPolynomial.P q*a
    ∀ v,fourCost N Z v≤4*c^2*(H v)^2 := by
  intro p a q gain δ L F μ R Y D _ X w
  obtain ⟨S,φ,hφ,hS,h0,h1,h2⟩ := scheduled_polynomial_skew_mark hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z
  refine ⟨S,φ,hφ,hS,?_⟩
  intro I H P A M J Θ N c v
  exact all_four_charges N Z v H c c h0 h1 h2

end
end ColdStartV13.VisitCoefficientActualMatrixCharges
#print axioms ColdStartV13.VisitCoefficientActualMatrixCharges.actual_local
#print axioms ColdStartV13.VisitCoefficientActualMatrixCharges.actual_initial
#print axioms ColdStartV13.VisitCoefficientActualMatrixCharges.actual_skew
