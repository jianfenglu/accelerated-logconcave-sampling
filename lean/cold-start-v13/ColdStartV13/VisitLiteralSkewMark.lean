import ColdStartV13.ClockScheduledPhysicalSkewMark
import ColdStartV13.VisitSkewMarkPolynomial
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitLiteralSkewMark
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockActualIdealJointBanks
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.GainAxisInverseOperator
open ColdStartV13.ClockPhysicalFittedSkewTable ColdStartV13.ClockSkewScalarCap
open ColdStartV13.GainSkewRegularity ColdStartV13.GainSkewScalar
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff
noncomputable section
theorem scheduled_polynomial_skew_mark {B K depth d : ℕ}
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
    Bound (b0 N Z) H c c ∧ Bound (b1 N Z) H c c ∧ Bound (b2 N Z) H c c := by
  intro p a q gain δ L F μ R Y D _ X w
  obtain ⟨S,φ,hφ,hode,h0,h1,h2⟩ := ClockScheduledPhysicalSkewMark.scheduled_physical_skew_mark hB hK hdy hCut hk hr hr1
    hU hsc hLip x₀ hmode terminal x hu Z
  refine ⟨S,φ,hφ,hode,?_⟩
  intro I H P A M J Θ N c
  have hg := VisitSkewMarkPolynomial.scheduled_skew_price hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have h := mul_le_mul_of_nonneg_right hg ha.le
  exact ⟨ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) h0 h h,
    ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) h1 h h,
    ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) h2 h h⟩
end
end ColdStartV13.VisitLiteralSkewMark
#print axioms ColdStartV13.VisitLiteralSkewMark.scheduled_polynomial_skew_mark
