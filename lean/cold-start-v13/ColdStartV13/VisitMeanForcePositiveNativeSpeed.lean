import ColdStartV13.VisitMeanForceLiteralLeafBill
import ColdStartV13.VisitMeanForcePositiveCarrier

/-! The already identified physical leaf current on any positive
original table horizon, with the identical raw source family. -/
namespace ColdStartV13.VisitMeanForcePositiveNativeSpeed
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare Total)
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitActualStackFullWitness
open ColdStartV13.VisitMeanForcePositiveCarrier (paddedReadPositive)
open ColdStartV13.VisitMeanForceTraceRestriction ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter pureOutput rootTime)
open ColdStartV13.VisitMeanForceRoutedPrice (leafPrice)
open ColdStartV13.VisitMeanForceDiscreteReadback
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackWholeNativeDerivative
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackPureGlobalFirst
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
noncomputable section
variable {p N d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p N+1) d

theorem actual (hH : 0<N) (hp : 1≤p) (ζ : Reduction p N) (μ : Measure X) [IsProbabilityMeasure μ]
    {prec s : ℝ} (hv : 10≤prec) (hs : s∈Icc (0:ℝ) (1/16))
    {U : X→ℝ} {κ a ξ : ℝ} (hk : 1≤κ) (ha : 0<a) (ha₁ : a≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (hξ : 0≤ξ) (hξ₁ : ξ≤1)
    (F : Frame p q L X)
    (i : Root p) (l : List (Clock p)) (hl : l.length≤N-1)
    (R : Radii l.length) (P : Program X l.length)
    (hP : smooth 1 P) (hOut : pureOutput P) (hTimes : rootTime P=node ((2^p)^2) i.val/2)
    (hR : unitRadii R) (hWeight : weightsOk (scaled R P))
    (hTag : LiteralChronology (depth:=N-1) F i.val l R P)
    (H : Reads X l.length→X→ℝ) (hDisc : DiscreteH F (gibbs (scaledPotential U a)) R H)
    (hLeaf : ∀ (g₁ g₂ : ℝ) (z : Input p ((N-1)+1) d),
      leafCenter P z.1.1 (unpack (rawTrace g₁ g₂ i.val z l))=rawCenter F g₁ g₂ i.val l z)
    (hStack : ∀ (x:X) (v:Array X l.length) (w:Array ℝ l.length) (z:X),
      ‖flatten (d:=d) (liftField P (colArray w z) (x,v))‖^2≤
        firstC q a l.length*‖w‖^2*H (nativeRead R P (x,v)) z)
    (x : X) (y : Y) :
    let r := radius q i.val l
    let β := gain prec
    let e := full β (retained p N ζ s)
    let b := tangent β (retained p N ζ s) (bare p N ζ)
    let π := gibbs (scaledPotential U a)
    let Q := gradient (smoothedPotential π r)
    let G := paddedReadPositive hH i l hl P Q ξ x
    let w := z μ β (normalizedRead β e y)
    let B := tapeGram F π i x y w l+smoothHessian π r (center F x i.val l y) w w
    ‖fderiv ℝ G y (velocity μ β e b y)‖^2 ≤
      4*(ξ^2*‖w‖^2+(1+2*leafPrice q l.length)*a*B) := by
  cases N with
  | zero => omega
  | succ h =>
    have hl' : l.length≤h := by simpa using hl
    exact VisitMeanForceLiteralLeafBill.actual hp ζ μ hv hs hk ha ha₁ hU hsc hLip x₀ hmode hξ hξ₁
      F i l hl' R P hP hOut hTimes hR hWeight hTag H hDisc hLeaf hStack x y

end
end ColdStartV13.VisitMeanForcePositiveNativeSpeed
#print axioms ColdStartV13.VisitMeanForcePositiveNativeSpeed.actual
