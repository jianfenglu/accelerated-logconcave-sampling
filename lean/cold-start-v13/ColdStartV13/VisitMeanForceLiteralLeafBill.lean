import ColdStartV13.VisitMeanForceLeafPointPrice
import ColdStartV13.VisitMeanForceDiscreteReadback

/-! Join the tested stack world and the literal original native
gain current, without replacing either the chart or the Gram. -/
namespace ColdStartV13.VisitMeanForceLiteralLeafBill
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare Total)
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitActualStackFullWitness
open ColdStartV13.VisitMeanForcePaddedRead (paddedRead)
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
open ColdStartV13.SmoothGibbsCurvature ColdStartV13.VisitLocalAugmentedClockRows
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d

theorem gram_nonneg {U : X→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (F : Frame p q L X)
    {n : ℕ} {R : Radii n} {H : Reads X n→X→ℝ}
    (hH : DiscreteH F (gibbs (scaledPotential U a)) R H) (x : Reads X n) (z : X) :
    0 ≤ H x z := by
  induction hH with
  | root => exact init_nonneg hk ha (hU.differentiable one_ne_zero) hsc hLip x₀ hmode F x z
  | append hh r hr hr1 u ih =>
    refine add_nonneg (ih x.1) ?_
    rw [VisitStackPureLocalRowPrice.localGram_read]
    apply Finset.sum_nonneg
    intro j _
    obtain ⟨h₀,h₁⟩ := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have hP : 0<physicalClockRadius p q L r (.inl j) := mul_pos hr h₀
    have hP' : physicalClockRadius p q L r (.inl j)≤1 :=
      (mul_le_of_le_one_right hr.le h₁).trans hr1
    have hκ : 0<κ := zero_lt_one.trans_le hk
    have hh := (v13_normalized_posterior_curvature hk ha hP hP' hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1
    exact (show 0≤a/(κ+a)*‖z‖^2 by positivity).trans (hh _ z).1

theorem actual (hp : 1≤p) (ζ : Reduction p (h+1)) (μ : Measure X) [IsProbabilityMeasure μ]
    {prec s : ℝ} (hv : 10≤prec) (hs : s∈Icc (0:ℝ) (1/16))
    {U : X→ℝ} {κ a ξ : ℝ} (hk : 1≤κ) (ha : 0<a) (ha₁ : a≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (hξ : 0≤ξ) (hξ₁ : ξ≤1)
    (F : Frame p q L X)
    (i : Root p) (l : List (Clock p)) (hl : l.length≤h)
    (R : Radii l.length) (P : Program X l.length)
    (hP : smooth 1 P) (hOut : pureOutput P) (hTimes : rootTime P=node ((2^p)^2) i.val/2)
    (hR : unitRadii R) (hWeight : weightsOk (scaled R P))
    (hTag : LiteralChronology (depth:=h) F i.val l R P)
    (H : Reads X l.length→X→ℝ) (hDisc : DiscreteH F (gibbs (scaledPotential U a)) R H)
    (hLeaf : ∀ (g₁ g₂ : ℝ) (z : Input p (h+1) d),
      leafCenter P z.1.1 (unpack (rawTrace g₁ g₂ i.val z l))=rawCenter F g₁ g₂ i.val l z)
    (hStack : ∀ (x:X) (v:Array X l.length) (w:Array ℝ l.length) (z:X),
      ‖flatten (d:=d) (liftField P (colArray w z) (x,v))‖^2≤
        firstC q a l.length*‖w‖^2*H (nativeRead R P (x,v)) z)
    (x : X) (y : Y) :
    let r := radius q i.val l
    let β := gain prec
    let e := full β (retained p (h+1) ζ s)
    let b := tangent β (retained p (h+1) ζ s) (bare p (h+1) ζ)
    let π := gibbs (scaledPotential U a)
    let Q := gradient (smoothedPotential π r)
    let G := paddedRead i l hl P Q ξ x
    let w := z μ β (normalizedRead β e y)
    let B := tapeGram F π i x y w l+smoothHessian π r (center F x i.val l y) w w
    ‖fderiv ℝ G y (velocity μ β e b y)‖^2 ≤
      4*(ξ^2*‖w‖^2+(1+2*leafPrice q l.length)*a*B) := by
  intro r β e b π Q G w B
  have hr := radius_bounds F.q_pos F.q_ceil i.val l
  have ht : |rootTime P|≤1 := by
    rw [hTimes,abs_of_nonneg (by linarith [(node_mem_unitInterval ((2^p)^2) i.val).1])]
    linarith [(node_mem_unitInterval ((2^p)^2) i.val).2]
  let v := traceLift i l hl y
  let T := H (nativeRead R P (x,v)) w
  have hT : 0≤T := gram_nonneg hk ha hU hsc hLip x₀ hmode F hDisc _ _
  have hC : leafCenter P x v = center F x i.val l y := by
    change leafCenter P x (traceLift i l hl y) = _
    rw [true_read i l hl 1 1 x y]
    exact (hLeaf 1 1 (compactDraw 1 1 x y)).trans (physical_center F 1 1 x y i l hl).symm
  have hD : T = tapeGram F π i x y w l :=
    VisitMeanForceDiscreteReadback.actual F π i l hl R P hTag H hDisc x y w
  have hResult := VisitMeanForceLeafPointPrice.actual hp ζ μ hv hs hk ha ha₁ hU hsc hLip x₀ hmode
    hr.1 hr.2 hξ hξ₁ i l hl R P hP hOut ht hR hWeight x y T hT (hStack x v (traceCoeff i b l hl) w)
  let P₀ : VisitStackAmbientCurvature.Point d := ⟨r,leafCenter P x v,hr.1,hr.2⟩
  have hP₀ : VisitStackAmbientCurvature.energy U a P₀ w =
      smoothHessian π r (center F x i.val l y) w w := by
    change smoothHessian π r (leafCenter P x v) w w = _
    rw [hC]
  change ‖fderiv ℝ G y (velocity μ β e b y)‖^2≤
    4*(ξ^2*‖w‖^2+(1+2*leafPrice q l.length)*a*(T+VisitStackAmbientCurvature.energy U a P₀ w)) at hResult
  rw [hD,hP₀] at hResult
  exact hResult

end
end ColdStartV13.VisitMeanForceLiteralLeafBill
#print axioms ColdStartV13.VisitMeanForceLiteralLeafBill.actual
