import ColdStartV13.VisitMeanForcePhysicalHessian
import ColdStartV13.VisitMeanForceRoutedPrice
import ColdStartV13.VisitMeanForceNativeSmoothPath

/-! Native pointwise pressure speed on the same finite-p tape.
The known directional stack estimate charges its own discrete bank,
and the sole additional Hessian is the exact final leaf. -/
namespace ColdStartV13.VisitMeanForceLeafPointPrice
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare Total)
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitGrid
open ColdStartV13.VisitMeanForcePhysicalWeak (actual_gain_bounds)
open ColdStartV13.VisitMeanForcePaddedRead ColdStartV13.VisitMeanForceTraceRestriction
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter pureOutput rootTime)
open ColdStartV13.VisitMeanForceRoutedPrice ColdStartV13.VisitMeanForceNativeSmoothPath
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackWholeNativeDerivative
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.SmoothGibbsCurvature ColdStartV13.VisitStackAmbientCurvature
noncomputable section
variable {p k d:ℕ}
local notation "X"=>Space d
local notation "Y"=>ArraySpace (Total p (k+1)+1) d

theorem actual (hp:1≤p) (ζ:Reduction p (k+1)) (μ:Measure X) [IsProbabilityMeasure μ]
    {prec s:ℝ} (hv:10≤prec) (hs:s∈Icc (0:ℝ) (1/16))
    {U:X→ℝ} {κ a q r ξ:ℝ} (hk:1≤κ) (ha:0<a) (ha₁:a≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:X) (hmode:∀x,U x₀≤U x)
    (hr:0<r) (hr₁:r≤1) (hξ:0≤ξ) (hξ₁:ξ≤1)
    (i:Root p) (l:List (Clock p)) (hl:l.length≤k)
    (R:Radii l.length) (P:Program X l.length)
    (hP:smooth 1 P) (hOut:pureOutput P) (hTimes:|rootTime P|≤1)
    (hR:unitRadii R) (hWeight:weightsOk (scaled R P))
    (x:X) (y:Y) (Hdisc:ℝ) (hDisc:0≤Hdisc):
    let β:=gain prec
    let e:=full β (retained p (k+1) ζ s)
    let b:=tangent β (retained p (k+1) ζ s) (bare p (k+1) ζ)
    let Q:=gradient (smoothedPotential (gibbs (scaledPotential U a)) r)
    let G:=paddedRead i l hl P Q ξ x
    let z₀:=z μ β (normalizedRead β e y)
    let c:=traceCoeff i b l hl
    let A:=traceLift i l hl y
    let W:=liftField P (colArray c z₀) (x,A)
    let J:=Hdisc+energy U a ⟨r,leafCenter P x A,hr,hr₁⟩ z₀
    ‖flatten (d:=d) W‖^2≤firstC q a l.length*‖c‖^2*Hdisc →
    ‖fderiv ℝ G y (velocity μ β e b y)‖^2≤
      4*(ξ^2*‖z₀‖^2+(1+2*leafPrice q l.length)*a*J):=by
  intro β e b Q G z₀ c A W J hW
  obtain ⟨_,_,hhalf⟩:=actual_gain_bounds hv
  have hcut:=timeCut_eq s (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have hbM:mass b≤4:=by
    simpa only [rates,hcut,b] using (bounds hp ζ hhalf s).2
  have hc:‖c‖≤2:=traceCoeff_two i b hbM l hl
  let P₀:Point d:=⟨r,leafCenter P x A,hr,hr₁⟩
  have hHp:0≤energy U a P₀ z₀:=
    (point_energy hk ha hsc (hU.differentiable one_ne_zero) hLip x₀ hmode P₀ z₀).1
  have hτ:(rootTime P)^2≤1:=by
    simpa only [sq_abs,one_pow] using ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hTimes)
  have hT:(rootTime P)^2*energy U a P₀ z₀≤J:=by
    apply (mul_le_of_le_one_left hHp hτ).trans
    exact le_add_of_nonneg_left hDisc
  have hBound:‖Center P (0,W)‖^2≤leafPrice q l.length*a*J:=by
    refine (square_price q a ha.le R P hR hWeight W c hc hDisc hW).trans ?_
    apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hHp)
    unfold leafPrice firstC
    positivity
  obtain ⟨hQ,hSquared⟩:=VisitMeanForcePhysicalHessian.actual hk ha ha₁ hU hsc hLip x₀ hmode
    P₀ hξ hξ₁ hTimes z₀ (Center P (0,W)) hT hBound
  have hDir:=padded_direction i l hl P hP hOut Q hQ ξ x y z₀ ζ s β
  change fderiv ℝ G y (velocity μ β e b y)=
    ξ • (rootTime P • z₀+Center P (0,W))+
      fderiv ℝ Q (leafCenter P x A) (rootTime P • z₀+Center P (0,W)) at hDir
  rw [hDir]
  exact hSquared

end
end ColdStartV13.VisitMeanForceLeafPointPrice
#print axioms ColdStartV13.VisitMeanForceLeafPointPrice.actual
