import ColdStartV13.VisitMeanForcePaddedRead
import ColdStartV13.VisitMeanForceCompactSource
import ColdStartV13.VisitCoefficientPathDomain
import ColdStartV13.VisitCoefficientJointHessianPrice

/-! Literal physical leaf read on the original full-weight gain path.
The only cutoff is on the raw source test, and the cutoff derivative is
retained explicitly. The subsequent space-time removal is separate. -/
namespace ColdStartV13.VisitMeanForcePhysicalWeak
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientPathDomain
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitMeanForceLeafDirection (rootTime leafCenter pureOutput)
open ColdStartV13.VisitMeanForceTraceRestriction ColdStartV13.VisitMeanForcePaddedRead
open ColdStartV13.VisitMeanForceSourceWeak
noncomputable section
variable {p h d:ℕ}
local notation "X"=>Space d
local notation "Y"=>ArraySpace (Total p (h+1)+1) d

theorem actual_gain_bounds {v:ℝ} (hv:10≤v):
    0<gain v ∧ (gain v)^2<1 ∧ 1/2≤(gain v)^2:=by
  have hp:0<v:=lt_of_lt_of_le (by norm_num) hv
  have hd:0<1+v:=by linarith
  have hs:(gain v)^2=v/(1+v):=Real.sq_sqrt (div_nonneg hp.le hd.le)
  refine ⟨Real.sqrt_pos.mpr (div_pos hp hd),?_,?_⟩
  · rw [hs]
    exact (div_lt_iff₀ hd).2 (by linarith)
  · rw [hs]
    exact (le_div_iff₀ hd).2 (by linarith)

theorem cutoff_test (hp:1≤p) (i:Root p) (l:List (Clock p)) (hl:l.length≤h)
    (P:Program X l.length) (hP:smooth 1 P) (hout:pureOutput P)
    (Q:X→X) (hQ:ContDiff ℝ 1 Q) (ξ:ℝ) (x:X)
    (μ:Measure X) [IsProbabilityMeasure μ] (ζ:Reduction p (h+1))
    {v S t:ℝ} (hv:10≤v) (hS:S∈Icc (0:ℝ) (1/16)) (ht:t∈Icc (0:ℝ) S)
    (χ:Y→ℝ) (hχ:ContDiff ℝ 1 χ) (hc:HasCompactSupport χ)
    (ψ:X→ℝ) (hψ:ContDiff ℝ 1 ψ):
    let β:=gain v
    let e:=fun s=>full β (retained p (h+1) ζ s)
    let b:=fun s=>tangent β (retained p (h+1) ζ s) (bare p (h+1) ζ)
    let φ:=paddedRead i l hl P Q ξ x
    let w:=velocity μ β (e t) (b t)
    let V:=fun y:Y=>z μ β (normalizedRead β (e t) y)
    let c:=traceCoeff i (b t) l hl
    let H:=fun y:Y=>rootTime P • V y+Center P (0,liftField P (colArray c (V y)) (x,traceLift i l hl y))
    HasDerivAt (fun s=>∫y,χ y*ψ (φ y) ∂rawLaw μ β (e s))
      (∫y,fderiv ℝ χ y (w y)*ψ (φ y)+χ y*fderiv ℝ ψ (φ y)
        (ξ • H y+fderiv ℝ Q (leafCenter P x (traceLift i l hl y)) (H y)) ∂rawLaw μ β (e t)) t:=by
  intro β e b φ w V c H
  obtain ⟨hb,hβ,hhalf⟩:=actual_gain_bounds hv
  obtain ⟨J,hJ,hN,hD,hB,hM⟩:=initial_box hp ζ hS hhalf
  let g:Y→ℝ:=fun y=>χ y*ψ (φ y)
  have hφ:ContDiff ℝ 1 φ:=(leaf_force_smooth P hP Q hQ ξ x).comp (traceLift i l hl).contDiff
  have hG:ContDiff ℝ 1 g:=hχ.mul (hψ.comp hφ)
  have hGc:HasCompactSupport g:=hc.mul_right
  have hTest:=VisitMeanForceCompactSource.actual μ hb hβ e b J (hN t ht) hJ hD hB hM g hG hGc
  apply hTest.congr_deriv
  apply integral_congr_ae
  apply ae_of_all _
  intro y
  have hVel:fderiv ℝ φ y (w y)=ξ • H y+fderiv ℝ Q (leafCenter P x (traceLift i l hl y)) (H y):=
    padded_direction i l hl P hP hout Q hQ ξ x y (V y) ζ t β
  have hχD:HasFDerivAt χ (fderiv ℝ χ y) y:=(hχ.differentiable one_ne_zero y).hasFDerivAt
  have hψD:=((hψ.differentiable one_ne_zero (φ y)).hasFDerivAt.comp y
    (hφ.differentiable one_ne_zero y).hasFDerivAt)
  have hGD:= (hχD.mul hψD).fderiv
  change fderiv ℝ g y (w y)=_
  rw [show fderiv ℝ g y=fderiv ℝ (χ * (ψ ∘ φ)) y from rfl,hGD]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,Function.comp_apply,smul_eq_mul]
  rw [hVel]
  ring

end
end ColdStartV13.VisitMeanForcePhysicalWeak
#print axioms ColdStartV13.VisitMeanForcePhysicalWeak.actual_gain_bounds
#print axioms ColdStartV13.VisitMeanForcePhysicalWeak.cutoff_test
