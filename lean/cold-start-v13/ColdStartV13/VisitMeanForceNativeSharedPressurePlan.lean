import ColdStartV13.VisitMeanForceNativeLeafAction
import ColdStartV13.VisitMeanForceSameRawPressureCost

namespace ColdStartV13.VisitMeanForceNativeSharedPressurePlan
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare Total)
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitMeanForceSourceWeak ColdStartV13.VisitMeanForcePaddedRead
open ColdStartV13.VisitMeanForceTraceRestriction ColdStartV13.VisitMeanForceLeafDirection
open scoped ENNReal NNReal
noncomputable section
variable {p d k : ℕ} {q L : ℝ}
local notation "E" => Space d
local notation "Y" => ArraySpace (Total p (k+1)+1) d

/-- Exact native adapter from the chronological padded action to the
common raw static/dynamic fitted-reference plan. The supplied static plan
is precisely the one constructed by the independent zero-gain finite
fit, while the action estimate here comes from the genuine native
continuity characteristic, not from a supplied dynamic hypothesis. -/
theorem actual (F : Frame p q L E) (hp : 1≤p)
    (ζ : Reduction p (k+1)) (μ : Measure E) [IsProbabilityMeasure μ]
    {prec S : ℝ} (hprec : 10≤prec) (hS : S∈Icc (0:ℝ) (1/16))
    (i : Root p) (l : List (Clock p)) (hl : l.length≤k) (P : Program E l.length)
    (hP : smooth 1 P)
    (hTrace : ∀ g₁ g₂ (z : Input p (k+1) d),
      chart P (rawTrace g₁ g₂ i.val z l)=obsTrace F hp g₁ g₂ i.val z l hl ∧
      center P (obsTrace F hp g₁ g₂ i.val z l hl)=rawCenter F g₁ g₂ i.val l z)
    (Q : E→E) (hQ : ContDiff ℝ 1 Q) (ξ : ℝ) {Lip : ℝ≥0}
    (hLip : LipschitzWith Lip (fun z=>ξ • z+Q z)) (x : E)
    (π : Measure (E×E)) [IsProbabilityMeasure π] (B : ℝ≥0∞)
    (hπ : π.fst=(rawLaw μ (gain prec) (full (gain prec) (retained p (k+1) ζ 0))).map
       (VisitCoefficientFreshPhysicalCenter.center F x i.val l))
    (hB : (∫⁻ z,ENNReal.ofReal (‖z.1-z.2‖^2) ∂π)≤B) :
    let β:=gain prec
    let e:=fun s=>full β (retained p (k+1) ζ s)
    let b:=fun s=>tangent β (retained p (k+1) ζ s) (bare p (k+1) ζ)
    let ρ:=fun s=>rawLaw μ β (e s)
    let G:=paddedRead i l hl P Q ξ x
    let A:=ENNReal.ofReal S*(∫⁻ t in Ioc 0 S, ∫⁻ y,ENNReal.ofReal
      (‖fderiv ℝ G y (velocity μ β (e t) (b t) y)‖^2) ∂(ρ t))
    ∃ J : Measure (Y×E), IsProbabilityMeasure J ∧ J.fst=ρ S ∧ J.snd=π.snd ∧
      (∫⁻ z,ENNReal.ofReal (‖G z.1-ξ • z.2-Q z.2‖^2) ∂J)≤
        2*A+ENNReal.ofReal (2*(Lip:ℝ)^2)*B := by
  intro β e b ρ G A
  let f : Y→E := VisitCoefficientFreshPhysicalCenter.center F x i.val l
  let H : E→E := fun z=>ξ • z+Q z
  have hf : Measurable f := (VisitCoefficientFreshPhysicalCenter.center_cont F x i.val l).measurable
  have hG : G=H ∘ f := by
    funext z
    have h := center_actual F hp i l hl P hTrace 0 0 x z
    change ξ • leafCenter P x (traceLift i l hl z)+Q (leafCenter P x (traceLift i l hl z))=H (f z)
    exact congrArg H h
  obtain ⟨T,hT,hTransport,hA⟩ := VisitMeanForceNativeLeafAction.actual hp ζ μ hprec hS
    i l hl P hP Q hQ ξ x
  let _ : IsProbabilityMeasure (ρ 0) := VisitImpulseLocalRawMoments.probability μ β (e 0)
  change (∫⁻ y,ENNReal.ofReal (‖G (T y)-G y‖^2) ∂(ρ 0))≤A at hA
  rw [hG] at hA
  obtain ⟨J,hJ,hRaw,hRef,hCost⟩ := VisitMeanForceSameRawPressureCost.actual (ρ 0) f hf T hT H hLip
    π hπ A B hA hB
  refine ⟨J,hJ,hRaw.trans hTransport,hRef,?_⟩
  have hEq (z:Y×E) : G z.1-ξ • z.2-Q z.2=H (f z.1)-H z.2 := by
    rw [show G z.1=H (f z.1) from congrFun hG z.1]
    dsimp only [H]
    abel
  calc
    _ = ∫⁻ z:Y×E,ENNReal.ofReal (‖H (f z.1)-H z.2‖^2) ∂J :=
      lintegral_congr (fun z=>congrArg (fun v:E=>ENNReal.ofReal (‖v‖^2)) (hEq z))
    _≤_ := hCost
end
end ColdStartV13.VisitMeanForceNativeSharedPressurePlan
#print axioms ColdStartV13.VisitMeanForceNativeSharedPressurePlan.actual
