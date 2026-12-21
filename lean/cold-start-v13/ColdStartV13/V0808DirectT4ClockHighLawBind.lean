import ColdStartV13.V0808DirectT4ClockPhysicalDensity
import ColdStartV13.V0808DirectT4ClockLowerNativeBorel

/-! The two upper fields in the numeric H price denote the original native
high marks. Equality is whole-spatial on a.e. genuine erased side; only
truly constant spatial offsets are removed by differentiation. -/
namespace ColdStartV13.V0808DirectT4ClockHighLawBind
open Set Filter MeasureTheory ProbabilityTheory
open scoped Gradient ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_noise_lower)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitPositionMixedScore (momScore_eq_gradient)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog)
open ColdStartV13.V0808MixedT4NativeQ (f w original_f retained_mass_bounds)
open ColdStartV13.V0808DirectT4ClockLowerNativeBorel (G log_C2)
open ColdStartV13.V0808DirectT4ClockPhysicalDensity (prior retainedA relative)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X

def upper (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (t : ℝ) (b : D.Erased) : X→X→ℝ :=
  relativeJointLog (prior D.spare rv.unitDensity b)
    (retainedA D.spare rv.unitDensity b (D.heatField t b)) (absoluteGain D.retainedMass v)

private theorem position_id (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (t : ℝ) (b : D.Erased) (z : Z)
    (h : ∀ z,upper D rv t b z.1 z.2=Real.log (normalized D.spare rv.fullDensity b z)+
      D.heatField t b z.1-Real.log (stdDensity z.2)) :
    upperPositionScore (upper D rv t b) z.1 z.2=D.highFaceMark t rv.fullDensity (b,z) := by
  have he : (fun x=>upper D rv t b x z.2)=(fun x=>Real.log (normalized D.spare rv.fullDensity b (x,z.2))+
      D.heatField t b x-Real.log (stdDensity z.2)) := funext (fun x=>h (x,z.2))
  unfold upperPositionScore Inputs.highFaceMark U
  rw [he]
  unfold gradient
  rw [fderiv_sub_const]

private theorem spare_id (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (t : ℝ) (b : D.Erased) (z : Z)
    (h : G D E t (v,b)=Function.uncurry (upper D rv t b))
    (hD : DifferentiableAt ℝ (G D E t (v,b)) z) (M : X→L[ℝ]X) :
    weightedScore (prior D.spare rv.unitDensity b z.1) M (absoluteGain D.retainedMass v) z.2 =
      M (w D E t b v z) := by
  dsimp only [weightedScore]
  change M _=M (VisitPositionMixedScore.momScore (G D E t (v,b)) z)
  rw [momScore_eq_gradient _ _ hD]
  apply congrArg M
  have he : (fun o=>G D E t (v,b) (z.1,o))=fun o=> (retainedA D.spare rv.unitDensity b (D.heatField t b) z.1)+
      RetainedWarmLikelihood.ell (prior D.spare rv.unitDensity b z.1)
        (absoluteGain D.retainedMass v) o := by
    funext o
    exact congrFun h (z.1,o)
  rw [he]
  unfold gradient
  rw [fderiv_const_add]

set_option maxHeartbeats 2400000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) (hJ : ∀ b,Continuous (D.heatField t b)) :
    ∀ᵐ b ∂(D.fullLaw E v).map (fun y=>(face D.spare y).1),
      ContDiff ℝ 2 (Function.uncurry (upper D rv t b)) ∧
      (∀ z : Z,upperPositionScore (upper D rv t b) z.1 z.2=D.highFaceMark t rv.fullDensity (b,z)) ∧
      (∀ (z : Z) (M : X→L[ℝ]X),
        weightedScore (prior D.spare rv.unitDensity b z.1) M (absoluteGain D.retainedMass v) z.2 =
          M (w D E t b v z)) := by
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hv₀ : 0<v := by linarith
  have hβ : (absoluteGain D.retainedMass v)^2<1 :=
    sub_pos.mp ((show 0<1/(2*v) by positivity).trans_le (physical_noise_lower hc hc' hv))
  have hA := V0808DirectT4ClockPhysicalDensity.actual D.spare (D.unitLaw E)
    (D.fullLaw E v) hβ rv (D.heatField t) hJ
  have hF := original_f D hξ hpaths hv E hE hEi rv
  filter_upwards [hA] with b hb
  have hLog : ∀ z,upper D rv t b z.1 z.2=Real.log (normalized D.spare rv.fullDensity b z)+
      D.heatField t b z.1-Real.log (stdDensity z.2) := hb.2.2.1
  have hEq : G D E t (v,b)=Function.uncurry (upper D rv t b) := by
    funext z
    change loLog D t (f D E v) b z = _
    rw [←hF]
    exact (hLog z).symm
  have hG := log_C2 D hξ hpaths E ht he hE hEi (v,b)
  exact ⟨hEq ▸ hG,fun z=>position_id D rv t b z hLog,
    fun z=>spare_id D rv t b z hEq (hG.differentiable (by norm_num) z)⟩

end
end ColdStartV13.V0808DirectT4ClockHighLawBind

#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHighLawBind.actual
