import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectNativeWindow
import ColdStartV13.VisitInitialLengthAvPrimitive

/-! The actual sampled-length support pays the unweighted curvature square
from its original length-weighted table budget; the joint raw tape is unchanged. -/
namespace ColdStartV13.V0808DirectUnweightNative
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitLengthDensity (law hi sample_measurable)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitGaussianSupply (readScalar)
open ColdStartV13.V0808DirectNativeWindow (Shared Tape)
open ColdStartV13.V0808DirectNativeKernel (s)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem lower (d step : ℕ) : ∀ᵐ r ∂law d step,hi/2≤r := by
  rw [law,ae_map_iff (sample_measurable step).aemeasurable measurableSet_Ici]
  apply ae_of_all
  intro ω
  let K := ((readScalar ω step 0)^2+(readScalar ω step 1)^2)/2
  change hi/2≤(hi/2)*(1+Real.sqrt (K/(1+K)))
  exact le_mul_of_one_le_right (by norm_num [hi]) (by linarith only [Real.sqrt_nonneg (K/(1+K))])

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M)
    (F : Tape C→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y,F y ∂M) ≤ 32*(∫⁻ y,ENNReal.ofReal (s y.1.2)*F y ∂M) := by
  let G := fun y : Tape C=>ENNReal.ofReal (s y.1.2)*F y
  have hs : Measurable (s (d:=d)) := (V0808DirectNativeKernel.parameters C ζ).2.2.1
  have hP : Measurable (fun a : Tape C=>a.1.2) := measurable_fst.snd
  have hS : Measurable (fun a : Tape C=>s a.1.2) := hs.comp hP
  have hG : Measurable G := hS.ennreal_ofReal.mul hF
  change _≤32*(∫⁻ y,G y ∂M)
  rw [←lintegral_const_mul 32 hG,hM F hF,hM (fun y=>32*G y) (measurable_const.mul hG)]
  apply lintegral_mono;intro t
  apply lintegral_mono_ae
  filter_upwards [length_support d step,lower d step] with r hr hl
  have hq : (1:ℝ)≤32*r := by norm_num only [hi] at hl; linarith
  have hp : (1:ℝ≥0∞)≤32*ENNReal.ofReal r := by
    have h := ENNReal.ofReal_le_ofReal hq
    rwa [ENNReal.ofReal_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤32),ENNReal.ofReal_ofNat] at h
  apply lintegral_mono;intro x
  apply lintegral_mono;intro p
  apply lintegral_mono;intro y
  change F ((t,((r,x),p)),y)≤32*(ENNReal.ofReal (s ((r,x),p))*F ((t,((r,x),p)),y))
  rw [show s ((r,x),p)=r from clip_eq hr,←mul_assoc]
  exact le_mul_of_one_le_left (show 0≤F ((t,((r,x),p)),y) from bot_le) hp

end
end ColdStartV13.V0808DirectUnweightNative

#assert_standard_axioms ColdStartV13.V0808DirectUnweightNative.lower
#print axioms ColdStartV13.V0808DirectUnweightNative.lower
#assert_standard_axioms ColdStartV13.V0808DirectUnweightNative.actual
#print axioms ColdStartV13.V0808DirectUnweightNative.actual
