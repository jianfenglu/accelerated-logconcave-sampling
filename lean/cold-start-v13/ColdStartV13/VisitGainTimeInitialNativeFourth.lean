import ColdStartV13.VisitPostChartPhysicalRaw
import ColdStartV13.VisitPostChartFourthTransport
import ColdStartV13.VisitActualTameRetained
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitTerminalAllLabels

/-! The original finite precision raw law, at its actual phase index,
transported through the chosen initial chart. The raw fourth-squared
tariff is the existing physical one, not a substituted terminal phase. -/
namespace ColdStartV13.VisitGainTimeInitialNativeFourth
open Set MeasureTheory ProbabilityTheory Module ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitActualTameRetained (rawLaw_probability)
open ColdStartV13.VisitPostChartPhysicalRaw (rawCap)
open ColdStartV13.VisitPostChartFourthTransport (fourth price)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal
noncomputable section
variable {d h : ℕ}
local notation "Wn" => VisitTerminalAllLabels.size
local notation "X" => Space d

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin (Wn C.p h)→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length+1
    let S := State d n
    let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ paths ζ p
    ∀ e : S≃S, ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm →
      ∀ (L H : ℝ≥0), LipschitzWith L e.symm →
        (∀x,‖fderiv ℝ (fderiv ℝ e) x‖≤(H:ℝ)) →
        ∃ f : S→ℝ, μ.map e=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ (∀z,0<f z) ∧
          fourth (μ.map e) f≤price (finrank ℝ X+finrank ℝ (ArraySpace n d)) L H
            (ENNReal.ofReal (rawCap d n ξ)) := by
  intro n S μ e he hi L H hL hH
  let : IsProbabilityMeasure μ := rawLaw_probability C.frame depth ξ history jstep (h+1) (Wn C.p h)
    time g₁ g₂ paths ζ p
  obtain ⟨g,hLaw,hG,hPos,hFour⟩:=VisitPostChartPhysicalRaw.native C.frame depth hξ history jstep
    (h+1) (Wn C.p h) time C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  have hC := positive_C2_density_of_chart (vol d n) e he hi g hG hPos
  let f := obs e g
  have hLawμ : μ = densityLaw (vol d n) g := hLaw
  have hD : μ.map e=densityLaw (vol d n) f := by
    rw [hLawμ]
    exact hC.1
  have hiL (z : S) : ‖fderiv ℝ e.symm (e z)‖≤(L:ℝ) :=
    ((hi.differentiable (by norm_num) (e z)).hasFDerivAt).le_of_lipschitz hL
  have hReal := VisitPostChartFourthTransport.transport μ e (he.of_le (by norm_num))
    (hi.differentiable (by norm_num)) g (hG.differentiable (by norm_num))
    (fun z=>(hPos z).ne') L.coe_nonneg H.coe_nonneg hiL hH
  refine ⟨f,hD,hC.2.1,hC.2.2,hReal.trans ?_⟩
  unfold price
  exact mul_le_mul_right (add_le_add hFour le_rfl) _

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialNativeFourth
