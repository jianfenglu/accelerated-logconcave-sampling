import ColdStartV13.VisitLengthDensity
import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitMixedBracketTail
import ColdStartV13.StandardAxiomAudit

/-! Exact signed transport on the original sampled length and bracket
The interval clip is literally the original one. Its use here requires no
root-cotangent chart or gain-tail body. -/
namespace ColdStartV13.VisitInitialEntropyInitialSignedAverage
open ClockScheduledHstarPrice (Data)
open VisitPrecisionAverage (endPoint)
noncomputable section
variable {d : ℕ}

def clip (C : Data d) (w : ℝ) := max 10 (min w (endPoint (C.L:ℝ)))

theorem clip_bounds (C : Data d) (w : ℝ) : 10≤clip C w ∧ clip C w≤100*(C.L:ℝ)+10 := by
  have hL : 0≤(C.L:ℝ) := by positivity
  exact ⟨le_max_left _ _,max_le (by linarith) ((min_le_right _ _).trans (by simp [endPoint,add_comm]))⟩

end
end ColdStartV13.VisitInitialEntropyInitialSignedAverage

namespace ColdStartV13.VisitEdropInitialLengthQ
open Set Filter MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open VisitGaussianSupply (baseMeasure)
open OuterTableColumns (bracketMeasure)
open VisitInitialEntropyInitialSignedAverage (clip)
noncomputable section
variable {d : ℕ}

theorem clip_ae (C : Data d) : ∀ᵐ w ∂bracketMeasure (C.L:ℝ),clip C w=w := by
  filter_upwards [VisitCoefficientOmegaResidual.supportP C] with w hw
  unfold clip
  rw [min_eq_left hw.2,max_eq_right hw.1.le]

/-- Signed equality on the actual independent t-free length and precision
read. The same test is evaluated before and after the map, with no change of
reference law or absolute value and no L¹ premise. -/
theorem transport (C : Data d) (step : ℕ) (F : ℝ×ℝ→ℝ) (hF : Measurable F) :
    (∫ o,∫ w,F (VisitLengthDensity.sample step o,clip C w)
      ∂bracketMeasure C.L ∂baseMeasure d) =
    ∫ s,∫ w,F (s,w) ∂bracketMeasure C.L ∂VisitLengthDensity.law d step := by
  let ν := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure ν :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let H := fun s=>∫ w,F (s,w) ∂ν
  have hH : Measurable H := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hs := VisitLengthDensity.sample_measurable (d:=d) step
  change (∫ o,∫ w,F (VisitLengthDensity.sample step o,clip C w) ∂ν ∂baseMeasure d)=
    ∫ s,H s ∂(baseMeasure d).map (VisitLengthDensity.sample step)
  rw [integral_map hs.aemeasurable hH.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun o=>by
    apply integral_congr_ae
    filter_upwards [clip_ae C] with w hw
    rw [hw])

end
end ColdStartV13.VisitEdropInitialLengthQ

#assert_standard_axioms ColdStartV13.VisitInitialEntropyInitialSignedAverage.clip_bounds
#assert_standard_axioms ColdStartV13.VisitEdropInitialLengthQ.clip_ae
#assert_standard_axioms ColdStartV13.VisitEdropInitialLengthQ.transport
