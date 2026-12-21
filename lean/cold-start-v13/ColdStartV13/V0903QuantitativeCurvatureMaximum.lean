import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.V0903QuantitativeLengthDominance

/-! Keep the M estimate in the survival integral, never as a pointwise
bound on curvature at a sampled length. -/
namespace ColdStartV13.V0903QuantitativeCurvatureMaximum
open Set MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open ClockScheduledRetainedColumn (Reduction)
open ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal
noncomputable section
def time : Icc (0:ℝ) (1/2):=⟨1/2,by norm_num⟩

theorem actual {d:ℕ}(D:Data d)(step:ℕ)(Λ:Measure (Space d×Space d))[IsProbabilityMeasure Λ]
    (u:D.ClockChoice)(ζ:Reduction D.p D.H):
    let K:=D.Z time.2 u Λ ζ none
    Measurable K ∧ (∫⁻s,K s ∂survivalMeasure d step)≤4*D.maximum step Λ:=by
  intro K
  refine ⟨D.measurable_Z time.2 u Λ ζ none,?_⟩
  have A:ENNReal.ofReal ((1/2:ℝ)^2)*(∫⁻s,K s ∂survivalMeasure d step)≤D.maximum step Λ:=
    (le_iSup (fun j : D.Idx=>ENNReal.ofReal ((j.elim (1/2) (ClockScheduledTableAddresses.time D.p D.H))^2)*
      ∫⁻ s,D.Z time.2 u Λ ζ j s ∂survivalMeasure d step) none).trans
      ((le_iSup (fun ζ'=>D.localMaximum step time.2 u Λ ζ') ζ).trans
      ((le_iSup (fun u'=>⨆ ζ',D.localMaximum step time.2 u' Λ ζ') u).trans
       (le_iSup (fun t: Icc (0:ℝ) (1/2)=>⨆ u',⨆ ζ',D.localMaximum step t.2 u' Λ ζ') time)))
  have q:(4:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^2)=1:=by
    rw [show (4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  simpa only [←mul_assoc,q,one_mul] using mul_le_mul_right A 4

end
end ColdStartV13.V0903QuantitativeCurvatureMaximum
#assert_standard_axioms ColdStartV13.V0903QuantitativeCurvatureMaximum.actual
