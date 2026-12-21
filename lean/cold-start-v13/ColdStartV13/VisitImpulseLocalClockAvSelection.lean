import ColdStartV13.VisitImpulseLocalClockContributionBorel
import ColdStartV13.VisitImpulseLocalSelectedBudget
import ColdStartV13.VisitImpulseLocalClockJointSelection
import ColdStartV13.VisitInitialEntropyActualAverage

/-! Bounds the signed sum on the genuine full selection. The measurable
length clamp agrees a.e. under the true sampled-length law. Triangle
inequality is applied only after the native fibre expectation of each
summand, and the finite sums exchange with the actual length law under proved measurability. -/
namespace ColdStartV13.VisitImpulseLocalClockAvSelection
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitInitialEntropyActualAverage ColdStartV13.VisitInitialLengthAvPrimitive
open ColdStartV13.VisitImpulseLocalClockJointSelection ColdStartV13.VisitLengthDensity ColdStartV13.OuterTableColumns
open ColdStartV13.VisitImpulseLocalClockContributionBorel
open ColdStartV13.VisitImpulseLocalClockSelectedSum
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "H"=>(ℝ×E)×ℝ

def sampled (C:Data d) (step:ℕ) (Λ:Measure (E×E)):Measure H:=
  ((law d step).prod Λ.fst).prod (bracketMeasure (C.L:ℝ))

instance sampled_finite (C:Data d) (step:ℕ) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] :
    IsFiniteMeasure (sampled C step Λ):=by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)):=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  unfold sampled
  infer_instance

theorem sampled_value (C:Data d) (step:ℕ) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (F:ℝ→E→ℝ→ℝ≥0∞) (hF:Measurable (fun h:H=>F h.1.1 h.1.2 (max 10 h.2))) :
    (∫⁻h,F h.1.1 h.1.2 (max 10 h.2) ∂sampled C step Λ)=actualAvg C step Λ F:=by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)):=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  unfold sampled actualAvg
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]

theorem actualAvg_clip (C:Data d) (step:ℕ) (Λ:Measure (E×E))
    (f:ℝ→E→ℝ→ℝ≥0∞):
    actualAvg C step Λ (fun s x p=>f (clip (1/16) s) x p)=actualAvg C step Λ f:=by
  unfold actualAvg
  apply lintegral_congr_ae
  filter_upwards [length_support d step] with s hs
  have hs':s∈Icc (0:ℝ) (1/16):=hs
  rw [clip_eq hs']

theorem exact_bound (C:Data d) (step:ℕ) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ζ:Reduction C.p C.H):
    actualAvg C step Λ (fun s x p=>ENNReal.ofReal |selectedSigned C Λ ζ s x p|)≤
      ∑j:Selected C,actualAvg C step Λ (VisitImpulseLocalClockOmegaFinal.contribution C Λ j.1 j.2 ζ) :=by
  let F:=fun (j:Selected C) s x p=>
    VisitImpulseLocalClockOmegaFinal.contribution C Λ j.1 j.2 ζ (clip (1/16) s) x p
  let G:=fun s x p=>ENNReal.ofReal |selectedSigned C Λ ζ (clip (1/16) s) x p|
  let ρ:=sampled C step Λ
  have hF(j):Measurable (fun h:H=>F j h.1.1 h.1.2 (max 10 h.2)):=
    nonnegative_meas C Λ j.1 j.2 ζ
  have hZ:Measurable (fun h:H=>selectedSigned C Λ ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2)):=
    Finset.measurable_sum _ (fun j _=>signed_meas C Λ j.1 j.2 ζ)
  have hG:Measurable (fun h:H=>G h.1.1 h.1.2 (max 10 h.2)):=
    (continuous_abs.measurable.comp hZ).ennreal_ofReal
  calc
    _ = actualAvg C step Λ G := (actualAvg_clip C step Λ (fun s x p=>ENNReal.ofReal |selectedSigned C Λ ζ s x p|)).symm
    _ = (∫⁻h:H,G h.1.1 h.1.2 (max 10 h.2) ∂ρ) :=
      (sampled_value C step Λ G hG).symm
    _ ≤ (∫⁻h:H,∑j:Selected C,F j h.1.1 h.1.2 (max 10 h.2) ∂ρ) :=by
      apply lintegral_mono
      intro h
      unfold G selectedSigned
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>abs_nonneg _)]
      simp only [F,contribution_eq]
    _ = ∑j:Selected C,(∫⁻h:H,F j h.1.1 h.1.2 (max 10 h.2) ∂ρ) :=
      lintegral_finsetSum _ (fun j _=>hF j)
    _ = _ :=by
      apply Finset.sum_congr rfl
      intro j _
      rw [sampled_value C step Λ (F j) (hF j)]
      exact actualAvg_clip C step Λ _

end
end ColdStartV13.VisitImpulseLocalClockAvSelection
#print axioms ColdStartV13.VisitImpulseLocalClockAvSelection.exact_bound
