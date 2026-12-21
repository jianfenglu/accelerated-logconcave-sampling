import ColdStartV13.VisitImpulseLocalClockContributionBorel
import ColdStartV13.VisitImpulseLocalClockOmegaJoint

/-! Bounds the signed sum on the genuine full selection. The measurable
length clamp agrees a.e. under the true surviving-length law. Triangle
inequality is applied only after the native fibre expectation of each
summand, and the finite sums exchange with Ω under proved measurability. -/
namespace ColdStartV13.VisitImpulseLocalClockJointSelection
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitImpulseLocalClockOmegaJoint
open ColdStartV13.VisitImpulseLocalClockContributionBorel
open ColdStartV13.VisitImpulseLocalClockSelectedSum
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "H"=>(ℝ×E)×ℝ

theorem avg_clip (C:Data d) (step:ℕ) (Λ:Measure (E×E))
    (f:ℝ→E→ℝ→ℝ≥0∞):
    avg C step Λ (fun s x p=>f (clip (1/16) s) x p)=avg C step Λ f:=by
  unfold avg
  apply lintegral_congr_ae
  filter_upwards [support_length C step] with s hs
  rw [clip_eq hs]

theorem exact_bound (C:Data d) (step:ℕ) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ζ:Reduction C.p C.H):
    avg C step Λ (fun s x p=>ENNReal.ofReal |selectedSigned C Λ ζ s x p|)≤
      ∑j:Selected C,avg C step Λ (VisitImpulseLocalClockOmegaFinal.contribution C Λ j.1 j.2 ζ) :=by
  let F:=fun (j:Selected C) s x p=>
    VisitImpulseLocalClockOmegaFinal.contribution C Λ j.1 j.2 ζ (clip (1/16) s) x p
  let G:=fun s x p=>ENNReal.ofReal |selectedSigned C Λ ζ (clip (1/16) s) x p|
  let ρ:=Ω C step Λ
  have hF(j):Measurable (fun h:H=>F j h.1.1 h.1.2 (max 10 h.2)):=
    nonnegative_meas C Λ j.1 j.2 ζ
  have hZ:Measurable (fun h:H=>selectedSigned C Λ ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2)):=
    Finset.measurable_sum _ (fun j _=>signed_meas C Λ j.1 j.2 ζ)
  have hG:Measurable (fun h:H=>G h.1.1 h.1.2 (max 10 h.2)):=
    (continuous_abs.measurable.comp hZ).ennreal_ofReal
  calc
    _ = avg C step Λ G := (avg_clip C step Λ (fun s x p=>ENNReal.ofReal |selectedSigned C Λ ζ s x p|)).symm
    _ = (∫⁻h:H,G h.1.1 h.1.2 (max 10 h.2) ∂ρ) :=
      (VisitImpulseLocalClockOmegaJoint.value C step Λ G hG).symm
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
      rw [VisitImpulseLocalClockOmegaJoint.value C step Λ (F j) (hF j)]
      exact avg_clip C step Λ _

end
end ColdStartV13.VisitImpulseLocalClockJointSelection
#print axioms ColdStartV13.VisitImpulseLocalClockJointSelection.exact_bound
