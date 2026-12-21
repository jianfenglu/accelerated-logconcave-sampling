import ColdStartV13.OUIntegratedMark

/-! The exact reverse conditional expectation between two true OU observations. -/

namespace ColdStartV13.VisitPosteriorStep

open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.OUJointMark ColdStartV13.HeatMarkCoupling
open ColdStartV13.OUMarkov ColdStartV13.OUProjection
open scoped MeasureTheory ProbabilityTheory
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local notation "Ω" => (E×E)×E
local notation "Γ" => (stdGaussian E)

open private measurable_priorPoint measurable_early measurable_late
  from ColdStartV13.HeatMarkCoupling

theorem heat_mark_conditional_step (p : Measure E) [IsProbabilityMeasure p] {f : E → F}
    (hfM : StronglyMeasurable f) (hf : Integrable f p) {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    (coupledLaw p)[fun z : Ω => heatMark p f (v,early v z) |
       (inferInstance : MeasurableSpace E).comap (late v s)] =ᵐ[coupledLaw p]
      fun z : Ω => heatMark p f (v+s,late v s z) := by
  let μ := coupledLaw p
  let : IsProbabilityMeasure μ := by unfold μ coupledLaw; infer_instance
  let W := fun z : Ω => f (priorPoint z)
  have hm1 := condExp_eq_posterior_of_joint μ p measurable_priorPoint (measurable_early v)
    (Real.sqrt_pos.mpr hv) (coupled_early_joint p v) hfM hf
  have hm2 := condExp_eq_posterior_of_joint μ p measurable_priorPoint (measurable_late v s)
    (Real.sqrt_pos.mpr (by positivity : 0 < v+s)) (coupled_late_joint p hv.le hs.le) hfM hf
  let Y : E×E → E := fun z => z.1+Real.sqrt v • z.2
  let step : E×E → E := fun z => z.1+Real.sqrt s • z.2
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hstep : Measurable step := by dsimp [step]; fun_prop
  have hMarkov := markov_sufficiency_prod (μ:=p.prod Γ) (ν:=Γ) hY hstep (hf.comp_fst Γ)
  have he := (measurable_early (E := E) v).comap_le
  have hl := (measurable_late (E := E) v s).comap_le
  let e := (inferInstance : MeasurableSpace E).comap (early v)
  let l := (inferInstance : MeasurableSpace E).comap (late v s)
  change μ[W | e ⊔ l] =ᵐ[μ] μ[W | e] at hMarkov
  have hnext : μ[μ[W | e] | l] =ᵐ[μ] μ[W | l] :=
    (condExp_congr_ae hMarkov.symm).trans
      (condExp_condExp_of_le le_sup_right (sup_le he hl))
  exact (condExp_congr_ae hm1.symm).trans (hnext.trans hm2)

theorem heat_mark_late_marginal (p : Measure E) [IsProbabilityMeasure p]
    {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) :
    (coupledLaw p).map (late v s) = (coupledLaw p).map (early (v+s)) := by
  have hi := (coupled_late_joint p hv hs).trans (coupled_early_joint p (v+s)).symm
  have h := congrArg (fun ν : Measure (E×E) => ν.map Prod.fst) hi
  rwa [Measure.map_map measurable_fst ((measurable_late v s).prodMk measurable_priorPoint),
    Measure.map_map measurable_fst ((measurable_early (v+s)).prodMk measurable_priorPoint)] at h

end
end ColdStartV13.VisitPosteriorStep
