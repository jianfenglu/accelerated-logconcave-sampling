import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitMixedBracketTail
import Mathlib.MeasureTheory.Integral.Prod

/-! The literal Ω iterated measure as one joint parameter measure.
The coordinate x law is the original Λ.fst; its conditional tape
continues to depend on x, and no independence of tape entries follows. -/
namespace ColdStartV13.VisitImpulseLocalClockOmegaJoint
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitLengthDensity ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "H"=>(ℝ×E)×ℝ

def Ω (C:Data d) (step:ℕ) (Λ:Measure (E×E)):Measure H:=
  ((ClockSurvivalTablePrice.survivalMeasure d step).prod Λ.fst).prod (bracketMeasure (C.L:ℝ))

instance finite (C:Data d) (step:ℕ) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] :
    IsFiniteMeasure (Ω C step Λ):=by
  let : IsFiniteMeasure (ClockSurvivalTablePrice.survivalMeasure d step):=
    ⟨(survivalMeasure_mass_le_one d step).trans_lt ENNReal.one_lt_top⟩
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)):=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  unfold Ω
  infer_instance

theorem value (C:Data d) (step:ℕ) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (F:ℝ→E→ℝ→ℝ≥0∞) (hF:Measurable (fun h:H=>F h.1.1 h.1.2 (max 10 h.2))) :
    (∫⁻h,F h.1.1 h.1.2 (max 10 h.2) ∂Ω C step Λ)=avg C step Λ F:=by
  let : IsFiniteMeasure (ClockSurvivalTablePrice.survivalMeasure d step):=
    ⟨(survivalMeasure_mass_le_one d step).trans_lt ENNReal.one_lt_top⟩
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)):=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  unfold Ω avg
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]

theorem support_length (_C:Data d) (step:ℕ):
    ∀ᵐ s ∂ClockSurvivalTablePrice.survivalMeasure d step,s∈Icc (0:ℝ) (1/16):=by
  have hh:∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16):=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hz=>⟨hz.1.le,hz.2.le⟩)
  exact (withDensity_absolutelyContinuous _ _).ae_le hh

theorem support (C:Data d) (step:ℕ) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ν:Measure E) [IsProbabilityMeasure ν] (hKL:klDiv Λ (ν.prod (stdGaussian E))≠⊤) :
    ∀ᵐ h ∂Ω C step Λ,h.1.1∈Icc (0:ℝ) (1/16) ∧ klDiv (Λ.condKernel h.1.2) (stdGaussian E)≠⊤ :=by
  let : IsFiniteMeasure (ClockSurvivalTablePrice.survivalMeasure d step):=
    ⟨(survivalMeasure_mass_le_one d step).trans_lt ENNReal.one_lt_top⟩
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)):=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hs:=support_length C step
  have hx:=fibre_finite Λ ν hKL
  have hm:Measurable (fun x=>klDiv (Λ.condKernel x) (stdGaussian E)):=by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv Λ.condKernel (Kernel.const E (stdGaussian E))
  have hpred:MeasurableSet {q:ℝ×E|q.1∈Icc (0:ℝ) (1/16) ∧
      klDiv (Λ.condKernel q.2) (stdGaussian E)≠⊤}:=
    (measurable_fst measurableSet_Icc).inter ((hm.comp measurable_snd) (measurableSet_singleton ⊤).compl)
  have hp:∀ᵐ q:ℝ×E ∂(ClockSurvivalTablePrice.survivalMeasure d step).prod Λ.fst,
      q.1∈Icc (0:ℝ) (1/16) ∧ klDiv (Λ.condKernel q.2) (stdGaussian E)≠⊤:=
    (Measure.ae_prod_iff_ae_ae hpred).mpr (hs.mono (fun s hh=>hx.mono (fun x h=>⟨hh,h⟩)))
  exact (Measure.ae_prod_iff_ae_ae (measurable_fst hpred)).mpr (hp.mono fun q hh=>ae_of_all _ fun _=>hh)

end
end ColdStartV13.VisitImpulseLocalClockOmegaJoint
#print axioms ColdStartV13.VisitImpulseLocalClockOmegaJoint.value
#print axioms ColdStartV13.VisitImpulseLocalClockOmegaJoint.support
