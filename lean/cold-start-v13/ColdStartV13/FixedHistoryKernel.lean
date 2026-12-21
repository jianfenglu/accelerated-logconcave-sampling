import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Explicit fixed-input pushforward kernels

The joint law of a measurable history and an output driven by an
independent tape disintegrates into the law of the history and the
literal frozen-history pushforward. No existence choice is made. -/
namespace ColdStartV13.FixedHistoryKernel
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

variable {H Ω X G : Type*} [MeasurableSpace H] [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace G]

def frozenKernel (ν : Measure Ω) [SFinite ν] (f : H×Ω → X) (hf : Measurable f) :
    Kernel H X where
  toFun h := ν.map (fun ω => f (h,ω))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hsec (h : H) : Measurable (fun ω => f (h,ω)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    simp_rw [Measure.map_apply (hsec _) hs]
    exact measurable_measure_prodMk_left (hf hs)

theorem frozenKernel_apply (ν : Measure Ω) [SFinite ν] (f : H×Ω → X) (hf : Measurable f)
    (h : H) : frozenKernel ν f hf h = ν.map (fun ω => f (h,ω)) := rfl

instance frozenKernel_markov (ν : Measure Ω) [IsProbabilityMeasure ν] (f : H×Ω → X)
    (hf : Measurable f) : IsMarkovKernel (frozenKernel ν f hf) :=
  ⟨fun _h => (Measure.isProbabilityMeasure_map_iff
    (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance⟩

def jointLaw (η : Measure H) (ν : Measure Ω) (f : H×Ω → X) : Measure (H×X) :=
  (η.prod ν).map (fun z => (z.1,f z))

instance jointLaw_finite (η : Measure H) (ν : Measure Ω) [IsFiniteMeasure η]
    [IsFiniteMeasure ν] (f : H×Ω → X) : IsFiniteMeasure (jointLaw η ν f) := by
  unfold jointLaw
  exact Measure.isFiniteMeasure_map _ _

theorem jointLaw_eq_compProd (η : Measure H) (ν : Measure Ω) [SFinite η] [IsProbabilityMeasure ν]
    (f : H×Ω → X) (hf : Measurable f) :
    jointLaw η ν f = η ⊗ₘ frozenKernel ν f hf := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hm : Measurable (fun z : H×Ω => (z.1,f z)) := measurable_fst.prodMk hf
  have hgm : Measurable (fun z : H×Ω => g (z.1,f z)) := hg.comp hm
  rw [jointLaw,lintegral_map hg hm,lintegral_prod _ hgm.aemeasurable,
    Measure.lintegral_compProd hg]
  apply lintegral_congr
  intro h
  rw [frozenKernel_apply]
  have hg' : Measurable (fun x : X => g (h,x)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hf' : Measurable (fun x : Ω => f (h,x)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_map hg' hf').symm

theorem jointLaw_fst (η : Measure H) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : H×Ω → X) (hf : Measurable f) :
    (jointLaw η ν f).fst = η := by
  rw [jointLaw,Measure.fst,Measure.map_map measurable_fst (measurable_fst.prodMk hf)]
  change (η.prod ν).map Prod.fst = η
  rw [Measure.map_fst_prod,measure_univ,one_smul]

/-- The actual chosen regular conditional law is a.e. this explicit
frozen pushforward. The explicit kernel itself is defined for all h. -/
theorem ae_frozen_eq_condKernel (η : Measure H) (ν : Measure Ω) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] [StandardBorelSpace X] [Nonempty X]
    (f : H×Ω → X) (hf : Measurable f) :
    ∀ᵐ h ∂η, frozenKernel ν f hf h = (jointLaw η ν f).condKernel h := by
  have h1 := jointLaw_fst η ν f hf
  have h2 : jointLaw η ν f = (jointLaw η ν f).fst ⊗ₘ frozenKernel ν f hf := by
    rw [h1]
    exact jointLaw_eq_compProd η ν f hf
  simpa only [h1] using eq_condKernel_of_measure_eq_compProd _ h2

theorem observed_history_eq_compProd (η : Measure G) (ν : Measure Ω) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] {obs : G → H} (hobs : Measurable obs)
    (f : H×Ω → X) (hf : Measurable f) :
    (η.prod ν).map (fun z => (obs z.1, f (obs z.1,z.2))) =
      (η.map obs) ⊗ₘ frozenKernel ν f hf := by
  rw [← jointLaw_eq_compProd _ _ _ hf]
  unfold jointLaw
  have h := Measure.map_prod_map η ν hobs (measurable_id (α:=Ω))
  rw [Measure.map_id] at h
  rw [h,Measure.map_map (measurable_fst.prodMk hf) (hobs.prodMap measurable_id)]
  rfl

end
end ColdStartV13.FixedHistoryKernel
