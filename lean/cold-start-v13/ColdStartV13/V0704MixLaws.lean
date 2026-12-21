import ColdStartV13.FixedHistoryKernel
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Probability identities used to return from the measured couplings to the
original phase and scalar-length kernels, including almost-everywhere-only
impulse readers. -/
namespace ColdStartV13.V0704MixLaws
open MeasureTheory ProbabilityTheory FixedHistoryKernel
noncomputable section

theorem observable_with_two_draws {S E U : Type*} [MeasurableSpace S] [MeasurableSpace E]
    [MeasurableSpace U] (μ : Measure S) [IsProbabilityMeasure μ] (γ : Measure E)
    [IsProbabilityMeasure γ] {m : Measure E} {f : S→E} (hf : HasLaw f m μ)
    (T : (E×E)×E→U) (hT : Measurable T) :
    ((μ.prod γ).prod γ).map (fun w=>T ((f w.1.1,w.1.2),w.2))=(((m.prod γ).prod γ).map T) := by
  let f' := hf.aemeasurable.mk f
  have hp : MeasurePreserving f' μ m := ⟨hf.aemeasurable.measurable_mk,
    (Measure.map_congr hf.aemeasurable.ae_eq_mk).symm.trans hf.map_eq⟩
  let u := (Prod.map (Prod.map f' (id : E→E)) (id : E→E))
  have hU : MeasurePreserving u ((μ.prod γ).prod γ) ((m.prod γ).prod γ) :=
    (hp.prod (MeasurePreserving.id γ)).prod (MeasurePreserving.id γ)
  have hQ : Measure.QuasiMeasurePreserving (fun w : (S×E)×E=>w.1.1)
      ((μ.prod γ).prod γ) μ :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  calc
    _ = ((μ.prod γ).prod γ).map (T ∘ u) := by
      apply Measure.map_congr
      filter_upwards [hQ.ae_eq_comp hf.aemeasurable.ae_eq_mk] with w hw
      change f w.1.1=f' w.1.1 at hw
      change T ((f w.1.1,w.1.2),w.2)=T ((f' w.1.1,w.1.2),w.2)
      rw [hw]
    _ = _ := by rw [←Measure.map_map hT hU.measurable,hU.map_eq]

theorem mix_frozen {S Y U : Type*} [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace U]
    (m : Measure S) [IsProbabilityMeasure m] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : S×Y→U) (hf : Measurable f) :
    frozenKernel ν f hf ∘ₘ m=(m.prod ν).map f := by
  rw [←Measure.snd_compProd,←jointLaw_eq_compProd m ν f hf,jointLaw,Measure.snd,
    Measure.map_map measurable_snd (measurable_fst.prodMk hf)]
  rfl

theorem comap_mix {S Y U : Type*} [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace U]
    (K : Kernel Y U) [IsMarkovKernel K] (f : S→Y) (hf : Measurable f) (m : Measure S) :
    K.comap f hf ∘ₘ m=K ∘ₘ m.map f := by
  rw [←Kernel.comp_deterministic_eq_comap,←Measure.comp_assoc,Measure.deterministic_comp_eq_map]

end
end ColdStartV13.V0704MixLaws
#print axioms ColdStartV13.V0704MixLaws.observable_with_two_draws
#print axioms ColdStartV13.V0704MixLaws.mix_frozen
#print axioms ColdStartV13.V0704MixLaws.comap_mix
