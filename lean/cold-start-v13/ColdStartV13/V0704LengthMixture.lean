import ColdStartV13.V0704MixLaws
import ColdStartV13.TVTransfer

/-! Probabilistic changes of variables for the manuscript's scalar length
and its independent pair of output draws. Neither a conditional law for a
null-probability length nor measurability of a TV supremum is required. -/
namespace ColdStartV13.V0704LengthMixture
open MeasureTheory ProbabilityTheory TVTransfer V0704MixLaws
noncomputable section

theorem regrouped {Y E U : Type*} [MeasurableSpace Y] [MeasurableSpace E] [MeasurableSpace U]
    (Q : Measure Y) [IsProbabilityMeasure Q] (γ : Measure E) [IsProbabilityMeasure γ]
    {f : Y→E} (hf : Measurable f) {T : (E×E)×E→U} (hT : Measurable T) :
    (((Q.map f).prod γ).prod γ).map T=(Q.prod (γ.prod γ)).map (fun z=>T ((f z.1,z.2.1),z.2.2)) := by
  let B := fun y : Y×(E×E)=>((f y.1,y.2.1),y.2.2)
  have hA := (measurePreserving_prodAssoc Q γ γ).symm MeasurableEquiv.prodAssoc
  have hB : MeasurePreserving B (Q.prod (γ.prod γ)) (((Q.map f).prod γ).prod γ) :=
    (((⟨hf,rfl⟩ : MeasurePreserving f Q (Q.map f)).prod (MeasurePreserving.id γ)).prod
      (MeasurePreserving.id γ)).comp hA
  rw [←hB.map_eq,Measure.map_map hT hB.measurable]
  rfl

theorem projected_fibres {S Y U : Type*} [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace U]
    (A B : Kernel Y U) [IsMarkovKernel A] [IsMarkovKernel B] {s : S→Y} (hs : Measurable s)
    (m : Measure S) [IsProbabilityMeasure m] {c : ℝ}
    (h : ∀ z,eventTV (A (s z)) (B (s z))≤c) :
    eventTV (A ∘ₘ m.map s) (B ∘ₘ m.map s)≤c := by
  have hAvg := eventTV_comp_pair_le (A.comap s hs) (B.comap s hs) m
    (fun _=>c) (integrable_const c) (Filter.Eventually.of_forall h)
  simpa only [comap_mix,integral_const,probReal_univ,one_smul] using hAvg

end
end ColdStartV13.V0704LengthMixture
#print axioms ColdStartV13.V0704LengthMixture.regrouped
#print axioms ColdStartV13.V0704LengthMixture.projected_fibres
