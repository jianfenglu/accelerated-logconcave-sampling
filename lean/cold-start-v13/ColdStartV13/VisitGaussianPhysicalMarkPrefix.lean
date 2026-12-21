import ColdStartV13.VisitGaussianOffTreeFreshHistory

namespace ColdStartV13.VisitGaussianPhysicalMarkPrefix
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitGaussianOffTreeFreshHistory (retain)
noncomputable section

/-- Append the actual next physical mark without replacing the
already exposed history. The next packet is one group of the genuine
disjoint finite tape; the known pushforward of the prefix is composed
with its independent packet law before applying the frozen mark
identity. In the physical traversal, h retains the entire revealed G
cache and all previously emitted physical W values. -/
theorem append {Ω H T E : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace T] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (η : Measure H) [IsProbabilityMeasure η] (γ : Measure E) [IsProbabilityMeasure γ]
    (past : Ω→H) (hpast : Measurable past) (hPast : μ.map past=η)
    (mark : H×T→E) (hm : Measurable mark)
    (hMark : ∀h,ν.map (fun y=>mark (h,y))=γ) :
    (μ.prod ν).map (fun q=>(past q.1,mark (past q.1,q.2)))=η.prod γ := by
  let F := fun q : H×T=>(q.1,mark q)
  have hF : Measurable F := measurable_fst.prodMk hm
  change (μ.prod ν).map (F ∘ Prod.map past id) = _
  rw [←Measure.map_map hF (hpast.prodMap measurable_id),
    ←Measure.map_prod_map _ _ hpast measurable_id,Measure.map_id,hPast]
  exact retain η ν γ mark hm hMark
end
end ColdStartV13.VisitGaussianPhysicalMarkPrefix
#print axioms ColdStartV13.VisitGaussianPhysicalMarkPrefix.append
