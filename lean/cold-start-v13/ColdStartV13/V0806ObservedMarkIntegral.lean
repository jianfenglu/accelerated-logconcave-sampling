import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

namespace ColdStartV13.V0806ObservedMarkIntegral
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {I S T X : Type*} [Fintype I] [MeasurableSpace S] [MeasurableSpace T]
  [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]

/-- Collapse the scaled-coordinate source bank under its original observed
law. The pointwise identity may be established along an equivalence, and
no measurability of the final cost as a separately selected function is
assumed. In particular no product reference law is ever substituted. -/
theorem actual (ν : Measure S) (c : S≃S) (G : T≃S) (hg : Measurable G.symm)
    (M : T→I→X) (hm : ∀i,Measurable (fun w=>M w i)) (F : S→ℝ≥0∞)
    (hF : ∀x,ENNReal.ofReal (∑i,‖M (G.symm (c x)) i‖^2)=F (c x)) :
    (∑i,∫⁻w,ENNReal.ofReal (‖M w i‖^2) ∂ν.map G.symm)=∫⁻y,F y ∂ν := by
  let f := fun i (w : T)=>ENNReal.ofReal (‖M w i‖^2)
  have hf (i : I) : Measurable (f i) := ((hm i).norm.pow_const 2).ennreal_ofReal
  change (∑i,∫⁻w,f i w ∂ν.map G.symm)=_
  rw [←lintegral_finsetSum Finset.univ (f:=f) (fun i _=>hf i),
    lintegral_map (Finset.measurable_sum Finset.univ (fun i _=>hf i)) hg]
  apply lintegral_congr
  intro y
  obtain ⟨x,rfl⟩ := c.surjective y
  exact (ENNReal.ofReal_sum_of_nonneg (fun i (_:i∈Finset.univ)=>sq_nonneg ‖M (G.symm (c x)) i‖)).symm.trans (hF x)

#print axioms actual
end
end ColdStartV13.V0806ObservedMarkIntegral
