import ColdStartV13.VisitTerminalConditionalKLLoss
import ColdStartV13.StandardAxiomAudit
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Identify the conditional KL used for the force estimate with the
actual finite KL decrease on the two physical projections. No choice of
smooth versions of the conditional densities need agree pointwise. -/
namespace ColdStartV13.V0903ClockConditionalLoss
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
noncomputable section
variable {A B E:Type*}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E]

theorem actual (P R:Measure A)[IsProbabilityMeasure P][IsProbabilityMeasure R]
    (M:A≃ᵐ B×E)(T:A→B)(mT:Measurable T)
    (K L:Kernel B E)[IsMarkovKernel K][IsMarkovKernel L]
    (kP:P.map M=P.map T ⊗ₘ K)(kR:R.map M=R.map T ⊗ₘ L)(finite:klDiv P R≠⊤):
    (∫⁻x,klDiv (K x) (L x) ∂P.map T)=
      ENNReal.ofReal ((klDiv P R).toReal-(klDiv (P.map T) (R.map T)).toReal):=by
  have eq:klDiv (P.map M) (R.map M)=klDiv P R:=by
    refine le_antisymm (klDiv_map_le P R M.measurable) ?_
    have h:=klDiv_map_le (P.map M) (R.map M) M.symm.measurable
    simpa only [Measure.map_map M.symm.measurable M.measurable,MeasurableEquiv.symm_comp_self,Measure.map_id] using h
  rw [kP,kR] at eq
  have h:klDiv (P.map T ⊗ₘ K) (R.map T ⊗ₘ L)≠⊤:=eq.symm ▸ finite
  have ac: P.map T ⊗ₘ K ≪ R.map T ⊗ₘ L:=(klDiv_ne_top_iff.mp h).1
  have chain:=klDiv_compProd_eq_add (μ:=P.map T) (ν:=R.map T) (κ:=K) (η:=L)
  rw [eq,VisitTerminalConditionalKLLoss.conditional_loss (P.map T) K L ac.kernel_of_compProd] at chain
  have f₁:klDiv (P.map T) (R.map T)≠⊤:=ne_top_of_le_ne_top finite (klDiv_map_le P R mT)
  have f₂:(∫⁻x,klDiv (K x) (L x) ∂P.map T)≠⊤:=(ENNReal.add_ne_top.mp (chain ▸ finite)).2
  rw [chain,ENNReal.toReal_add f₁ f₂,add_sub_cancel_left,ENNReal.ofReal_toReal f₂]

end
end ColdStartV13.V0903ClockConditionalLoss
#assert_standard_axioms ColdStartV13.V0903ClockConditionalLoss.actual
