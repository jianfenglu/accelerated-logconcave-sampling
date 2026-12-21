import ColdStartV13.VisitArrayConditioning
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

namespace ColdStartV13.VisitStackAuxiliaryDisintegrate
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
local notation "X" => Space d

/-- Unpack the true raw product source into its original retained
position and conditional momentum law before making any array
replacement. The same observation map T is used on both sides. -/
theorem phase (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (γ : Measure Ω) [SFinite γ]
    (T : X×Ω→Y) (hT : Measurable T) (G : X×Y→ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ q,G q ∂(Λ.prod γ).map (fun z : (X×X)×Ω=>(z.1.1,T (z.1.2,z.2)))) =
      ∫⁻ x,∫⁻ v,∫⁻ w,G (x,T (v,w)) ∂γ ∂Λ.condKernel x ∂Λ.fst := by
  let F := fun z : (X×X)×Ω=>(z.1.1,T (z.1.2,z.2))
  have hF : Measurable F :=
    (measurable_fst.comp measurable_fst).prodMk
      (hT.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h := hG.comp hF
  rw [lintegral_map hG hF]
  have hProd : (∫⁻ z,G (F z) ∂Λ.prod γ)=∫⁻ q,∫⁻ w,G (q.1,T (q.2,w)) ∂γ ∂Λ :=
    lintegral_prod (G ∘ F) h.aemeasurable
  rw [hProd]
  have hM : Measurable (fun q : X×X=>∫⁻ w,G (q.1,T (q.2,w)) ∂γ) := h.lintegral_prod_right'
  change (∫⁻ q,(∫⁻ w,G (q.1,T (q.2,w)) ∂γ) ∂Λ)=_
  conv_lhs => rw [←Λ.disintegrate Λ.condKernel]
  exact Measure.lintegral_compProd hM
end
end ColdStartV13.VisitStackAuxiliaryDisintegrate
#print axioms ColdStartV13.VisitStackAuxiliaryDisintegrate.phase
