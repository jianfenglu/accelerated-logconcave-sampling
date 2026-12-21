import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitImpulseFixedMeanProductJoin
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
variable {A B P Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace P] [MeasurableSpace Y]

private theorem reorder (μ : Measure A) (ν : Measure B) (π : Measure P)
    [SFinite μ] [SFinite ν] [SFinite π] (g : (A × B) × P → ℝ)
    (hg : Integrable g ((μ.prod ν).prod π)) :
    (∫ z,g z ∂(μ.prod ν).prod π) = ∫ a,∫ p,∫ b,g ((a,b),p) ∂ν ∂π ∂μ := by
  let E : ((A × B) × P) ≃ᵐ (A × B × P) := MeasurableEquiv.prodAssoc
  let G : A × B × P → ℝ := g ∘ E.symm
  have hE : MeasurePreserving E ((μ.prod ν).prod π) (μ.prod (ν.prod π)) :=
    measurePreserving_prodAssoc μ ν π
  have hEq : G ∘ E = g := by
    funext z
    change g (E.symm (E z)) = g z
    rw [MeasurableEquiv.symm_apply_apply]
  have hG : Integrable G (μ.prod (ν.prod π)) :=
    (hE.integrable_comp_emb E.measurableEmbedding).mp (hEq.symm ▸ hg)
  have hIntegral := hE.integral_comp' G
  calc
    _ = ∫ z,G z ∂μ.prod (ν.prod π) := by
      exact hEq ▸ hIntegral
    _ = ∫ a,∫ z,G (a,z) ∂ν.prod π ∂μ := integral_prod G hG
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hG.prod_right_ae] with a ha
      exact integral_prod_symm _ ha

/-- Use Fubini on the integrable rate under the actual parameter/tape
law, then replace each nested mean by its fixed-time signed identity.
No hypothesis of joint integrability or measurability of the replacement
signed payoff is used in this mean identity. The per-time exceptional
sets remain nested under the exact measures rather than being intersected
over a continuum of times. -/
theorem actual (μ : Measure A) (ν : Measure B) (π : Measure P)
    [SFinite μ] [SFinite ν] [SFinite π] (κ : Kernel ((A × B) × P) Y) [IsMarkovKernel κ]
    (f : ((A × B) × P) × Y → ℝ) (hf : Measurable f)
    (hI : Integrable f (((μ.prod ν).prod π) ⊗ₘ κ)) (g : (A × B) × P → ℝ)
    (h : ∀ᵐ a ∂μ, ∀ᵐ p ∂π, ∀ᵐ b ∂ν,
      (∫ y,f (((a,b),p),y) ∂κ ((a,b),p)) = g ((a,b),p)) :
    (∫ z,f z ∂((μ.prod ν).prod π) ⊗ₘ κ) = ∫ a,∫ p,∫ b,g ((a,b),p) ∂ν ∂π ∂μ := by
  let ω := (μ.prod ν).prod π
  let G := fun v => ∫ y,f (v,y) ∂κ v
  have hGm : StronglyMeasurable G := hf.stronglyMeasurable.integral_kernel_prod_right'
  have hGN : Integrable (fun v => ∫ y,‖f (v,y)‖ ∂κ v) ω :=
    ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI).2
  have hG : Integrable G ω := hGN.mono' hGm.aestronglyMeasurable
    (ae_of_all _ fun _ => norm_integral_le_integral_norm _)
  rw [Measure.integral_compProd hI]
  change (∫ v,G v ∂ω) = _
  rw [reorder μ ν π G hG]
  apply integral_congr_ae
  filter_upwards [h] with a ha
  apply integral_congr_ae
  filter_upwards [ha] with p hp
  exact integral_congr_ae hp

end
end ColdStartV13.VisitImpulseFixedMeanProductJoin
#print axioms ColdStartV13.VisitImpulseFixedMeanProductJoin.actual
