import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact Fubini/tower bridge for a weighted one-observation
conditional moment.  The spectral mark is any bounded measurable
linear test on the upper variable, so it need not be smooth. -/
namespace ColdStartV13.VisitClockPayoffFubini
open MeasureTheory Set Filter
noncomputable section

variable {P X Z F : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def exchange : (X×(P×Z)) ≃ᵐ (P×(X×Z)) :=
  ((MeasurableEquiv.prodAssoc : ((X×P)×Z) ≃ᵐ X×(P×Z)).symm.trans
    ((MeasurableEquiv.prodComm : X×P ≃ᵐ P×X).prodCongr (MeasurableEquiv.refl Z))).trans
      (MeasurableEquiv.prodAssoc : ((P×X)×Z) ≃ᵐ P×(X×Z))

theorem exchange_apply (x : X) (p : P) (z : Z) :
    exchange (x,(p,z)) = (p,(x,z)) := rfl

theorem exchange_preserving (ρ : Measure P) (μ : Measure X) (γ : Measure Z)
    [SFinite μ] [SFinite ρ] [SFinite γ] :
    MeasurePreserving exchange (μ.prod (ρ.prod γ)) (ρ.prod (μ.prod γ)) :=
  (((measurePreserving_prodAssoc μ ρ γ).symm.trans
    (MeasurePreserving.prod (Measure.measurePreserving_swap (μ:=μ) (ν:=ρ))
      (MeasurePreserving.id γ))).trans (measurePreserving_prodAssoc ρ μ γ))

def upperAverage (ρ : Measure P) (γ : Measure Z) (K : P×(X×Z) → F) (x : X) : F :=
  ∫ w : P×Z, K (w.1,(x,w.2)) ∂(ρ.prod γ)

omit [CompleteSpace F] in
theorem upperAverage_nested (ρ : Measure P) (μ : Measure X) (γ : Measure Z)
    [SFinite μ] [SFinite ρ] [SFinite γ]
    (K : P×(X×Z) → F) (hK : Integrable K (ρ.prod (μ.prod γ))) :
    ∀ᵐ x ∂μ, upperAverage ρ γ K x = ∫ p, ∫ z, K (p,(x,z)) ∂γ ∂ρ := by
  have hE : Integrable (K ∘ exchange) (μ.prod (ρ.prod γ)) :=
    ((exchange_preserving ρ μ γ).integrable_comp_emb exchange.measurableEmbedding).mpr hK
  filter_upwards [hE.prod_right_ae] with x hx
  exact integral_prod _ hx

theorem upperAverage_payoff (ρ : Measure P) [SFinite ρ] (μ : Measure X) [SFinite μ]
    (γ : Measure Z) [SFinite γ]
    (K : P×(X×Z) → F) (hK : Integrable K (ρ.prod (μ.prod γ)))
    (B : X → F →L[ℝ] ℝ) (hB : StronglyMeasurable B) {C : ℝ} (hC : ∀ x, ‖B x‖ ≤ C) :
    Integrable (fun p => ∫ y : X×Z, B y.1 (K (p,y)) ∂(μ.prod γ)) ρ ∧
      (∫ x, B x (upperAverage ρ γ K x) ∂μ) =
        ∫ p, ∫ y : X×Z, B y.1 (K (p,y)) ∂(μ.prod γ) ∂ρ := by
  let L := fun q : P×(X×Z) => B q.2.1 (K q)
  have hS : AEStronglyMeasurable L (ρ.prod (μ.prod γ)) :=
    (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hK.aestronglyMeasurable
      (hB.comp_measurable (by fun_prop : Measurable (fun q : P×(X×Z) => q.2.1))).aestronglyMeasurable
  have hL : Integrable L (ρ.prod (μ.prod γ)) := by
    refine (hK.norm.const_mul C).mono' hS (ae_of_all _ fun q => ?_)
    change ‖B q.2.1 (K q)‖ ≤ C*‖K q‖
    exact ((B q.2.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have hE : Integrable (K ∘ exchange) (μ.prod (ρ.prod γ)) :=
    ((exchange_preserving ρ μ γ).integrable_comp_emb exchange.measurableEmbedding).mpr hK
  have hEL : Integrable (L ∘ exchange) (μ.prod (ρ.prod γ)) :=
    ((exchange_preserving ρ μ γ).integrable_comp_emb exchange.measurableEmbedding).mpr hL
  refine ⟨hL.integral_prod_left,?_⟩
  have he : (fun x => B x (upperAverage ρ γ K x)) =ᵐ[μ]
      fun x => ∫ w : P×Z, (L ∘ exchange) (x,w) ∂(ρ.prod γ) := by
    filter_upwards [hE.prod_right_ae] with x hx
    exact ((B x).integral_comp_comm hx).symm
  calc
    _ = ∫ x, ∫ w : P×Z, (L ∘ exchange) (x,w) ∂(ρ.prod γ) ∂μ := integral_congr_ae he
    _ = ∫ q, (L ∘ exchange) q ∂(μ.prod (ρ.prod γ)) := (integral_prod _ hEL).symm
    _ = ∫ q, L q ∂(ρ.prod (μ.prod γ)) := (exchange_preserving ρ μ γ).integral_comp' L
    _ = _ := integral_prod _ hL

omit [CompleteSpace F] [NormedSpace ℝ F] in
theorem product_integrable_from_uniform_fibre (ρ : Measure P) (ν : Measure (X×Z))
    [IsFiniteMeasure ρ] [SFinite ν]
    (K : P×(X×Z) → F) (hK : StronglyMeasurable K) {C : ℝ}
    (hI : ∀ᵐ p ∂ρ, Integrable (fun y => K (p,y)) ν)
    (hN : ∀ᵐ p ∂ρ, (∫ y, ‖K (p,y)‖ ∂ν) ≤ C) :
    Integrable K (ρ.prod ν) := by
  refine (integrable_prod_iff hK.aestronglyMeasurable).mpr ⟨hI,?_⟩
  refine (integrable_const C).mono' (hK.norm.integral_prod_right').aestronglyMeasurable ?_
  exact hN.mono fun p hp => by rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg (K (p,y)))]; exact hp

omit [CompleteSpace F] in
theorem upperAverage_measurable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (ρ : Measure P) (γ : Measure Z) [SFinite ρ] [SFinite γ]
    (K : P×(X×Z) → F) (hK : Measurable K) :
    Measurable (upperAverage ρ γ K) :=
  ((hK.comp exchange.measurable).stronglyMeasurable.integral_prod_right').measurable

end
end ColdStartV13.VisitClockPayoffFubini
