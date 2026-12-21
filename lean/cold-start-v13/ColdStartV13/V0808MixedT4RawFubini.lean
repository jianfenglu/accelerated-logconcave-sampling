import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitClockPayoffFubini

/-! Unlike the stock bounded-test corollary, the native test carries
both Δ and the upper score. Its actual joint L¹ is used directly
before exchanging precision, observation and fresh Gaussian noise. -/
namespace ColdStartV13.V0808MixedT4RawFubini
open Set Filter MeasureTheory
open ColdStartV13.VisitClockPayoffFubini (exchange exchange_preserving upperAverage)
noncomputable section
variable {P X Z F : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem unbounded_payoff (ρ : Measure P) [SFinite ρ] (μ : Measure X) [SFinite μ]
    (γ : Measure Z) [SFinite γ] (K : P×(X×Z)→F)
    (B : X→F→L[ℝ]ℝ)
    (hK : Integrable K (ρ.prod (μ.prod γ)))
    (hL : Integrable (fun q : P×(X×Z)=>B q.2.1 (K q)) (ρ.prod (μ.prod γ))) :
    Integrable (fun p=>∫ y : X×Z,B y.1 (K (p,y)) ∂(μ.prod γ)) ρ ∧
    (∫ x,B x (upperAverage ρ γ K x) ∂μ)=
      ∫ p,∫ y : X×Z,B y.1 (K (p,y)) ∂(μ.prod γ) ∂ρ := by
  let L := fun q : P×(X×Z)=>B q.2.1 (K q)
  have hE : Integrable (K ∘ exchange) (μ.prod (ρ.prod γ)) :=
    ((exchange_preserving ρ μ γ).integrable_comp_emb exchange.measurableEmbedding).2 hK
  have hEL : Integrable (L ∘ exchange) (μ.prod (ρ.prod γ)) :=
    ((exchange_preserving ρ μ γ).integrable_comp_emb exchange.measurableEmbedding).2 hL
  refine ⟨hL.integral_prod_left,?_⟩
  have he : (fun x=>B x (upperAverage ρ γ K x)) =ᵐ[μ]
      fun x=>∫ w : P×Z,(L ∘ exchange) (x,w) ∂(ρ.prod γ) := by
    filter_upwards [hE.prod_right_ae] with x hx
    exact ((B x).integral_comp_comm hx).symm
  calc
    _ = ∫ x,∫ w : P×Z,(L ∘ exchange) (x,w) ∂(ρ.prod γ) ∂μ := integral_congr_ae he
    _ = ∫ q,(L ∘ exchange) q ∂(μ.prod (ρ.prod γ)) := (integral_prod _ hEL).symm
    _ = ∫ q,L q ∂(ρ.prod (μ.prod γ)) := (exchange_preserving ρ μ γ).integral_comp' L
    _ = _ := integral_prod _ hL

end
end ColdStartV13.V0808MixedT4RawFubini
#assert_standard_axioms ColdStartV13.V0808MixedT4RawFubini.unbounded_payoff
