import ColdStartV13.VisitOUFibrePair
import ColdStartV13.VisitClockPayoffFubini

/-! Exact signed precision-window conditioning with an unbounded
square-integrable upper mark. The lower law is the actual OU
observed row at each precision, not a supplied conditional expectation. -/
namespace ColdStartV13.VisitOUPrecisionPair

open MeasureTheory ProbabilityTheory Real Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitOUFibrePair
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))

set_option maxHeartbeats 190000 in
theorem ou_precision_weighted_pair (ρ : Measure ℝ) [SFinite ρ]
    (ν : Measure (V I)) [IsProbabilityMeasure ν] (t χ : ℝ → ℝ)
    (f : V I → ℝ) (g : ℝ → V I → ℝ) (hf : StronglyMeasurable f) (hF : MemLp f 2 ν)
    (hG : ∀ᵐ p ∂ρ, 0 < t p ∧ StronglyMeasurable (g p) ∧
      MemLp (g p) 2 ((ν.prod Γ).map (observedPair (t p))))
    (hK : Integrable (fun q : ℝ×(V I×V I) => χ q.1*g q.1 (observedPair (t q.1) q.2))
      (ρ.prod (ν.prod Γ)))
    (hProd : Integrable (fun q : ℝ×(V I×V I) => f q.2.1*(χ q.1*g q.1 (observedPair (t q.1) q.2)))
      (ρ.prod (ν.prod Γ))) :
    (∫ p, χ p*(∫ y, ouMark ν f (t p) y*g p y ∂(ν.prod Γ).map (observedPair (t p))) ∂ρ) =
      ∫ x, f x*(∫ w : ℝ×V I, χ w.1*g w.1 (observedPair (t w.1) (x,w.2)) ∂ρ.prod Γ) ∂ν := by
  let K := fun q : ℝ×(V I×V I) => χ q.1*g q.1 (observedPair (t q.1) q.2)
  let L := fun q : ℝ×(V I×V I) => f q.2.1*K q
  have hEA : Integrable (K ∘ exchange) (ν.prod (ρ.prod Γ)) :=
    ((exchange_preserving ρ ν Γ).integrable_comp_emb exchange.measurableEmbedding).mpr hK
  have hEL : Integrable (L ∘ exchange) (ν.prod (ρ.prod Γ)) :=
    ((exchange_preserving ρ ν Γ).integrable_comp_emb exchange.measurableEmbedding).mpr hProd
  have hInt :
      (∫ p, χ p*(∫ y, ouMark ν f (t p) y*g p y ∂(ν.prod Γ).map (observedPair (t p))) ∂ρ) =
        ∫ p, ∫ z : V I×V I, L (p,z) ∂ν.prod Γ ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hG,hProd.prod_right_ae] with p hp hLp
    rw [true_ou_fibre_pair ν hp.1 f (g p) hf hp.2.1 hF hp.2.2,
      integral_prod _ hLp]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change χ p*(f x*(∫ z, g p (observedPair (t p) (x,z)) ∂Γ)) =
        ∫ z, f x*(χ p*g p (observedPair (t p) (x,z))) ∂Γ
      rw [integral_const_mul,integral_const_mul]
      ring
  rw [hInt,←integral_prod L hProd]
  have hSwap := (exchange_preserving ρ ν Γ).integral_comp exchange.measurableEmbedding L
  rw [←hSwap]
  change (∫ q, (L ∘ exchange) q ∂ν.prod (ρ.prod Γ)) = _
  rw [integral_prod _ hEL]
  apply integral_congr_ae
  filter_upwards [hEA.prod_right_ae] with x _
  change (∫ w : ℝ×V I, f x*(χ w.1*g w.1 (observedPair (t w.1) (x,w.2))) ∂ρ.prod Γ) = _
  rw [integral_const_mul]

end
end ColdStartV13.VisitOUPrecisionPair

open ColdStartV13.VisitOUPrecisionPair
#print axioms ou_precision_weighted_pair
