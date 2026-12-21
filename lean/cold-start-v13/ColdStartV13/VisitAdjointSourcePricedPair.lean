import ColdStartV13.VisitAdjointHilbertPair

/-! Exact Cauchy–Schwarz pairing with the priced Appendix B adjoint.
The HS source price and the independent spectral-score price are kept
separate, because they come from different proof steps. -/
namespace ColdStartV13.VisitAdjointSourcePricedPair
open MeasureTheory
open ColdStartV13.VisitAdjointHilbertPair (inner_pair_of_adjoint_energy)
open scoped RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem priced_adjoint_pair (μ : Measure Ω) (f div : Ω → E) (HS U : Ω → ℝ)
    (hF : MemLp f 2 μ) (hDiv : AEStronglyMeasurable div μ)
    (hDivI : Integrable (fun z => ‖div z‖^2) μ)
    (hHS : Integrable HS μ) (hU : Integrable U μ)
    (hAdj : (∫ z, ‖div z‖^2 ∂μ) ≤ 100*(∫ z, HS z + U z ∂μ))
    (P Q : ℝ) (hP : (∫ z, HS z ∂μ) ≤ P) (hQ : (∫ z, U z ∂μ) ≤ Q) :
    Integrable (fun z => ⟪f z,div z⟫) μ ∧
    |∫ z, ⟪f z,div z⟫ ∂μ| ≤
      Real.sqrt (∫ z, ‖f z‖^2 ∂μ) * Real.sqrt (100*(P+Q)) := by
  apply inner_pair_of_adjoint_energy μ f div (100*(P+Q)) hF hDiv hDivI
  rw [integral_add hHS hU] at hAdj
  exact hAdj.trans (mul_le_mul_of_nonneg_left (add_le_add hP hQ) (by norm_num))

end
end ColdStartV13.VisitAdjointSourcePricedPair

