import ColdStartV13.VisitActualPriceOU

/-! Hilbert-space Parseval binding of the actual price to an operator square
root (the measured frame is not an extra analytic hypothesis). -/
namespace ColdStartV13.VisitActualPriceFrame
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualSpareFibreEntropy ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitActualPriceOU
open ColdStartV13.OuterTableColumns ColdStartV13.VisitPrecisionAverage
open scoped ENNReal
noncomputable section
variable {I Y : Type*} [Fintype I]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

def adjointFrame (B : Y→X→L[ℝ]X) (i : Fin (Module.finrank ℝ X)) (y : Y) : X :=
  (B y).adjoint (stdOrthonormalBasis ℝ X i)

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem adjoint_frame_measurable (B : Y→X→L[ℝ]X)
    [MeasurableSpace (X→L[ℝ]X)] [BorelSpace (X→L[ℝ]X)] (hB : Measurable B)
    (i : Fin (Module.finrank ℝ X)) :
    Measurable (adjointFrame B i) := by
  let P : (X→L[ℝ]X) ≃ₗᵢ[ℝ] (X→L[ℝ]X) := ContinuousLinearMap.adjoint
  exact (ContinuousLinearMap.apply ℝ X (stdOrthonormalBasis ℝ X i)).continuous.measurable.comp
    (P.continuous.measurable.comp hB)

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem adjoint_frame_parseval (B : Y→X→L[ℝ]X) (y : Y) (F : X→L[ℝ]ℝ) :
    (∑ i, ‖F (adjointFrame B i y)‖^2) = ‖B y ((toDual ℝ X).symm F)‖^2 := by
  let e := stdOrthonormalBasis ℝ X
  let z := (toDual ℝ X).symm F
  have hU (i : Fin (Module.finrank ℝ X)) :
      F (adjointFrame B i y) = inner ℝ (e i) (B y z) := by
    change F ((B y).adjoint (e i)) = _
    calc
      _ = inner ℝ z ((B y).adjoint (e i)) := toDual_symm_apply.symm
      _ = inner ℝ (B y z) (e i) := (B y).adjoint_inner_right z (e i)
      _ = _ := real_inner_comm (e i) (B y z)
  simp_rw [hU]
  exact e.sum_sq_norm_inner_right (B y z)

theorem actual_priceOU_operator (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r C : ℝ} (hr : r^2≤1/128) (hC : 0≤C) (hKL : klDiv μ γ≠∞)
    [MeasurableSpace (X→L[ℝ]X)] [BorelSpace (X→L[ℝ]X)]
    (B : Y→X→L[ℝ]X) (hB : Measurable B) (hOp : ∀ A₀, ‖B A₀‖^2≤C)
    (L : ℕ) (hL : 1≤L) :
    let c := r^2
    let ρ := (sourceRetainedJoint μ J r).fst
    let K := standardizedBayes μ J r
    let Q := fun p : ℝ => ∫⁻ A₀,∑ i, directionalCurvaturePrice K c (adjointFrame B i) p A₀ ∂ρ
    let Z := fun p : ℝ => ∫⁻ A₀,∑ i, directionalMarkPrice K c (adjointFrame B i) p A₀ ∂ρ
    let P := endPoint L
    (∫⁻ p, Q p ∂bracketMeasure L) ≤ ENNReal.ofReal (8*(P+2)^2*Real.exp 3)*
      ((∫⁻ p, Z p ∂bracketMeasure L) +
       ENNReal.ofReal (10*C*(P+2)*Real.exp (1-100*(L:ℝ)))*klDiv μ γ) := by
  refine actual_priceOU μ J hJ hr hC hKL (adjointFrame B) (adjoint_frame_measurable B hB) ?_ L hL
  intro y F
  rw [adjoint_frame_parseval B y F]
  let x := (toDual ℝ X).symm F
  have hX : ‖x‖=‖F‖ := (toDual ℝ X).symm.norm_map F
  have hN := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    ((B y).le_opNorm x)
  rw [mul_pow,hX] at hN
  exact hN.trans (mul_le_mul_of_nonneg_right (hOp y) (sq_nonneg _))

end
end ColdStartV13.VisitActualPriceFrame
open ColdStartV13.VisitActualPriceFrame
