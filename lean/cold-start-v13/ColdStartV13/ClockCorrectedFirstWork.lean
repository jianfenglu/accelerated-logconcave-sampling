import ColdStartV13.ClockCorrectedPair
import ColdStartV13.ClockSkewCutoff

/-! Warmed clock balance with the exact first-order work costs only. -/
namespace ColdStartV13.ClockCorrectedFirstWork
open MeasureTheory Filter ColdStartV13.ClockWeightedDivergence ColdStartV13.ClockWeightedSkew
open ColdStartV13.ClockWeightedPair ColdStartV13.ClockCorrectedPair ColdStartV13.ClockSkewCutoff
open scoped ContDiff
noncomputable section
variable {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] [Fintype ι]

set_option maxHeartbeats 1300000 in
/-- Exact warmed law clock balance with the skew part removed. The same
quantity `pairedScore` is tested at the rendered velocity and at Delta. -/
theorem weighted_skew_corrected_clock_firstWork (base : Measure B) [base.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ B) (Φ : B→B) (V U W : B→ℝ) (v : B→B) (K : B→B→L[ℝ] B)
    (hΦ : ContDiff ℝ 2 Φ)
    (hInv : ∀ z, (fderiv ℝ Φ z).IsInvertible) (hPos : ∀ z, 0<(fderiv ℝ Φ z).det)
    (hV : Differentiable ℝ V) (hU : ContDiff ℝ 1 U) (hW : Differentiable ℝ W)
    (hv : Differentiable ℝ v) (hK : ContDiff ℝ 1 K)
    (hTest : ContDiff ℝ 2 (scoreTest Φ V U W))
    (hZ : Integrable (fun z => Real.exp (-U z)) base)
    (hScore : MemLp (fderiv ℝ U) 2 (law base U))
    (hPull : MemLp (pull (inverseFibre Φ) v) 2 (law base U))
    (hDP : Integrable (fun z => ‖fderiv ℝ (pull (inverseFibre Φ) v) z‖) (law base U))
    (hTr : Integrable (traceVelocity (inverseFibre Φ) v) (law base U))
    (hWV : Integrable (fun z => fderiv ℝ W (Φ z) (v z)) (law base U))
    (hSk : ∀ z i j, b.coord i (K z (b j)) = -b.coord j (K z (b i)))
    (hW₀ : Integrable (fun x => ‖scoreTest Φ V U W x‖*‖skewVelocity b U K x‖) (law base U))
    (hW₁ : Integrable (fun x => ‖fderiv ℝ (scoreTest Φ V U W) x‖*‖skewVelocity b U K x‖) (law base U)) :
    let Δ := fun z => v z-fderiv ℝ Φ z (skewVelocity b U K z)
    Integrable (fun z => pairedScore Φ U W (inverseFibre Φ) z (Δ z)) (law base U) ∧
    (∫ z, fderiv ℝ W (Φ z) (v z)-traceVelocity (inverseFibre Φ) v z ∂law base U) =
      ∫ z, pairedScore Φ U W (inverseFibre Φ) z (Δ z) ∂law base U := by
  intro Δ
  let M := inverseFibre Φ
  have hM : Differentiable ℝ M := fun z => inverseFibre_differentiableAt hΦ.contDiffAt (hInv z)
  obtain ⟨hvI,hvE⟩ := actual_weighted_clock_pair base Φ U W M v
    (hU.differentiable one_ne_zero) hM hv hZ hScore hPull hDP hTr hWV
  obtain ⟨hsI,hsE⟩ := skew_stationary_with_first_work base b U K (scoreTest Φ V U W)
    hU hK hTest hZ hSk hScore hW₀ hW₁
  have he (z : B) : pairedScore Φ U W M z (Δ z) =
      pairedScore Φ U W M z (v z)-fderiv ℝ (scoreTest Φ V U W) z (skewVelocity b U K z) := by
    change pairedScore Φ U W M z (v z-fderiv ℝ Φ z (skewVelocity b U K z)) = _
    rw [paired_sub (hM z),paired_on_image hΦ.contDiffAt (hInv z) (hPos z) (hV z) (hU.differentiable one_ne_zero z) (hW _)]
  refine ⟨(hvI.sub hsI).congr (Eventually.of_forall fun z => (he z).symm),?_⟩
  change (∫ z, fderiv ℝ W (Φ z) (v z)-traceVelocity M v z ∂law base U) =
    ∫ z, pairedScore Φ U W M z (Δ z) ∂law base U
  have hsub := integral_sub hvI hsI
  change (∫ z, pairedScore Φ U W M z (v z)-fderiv ℝ (scoreTest Φ V U W) z (skewVelocity b U K z) ∂law base U) = _ at hsub
  simp_rw [he]
  rw [hsub,hsE,sub_zero]
  exact hvE


end
end ColdStartV13.ClockCorrectedFirstWork
