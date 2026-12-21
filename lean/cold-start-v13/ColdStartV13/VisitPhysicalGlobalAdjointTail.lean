import ColdStartV13.VisitKernelAdjointTail
import ColdStartV13.VisitActualSpareSpectralTail
import ColdStartV13.VisitActualInterpolatedSpectralTail
import ColdStartV13.VisitSpectralTailDecay

/-! Appendix B's global centered score estimate for the actual two
operator windows. Retained marginals vary, as do the latent priors and
physical directions; only the joint measurable kernel representation
and the actual score moment enter here. -/
namespace ColdStartV13.VisitPhysicalGlobalAdjointTail
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualSpareSpectralTail ColdStartV13.VisitActualInterpolatedSpectralTail
open ColdStartV13.VisitPhysicalMomentumLower ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitInterpolatedMomentumLower ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitSpectralTailDecay ColdStartV13.VisitMatrixEntropyEndpoints
open ColdStartV13.VisitKernelAdjointTail
open scoped ENNReal
noncomputable section

variable {A I : Type*} [MeasurableSpace A] [Fintype I] [DecidableEq I]
local notation "Ops" I:max => ((V I) →L[ℝ] V I)
variable [MeasurableSpace (Ops I)] [BorelSpace (Ops I)]

theorem actual_spare_global_score_multiplier (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A (V I)) [IsMarkovKernel K]
    (μ : A → Measure (V I)) [∀ y, IsProbabilityMeasure (μ y)]
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (c : A → ℝ) (hc : ∀ᵐ y ∂ν, 0 ≤ c y ∧ c y ≤ 1/128)
    {a l v L C : ℝ} (ha : 10 ≤ a) (hal : a ≤ l) (hlv : l < v) (hlen : l-a ≤ 1)
    (hd : 0 < dimension I) (hL : 1 ≤ L) (hC : 0 ≤ C) (hdl : log (dimension I) ≤ L)
    (hvl : log v ≤ L)
    (hLaw : ∀ᵐ y ∂ν, K y = physicalMomentumLaw (μ y) (c y) v)
    (hTM : Measurable (fun q : A×V I => ‖physicalClockOperator (μ q.1) χ (c q.1) a l v q.2‖))
    (u : A×V I → V I) (j : A → V I)
    (hu : MemLp u 4 (ν ⊗ₘ K)) (hw : MemLp (fun q => u q-j q.1) 4 (ν ⊗ₘ K))
    (hMoment : (∫ q, ‖u q-j q.1‖^4 ∂ν ⊗ₘ K) ≤ (2:ℝ)^(L*C)) :
    let T := fun q : A×V I => physicalClockOperator (μ q.1) χ (c q.1) a l v q.2
    let b := threshold (C+8) L v
    (∫ q, ‖T q‖^2 * ‖u q‖^2 ∂ν ⊗ₘ K) ≤
      (b^2+2)*(∫ q, ‖u q‖^2 ∂ν ⊗ₘ K)+8*(2:ℝ)^(-4*L) := by
  dsimp only
  apply kernel_adjoint_negligible ν K _ hTM (fun _ => norm_nonneg _) u hu j hw hC
    (by linarith) hMoment
  have hNum := spectral_tail_negligible_log (show 0 ≤ C+8 by positivity) hL
    (show 10 ≤ v by linarith) hvl hd hdl
  filter_upwards [hLaw,hc] with y hy hcy
  rw [hy]
  have hTail := actual_spare_spectral_fourth (μ y) hχ hχB hcy.1 hcy.2 ha hal hlv hlen hd hNum.1
  exact hTail.trans (ENNReal.ofReal_le_ofReal hNum.2)

theorem actual_interpolated_global_score_multiplier (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A (V I)) [IsMarkovKernel K]
    (μ : A → Measure (V I)) [∀ y, IsProbabilityMeasure (μ y)]
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (k h : A → ℝ) (hk : ∀ᵐ y ∂ν, 0 ≤ k y ∧ k y ≤ 128/127)
    {a l v L C : ℝ} (hh : ∀ᵐ y ∂ν, 0 ≤ h y ∧ h y ≤ 1/10 ∧ h y*(v+2) ≤ 3/2)
    (ha : 10 ≤ a) (hal : a ≤ l) (hlv : l < v) (hlen : l-a ≤ 1)
    (hd : 0 < dimension I) (hL : 1 ≤ L) (hC : 0 ≤ C) (hdl : log (dimension I) ≤ L)
    (hvl : log v ≤ L)
    (hLaw : ∀ᵐ y ∂ν, K y = interpolatedLaw (μ y) (k y) (h y) v)
    (hTM : Measurable (fun q : A×V I =>
      ‖interpolatedClockOperator (μ q.1) χ (k q.1) (h q.1) a l v q.2‖))
    (u : A×V I → V I) (j : A → V I)
    (hu : MemLp u 4 (ν ⊗ₘ K)) (hw : MemLp (fun q => u q-j q.1) 4 (ν ⊗ₘ K))
    (hMoment : (∫ q, ‖u q-j q.1‖^4 ∂ν ⊗ₘ K) ≤ (2:ℝ)^(L*C)) :
    let T := fun q : A×V I => interpolatedClockOperator (μ q.1) χ (k q.1) (h q.1) a l v q.2
    let b := threshold (C+8) L v
    (∫ q, ‖T q‖^2 * ‖u q‖^2 ∂ν ⊗ₘ K) ≤
      (b^2+2)*(∫ q, ‖u q‖^2 ∂ν ⊗ₘ K)+8*(2:ℝ)^(-4*L) := by
  dsimp only
  apply kernel_adjoint_negligible ν K _ hTM (fun _ => norm_nonneg _) u hu j hw hC
    (by linarith) hMoment
  have hNum := spectral_tail_negligible_log (show 0 ≤ C+8 by positivity) hL
    (show 10 ≤ v by linarith) hvl hd hdl
  filter_upwards [hLaw,hk,hh] with y hy hky hhy
  rw [hy]
  have hTail := actual_interpolated_spectral_fourth (μ y) hχ hχB hky.1 hky.2 hhy.1 hhy.2.1
    ha hal hlv hlen hhy.2.2 hd hNum.1
  exact hTail.trans (ENNReal.ofReal_le_ofReal hNum.2)

end
end ColdStartV13.VisitPhysicalGlobalAdjointTail
open ColdStartV13.VisitPhysicalGlobalAdjointTail
#print axioms actual_spare_global_score_multiplier
#print axioms actual_interpolated_global_score_multiplier
