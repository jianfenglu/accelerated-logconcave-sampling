import ColdStartV13.VisitEasyMixedTerm
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The easy mixed derivative term on its actual precision-dependent
lower-law kernel. The absolute value is outside each precision's
expectation, and the Hilbert--Schmidt contraction is dimension-free. -/
namespace ColdStartV13.VisitMixedKernelTerm
open MeasureTheory ProbabilityTheory
open VisitEasyMixedTerm
open scoped MeasureTheory ProbabilityTheory
noncomputable section

variable {P X I K : Type*} [MeasurableSpace P] [MeasurableSpace X] [Fintype I] [Fintype K]

theorem absolute_kernel_pair_bound (ρ : Measure P) [SFinite ρ]
    (κ : Kernel P X) [IsMarkovKernel κ]
    (F G : P × X → K × I → ℝ)
    (hF : ∀ i, Measurable (fun z => F z i)) (hG : ∀ i, Measurable (fun z => G z i))
    (hFi : Integrable (fun z => sqEnergy (F z)) (ρ ⊗ₘ κ))
    (hGi : Integrable (fun z => sqEnergy (G z)) (ρ ⊗ₘ κ)) :
    Integrable (fun p => |∫ x, pair (F (p,x)) (G (p,x)) ∂κ p|) ρ ∧
    (∫ p, |∫ x, pair (F (p,x)) (G (p,x)) ∂κ p| ∂ρ) ≤
      Real.sqrt (∫ z, sqEnergy (F z) ∂ρ ⊗ₘ κ) * Real.sqrt (∫ z, sqEnergy (G z) ∂ρ ⊗ₘ κ) := by
  let f := fun z : P × X => pair (F z) (G z)
  have h := integrated_abs_pair_bound (ρ ⊗ₘ κ) F G hF hG hFi hGi
  have hPair : Integrable f (ρ ⊗ₘ κ) := h.1
  have hL : Integrable (fun p => |∫ x, f (p,x) ∂κ p|) ρ := hPair.integral_compProd.abs
  have hR : Integrable (fun p => ∫ x, |f (p,x)| ∂κ p) ρ := hPair.abs.integral_compProd
  refine ⟨hL,(integral_mono hL hR fun p => abs_integral_le_integral_abs).trans ?_⟩
  rw [← Measure.integral_compProd hPair.abs]
  exact h.2

set_option maxHeartbeats 650000 in
theorem kernel_acted_mixed_bound (ρ : Measure P) [SFinite ρ]
    (κ : Kernel P X) [IsMarkovKernel κ]
    (N : P × X → I → K → ℝ) (DU : P × X → I → I → ℝ)
    (F V : P × X → K × I → ℝ)
    (hN : ∀ (z : P × X) (v : I → ℝ), ∑ a, (∑ j, N z j a*v j)^2 ≤ ∑ j, (v j)^2)
    (hNm : ∀ j a, Measurable (fun z => N z j a))
    (hDUm : ∀ j i, Measurable (fun z => DU z j i))
    (hFm : ∀ i, Measurable (fun z => F z i))
    (hVm : ∀ i, Measurable (fun z => V z i))
    (hDU : Integrable (fun z => ∑ i, ∑ j, (DU z j i)^2) (ρ ⊗ₘ κ))
    (hF : Integrable (fun z => sqEnergy (F z)) (ρ ⊗ₘ κ))
    (hV : Integrable (fun z => sqEnergy (V z)) (ρ ⊗ₘ κ)) :
    (∫ p, |∫ x, pair (fun i => acted (N (p,x)) (DU (p,x)) i + V (p,x) i)
      (F (p,x)) ∂κ p| ∂ρ) ≤
      (Real.sqrt (∫ z, ∑ i, ∑ j, (DU z j i)^2 ∂ρ ⊗ₘ κ) +
        Real.sqrt (∫ z, sqEnergy (V z) ∂ρ ⊗ₘ κ)) *
          Real.sqrt (∫ z, sqEnergy (F z) ∂ρ ⊗ₘ κ) := by
  let U := fun z => acted (N z) (DU z)
  have hUm (i : K × I) : Measurable (fun z => U z i) :=
    Finset.measurable_sum _ (fun j _ => (hNm j i.1).mul (hDUm j i.2))
  have hUE : Measurable (fun z => sqEnergy (U z)) :=
    Finset.measurable_sum _ (fun i _ => (hUm i).pow_const 2)
  have hpt (z : P × X) : sqEnergy (U z) ≤ ∑ i, ∑ j, (DU z j i)^2 :=
    acted_energy_le _ (hN z) _
  have hU : Integrable (fun z => sqEnergy (U z)) (ρ ⊗ₘ κ) := by
    refine hDU.mono' hUE.aestronglyMeasurable (.of_forall fun z => ?_)
    have h₀ : 0 ≤ sqEnergy (U z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg h₀]
    exact hpt z
  have hUb := absolute_kernel_pair_bound ρ κ U F hUm hFm hU hF
  have hVb := absolute_kernel_pair_bound ρ κ V F hVm hFm hV hF
  have hUp := (integrated_abs_pair_bound (ρ ⊗ₘ κ) U F hUm hFm hU hF).1
  have hVp := (integrated_abs_pair_bound (ρ ⊗ₘ κ) V F hVm hFm hV hF).1
  have hE (z : P × X) :
      pair (fun i => U z i+V z i) (F z) = pair (U z) (F z)+pair (V z) (F z) := by
    unfold pair
    simp_rw [add_mul,Finset.sum_add_distrib]
  have hL : Integrable (fun p => |∫ x, pair (fun i => U (p,x) i+V (p,x) i) (F (p,x)) ∂κ p|) ρ := by
    simp_rw [hE]
    exact (hUp.add hVp).integral_compProd.abs
  have hM : ∀ᵐ p ∂ρ, |∫ x, pair (fun i => U (p,x) i+V (p,x) i) (F (p,x)) ∂κ p| ≤
      |∫ x, pair (U (p,x)) (F (p,x)) ∂κ p| + |∫ x, pair (V (p,x)) (F (p,x)) ∂κ p| := by
    have hUF := (Measure.integrable_compProd_iff hUp.aestronglyMeasurable).mp hUp
    have hVF := (Measure.integrable_compProd_iff hVp.aestronglyMeasurable).mp hVp
    filter_upwards [hUF.1,hVF.1] with p h₁ h₂
    simp_rw [hE]
    rw [integral_add h₁ h₂]
    exact abs_add_le _ _
  have hs := integral_mono_ae hL (hUb.1.add hVb.1) hM
  refine hs.trans ?_
  change (∫ p, |∫ x, pair (U (p,x)) (F (p,x)) ∂κ p| +
    |∫ x, pair (V (p,x)) (F (p,x)) ∂κ p| ∂ρ) ≤ _
  rw [integral_add hUb.1 hVb.1, add_mul]
  exact add_le_add (hUb.2.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (integral_mono hU hDU hpt)) (Real.sqrt_nonneg _))) hVb.2

end
end ColdStartV13.VisitMixedKernelTerm
