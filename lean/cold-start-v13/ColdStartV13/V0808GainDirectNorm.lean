import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitDerivativePriceAssembly

/-! The existing direct-error bound isolated from the wider native
array chain. It uses the same weighted score and perturbation prices. -/
namespace ColdStartV13.V0808GainDirectNorm
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace A]

theorem direct (μ : Measure A) (B : A→E→L[ℝ]E) (z v : A→E)
    {a C T R : ℝ} (ha : 0≤a) (hC : 0≤C) (hT : 0≤T) (hR : 0≤R)
    (hB : ∀ᵐ w ∂μ,‖B w‖≤Real.sqrt a)
    (hg : AEStronglyMeasurable (fun w=>⟪B w (z w),B w (v w)⟫_ℝ) μ)
    (hV : MemLp (fun w=>‖v w‖) 2 μ)
    (hZ : MemLp (fun w=>‖B w (z w)‖) 2 μ)
    (hEV : (∫ w,‖v w‖^2 ∂μ)≤C*T)
    (hEZ : (∫ w,‖B w (z w)‖^2 ∂μ)≤C*(T+R)) :
    Integrable (fun w=>⟪B w (z w),B w (v w)⟫_ℝ) μ ∧
    (∫ w, |⟪B w (z w),B w (v w)⟫_ℝ| ∂μ)≤C*Real.sqrt a*(T+R) := by
  let U := fun w=>Real.sqrt a*‖v w‖
  let W := fun w=>‖B w (z w)‖
  let g := fun w=>⟪B w (z w),B w (v w)⟫_ℝ
  have hm : MemLp U 2 μ := hV.const_mul _
  have hU : ∀ᵐ w ∂μ,0≤U w := ae_of_all _ fun _=>mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hW : ∀ᵐ w ∂μ,0≤W w := ae_of_all _ fun _=>norm_nonneg _
  have hDom : ∀ᵐ w ∂μ,|g w|≤U w*W w := by
    filter_upwards [hB] with w hw
    unfold U W g
    have hNorm : ‖B w (v w)‖ ≤ Real.sqrt a*‖v w‖ :=
      ((B w).le_opNorm (v w)).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    rw [mul_comm (Real.sqrt a*‖v w‖)]
    exact (abs_real_inner_le_norm (B w (z w)) (B w (v w))).trans
      (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
  have hEU : (∫ w,(U w)^2 ∂μ)≤a*C*T := by
    simp_rw [U,mul_pow,Real.sq_sqrt ha,integral_const_mul,mul_assoc a C T]
    exact mul_le_mul_of_nonneg_left hEV ha
  refine ⟨(VisitDerivativePriceAssembly.dominate μ g U W hg hm hZ hU hW hDom).1,?_⟩
  exact VisitDerivativePriceAssembly.scaled_Cauchy μ g U W hg hm hZ hU hW hDom ha hC hT hR hEU hEZ

end
end ColdStartV13.V0808GainDirectNorm

#assert_standard_axioms ColdStartV13.V0808GainDirectNorm.direct
#print axioms ColdStartV13.V0808GainDirectNorm.direct
