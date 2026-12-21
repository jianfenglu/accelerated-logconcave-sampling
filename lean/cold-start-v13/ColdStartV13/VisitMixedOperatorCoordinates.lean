import ColdStartV13.GaussianSobolev
import ColdStartV13.VisitMixedKernelTerm

namespace ColdStartV13.VisitMixedOperatorCoordinates
open InnerProductSpace ContinuousLinearMap WithLp MeasureTheory ProbabilityTheory
open ColdStartV13.VisitEasyMixedTerm ColdStartV13.VisitMixedKernelTerm
open scoped MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open scoped RealInnerProductSpace
noncomputable section

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

def coefficient (N : V K →L[ℝ] V I) (j : I) (a : K) : ℝ :=
  N (EuclideanSpace.single a 1) j

theorem adjoint_coefficient (N : V K →L[ℝ] V I) (v : I → ℝ) (a : K) :
    N.adjoint (toLp 2 v) a = ∑ j, coefficient N j a * v j := by
  have h := N.adjoint_inner_right (EuclideanSpace.single a 1) (toLp 2 v)
  rw [EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul] at h
  rw [h,PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial,coefficient]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The coordinate hypothesis in the easy mixed-term Cauchy–Schwarz bound
is exactly an operator-norm contraction, with no dimension factor. -/
theorem operator_to_acted_contraction (N : V K →L[ℝ] V I) (hN : ‖N‖ ≤ 1)
    (v : I → ℝ) :
    (∑ a, (∑ j, coefficient N j a * v j)^2) ≤ ∑ j, (v j)^2 := by
  let x : V I := toLp 2 v
  have h := N.adjoint.le_opNorm x
  have h' : ‖N.adjoint x‖ ≤ ‖x‖ := by
    rw [LinearIsometryEquiv.norm_map] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hN)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hsq
  simp only [Real.norm_eq_abs,sq_abs] at hsq
  simpa only [x,adjoint_coefficient] using hsq

/-- The easy mixed term on the precision-varying law, using the literal
operator hypothesis ‖N‖ ≤ 1 of Appendix B rather than coordinate budgets. -/
theorem kernel_operator_mixed_bound {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    (ρ : Measure P) [SFinite ρ] (κ : Kernel P X) [IsMarkovKernel κ]
    (N : P × X → V K →L[ℝ] V I) (DU : P × X → I → I → ℝ)
    (F G : P × X → K × I → ℝ)
    (hN : ∀ z, ‖N z‖ ≤ 1) (hNm : StronglyMeasurable N)
    (hDUm : ∀ j i, Measurable (fun z => DU z j i))
    (hFm : ∀ i, Measurable (fun z => F z i))
    (hGm : ∀ i, Measurable (fun z => G z i))
    (hDU : Integrable (fun z => ∑ i, ∑ j, (DU z j i)^2) (ρ ⊗ₘ κ))
    (hF : Integrable (fun z => sqEnergy (F z)) (ρ ⊗ₘ κ))
    (hG : Integrable (fun z => sqEnergy (G z)) (ρ ⊗ₘ κ)) :
    (∫ p, |∫ x, pair (fun i => acted (coefficient (N (p,x))) (DU (p,x)) i + G (p,x) i)
      (F (p,x)) ∂κ p| ∂ρ) ≤
      (Real.sqrt (∫ z, ∑ i, ∑ j, (DU z j i)^2 ∂ρ ⊗ₘ κ) +
        Real.sqrt (∫ z, sqEnergy (G z) ∂ρ ⊗ₘ κ)) *
          Real.sqrt (∫ z, sqEnergy (F z) ∂ρ ⊗ₘ κ) := by
  have hM (i : I) (a : K) : Measurable (fun z => coefficient (N z) i a) := by
    have hC : Continuous (fun n : V K →L[ℝ] V I => coefficient n i a) := by
      unfold coefficient
      exact (PiLp.continuous_apply 2 (fun _ : I => ℝ) i).comp (continuous_id.clm_apply continuous_const)
    exact (hC.comp_stronglyMeasurable hNm).measurable
  exact kernel_acted_mixed_bound ρ κ (coefficient ∘ N) DU F G
    (fun z => operator_to_acted_contraction (N z) (hN z)) hM hDUm hFm hGm hDU hF hG

/-- Exactly the derivative-of-N part of the manuscript's curvature weight:
the split term's Hilbert--Schmidt energy is a Gram quadratic form. -/
theorem differentiated_energy_eq_gram (DN : I → V K →L[ℝ] V I) (w : V I) :
    sqEnergy (differentiated (fun i => coefficient (DN i)) (fun j => w j)) =
      ∑ i, inner ℝ ((DN i) ((DN i).adjoint w)) w := by
  unfold sqEnergy differentiated
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he (a : K) : (∑ j, coefficient (DN i) j a * w j) = (DN i).adjoint w a := by
    exact (adjoint_coefficient (DN i) (fun j => w j) a).symm
  simp_rw [he]
  rw [← (DN i).adjoint_inner_right,real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]

end
end ColdStartV13.VisitMixedOperatorCoordinates
