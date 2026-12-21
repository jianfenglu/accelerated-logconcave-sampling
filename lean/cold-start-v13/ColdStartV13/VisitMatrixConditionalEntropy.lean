import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import ColdStartV13.SpectralEntropy

/-!
# Conditional cancellation of the matrix Klein tangent

The coefficient of the linear term is measurable for the lower
sigma-algebra, and the matrix entries are projected conditional means.
The expectation-level inequality does not suppose that the upper and
lower matrices commute.
-/

namespace ColdStartV13.VisitMatrixConditionalEntropy

open MeasureTheory Finset

noncomputable section

variable {Ω I : Type*} [Fintype I] {m₀ : MeasurableSpace Ω}

theorem conditional_tangent_zero (μ : @Measure Ω m₀) {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (A B K : I → Ω → ℝ)
    (hA : ∀ i, Integrable (A i) μ) (hB : ∀ i, Integrable (B i) μ)
    (hK : ∀ i, AEStronglyMeasurable[m] (K i) μ)
    (hProj : ∀ i, μ[A i | m] =ᵐ[μ] B i)
    (hRetained : ∀ i, StronglyMeasurable[m] (B i))
    (hKi : ∀ i, Integrable (K i*(A i-B i)) μ) :
    (∫ x, ∑ i, K i x*(A i x-B i x) ∂μ) = 0 := by
  have hTerm (i : I) : (∫ x, K i x*(A i x-B i x) ∂μ) = 0 := by
    have he : μ[A i-B i | m] =ᵐ[μ] 0 := by
      have hSub := condExp_sub (hA i) (hB i) m
      rw [condExp_of_stronglyMeasurable hm (hRetained i) (hB i)] at hSub
      filter_upwards [hSub,hProj i] with x hx hax
      change (μ[A i-B i | m]) x = 0
      exact hx.trans (by simp [hax,Pi.sub_apply])
    have hlin := condExp_mul_of_aestronglyMeasurable_left (hK i) (hKi i) ((hA i).sub (hB i))
    have hzero : μ[K i*(A i-B i) | m] =ᵐ[μ] 0 := by
      filter_upwards [hlin,he] with x hx hx'
      exact hx.trans (by simp [Pi.mul_apply,hx'])
    calc
      _ = ∫ x, (μ[K i*(A i-B i) | m]) x ∂μ :=
        (integral_condExp hm).symm
      _ = _ := by rw [integral_congr_ae hzero]; simp
  have hi (i : I) : Integrable (fun x => K i x*(A i x-B i x)) μ := hKi i
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hTerm]
  simp

theorem expected_klein_after_projection (μ : @Measure Ω m₀) {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (A B K : I → Ω → ℝ)
    (hA : ∀ i, Integrable (A i) μ) (hB : ∀ i, Integrable (B i) μ)
    (hK : ∀ i, AEStronglyMeasurable[m] (K i) μ)
    (hProj : ∀ i, μ[A i | m] =ᵐ[μ] B i)
    (hRetained : ∀ i, StronglyMeasurable[m] (B i))
    (hKi : ∀ i, Integrable (K i*(A i-B i)) μ)
    (G Hup Hlow : Ω → ℝ)
    (hG : AEStronglyMeasurable[m₀] G μ) (hG₀ : 0 ≤ᵐ[μ] G)
    (hiup : Integrable Hup μ) (hilow : Integrable Hlow μ)
    (hKlein : ∀ᵐ x ∂μ, G x ≤ Hup x-Hlow x-∑ i, K i x*(A i x-B i x)) :
    Integrable G μ ∧
      (∫ x, G x ∂μ) ≤ (∫ x, Hup x ∂μ)-(∫ x, Hlow x ∂μ) := by
  let T := fun x => ∑ i, K i x*(A i x-B i x)
  have hiT : Integrable T μ := integrable_finsetSum _ (fun i _ => (show Integrable (fun x => K i x*(A i x-B i x)) μ from hKi i))
  have hiR : Integrable (fun x => Hup x-Hlow x-T x) μ := (hiup.sub hilow).sub hiT
  have hiG : Integrable G μ := by
    refine hiR.mono' hG ?_
    filter_upwards [hG₀,hKlein] with x hx h
    simpa [T,Real.norm_of_nonneg hx] using h
  refine ⟨hiG,(integral_mono_ae hiG hiR hKlein).trans_eq ?_⟩
  have he : (∫ x, Hup x-Hlow x-T x ∂μ) =
      (∫ x, Hup x-Hlow x ∂μ)-∫ x, T x ∂μ := integral_sub (hiup.sub hilow) hiT
  rw [he,integral_sub hiup hilow,conditional_tangent_zero μ hm A B K hA hB hK hProj hRetained hKi,
    sub_zero]

/-- Discrete entropy budget along an arbitrary finite refinement. Each
local cost can use a different conditional sigma-algebra. -/
theorem entropy_budget_partition (cost ent : ℕ → ℝ) (n : ℕ)
    (h : ∀ i<n, cost i ≤ ent i-ent (i+1)) :
    ∑ i ∈ range n, cost i ≤ ent 0-ent n := by
  refine (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans_eq ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    ring

end
end ColdStartV13.VisitMatrixConditionalEntropy
