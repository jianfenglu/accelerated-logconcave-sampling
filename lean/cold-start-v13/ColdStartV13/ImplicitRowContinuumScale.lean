import ColdStartV13.ImplicitRowPhysicalScale
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exact physical and normalized units for genuine integral rows
-/

namespace ColdStartV13.ImplicitRowContinuumScale

open MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowPhysicalScale
open scoped ContDiff

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Conjugate physical Volterra equation; the signed kernel and
its exact absolute row mass are unchanged. -/
theorem integral_unit_row_equation [MeasurableSpace J] {μ : Measure J}
    (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (he : ∀ x i,Y x i-d x i=∫ j,A i j • f j (Y x j) ∂μ)
    (x : V ι) {h b : ℝ} (hh : 0<h) :
    ∀ y i,unitRows Y x h b y i-unitRows d x h b y i =
      ∫ j,A i j • unitForces f h j (unitRows Y x h b y j) ∂μ := by
  intro y i
  unfold unitRows unitForces
  simp only [smul_smul,mul_inv_cancel₀ hh.ne',one_smul,← smul_sub,he]
  rw [← integral_smul]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro j
  simp only [smul_smul,mul_comm (h⁻¹) (A i j)]

/-- Physical rescaling of the true jet is pointwise in the row
index; it requires no finiteness or quadrature approximation. -/
theorem continuum_unit_row_tensor_eq (Y d : V ι→J→V ι) (x : V ι) (h b : ℝ)
    (hY : ∀ j,ContDiff ℝ ω (fun y=>Y y j)) (hd : ∀ j,ContDiff ℝ ω (fun y=>d y j))
    (n : ℕ) (j : J) :
    rowTensor (unitRows Y x h b) (unitRows d x h b) 0 n j =
      fun z=>(h⁻¹*(h/b)^n)*rowTensor Y d x n j z := by
  unfold rowTensor
  have he : (fun z=>unitRows Y x h b z j-unitRows d x h b z j) =
      rescale h⁻¹ (h/b) (fun z=>Y z j-d z j) x := by
    funext z
    simp only [rescale,unitRows,smul_sub]
  rw [he,jet_rescale _ ((hY j).sub (hd j)),coeffTensor_smul]
  simp only [smul_zero,add_zero]

/-- Reinsert the exact physical scale and arbitrary affine cap.
The coefficient scale is aL·(8b)^n·h^(1−n), and the true
derivative scale is this multiplied by n!. -/
theorem physical_continuum_row_budget_of_unit (Y d : V ι→J→V ι) (x : V ι)
    {h b α : ℝ} (hh : 0<h) (hb : 0<b)
    (hY : ∀ j,ContDiff ℝ ω (fun y=>Y y j)) (hd : ∀ j,ContDiff ℝ ω (fun y=>d y j))
    (H : (ι→ℝ)→ℝ) (n : ℕ)
    (hUnit : α*(8:ℝ)^n ∈ budgetSet (rowTensor (unitRows Y x h b) (unitRows d x h b) 0 n) (fun _ w=>H w)) :
    α*(8*b)^n*h/h^n ∈ budgetSet (rowTensor Y d x n) (fun _ w=>H w) := by
  let R := h*b^n/h^n
  have hR : 0≤R := by dsimp [R]; positivity
  have h1 : R*(h⁻¹*(h/b)^n)=1 := by
    dsimp [R]
    rw [div_pow]
    field_simp
  have hC : R*(α*(8:ℝ)^n)=α*(8*b)^n*h/h^n := by dsimp [R]; rw [mul_pow]; ring
  refine ⟨by rw [← hC]; exact mul_nonneg hR hUnit.1,fun j=>?_⟩
  have hS := scaled_controls (hUnit.2 j).1 (hUnit.2 j).2 hR
  rw [continuum_unit_row_tensor_eq Y d x h b hY hd n j, hC] at hS
  simpa only [← mul_assoc,h1,one_mul] using hS

end
end ColdStartV13.ImplicitRowContinuumScale
