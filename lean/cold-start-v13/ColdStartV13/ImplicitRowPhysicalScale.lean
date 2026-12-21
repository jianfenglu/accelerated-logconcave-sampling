import ColdStartV13.ImplicitRowFiniteRecurrence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Exact physical-to-unit rescaling for Appendix A implicit rows
-/

namespace ColdStartV13.ImplicitRowPhysicalScale

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget
open scoped ContDiff

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

/-- Apply output multiplier α, input multiplier β and basepoint x. -/
def rescale (α β : ℝ) (f : V ι→V ι) (x : V ι) (y : V ι) :=
  α • f (x+β•y)

omit [DecidableEq ι] in
/-- Exact normalized Fréchet jet rule for physical scaling at a shifted
basepoint, also valid in degree zero. -/
theorem jet_rescale (f : V ι→V ι) (hf : ContDiff ℝ ω f)
    (α β : ℝ) (x y : V ι) (n : ℕ) :
    jet (rescale α β f x) y n = (α*β^n) • jet f (x+β•y) n := by
  let g := fun w : V ι=>f (x+w)
  have hg : ContDiff ℝ ω g := hf.comp (contDiff_const.add contDiff_id)
  have hsm : ContDiff ℝ ω (fun w : V ι=>β•w) := by fun_prop
  have hgs : ContDiff ℝ ω (fun w : V ι=>g (β•w)) := hg.comp hsm
  change (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n (fun w => α•g (β•w)) y =
    (α*β^n) • ((n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f (x+β•y))
  rw [iteratedFDeriv_const_smul_apply' (hgs.of_le (by simp)).contDiffAt,iteratedFDeriv_comp_const_smul β
    (hg.of_le (by simp))]
  simp only [g,iteratedFDeriv_comp_add_left,smul_smul]
  congr 1
  ring

/-- Scale a tensor coefficient without altering any slot labels. -/
theorem coeffTensor_smul {n : ℕ} (A : V ι [×n]→L[ℝ] V ι) (b : ℝ) :
    coeffTensor (b•A) = fun z=>b*coeffTensor A z := by
  funext z
  rfl

variable {S K : Type*} [Fintype S] [Fintype K]

/-- Exact scaling of all ordinary and tested bounds on one tensor. -/
theorem scaled_controls {t : Tensor S K} {c : ℝ} {H : S→(K→ℝ)→ℝ}
    (hs : allSplits t c) (ht : allTests t H c) {a : ℝ} (ha : 0≤a) :
    allSplits (fun z=>a*t z) (a*c) ∧ allTests (fun z=>a*t z) H (a*c) := by
  have he : (fun z=>a*t z) = linearCombination (fun _ : PUnit.{1}=>a) (fun _=>t) := by
    funext z
    simp [linearCombination]
  rw [he]
  exact ⟨by simpa [abs_of_nonneg ha] using
      allSplits_linearCombination (fun _ : PUnit.{1}=>a) (fun _=>c) (fun _=>t) (fun _=>hs),
    fun s w=>by
      have h := allTests_linearCombination (fun _ : PUnit.{1}=>a) (fun _=>t)
        (fun _=>H) (fun _=>c) (fun _=>ht) s w
      simpa [abs_of_nonneg ha,mul_assoc] using h⟩

/-- Unit row variables. Input units are h/b and output units are h. -/
def unitRows (Y : V ι→J→V ι) (x : V ι) (h b : ℝ) (y : V ι) (j : J) : V ι :=
  h⁻¹ • Y (x+(h/b)•y) j

/-- Rescaled outer force, with the same original row weights. -/
def unitForces (f : J→V ι→V ι) (h : ℝ) (j : J) (z : V ι) : V ι :=
  h⁻¹ • f j (h•z)

omit [DecidableEq ι] in
/-- The actual normalized maps satisfy the conjugate row equation with
exactly the same signed row weights. -/
theorem unit_row_equation [Fintype J] (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (he : ∀ x i,Y x i-d x i=∑ j,A i j • f j (Y x j))
    (x : V ι) {h b : ℝ} (hh : 0<h) :
    ∀ y i,unitRows Y x h b y i-unitRows d x h b y i =
      ∑ j,A i j • unitForces f h j (unitRows Y x h b y j) := by
  intro y i
  unfold unitRows unitForces
  simp only [smul_smul,mul_inv_cancel₀ hh.ne',one_smul,← smul_sub,he,smul_sum]
  apply sum_congr rfl
  intro j _
  simp only [mul_comm]

omit [DecidableEq ι] in
/-- Row and force regularity are preserved by the actual changes of
units, not additionally postulated. -/
theorem unitRows_contDiff [Fintype J] (Y : V ι→J→V ι) (hY : ContDiff ℝ ω Y)
    (x : V ι) (h b : ℝ) : ContDiff ℝ ω (unitRows Y x h b) := by
  apply contDiff_pi.mpr
  intro j
  have hsm : ContDiff ℝ ω (fun y : V ι=>x+(h/b)•y) := by fun_prop
  change ContDiff ℝ ω (fun y : V ι=>h⁻¹ • Y (x+(h/b)•y) j)
  exact (contDiff_pi.mp hY j |>.comp hsm).const_smul h⁻¹

/-- The actual unit row tensor is the physical displacement tensor
times h⁻¹(h/b)^k. -/
theorem unit_row_tensor_eq [Fintype J] (Y d : V ι→J→V ι) (x : V ι) (h b : ℝ)
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (n : ℕ) (j : J) :
    rowTensor (unitRows Y x h b) (unitRows d x h b) 0 n j =
      fun z=>(h⁻¹*(h/b)^n)*rowTensor Y d x n j z := by
  unfold rowTensor
  have hEq : (fun z=>unitRows Y x h b z j-unitRows d x h b z j) =
      rescale h⁻¹ (h/b) (fun z=>Y z j-d z j) x := by
    funext z
    simp only [rescale,unitRows,smul_sub]
  rw [hEq,jet_rescale _ ((contDiff_pi.mp hY j).sub (contDiff_pi.mp hd j)),coeffTensor_smul]
  simp only [smul_zero,add_zero]

/-- Translate verified unit coefficient bounds back to the actual
physical displacement coefficients. The prefactor is exactly the
source a L (8b)^k h^(1-k); multiplication by k! recovers D^k. -/
theorem physical_row_budget_of_unit [Fintype J] (Y d : V ι→J→V ι) (x : V ι)
    {h b α : ℝ} (hh : 0<h) (hb : 0<b)
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d)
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
  rw [unit_row_tensor_eq Y d x h b hY hd n j, hC] at hS
  simpa only [← mul_assoc,h1,one_mul] using hS

/-- Physical smoothing widths r at least h are exactly what is
needed to normalize the force derivative cap. -/
theorem normalized_force_scalar_cap {a h r : ℝ} (ha : 0≤a) (hh : 0<h) (hr : h≤r)
    {n : ℕ} (hn : 0<n) :
    (h⁻¹*h^n)*(a*(2:ℝ)^n*r/r^n)≤a*(2:ℝ)^n := by
  have hr' : 0<r := hh.trans_le hr
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hEq : (h⁻¹*h^(k+1))*(a*(2:ℝ)^(k+1)*r/r^(k+1)) =
      (a*(2:ℝ)^(k+1))*(h/r)^k := by
    rw [pow_succ h,pow_succ r,div_pow]
    field_simp
  rw [hEq]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_one₀ (div_nonneg hh.le hr'.le) ((div_le_iff₀ hr').mpr (by simpa using hr))) (by positivity)).trans_eq
    (mul_one _)

end
end ColdStartV13.ImplicitRowPhysicalScale
