import ColdStartV13.V13RoundingDyadic
import ColdStartV13.VisitArithmetic

/-!
# Executable comparison cap for zero-noise gradient rounding

Start with machine state (0,1), compare the threshold to the current
power, and increment/double only on failure. The least exponent from
RoundingDyadicCap is used in erased proof arguments, not in a numerical
step. The tape charges every comparison, increment and doubling.
-/

namespace ColdStartV13.RoundingCapExecution

open Set InnerProductSpace Metric MeasureTheory
open ColdStartV13.RoundingDyadicCap ColdStartV13.VisitArithmetic
open ColdStartV13.RoundingController ColdStartV13.RoundingMidpoints
open ColdStartV13.V13RoundingCertificates ColdStartV13.V13RoundingDyadic
open ColdStartV13.ProxEllipsoid ColdStartV13.ApproxLMCTransfer
open scoped RealInnerProductSpace NNReal

noncomputable section

private theorem failed_doubling (x p : ℝ) (j : ℕ)
    (hp : p = (2:ℝ)^j) (hj : j ≤ firstDyadic x) (h : ¬ x ≤ p) :
    j < firstDyadic x := by
  by_contra! hn
  have he := hj.antisymm hn
  exact h (hp.symm ▸ he.symm ▸ (firstDyadic_spec x).1)

private theorem next_power (p : ℝ) (j : ℕ) (hp : p = (2:ℝ)^j) :
    p*2 = (2:ℝ)^(j+1) := by rw [hp,pow_succ]

/-- Actual comparison loop, whose numerical state is the current exponent
and power. The recursion guard uses only x and the current power. -/
def doublingLoop (x p : ℝ) (j : ℕ) (hp : p = (2:ℝ)^j) (hj : j ≤ firstDyadic x) : Exec ℕ :=
  if h : x ≤ p then ⟨j,[.compare]⟩
  else
    let _hh := failed_doubling x p j hp hj h
    let rest := doublingLoop x (p*2) (j+1) (next_power p j hp) _hh
    ⟨rest.value,[.compare,.add,.mul]++rest.tape⟩
termination_by firstDyadic x-j
decreasing_by omega

/-- The actual return agrees with the mathematical least exponent. -/
theorem doublingLoop_exact (x p : ℝ) (j : ℕ) (hp : p = (2:ℝ)^j) (hj : j ≤ firstDyadic x) :
    (doublingLoop x p j hp hj).value = firstDyadic x := by
  rw [doublingLoop]
  split
  · rename_i h
    have hi : firstDyadic x ≤ j := by
      by_contra! hh
      exact not_le_of_gt ((firstDyadic_spec x).2 j hh) (by simpa only [hp] using h)
    exact hj.antisymm hi
  · rename_i h
    exact doublingLoop_exact x (p*2) (j+1) (next_power p j hp) (failed_doubling x p j hp hj h)
termination_by firstDyadic x-j
decreasing_by
  rename_i h
  have hh := failed_doubling x p j hp hj h
  omega

/-- Each failed test incurs exactly a comparison, increment and
doubling. The final successful test incurs just a comparison. -/
theorem doublingLoop_cost (x p : ℝ) (j : ℕ) (hp : p = (2:ℝ)^j) (hj : j ≤ firstDyadic x) :
    (doublingLoop x p j hp hj).tape.length = 3*(firstDyadic x-j)+1 := by
  rw [doublingLoop]
  split
  · rename_i h
    have hi : firstDyadic x ≤ j := by
      by_contra! hh
      exact not_le_of_gt ((firstDyadic_spec x).2 j hh) (by simpa only [hp] using h)
    simp only [List.length_cons,List.length_nil]
    omega
  · rename_i h
    have hh := failed_doubling x p j hp hj h
    have hr := doublingLoop_cost x (p*2) (j+1) (next_power p j hp) hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    rw [hr]
    omega
termination_by firstDyadic x-j
decreasing_by
  rename_i h
  have _hh := failed_doubling x p j hp hj h
  omega

def firstDyadicRun (x : ℝ) : Exec ℕ :=
  doublingLoop x 1 0 (by norm_num) (Nat.zero_le _)

theorem firstDyadicRun_value (x : ℝ) : (firstDyadicRun x).value = firstDyadic x :=
  doublingLoop_exact x 1 0 _ _

/-- Exact real arithmetic for the public cap: sqrt, multiply by 8,
the actual doubling loop, three multiplications and one addition. -/
def roundLimitRun (d : ℕ) (κ : ℝ) : Exec ℕ :=
  (opSqrt κ).thenDo fun sq =>
    (opMul 8 sq).thenDo fun x =>
      (firstDyadicRun x).thenDo fun j => ⟨2+8*d^2*j,[.mul,.mul,.mul,.add]⟩

theorem roundLimitRun_value (d : ℕ) (κ : ℝ) :
    (roundLimitRun d κ).value = publicRoundLimit d κ := by
  simp only [roundLimitRun,Exec.thenDo,opSqrt,opMul,firstDyadicRun_value,publicRoundLimit]

theorem roundLimitRun_cost (d : ℕ) (κ : ℝ) :
    (roundLimitRun d κ).tape.length = 3*firstDyadic (8*Real.sqrt κ)+7 := by
  have h := doublingLoop_cost (8*Real.sqrt κ) 1 0 (by norm_num) (Nat.zero_le _)
  simp only [roundLimitRun,Exec.thenDo,opSqrt,opMul,List.length_append,List.length_cons,List.length_nil,
    firstDyadicRun] at *
  omega

theorem roundLimitRun_log_cost (d : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) :
    ((roundLimitRun d κ).tape.length : ℝ) ≤ 3*(Real.log (8*Real.sqrt κ)/Real.log 2+1)+7 := by
  have hx : 1 ≤ 8*Real.sqrt κ := by
    have h := Real.sqrt_le_sqrt hκ
    rw [Real.sqrt_one] at h
    linarith
  rw [roundLimitRun_cost]
  push_cast
  linarith only [firstDyadic_upper hx]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- V12.01 through the exact comparison/arithmetic cap execution. The
separate number of gradient calls is recorded by the actual midpoint
search; the cap tape has no oracle queries. -/
theorem v13_gradient_rounding_execution {U : E → ℝ} (hD : Differentiable ℝ U)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hU : StrongConvexOn univ (κ:ℝ)⁻¹ U)
    (hG : LipschitzWith 1 (gradient U)) (h0 : U 0 = 0) (hn : ∀ x, 0 ≤ U x)
    (hd : 1 ≤ Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    let d : ℝ := Module.finrank ℝ E
    let r := d/δ
    let cap := roundLimitRun (Module.finrank ℝ E) κ
    let out := search (normalizedOracle d κ (gradient U)) cap.value (Ellipsoid.start 2)
    out.1 ≤ 2*(Module.finrank ℝ E)*cap.value ∧
    ∃ S : Ellipsoid E, out.2 = some S ∧
      ∃ hS : S.det ≠ 0,
        let T := roundedMap S r d κ
        let z := roundedCenter S hS r
        let H := fun x => U (T x)
        LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 ∧
        (∀ x, ‖x-z‖ ≤ d/δ → H x ≤ d) ∧
        (∀ x, H x ≤ d → ‖x‖ ≤ fallbackR d δ) ∧
        r*‖T‖ ≤ Real.sqrt (2*d*κ) := by
  simpa only [roundLimitRun_value] using v13_gradient_rounding_dyadic hD hκ hU hG h0 hn hd hδ

end
end ColdStartV13.RoundingCapExecution
