import ColdStartV13.RoundingCapExecution
import ColdStartV13.VisitScheduleArithmetic
import ColdStartV13.V13ExactLMCSchedule

/-!
# Comparison/arithmetic schedule for the large-condition-number fallback
-/

namespace ColdStartV13.FallbackScheduleExecution

open ColdStartV13.VisitArithmetic ColdStartV13.VisitRuleArithmetic ColdStartV13.VisitScheduleArithmetic
open ColdStartV13.ApproxLMCTransfer ColdStartV13.RoundingCapExecution ColdStartV13.RoundingDyadicCap
open scoped NNReal

noncomputable section

def scheduleK : ℝ := 32
def scheduleC : ℝ := (2:ℝ)^60
def scheduleCstep : ℝ := 1/6
def schedulePower : ℕ := 128

structure Params where
  h : ℝ
  steps : ℕ
  ell : ℝ
  cuts : ℕ

/-- Same closed-form radius as in the source, evaluated without a
fractional-power operation. -/
def radiusRun (d δ : ℝ) : Exec ℝ :=
  (opSqrt d).thenDo fun q =>
    (opMul 320 d).thenDo fun p =>
      (opMul p q).thenDo fun t =>
        (opDiv d δ).thenDo fun w => opMul t w

/-- Source schedule through arithmetic, a comparison-only integer
ceiling loop, and a comparison-only doubling loop. -/
def paramsRun (d κ δ u : ℝ) : Exec Params :=
  (radiusRun d δ).thenDo fun R =>
    (opMul R R).thenDo fun R2 =>
      (opDiv R2 δ).thenDo fun k =>
        (opAdd 1 k).thenDo fun χ =>
          (opMul δ δ).thenDo fun δ2 =>
            (opMul scheduleCstep δ2).thenDo fun p =>
              (opMul d χ).thenDo fun q =>
                (opDiv p q).thenDo fun h =>
                  (opMul scheduleC χ).thenDo fun a =>
                    (opMul a u).thenDo fun b =>
                      (opDiv b h).thenDo fun f =>
                        (ceilingRun f).thenDo fun N =>
                          (powRun u (schedulePower+11)).thenDo fun invEll =>
                            (opDiv 1 invEll).thenDo fun ell =>
                              (opMul 4 κ).thenDo fun L =>
                                (opMul L L).thenDo fun L2 =>
                                  (opMul 2 L2).thenDo fun b2 =>
                                    (opDiv b2 ell).thenDo fun target =>
                                      (firstDyadicRun target).thenDo fun j =>
                                        Exec.pure ⟨h,N,ell,j⟩

theorem radiusRun_exact (d δ : ℝ) : (radiusRun d δ).value = fallbackR d δ := rfl

theorem paramsRun_exact (d κ δ u : ℝ) :
    let h := fallbackH scheduleCstep d δ
    let N := fallbackN scheduleC d δ h u
    let ell := (u^(schedulePower+11))⁻¹
    (paramsRun d κ δ u).value = ⟨h,N,ell,firstDyadic (2*(4*κ)^2/ell)⟩ := by
  intro h N ell
  simp only [paramsRun,Exec.thenDo,opMul,opDiv,opAdd,Exec.pure,ceilingRun_exact,powRun_exact,
    firstDyadicRun_value,radiusRun_exact,h,N,ell,fallbackH,fallbackN,fallbackChi]
  congr 1 <;> simp only [pow_two,one_div]

theorem paramsRun_tape (d κ δ u : ℝ) :
    let p := (paramsRun d κ δ u).value
    (paramsRun d κ δ u).tape.length = 2*p.steps+3*p.cuts+161 := by
  intro p
  rw [show p = (paramsRun d κ δ u).value from rfl,paramsRun_exact]
  simp only [paramsRun,Exec.thenDo,opMul,opDiv,opAdd,Exec.pure,ceilingRun_exact,
    ceilingRun_count,powRun_exact,powRun_cost,
    List.length_append,List.length_cons,List.length_nil,radiusRun,opSqrt,
    firstDyadicRun,doublingLoop_cost,Nat.sub_zero,one_div,pow_two,schedulePower,
    fallbackR,fallbackH,fallbackN,fallbackChi]
  omega

theorem calibration_constants :
    0 < scheduleCstep ∧ scheduleCstep ≤ 1/6 ∧ 0 < scheduleC ∧ 0 < scheduleK ∧
      24*(1+102400*scheduleK^3+8)*scheduleK^2 ≤ scheduleC^4 ∧
      (scheduleC*(1+102400*scheduleK^3)+1)*scheduleK ≤ (2:ℝ)^schedulePower := by
  norm_num [scheduleCstep,scheduleC,scheduleK,schedulePower]

/-- Upper prox-iteration exponent with the same actual doubling target. -/
theorem paramsRun_cuts_log (d : ℝ) {κ δ u : ℝ} (hκ : 1 ≤ κ) (hu : 1 ≤ u) :
    ((paramsRun d κ δ u).value.cuts : ℝ) ≤
      (Real.log 32+2*Real.log κ+(schedulePower+11:ℕ)*Real.log u)/Real.log 2+1 := by
  rw [paramsRun_exact]
  dsimp only
  have hu0 := zero_lt_one.trans_le hu
  have hκ0 := zero_lt_one.trans_le hκ
  have hx : 1 ≤ 2*(4*κ)^2/(u^(schedulePower+11))⁻¹ := by
    rw [div_inv_eq_mul]
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hu : 1 ≤ u^(schedulePower+11))
      (show 0 ≤ 2*(4*κ)^2 by positivity)
    have h' := pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num)
      (by linarith : (4:ℝ) ≤ 4*κ) 2
    nlinarith only [h,h']
  refine (firstDyadic_upper hx).trans_eq ?_
  rw [div_inv_eq_mul,show 2*(4*κ)^2 = 32*κ^2 by ring,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_ofNat]

end
end ColdStartV13.FallbackScheduleExecution
