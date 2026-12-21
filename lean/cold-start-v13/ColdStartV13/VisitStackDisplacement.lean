import ColdStartV13.VisitStackPriceCalculus

namespace ColdStartV13.VisitStackDisplacement
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

def stack : List (E→E) → E→E
  | [] => id
  | F::Fs => F ∘ stack Fs

def displacement (F : E→E) : E→E := fun x => F x-x

theorem map_lip_of_displacement {F : E→E} {ε : NNReal}
    (h : LipschitzWith ε (displacement F)) : LipschitzWith (1+ε) F := by
  have h' := LipschitzWith.id.add h
  convert h' using 1
  funext x
  change F x = x + (F x-x)
  abel

/-- Telescope the exact displacement of a finite stack, preserving
the perturbative estimate instead of multiplying full block constants. -/
theorem stack_displacement_lip (Fs : List (E→E)) {ε : NNReal}
    (h : ∀ F∈Fs, LipschitzWith ε (displacement F)) :
    LipschitzWith ((1+ε)^Fs.length-1) (displacement (stack Fs)) := by
  induction Fs with
  | nil =>
    simp [stack,displacement]
  | cons F Fs ih =>
    have hhead := h F (List.mem_cons_self)
    have hrest := ih (fun f hf => h f (List.mem_cons_of_mem F hf))
    have hp : 1 ≤ (1+ε)^Fs.length := one_le_pow₀ (le_add_of_nonneg_right ε.coe_nonneg)
    have hS := map_lip_of_displacement hrest
    have heq : 1+((1+ε)^Fs.length-1) = (1+ε)^Fs.length := by
      rw [add_comm,tsub_add_cancel_of_le hp]
    rw [heq] at hS
    have hcomp := (hhead.comp hS).add hrest
    have hcoeff : ε*(1+ε)^Fs.length+((1+ε)^Fs.length-1) =
        (1+ε)^(Fs.length+1)-1 := by
      have hp' : 1 ≤ (1+ε)^(Fs.length+1) := one_le_pow₀ (le_add_of_nonneg_right ε.coe_nonneg)
      apply NNReal.eq
      rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub hp,NNReal.coe_sub hp']
      push_cast
      rw [pow_succ]
      ring
    rw [hcoeff] at hcomp
    convert hcomp using 1
    funext x
    change F (stack Fs x) - x = (F (stack Fs x)-stack Fs x)+(stack Fs x-x)
    abel

theorem coeff_linear {ε : NNReal} {n : ℕ} (hsmall : (n:ℝ)*(ε:ℝ) ≤ 1) :
    ((1+ε)^n-1) ≤ 2*(n:NNReal)*ε := by
  have hpow : (1:NNReal) ≤ (1+ε)^n := one_le_pow₀ (le_add_of_nonneg_right ε.coe_nonneg)
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sub hpow]
  push_cast
  have ha : 0 ≤ (n:ℝ)*(ε:ℝ) := by positivity
  have hj : (1+(ε:ℝ))^n ≤ Real.exp ((n:ℝ)*(ε:ℝ)) := by
    rw [Real.exp_nat_mul]
    have hh : 1+(ε:ℝ) ≤ Real.exp (ε:ℝ) := by
      simpa only [add_comm] using Real.add_one_le_exp (ε:ℝ)
    exact pow_le_pow_left₀ (by positivity) hh n
  have hk := Real.abs_exp_sub_one_le (show |(n:ℝ)*(ε:ℝ)| ≤ 1 by rwa [abs_of_nonneg ha])
  rw [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha))] at hk
  linarith only [hj,hk]

variable [NormedSpace ℝ E]

/-- Quantitative first derivative of the exact stacked displacement when
the total budget of all stages is ≤1. A caller can use n≤K and a
q-polynomial bound for the individual scaled readouts. -/
theorem stacked_first_derivative (Fs : List (E→E)) {ε : NNReal}
    (h : ∀ F∈Fs, LipschitzWith ε (displacement F))
    (hsmall : (Fs.length:ℝ)*(ε:ℝ) ≤ 1)
    (x : E) (hD : DifferentiableAt ℝ (displacement (stack Fs)) x) :
    ‖fderiv ℝ (displacement (stack Fs)) x‖ ≤ 2*(Fs.length:ℝ)*(ε:ℝ) := by
  have hh := (stack_displacement_lip Fs h).weaken (coeff_linear hsmall)
  simpa only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] using
    hD.hasFDerivAt.le_of_lipschitz hh

#print axioms stack_displacement_lip
#print axioms stacked_first_derivative

end
end ColdStartV13.VisitStackDisplacement
