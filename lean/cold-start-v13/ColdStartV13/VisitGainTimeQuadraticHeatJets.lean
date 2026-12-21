import ColdStartV13.HeatSpatialJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Positive-order jets of the fixed quadratic Gaussian log factor;
the purely spatial statement does not import a different stack. -/
namespace ColdStartV13.VisitGainTimeQuadraticHeatJets
open ContinuousLinearMap InnerProductSpace Real
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def gaussConstant : ℝ := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E

def gaussLog (a : E) := log (gaussConstant (E:=E))-(1/2)*‖a‖^2

omit [FiniteDimensional ℝ E] in
theorem gaussLogAnalytic : ContDiff ℝ ω (gaussLog (E:=E)) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))

theorem gaussLog_jet (n : ℕ) : ∃ C≥1,∀ k,1≤k→k≤n→∀ x : E,
    ‖iteratedFDeriv ℝ k (gaussLog (E:=E)) x‖≤C*(1+‖x‖)^1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E→L[ℝ](E→L[ℝ]ℝ) := -(toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hDer : fderiv ℝ (gaussLog (E:=E))=L := by
    funext x
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1/2:ℝ)).const_sub
      (log (gaussConstant (E:=E)))
    change fderiv ℝ gaussLog x=_
    rw [show fderiv ℝ gaussLog x = _ from h.fderiv]
    change -((1/2:ℝ) • ((2:ℕ) • innerSL ℝ x))= -(innerSL ℝ x)
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    norm_num
  let C := 1+‖L‖
  have hCL : ‖L‖≤C := by dsimp [C]; linarith
  refine ⟨C,by dsimp [C];linarith [norm_nonneg L],?_⟩
  intro k hk _ x
  rw [pow_one]
  cases k with
  | zero => omega
  | succ k =>
    rw [←norm_iteratedFDeriv_fderiv,hDer]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (L.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hCL (norm_nonneg x)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by dsimp [C];positivity)))
    | succ j =>
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_one,L.fderiv]
        exact hCL.trans (le_mul_of_one_le_right (by dsimp [C];positivity) (by linarith [norm_nonneg x]))
      | succ i =>
        rw [←norm_iteratedFDeriv_fderiv,
          show fderiv ℝ (L:E→(E→L[ℝ]ℝ))=(fun _=>L) from funext (fun _=>L.fderiv),
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i),Pi.zero_apply,norm_zero]
        dsimp [C]
        positivity

#print axioms gaussLogAnalytic
#print axioms gaussLog_jet
end
end ColdStartV13.VisitGainTimeQuadraticHeatJets
