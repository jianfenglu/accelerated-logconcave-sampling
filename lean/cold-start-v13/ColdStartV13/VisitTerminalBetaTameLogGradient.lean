import ColdStartV13.VisitFiniteGaussianProjection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ColdStartV13.VisitTerminalBetaTameLogGradient
open Real
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
noncomputable section
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The true old positive density derivative pays a linearly growing
absolute log gradient on its own physical coordinates. The bound is
used solely for the integrability of fixed tested covectors. -/
theorem actual (f : A→ℝ) (hf : TameRatio f 1) :
    (∀x,0<f x) ∧ ContDiff ℝ 1 (log ∘ f) ∧
      ∃ K≥(0:ℝ),∀ x,‖fderiv ℝ (log ∘ f) x‖≤K*(1+‖x‖) := by
  obtain ⟨hC,U,L,c,d,K,hU,hL,hc,hd,hK,hu,hl,hD⟩ := hf
  have hpos (x : A) : 0<f x := (mul_pos hL (exp_pos _)).trans_le (hl x)
  refine ⟨hpos,hC.log (fun x=>(hpos x).ne'),K,hK,?_⟩
  intro x
  have hdx := ((hC.differentiable_one x).hasFDerivAt.log (hpos x).ne').fderiv
  change fderiv ℝ (log ∘ f) x=_ at hdx
  rw [hdx,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hpos x).le)]
  calc
    _ ≤ (f x)⁻¹*(K*(1+‖x‖)*f x) :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hD x) (inv_nonneg.mpr (hpos x).le)
    _ = _ := by field_simp [(hpos x).ne']

end
end ColdStartV13.VisitTerminalBetaTameLogGradient
#print axioms ColdStartV13.VisitTerminalBetaTameLogGradient.actual
