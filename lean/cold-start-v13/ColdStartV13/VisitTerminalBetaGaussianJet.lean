import ColdStartV13.VisitTerminalBetaReadVelocity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ColdStartV13.VisitTerminalBetaGaussianJet
open Real
open ColdStartV13.VisitTerminalBetaReadVelocity (row row_derivative)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual moving O_{1/p} conditional mean on the old (e,d₀) row pair.
The time variable here is β, not h at fixed p. -/
def center (z : E×E) (b : ℝ) := row z.1 z.2 b
def centerDeriv (z : E×E) (b : ℝ) := z.1-(1+(b^2)⁻¹) • z.2

/-- The fresh O_{1/p} variance is what is left after the two
orthogonal nonfresh coefficients, of norms one and sqrt χ. -/
def var (χ b : ℝ) := 1-b^2-χ*(b⁻¹-b)^2
def varDeriv (χ b : ℝ) := -(2*b)-χ*(2*(b⁻¹-b)*(-((b^2)⁻¹)-1))

theorem variance_derivative (χ : ℝ) {b : ℝ} (hb : b≠0) :
    HasDerivAt (var χ) (varDeriv χ b) b := by
  have h := ((hasDerivAt_inv hb).sub (hasDerivAt_id b)).pow 2
  convert ((hasDerivAt_id b).pow 2 |>.const_sub (1:ℝ)).sub (h.const_mul χ) using 1
  · rfl
  · simp only [varDeriv,Pi.sub_apply,id_eq,mul_one]
    ring

def weight (χ b : ℝ) (z : E×E) (o : E) :=
    exp (-‖center z b-o‖^2/(2*var χ b))
def rate (χ b : ℝ) (z : E×E) (o : E) :=
    -inner ℝ (center z b-o) (centerDeriv z b)/(var χ b)+
      ‖center z b-o‖^2*varDeriv χ b/(2*(var χ b)^2)

/-- Literal derivative of the true old-side Gaussian normalizer on
the beta-swept diagonal h=1/p(β). The fresh positive variance stays
inside the derivative, restoring the physical divergence term. -/
theorem actual (χ : ℝ) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) (z : E×E) (o : E) :
    HasDerivAt (fun t=>weight χ t z o) (weight χ b z o*rate χ b z o) b := by
  have hC : HasDerivAt (center z) (centerDeriv z b) b := row_derivative z.1 z.2 hb
  have hN := (hC.sub_const o).norm_sq
  have hD := (variance_derivative χ hb).const_mul 2
  have h := (hN.neg.div hD (mul_ne_zero (by norm_num) hv.ne')).exp
  convert h using 1
  · rfl
  · unfold weight rate
    dsimp only [Pi.div_apply,Pi.neg_apply,Function.comp_apply]
    field_simp [hv.ne']
    ring

end
end ColdStartV13.VisitTerminalBetaGaussianJet
#print axioms ColdStartV13.VisitTerminalBetaGaussianJet.actual
