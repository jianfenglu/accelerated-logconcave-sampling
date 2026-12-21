import ColdStartV13.VisitTerminalBetaGaussianJet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace ColdStartV13.VisitTerminalBetaGaussianDensityJet
open Real
open ColdStartV13.VisitTerminalBetaGaussianJet
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Full normalized Gaussian likelihood on the literal β path.
The scalar exponent is negative half of the actual fresh dimension. -/
def density (k C χ b : ℝ) (z : E×E) (o : E) :=
  C*(var χ b)^k*weight χ b z o

/-- The normalization tangent is essential to conservation of old-side
mass; the Gaussian square-exponential derivative alone is not the
pushforward-law derivative. -/
theorem actual (k C χ : ℝ) {b : ℝ} (hb : b≠0) (hv : 0<var χ b)
    (z : E×E) (o : E) :
    HasDerivAt (fun t=>density k C χ t z o)
      (density k C χ b z o*(rate χ b z o+k*varDeriv χ b/(var χ b))) b := by
  have hm : HasDerivAt (fun t=>(var χ t)^k)
      (varDeriv χ b*k*(var χ b)^(k-1)) b :=
    (variance_derivative χ hb).rpow_const (Or.inl hv.ne')
  have hw := VisitTerminalBetaGaussianJet.actual χ hb hv z o
  convert (hm.const_mul C).mul hw using 1
  · rfl
  · unfold density
    rw [rpow_sub hv,rpow_one]
    ring

theorem positive (k C χ b : ℝ) (hC : 0<C) (hv : 0<var χ b)
    (z : E×E) (o : E) : 0<density k C χ b z o :=
  mul_pos (mul_pos hC (rpow_pos_of_pos hv _)) (exp_pos _)

end
end ColdStartV13.VisitTerminalBetaGaussianDensityJet
#print axioms ColdStartV13.VisitTerminalBetaGaussianDensityJet.actual
