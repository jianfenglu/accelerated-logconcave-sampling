import ColdStartV13.VisitTerminalBetaGaussianDensityJet
import ColdStartV13.VisitTerminalBetaGaussianCoercive

namespace ColdStartV13.VisitTerminalBetaJointGaussianEnvelope
open Real
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var)
open ColdStartV13.VisitTerminalBetaGaussianCoercive
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-sided absolute bounds for the literal moving physical Gaussian
density multiplied by the old joint density. Old retained and observed
coordinates stay in the Gaussian envelope; an independent old-tape
factor remains for exact marginalization. -/
theorem actual (k C χ b : ℝ) (z : E×E) (o : E) {g Ah Al a l M v₀ V Nh Nl s t : ℝ}
    (hg : 0≤g) (hAh : 0≤Ah) (hAl : 0≤Al) (ha : 0<a)
    (hM : 0≤M) (ht : 0≤t) (hv₀ : 0<v₀)
    (hvL : v₀≤var χ b) (hvU : var χ b≤V)
    (hNlow : Nl≤C*(var χ b)^k) (hNl : 0≤Nl)
    (hNup : C*(var χ b)^k≤Nh)
    (hm : ‖center z b‖≤M*t)
    (hgup : g≤Ah*exp (-a*(s^2+t^2)))
    (hglo : Al*exp (-l*(s^2+t^2))≤g) :
    g*density k C χ b z o≤(Ah*Nh)*exp (-(a*s^2+decay a M V*‖o‖^2+(a/2)*t^2)) ∧
    (Al*Nl)*exp (-(l*s^2+‖o‖^2/v₀+(l+M^2/v₀)*t^2))≤g*density k C χ b z o := by
  have hv : 0<var χ b := hv₀.trans_le hvL
  have hNorm : 0≤C*(var χ b)^k := hNl.trans hNlow
  have hNh := hNorm.trans hNup
  let R := ‖center z b-o‖^2
  let j := C*(var χ b)^k
  have hHigh := upper_energy ha hM hv hvU ht (center z b) o hm
  have hLow := lower_energy hM hv₀ hvL ht (center z b) o hm
  change decay a M V*‖o‖^2+a/2*t^2≤a*t^2+R/(4*var χ b) at hHigh
  change R/(2*var χ b)≤M^2/v₀*t^2+‖o‖^2/v₀ at hLow
  have hR : 0≤R := sq_nonneg _
  have hRle : R/(4*var χ b)≤R/(2*var χ b) :=
    div_le_div_of_nonneg_left hR (by positivity) (by linarith)
  constructor
  · change g*(j*exp (-R/(2*var χ b)))≤_
    calc
      _ ≤ (Ah*exp (-a*(s^2+t^2)))*(Nh*exp (-R/(2*var χ b))) :=
        mul_le_mul hgup (mul_le_mul_of_nonneg_right hNup (exp_pos _).le)
          (mul_nonneg hNorm (exp_pos _).le) (by positivity)
      _ = (Ah*Nh)*exp (-a*(s^2+t^2)+(-R/(2*var χ b))) := by rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by simp only [neg_div]; nlinarith only [hHigh,hRle])) (mul_nonneg hAh hNh)
  · change _≤g*(j*exp (-R/(2*var χ b)))
    calc
      _ ≤ (Al*Nl)*exp (-l*(s^2+t^2)+(-R/(2*var χ b))) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by simp only [neg_div]; nlinarith only [hLow])) (mul_nonneg hAl hNl)
      _ = (Al*exp (-l*(s^2+t^2)))*(Nl*exp (-R/(2*var χ b))) := by rw [exp_add]; ring
      _ ≤ _ := mul_le_mul hglo (mul_le_mul_of_nonneg_right hNlow (exp_pos _).le)
        (mul_nonneg hNl (exp_pos _).le) hg

end
end ColdStartV13.VisitTerminalBetaJointGaussianEnvelope
#print axioms ColdStartV13.VisitTerminalBetaJointGaussianEnvelope.actual
