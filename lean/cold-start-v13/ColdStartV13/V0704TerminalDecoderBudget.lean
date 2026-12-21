import ColdStartV13.V0704DecoderBudget
import ColdStartV13.V0704NamedRay
import ColdStartV13.VisitGaussianV0704Step104DecoderTerminalTV

/-! Exact decoder posterior and terminal smoothing budget at the original
first physical leaf. The two path-error estimates and the actual comparison
second moment are established on the native tape in V0704NativeImplementation. -/
namespace ColdStartV13.V0704TerminalDecoderBudget
open MeasureTheory ProbabilityTheory ClockScheduledHstarPrice GaussianSobolev
open GibbsCurvature GaussianPosterior VisitGrid VisitController VisitArrayConditioning
open V0704ExactDecoderPath (rayRadius rayLaw)
open VisitGaussianV0704Step92DecoderTestTelescope (TestClose)
open ModerateDecoderGaussian TVTransfer
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

theorem actual (C : Data d) [Nontrivial E] (hmode₀ : ∀ y,C.U 0≤C.U y)
    [IsProbabilityMeasure (gibbs (scaledPotential C.U C.a))]
    (hd : 1≤d) (X : E) (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hMom : MemLp (id : E→E) 2 Q) :
    let n := C.k/2-1
    let e := Precision.ε₀ C.A C.k
    let π := gibbs (scaledPotential C.U C.a)
    let M := 1+‖X‖+2*Real.sqrt (d:ℝ)
    TestClose P Q (e^3*M) →
    TestClose Q (rayLaw π C.p C.q X n) (((n:ℝ)+1)*e^8) →
    (∫ x,‖x‖^2 ∂Q)≤((C.q^4)⁻¹*M)^2 →
    eventTV (smooth P e) (GaussianConvolution.posterior π 1 X)≤
      4*e*(Real.sqrt (d:ℝ)+‖X‖) := by
  intro n e π M cmp fit hMoment
  let r := rayRadius C.p C.q n
  let R := rayLaw π C.p C.q X n
  let : IsProbabilityMeasure R := V0704ExactDecoderPath.ray_probability π C.p C.frame.q_pos X n
  have he : 0<e := pow_pos C.frame.q_pos _
  have hrEq : r=ComparisonTableTree.radius C.q (firstRoot C.p) (V0704FittedDecoderPath.path C.p n) :=
    (V0704FittedDecoderPath.radius_at_zero_path C.p C.q n).symm
  have hR : 0<r ∧ r≤1 := by
    rw [hrEq]
    exact ComparisonTableTree.radius_bounds C.frame.q_pos C.frame.q_ceil _ _
  have hm := V0704ExactDecoderPath.terminal_mix π C.p C.frame.q_pos C.frame.q_ceil X n
  have hTV := VisitGaussianV0704Step104DecoderTerminalTV.actual C hmode₀ hR.1 hR.2 he X
    P Q R hMom cmp fit hm
  rw [posteriorKernel_apply] at hTV
  have h90 : 90≤C.A := by have := C.hA;omega
  have hQ : C.q≤1/2 := (ComparisonTableBounds.scheduled_row_inputs h90 C.k16 rfl C.cut).2.2.1
  have hPay := V0704DecoderBudget.terminal_estimate C.p C.k d C.frame.q_pos hQ C.k16
    (Precision.four_dvd C.k16 (s:=C.s) rfl) hd C.pars.1.le C.pars.2.1 (norm_nonneg X) hMoment
  exact hTV.trans hPay

end
end ColdStartV13.V0704TerminalDecoderBudget
#print axioms ColdStartV13.V0704TerminalDecoderBudget.actual
