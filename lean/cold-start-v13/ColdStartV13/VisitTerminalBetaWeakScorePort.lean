import ColdStartV13.VisitTerminalBetaRowNormal
import ColdStartV13.VisitTerminalGaussianScore

namespace ColdStartV13.VisitTerminalBetaWeakScorePort
open Real MeasureTheory
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalBetaRowNormal
noncomputable section
variable {C S E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact old relative Gaussian mark after cancellation of the one
fresh row in the moving-diagonal velocity. -/
theorem actual (f : Base S C E→ℝ) (hf : Differentiable ℝ f) (hpos : ∀z,0<f z)
    (l e : C) (b : ℝ) (q : E) (x : Tape S C E) :
    let v := betaSpeed e (e-l) b
    source f x q l-(b^2)⁻¹*source f x q (e-l)=
      fderiv ℝ (log ∘ den f) x (dir v q)+inner ℝ q (line v x) := by
  intro v
  rw [cancel f hf hpos]
  change source f x q l-(b^2)⁻¹*source f x q (e-l)=
    source f x q (e-(1+(b^2)⁻¹) • (e-l))
  simp only [map_sub,map_smul,smul_eq_mul]
  ring

end
end ColdStartV13.VisitTerminalBetaWeakScorePort
#print axioms ColdStartV13.VisitTerminalBetaWeakScorePort.actual
