import ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope
import ColdStartV13.VisitFiniteGaussianProjection
import ColdStartV13.SourceGaussianTails

namespace ColdStartV13.VisitTerminalBetaOriginalFibreMoment
open Real MeasureTheory
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.SourceGaussianTails (polynomial_absorbed_in_gaussian)
open ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope (gaussian_integrable)
noncomputable section
variable {S A E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The already proved old Tame likelihood pays every old Haar slice
needed by the normalized directional beta derivative. This is not a
uniform bound on a normalized conditional probability: it prices the
actual unnormalized old likelihood and its two deterministic row
reads, before integrating with the original retained density. -/
theorem actual (f : S×A→ℝ) (hf : TameRatio f 1) (Z : A→L[ℝ](E×E)) (s : S) :
    Integrable (fun y=> (1+‖Z y‖)*|f (s,y)|) volume := by
  obtain ⟨hr,C,L,c,b,D,hC,hL,hc,hb,_,hUp,hLo,_⟩ := hf
  obtain ⟨K,hK,hK'⟩ := polynomial_absorbed_in_gaussian hc 1
  have hF (y : A) : 0 ≤ f (s,y) := (by positivity : 0 ≤ L*exp (-b*‖(s,y)‖^2)).trans (hLo _)
  have hFc : Continuous (fun y : A=>f (s,y)) :=
    hr.continuous.comp (continuous_const.prodMk continuous_id)
  have hMeas : Measurable (fun y : A=>(1+‖Z y‖)*|f (s,y)|) :=
    (measurable_const.add Z.continuous.norm.measurable).mul (continuous_abs.comp hFc).measurable
  have hB : Integrable (fun y : A=>(C*(1+‖Z‖)*K)*exp (-(c/2)*‖y‖^2)) volume :=
    (gaussian_integrable (by positivity : 0 < c/2)).const_mul _
  refine hB.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun y=>?_ )
  have hy : ‖y‖ ≤ ‖(s,y)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hup : f (s,y)≤C*exp (-c*‖y‖^2) := (hUp _).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      exact mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (norm_nonneg y) hy 2) (neg_nonpos.mpr hc.le))) hC.le)
  have hz : 1+‖Z y‖≤(1+‖Z‖)*(1+‖y‖) := by
    have h := Z.le_opNorm y
    nlinarith only [h,norm_nonneg Z,norm_nonneg y]
  have hn : 0 ≤ (1+‖Z y‖)*|f (s,y)| := by positivity
  rw [norm_of_nonneg hn,abs_of_nonneg (hF y)]
  calc
    _ ≤ ((1+‖Z‖)*(1+‖y‖))*(C*exp (-c*‖y‖^2)) :=
      mul_le_mul hz hup (hF y) (by positivity)
    _ = (C*(1+‖Z‖))*((1+‖y‖)^1*exp (-c*‖y‖^2)) := by rw [pow_one]; ring
    _ ≤ _ := by
      rw [mul_assoc (C*(1+‖Z‖)) K]
      exact mul_le_mul_of_nonneg_left (hK' _ (norm_nonneg y)) (by positivity)

end
end ColdStartV13.VisitTerminalBetaOriginalFibreMoment
#print axioms ColdStartV13.VisitTerminalBetaOriginalFibreMoment.actual
