import ColdStartV13.ShiftedPlaneCurrent
import ColdStartV13.ActualMeanSlope

/-! Actual fixed-length consumer of the integrated V03.04 bound, in
the orientation used in the one-step discrete current. -/
namespace ColdStartV13.ActualShiftedCurrent
open MeasureTheory ProbabilityTheory InformationTheory Set InnerProductSpace
open ColdStartV13.ShiftedPlaneCurrent ColdStartV13.ActualMeanSlope ColdStartV13.PastShiftedPlane
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation ColdStartV13.HeatPosteriorUpper
open ColdStartV13.ShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.HeatTail
open ColdStartV13.SourceShiftedPlane ColdStartV13.EntropyJacobian ColdStartV13.SourcePlaneMomentUse
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree ColdStartV13.RandomLengthDisintegration
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {p d : ℕ} {q L : ℝ}

/-- `dB` is the observed endpoint's displacement. No bound or model
for the mean slope is supplied; it is the actual conditional first
moment of the scaled momentum defect under the comparison law. -/
theorem actual_shifted_current (F : Frame p q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (history : ℕ→ℝ×ℝ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) {v : ℝ} (hv : 0 < v)
    (hwindow : 2*ξ*v ≤ 1) {dB : Space d→Space d}
    (hdB : MemLp dB 2 (heatLaw (pastPosition F depth ξ j (pastLengths j history)) v)) :
    let μ := pastPosition F depth ξ j (pastLengths j history)
    let G := meanSlope F depth ξ history j
    ∃ U : Space d→ℝ, ContDiff ℝ 1 U ∧
      Integrable (fun x => Real.exp (-U x)) volume ∧ gibbs U = μ ∧
      DensityTail (normalizedDensity U) ∧
      klDiv μ (gibbs V) ≠ ⊤ ∧ gibbsFisher U V μ ≠ ⊤ ∧
      (klDiv μ (gibbs V)).toReal -
          (∫ x, forceGap V x (gradient V x) (G x) ξ ∂μ) -
          v*(gibbsFisher U V μ).toReal ≤
        (∫ y, Real.log (density μ v y/density (gibbs V) v (y-dB y)) ∂(heatLaw μ v)) +
          ∫ z, inner ℝ (G z.2) (dB z.1) ∂(positionJoint μ v) := by
  intro μ G
  obtain ⟨U,hU,hIU,hUeq,hTail⟩ := pastPosition_gibbs F depth ξ j history
  have hEq : gibbs U = μ := hUeq
  have hG : MemLp G 2 μ := meanSlope_memLp F depth ξ history j
  have hW : MemLp (-dB) 2 (heatLaw (gibbs U) v) := by rw [hEq]; exact hdB.neg
  obtain ⟨_,hK,hbound⟩ :=
    integrated_shifted_plane hU hV hIU hIV hTail hm hSC hLip hξ hv hwindow (hEq.symm ▸ hG) hW
  obtain ⟨_,hFi,_⟩ := actual_fisher_finite hU hV hIU hTail hLip
  rw [hEq] at hK hFi hbound
  simp only [Pi.neg_apply,← sub_eq_add_neg, inner_neg_right, integral_neg] at hbound
  exact ⟨U,hU,hIU,hEq,hTail,hK,hFi,by linarith⟩

end
end ColdStartV13.ActualShiftedCurrent
