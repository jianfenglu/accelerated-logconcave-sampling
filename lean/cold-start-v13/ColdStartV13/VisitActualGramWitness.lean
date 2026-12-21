import ColdStartV13.VisitPhysicalGramBudget
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The compact Gram witness with the actual gradient score (no
independent auxiliary score vector or directional hypothesis). -/
namespace ColdStartV13.VisitActualGramWitness
open Real MeasureTheory Finset InnerProductSpace
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGramReweight
open ColdStartV13.VisitActualGramField ColdStartV13.VisitCompactGramMajorant
open ColdStartV13.VisitPhysicalGramBudget
open scoped RealInnerProductSpace ContDiff Gradient
noncomputable section
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {I : Type*} [Fintype I]

def score (h : E → ℝ) (x : E) : E := gradient (fun y => Real.log (h y)) x

theorem score_coordinates (e : OrthonormalBasis I ℝ E) (h : E → ℝ) (x : E) (i : I) :
    ⟪e i,score h x⟫_ℝ = fderiv ℝ (fun y => Real.log (h y)) x (e i) := by
  unfold score
  rw [real_inner_comm]
  exact inner_gradient_left

theorem actual_gram_shifted_score (e : OrthonormalBasis I ℝ E)
    (h r : E → ℝ) (x : E) (hh : DifferentiableAt ℝ h x)
    (hr : DifferentiableAt ℝ r x) (hh₀ : 0 < h x) (hr₀ : 0 < r x) :
    score (fun y => h y/(r y)^2) x = shiftedScore (r x) (score h x) (gradient r x) := by
  apply e.repr.injective
  ext i
  simp only [e.repr_apply_apply,score_coordinates,shiftedScore,inner_sub_right,
    real_inner_smul_right,actual_reweight_score h r x (e i) hh hr hh₀ hr₀]
  rw [show ⟪e i,gradient r x⟫_ℝ = fderiv ℝ r x (e i) from by
    rw [real_inner_comm]; exact inner_gradient_left]

variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 190000 in
theorem actual_compact_gram_witness (μ : Measure E) (e : OrthonormalBasis I ℝ E)
    (H : E → E →L[ℝ] E) (R : E → E →L[ℝ] F) (h : E → ℝ) (hR : ContDiff ℝ 2 R)
    (hRc : HasCompactSupport R) (hh : ContDiff ℝ 2 h) (hh₀ : ∀ x, 0 < h x)
    (hhI : Integrable h μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : E → ℝ, ContDiff ℝ 2 r ∧ (∀ x, ε/2 ≤ r x ∧ ‖R x‖ ≤ r x ∧ r x ≤ ‖R x‖+ε) ∧
      ContDiff ℝ 2 (fun x => gram (R x)) ∧ HasCompactSupport (fun x => gram (R x)) ∧
      ContDiff ℝ 2 (fun x => h x/(r x)^2) ∧ (∀ x, 0 < h x/(r x)^2) ∧
      Integrable (fun x => h x/(r x)^2) μ ∧
      ∀ x, (h x/(r x)^2)*fieldCost e H (fun y => gram (R y))
        (score (fun y => h y/(r y)^2)) x ≤ 12*h x*fieldCost e H R (score h) x := by
  obtain ⟨r,hr,hB,hD,hGram,hGc,hTilt,hTilt₀,hTiltI,_⟩ :=
    compact_reweighted_gram_admissible μ R h hR hRc hh hh₀ hhI hε
  refine ⟨r,hr,hB,hGram,hGc,hTilt,hTilt₀,hTiltI,?_⟩
  intro x
  have hr₀ := (by positivity : 0 < ε/2).trans_le (hB x).1
  have hP := physical_gram_test_pointwise e H R h r (score h) (gradient r) x
    (hR.differentiable (by decide) x) (hh₀ x).le hr₀ (hB x).2.1
    (fun i => by rw [real_inner_comm]; exact inner_gradient_left) (hD x)
  have he : score (fun y => h y/(r y)^2) = fun y => shiftedScore (r y) (score h y) (gradient r y) :=
    funext fun y => actual_gram_shifted_score e h r y (hh.differentiable (by decide) y)
      (hr.differentiable (by decide) y) (hh₀ y) ((by positivity : 0 < ε/2).trans_le (hB y).1)
  rwa [←he] at hP

end
end ColdStartV13.VisitActualGramWitness
open ColdStartV13.VisitActualGramWitness
#print axioms actual_compact_gram_witness
