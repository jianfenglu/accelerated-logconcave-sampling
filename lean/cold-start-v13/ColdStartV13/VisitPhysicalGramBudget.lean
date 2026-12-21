import ColdStartV13.VisitCompactGramMajorant

/-! The actual smooth Gram test is in the same admissible class,
with no substitution of an abstract derivative or a normalized weight.
This is the uniform cost estimate for the manuscript's test. -/
namespace ColdStartV13.VisitPhysicalGramBudget
open MeasureTheory Filter Set Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGramReweight
open ColdStartV13.VisitActualGramField ColdStartV13.VisitCompactGramMajorant
open scoped ContDiff Topology ENNReal RealInnerProductSpace
noncomputable section
variable {E F : Type*}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 {I : Type*} [Fintype I]

def fieldCost (e : OrthonormalBasis I ℝ E) (H : E → E →L[ℝ] E)
    (R : E → E →L[ℝ] F) (u : E → E) (x : E) : ℝ :=
    hsSq e ((R x).comp (H x))+(∑ i, hsSq e (fderiv ℝ R x (e i)))+‖R x‖^2*‖u x‖^2

theorem physical_gram_test_pointwise (e : OrthonormalBasis I ℝ E)
    (H : E → E →L[ℝ] E) (R : E → E →L[ℝ] F) (h r : E → ℝ)
    (u g : E → E) (x : E)
    (hR : DifferentiableAt ℝ R x) (hh : 0 ≤ h x) (hr : 0 < r x) (hB : ‖R x‖ ≤ r x)
    (hU : ∀ i, ⟪e i,g x⟫_ℝ = fderiv ℝ r x (e i))
    (hD : ∀ z, ‖fderiv ℝ r x z‖ ≤ ‖fderiv ℝ R x z‖) :
    (h x/(r x)^2) * fieldCost e H (fun y => gram (R y))
      (fun y => shiftedScore (r y) (u y) (g y)) x ≤
      12*h x*fieldCost e H R u x := by
  have hg := norm_majorant_gradient_budget e R r x (g x) hU hD
  simpa only [fieldCost,actual_gram_jet R x _ hR] using
    gram_reweighted_budget e (R x) (H x) (fun i => fderiv ℝ R x (e i))
      hr hh hB (u x) (g x) hg

variable [MeasurableSpace E] [BorelSpace E]

/-- Reweighting really returns an admissible compact smooth test with an
integrable positive density. The score is the gradient of the actual
log-reweighted density (tested in every direction). -/
theorem compact_reweighted_gram_admissible (μ : Measure E)
    (R : E → E →L[ℝ] F) (h : E → ℝ) (hR : ContDiff ℝ 2 R)
    (hRc : HasCompactSupport R) (hh : ContDiff ℝ 2 h) (hh₀ : ∀ x, 0 < h x)
    (hhI : Integrable h μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : E → ℝ, ContDiff ℝ 2 r ∧ (∀ x, ε/2 ≤ r x ∧ ‖R x‖ ≤ r x ∧ r x ≤ ‖R x‖+ε) ∧
      (∀ x z, ‖fderiv ℝ r x z‖ ≤ ‖fderiv ℝ R x z‖) ∧
      ContDiff ℝ 2 (fun x => gram (R x)) ∧ HasCompactSupport (fun x => gram (R x)) ∧
      ContDiff ℝ 2 (fun x => h x/(r x)^2) ∧ (∀ x, 0 < h x/(r x)^2) ∧
      Integrable (fun x => h x/(r x)^2) μ ∧
      ∀ x z, fderiv ℝ (fun y => Real.log (h y/(r y)^2)) x z =
        fderiv ℝ (fun y => Real.log (h y)) x z - (2/r x)*fderiv ℝ r x z := by
  obtain ⟨r,hr,hB,hD⟩ := compact_smooth_norm_majorant R hR hRc hε
  have hr₀ (x : E) : 0 < r x := (by positivity : 0 < ε/2).trans_le (hB x).1
  refine ⟨r,hr,hB,hD,actual_gram_contDiff R hR,actual_gram_compact_support R hRc,
    gram_reweight_contDiff h r hh hr hr₀,gram_reweight_pos h r hh₀ hr₀,
    reweighted_density_integrable μ h r hh.continuous.measurable hr.continuous.measurable hhI hh₀
      (by positivity) (fun x => (hB x).1),?_⟩
  exact fun x z => actual_reweight_score h r x z
    (hh.differentiable (by decide) x) (hr.differentiable (by decide) x) (hh₀ x) (hr₀ x)

end
end ColdStartV13.VisitPhysicalGramBudget
open ColdStartV13.VisitPhysicalGramBudget
#print axioms physical_gram_test_pointwise
#print axioms compact_reweighted_gram_admissible
