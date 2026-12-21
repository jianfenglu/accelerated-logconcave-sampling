import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded

namespace ColdStartV13.VisitTerminalBetaCompactTestBounds
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact smooth scalar test and its derivative are bounded in the
actual retained product norm. This only pays the test domain. -/
theorem bounded {φ : E→ℝ} (hC : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    ∃ K : ℝ,∀ x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K := by
  obtain ⟨A,hA⟩ := hC.continuous.bounded_above_of_compact_support hs
  obtain ⟨B,hB⟩ := (hC.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hs.fderiv (𝕜:=ℝ))
  exact ⟨max A B,fun x=>⟨(hA x).trans (le_max_left _ _),(hB x).trans (le_max_right _ _)⟩⟩

/-- The bounded scalar directional test required by the physical weak
identity follows from a single original C² compact support test. -/
theorem directional {φ : E→ℝ} (hC : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (q : E) :
    let ψ := fun x=>fderiv ℝ φ x q
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      ∃ K : ℝ,∀ x,‖ψ x‖≤K ∧ ‖fderiv ℝ ψ x‖≤K := by
  intro ψ
  have hC' : ContDiff ℝ 1 ψ :=
    (hC.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hs' : HasCompactSupport ψ := hs.fderiv_apply (𝕜:=ℝ) q
  exact ⟨hC',hs',bounded hC' hs'⟩

end
end ColdStartV13.VisitTerminalBetaCompactTestBounds
#print axioms ColdStartV13.VisitTerminalBetaCompactTestBounds.directional
