import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeCompactJets
noncomputable section
variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]

private theorem grad_bounded (f:E→F)(hf:ContDiff ℝ 1 f)(sc:HasCompactSupport f):
    ∃ k:ℝ,∀x:E,‖fderiv ℝ f x‖≤k :=
  (sc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by norm_num))

private theorem second_bounded (f:E→ℝ)(hf:ContDiff ℝ 2 f)(sc:HasCompactSupport f):
    ∃ k:ℝ,∀x:E,‖fderiv ℝ (fderiv ℝ f) x‖≤k :=
  grad_bounded (fderiv ℝ f) (hf.fderiv_right (m:=1) (by norm_num)) (sc.fderiv ℝ)

/-- A compact C² test pays itself, its derivative and its Hessian. -/
theorem bounded (f:E→ℝ)(hf:ContDiff ℝ 2 f)(sc:HasCompactSupport f):
    ∃k:ℝ,0≤k ∧ ∀x:E,‖f x‖≤k ∧ ‖fderiv ℝ f x‖≤k ∧ ‖fderiv ℝ (fderiv ℝ f) x‖≤k:=by
  obtain ⟨u,hu⟩:=sc.exists_bound_of_continuous hf.continuous
  obtain ⟨v,hv⟩:=grad_bounded f (hf.of_le (by norm_num)) sc
  obtain ⟨w,hw⟩:=second_bounded f hf sc
  let k:ℝ:=max (max 0 u) (max v w)
  have a:0≤k:=(le_max_left 0 u).trans (le_max_left (max 0 u) (max v w))
  have b:u≤k:=(le_max_right 0 u).trans (le_max_left (max 0 u) (max v w))
  have c:v≤k:=(le_max_left v w).trans (le_max_right (max 0 u) (max v w))
  have e:w≤k:=(le_max_right v w).trans (le_max_right (max 0 u) (max v w))
  exact ⟨k,a,fun x=>⟨(hu x).trans b,(hv x).trans c,(hw x).trans e⟩⟩
end
end ColdStartV13.V0903TimeCompactJets
#assert_standard_axioms ColdStartV13.V0903TimeCompactJets.bounded
