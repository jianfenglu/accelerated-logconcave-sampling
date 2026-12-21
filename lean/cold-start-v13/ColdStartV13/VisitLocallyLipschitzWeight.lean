import ColdStartV13.BoundedLipschitzMollify
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Smooth bounded local approximation of a genuinely locally Lipschitz
log weight: clamp a McShane extension on a slightly larger closed ball,
and apply the pinned a.e. derivative convergence for normalized bumps. -/
namespace ColdStartV13.VisitLocallyLipschitzWeight
open MeasureTheory Filter Set Metric
open scoped Topology BoundedContinuousFunction NNReal ContDiff
open ColdStartV13.BoundedLipschitzMollify (exists_smooth_approximation)
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem positive_log_locallyLipschitz (h : E → ℝ) (hh : LocallyLipschitz h)
    (hp : ∀ x, 0<h x) : LocallyLipschitz (fun x => Real.log (h x)) := by
  intro x
  obtain ⟨K,t,ht,hK⟩ := hh x
  have hlog : ContDiffAt ℝ 1 Real.log (h x) := Real.contDiffAt_log.mpr (hp x).ne'
  obtain ⟨L,u,hu,hL⟩ := hlog.exists_lipschitzOnWith
  refine ⟨L*K,t ∩ h ⁻¹' u,inter_mem ht (hh.continuous.continuousAt hu),?_⟩
  exact hL.comp (hK.mono inter_subset_left) ((mapsTo_preimage h u).mono_left inter_subset_right)

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

theorem smooth_log_approx_on_compact {f : E→ℝ} (hf : LocallyLipschitz f)
    {S : Set E} (hS : IsCompact S) :
    ∃ (B : ℝ) (K : ℝ≥0) (g : ℕ → E → ℝ),
      0≤B ∧ (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n x, ‖g n x‖≤B) ∧
      (∀ n, LipschitzWith K (g n)) ∧
      (∀ x∈S, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      (∀ᵐ x ∂(volume : Measure E), x∈S →
        Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x))) := by
  obtain ⟨r,hr,hSr⟩ := hS.isBounded.subset_ball_lt 0 (0:E)
  let C := closedBall (0:E) r
  have hC : IsCompact C := isCompact_closedBall _ _
  have hC₀ : (0:E)∈C := mem_closedBall_self hr.le
  obtain ⟨B,hB⟩ := hC.bddAbove_image (f:=fun x => ‖f x‖) hf.continuous.norm.continuousOn
  have hB₀ : 0≤B := (norm_nonneg (f 0)).trans (hB (mem_image_of_mem _ hC₀))
  obtain ⟨K,hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hC
  obtain ⟨G,hLip,hEq⟩ := hK.extend_real
  let F := fun x => max (-B) (min B (G x))
  have hK₀ (t : ℝ) : LipschitzWith K (fun _ : E => t) :=
    (LipschitzWith.const t).weaken (by positivity)
  have hMin : LipschitzWith K (fun x => min B (G x)) := by
    simpa only [one_mul,max_self,Function.comp_def] using
      lipschitzWith_min.comp ((hK₀ B).prodMk hLip)
  have hF : LipschitzWith K F := by
    simpa only [F,one_mul,max_self,Function.comp_def] using
      lipschitzWith_max.comp ((hK₀ (-B)).prodMk hMin)
  have hBF (x : E) : ‖F x‖≤B := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hFC : EqOn f F C := by
    intro x hx
    have hh := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB (mem_image_of_mem (fun x => ‖f x‖) hx))
    simp only [F,← hEq hx,min_eq_right hh.2,max_eq_right hh.1]
  let bF : E →ᵇ ℝ := .mkOfBound ⟨F,hF.continuous⟩ (2*B) (fun x y => by
    rw [Real.dist_eq]
    exact (norm_sub_le (F x) (F y)).trans (by linarith [hBF x,hBF y]))
  obtain ⟨g,hg,hnorm,hlip,_,hv,hd⟩ := exists_smooth_approximation (μ:=(volume : Measure E)) bF hF
  refine ⟨‖bF‖,K,g,norm_nonneg _,hg,hnorm,hlip,?_,?_⟩
  · intro x hx
    exact (hFC (ball_subset_closedBall (hSr hx))) ▸ hv x
  · filter_upwards [hd] with x hx hSx
    have hLocal : f =ᶠ[𝓝 x] (bF : E→ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (hSr hSx)] with y hy
      exact hFC (ball_subset_closedBall hy)
    rw [hLocal.fderiv_eq (𝕜:=ℝ)]
    exact hx

end
end ColdStartV13.VisitLocallyLipschitzWeight
