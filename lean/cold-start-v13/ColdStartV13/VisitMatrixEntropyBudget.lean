import ColdStartV13.VisitMatrixBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The continuous regularized matrix entropy budget of the actual OU observation. -/
namespace ColdStartV13.VisitMatrixEntropyBudget

open MeasureTheory ProbabilityTheory Finset Real Filter Set InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitRidgeContinuity
open ColdStartV13.VisitTransformedOU ColdStartV13.VisitMatrixBounds ColdStartV13.VisitMatrixOUDrop
open ColdStartV13.OUJointMark ColdStartV13.OUIntegratedMark ColdStartV13.HeatMarkCoupling
open scoped MeasureTheory ENNReal RealInnerProductSpace Topology ProbabilityTheory
noncomputable section
set_option maxHeartbeats 330000

variable {I E : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ω" => (E×E)×E

open private measurable_early from ColdStartV13.HeatMarkCoupling
open private strictMono_clock clock_pos continuous_clock from ColdStartV13.OUIntegratedMark

theorem heat_entropy_continuousAt (p : Measure E) [IsProbabilityMeasure p] (f : E → Mat I)
    (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η)
    (H : ℝ)
    (hEntropy : ∀ A : Mat I, isPSDContraction A → ‖A‖ ≤ C → |ridgeEntropy η A| ≤ H)
    {v : ℝ} (hv : 0 < v) :
    ContinuousAt (matrixEntropyAtHeat p f η) v := by
  let μ := coupledLaw p
  let : IsProbabilityMeasure μ := by unfold μ coupledLaw; infer_instance
  have hi : Integrable f p := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  let F := fun v (z : Ω) => ridgeEntropy η (heatMark p f (v,early v z))
  have hPos : ∀ᶠ s in 𝓝 v, 0 < s := lt_mem_nhds hv
  have hDom (s : ℝ) (hs : 0 < s) (z : Ω) : ‖F s z‖ ≤ H := by
    rw [Real.norm_eq_abs]
    have hP := heat_mark_psd_contraction p f hf hB hPSD hs (early s z)
    exact hEntropy _ hP.1 hP.2
  have hMeas (s : ℝ) (hs : 0 < s) : AEStronglyMeasurable (F s) μ := by
    have hM : Continuous (fun y : E => ridgeEntropy η (heatMark p f (s,y))) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hP := (heat_mark_psd_contraction p f hf hB hPSD hs y).1
      have hC : ContinuousAt (fun y : E => heatMark p f (s,y)) y :=
        (heatMark_differentiableAt hi (z := (s,y)) hs).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt
      exact ContinuousAt.comp' (f := fun y : E => heatMark p f (s,y))
        (ridgeEntropy_continuousAt hη _ hP.1 (fun x => (hP.2 x).1)) hC
    exact (hM.measurable.comp (measurable_early s)).aestronglyMeasurable
  have hC (z : Ω) : ContinuousAt (fun s => F s z) v := by
    have hP := (heat_mark_psd_contraction p f hf hB hPSD hv (early v z)).1
    have hA : Continuous (fun s : ℝ => (s,early s z)) := by unfold early; fun_prop
    have hMark : ContinuousAt (fun s => heatMark p f (s,early s z)) v :=
      ContinuousAt.comp' (f := fun s => (s,early s z))
        (heatMark_differentiableAt hi (z := (v,early v z)) hv).continuousAt hA.continuousAt
    exact ContinuousAt.comp' (f := fun s => heatMark p f (s,early s z))
      (ridgeEntropy_continuousAt hη _ hP.1 (fun x => (hP.2 x).1)) hMark
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => H)
    (hPos.mono hMeas) (hPos.mono (fun s hs => ae_of_all _ (hDom s hs)))
    (integrable_const _) (ae_of_all _ hC)

theorem true_regularized_matrix_entropy_budget (p : Measure E) [IsProbabilityMeasure p]
    (f : E → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η)
    (lo hi : ℝ) (hRange : ∀ t, 0 < t → lo ≤ matrixEntropyAtHeat p f η (clock t) ∧
      matrixEntropyAtHeat p f η (clock t) ≤ hi) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : E×E,
      ENNReal.ofReal (2*ColdStartV13.GaussianHilbertSchmidt.hsSq
        (fderiv ℝ (fun x => rootCoordinates η (ouMark p f t x))
         (ColdStartV13.OUGradientBudget.observedPair t z))) ∂(p.prod (stdGaussian E))) ≤
      ENNReal.ofReal (hi-lo) := by
  obtain ⟨H,K,hH,hK⟩ := uniform_ridge_bounds (I:=I) hη C
  let e := fun t : ℝ => if 0 < t then matrixEntropyAtHeat p f η (clock t)-lo else hi-lo
  have hCe : ContinuousOn (fun t => matrixEntropyAtHeat p f η (clock t)-lo) (Ioi (0:ℝ)) := by
    intro t ht
    have hC := heat_entropy_continuousAt p f hf hB hPSD hη H hH (clock_pos ht)
    exact ((hC.comp continuous_clock.continuousAt).sub continuousAt_const).continuousWithinAt
  have he : Measurable e := by
    have hh := hCe.measurable_piecewise (g := fun _ : ℝ => hi-lo)
      continuous_const.continuousOn measurableSet_Ioi
    exact hh
  have hDiff : 0 ≤ hi-lo := by linarith [(hRange 1 one_pos).1,(hRange 1 one_pos).2]
  have hE : ∀ t ∈ Ici (0:ℝ), 0 ≤ e t ∧ e t ≤ hi-lo := by
    intro t ht
    by_cases ht' : 0 < t
    · simp only [e,ht',ite_true]
      exact ⟨sub_nonneg.mpr (hRange t ht').1,sub_le_sub_right (hRange t ht').2 _⟩
    · simpa only [e,ht',ite_false,le_refl,and_true] using hDiff
  have hS (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :=
    matrix_heat_entropy_decrement p f hf hB hPSD hη H K hH hK (clock_pos ht)
      (sub_pos.mpr (strictMono_clock (lt_add_of_pos_right t hs)))
  have hFresh (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
      Integrable (postprocessedStepSquared (p := p) f (rootCoordinates η) t s) (coupledLaw p) ∧
      (∫ z : Ω, postprocessedStepSquared (p := p) f (rootCoordinates η) t s z ∂coupledLaw p) ≤
        e t-e (t+s) := by
    have h := hS t s ht hs
    have hClock : clock t+(clock (t+s)-clock t) = clock (t+s) := by ring
    rw [hClock] at h
    simp only [e,ht,add_pos ht hs,ite_true]
    have hCancel : matrixEntropyAtHeat p f η (clock t)-lo-
        (matrixEntropyAtHeat p f η (clock (t+s))-lo) =
          matrixEntropyAtHeat p f η (clock t)-matrixEntropyAtHeat p f η (clock (t+s)) := by ring
    rw [hCancel]
    have hEq : postprocessedStepSquared (p := p) f (rootCoordinates η) t s =
        (fun z => ‖rootCoordinates η (heatMark p f (clock t,early (clock t) z))-
           rootCoordinates η (heatMark p f (clock (t+s),late (clock t) (clock (t+s)-clock t) z))‖^2) := by
      funext z
      unfold postprocessedStepSquared
      rw [norm_sub_rev]
    rw [hEq]
    exact h
  have hAnt : AntitoneOn e (Ici 0) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with heq|hl
    · simp [heq]
    by_cases ha' : 0 < a
    · have h := (hFresh a (b-a) ha' (sub_pos.mpr hl)).2
      have hn : 0 ≤ ∫ z : Ω, postprocessedStepSquared (p := p) f (rootCoordinates η) a (b-a) z
          ∂coupledLaw p := by
        apply integral_nonneg
        intro z
        exact sq_nonneg _
      have h' := hn.trans h
      rw [show a+(b-a) = b by ring] at h'
      linarith
    · have hz : a = 0 := le_antisymm (le_of_not_gt ha') ha
      exact (hE b hb).2.trans_eq (by simp [e,hz])
  refine regularized_ou_hs_of_drop p f hf hB hPSD hη e (hi-lo) he hE hAnt (fun t ht s hs => ?_)
  obtain ⟨hFi,hFb⟩ := hFresh t s ht hs
  have hi₂ := hFi.div_const s
  have hdd : ∀ᵐ z ∂coupledLaw p,
      0 ≤ postprocessedStepSquared (p := p) f (rootCoordinates η) t s z/s :=
    ae_of_all _ fun z => div_nonneg (sq_nonneg _) hs.le
  rw [←ofReal_integral_eq_lintegral_ofReal hi₂ hdd, integral_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hFb hs.le)

end
end ColdStartV13.VisitMatrixEntropyBudget
