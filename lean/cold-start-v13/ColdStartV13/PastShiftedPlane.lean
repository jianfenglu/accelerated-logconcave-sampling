import ColdStartV13.SourcePlaneMomentUse
import ColdStartV13.ScheduledDensityTail
import ColdStartV13.RandomLengthDisintegration

/-! # The shifted plane on the actual random-history position law

At every realized scalar history the phase kernel is the checked
scheduled phase. The Gaussian endpoint posterior is the normalized
literal observation tilt; it is a regular conditional law of the
actual joint observation. -/
namespace ColdStartV13.PastShiftedPlane
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ScheduledDensityTail ColdStartV13.SourcePlaneMomentUse
open ColdStartV13.SourcePlaneIntegrability
open ColdStartV13.GaussianPosterior ColdStartV13.HeatTail ColdStartV13.HeatEntropyDrop
open ColdStartV13.GibbsCurvature ColdStartV13.SourceShiftedPlane ColdStartV13.ShiftedPlane
open ColdStartV13.EntropyJacobian ColdStartV13.HeatPosteriorUpper
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem posteriorKernel_variance (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) (y : E) : posteriorKernel p (Real.sqrt v) y =
      ColdStartV13.HeatEquation.posterior p v y := by
  rw [posteriorKernel_apply]
  unfold ColdStartV13.HeatEquation.posterior ColdStartV13.GaussianConvolution.posterior
  rw [Real.sq_sqrt hv.le]

def positionJoint (p : Measure E) (v : ℝ) : Measure (E×E) :=
  observationJoint p (Real.sqrt v)

instance positionJoint_finite (p : Measure E) [IsProbabilityMeasure p] (v : ℝ) :
    IsFiniteMeasure (positionJoint p v) := by
  unfold positionJoint observationJoint
  exact Measure.isFiniteMeasure_map _ _

theorem positionJoint_fst (p : Measure E) (v : ℝ) :
    (positionJoint p v).fst = heatLaw p v :=
  observedLaw_eq_map p (Real.sqrt v)

theorem canonical_posterior_eq_condKernel (p : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 < v) :
    ∀ᵐ y ∂heatLaw p v, ColdStartV13.HeatEquation.posterior p v y =
      (positionJoint p v).condKernel y := by
  let k := posteriorKernel p (Real.sqrt v)
  let : IsMarkovKernel k := posteriorKernel_markov p (Real.sqrt_pos.mpr hv)
  have hj : positionJoint p v = (positionJoint p v).fst ⊗ₘ k :=
    observationJoint_disintegrates_fst p (Real.sqrt_pos.mpr hv)
  have he := eq_condKernel_of_measure_eq_compProd k hj
  rw [positionJoint_fst] at he
  filter_upwards [he] with y hy
  rw [← hy]
  exact (posteriorKernel_variance p hv y).symm

variable {p d : ℕ} {q L : ℝ}

def pastPosition (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (j : ℕ) (h : Fin j→ℝ) : Measure (Space d) :=
  (pastKernel F depth ξ j h).map Prod.fst

instance pastPosition_probability (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (j : ℕ) (h : Fin j→ℝ) : IsProbabilityMeasure (pastPosition F depth ξ j h) :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance

theorem pastPosition_gibbs (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (j : ℕ) (history : ℕ→ℝ×ℝ) :
    ∃ U : Space d→ℝ, ContDiff ℝ 1 U ∧
      Integrable (fun x => Real.exp (-U x)) volume ∧
      gibbs U = pastPosition F depth ξ j (pastLengths j history) ∧
      DensityTail (normalizedDensity U) := by
  unfold pastPosition
  rw [pastKernel_eq_frozenPhase F depth ξ j history]
  exact phaseLaw_position_tail F depth ξ history j

/-- Actual V13 shifted plane at the conditioned position of the
random-length experiment. The gradient score is square integrable
and is the exact Fisher input. The inequality holds at every y for
the canonical posterior, and hence a.e. for the actual RCD. -/
theorem actual_past_shifted_plane (F : Frame p q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (history : ℕ→ℝ×ℝ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) {v : ℝ} (hv : 0 < v)
    (hwindow : 2*ξ*v ≤ 1) {G : Space d→Space d}
    (hG : MemLp G 2 (pastPosition F depth ξ j (pastLengths j history)))
    (w : Space d→Space d) :
    let μ := pastPosition F depth ξ j (pastLengths j history)
    ∃ U : Space d→ℝ, ContDiff ℝ 1 U ∧
      Integrable (fun x => Real.exp (-U x)) volume ∧ gibbs U = μ ∧
      DensityTail (normalizedDensity U) ∧
      MemLp (id : Space d→Space d) 2 μ ∧
      MemLp (fun x => gradient V x-gradient U x) 2 μ ∧
      gibbsFisher U V μ ≠ ⊤ ∧
      (gibbsFisher U V μ).toReal = (∫ x, ‖gradient V x-gradient U x‖^2 ∂μ) ∧
      (∀ y,
        (∫ x, conclusionIntegrand U V ξ v x (G x) (w y)
          ∂(ColdStartV13.HeatEquation.posterior μ v y)) ≤
        Real.log (ColdStartV13.HeatEquation.density μ v y /
          ColdStartV13.HeatEquation.density (gibbs V) v (y+w y))) ∧
      (∀ᵐ y ∂heatLaw μ v,
        (∫ x, conclusionIntegrand U V ξ v x (G x) (w y) ∂((positionJoint μ v).condKernel y)) ≤
        Real.log (ColdStartV13.HeatEquation.density μ v y /
          ColdStartV13.HeatEquation.density (gibbs V) v (y+w y))) := by
  intro μ
  obtain ⟨U,hU,hIU,hUeq,hTail⟩ := pastPosition_gibbs F depth ξ j history
  have hUG : gibbs U = μ := hUeq
  have hG' : MemLp G 2 (gibbs U) := hUG.symm ▸ hG
  have hX : MemLp (id : Space d→Space d) 2 μ := hUG ▸
    gibbs_position_memLp hU.continuous hIU hTail
  obtain ⟨hF,hFin,hI⟩ := actual_fisher_finite hU hV hIU hTail hLip
  have hp (y : Space d) :
      (∫ x, conclusionIntegrand U V ξ v x (G x) (w y)
        ∂(ColdStartV13.HeatEquation.posterior μ v y)) ≤
      Real.log (ColdStartV13.HeatEquation.density μ v y /
        ColdStartV13.HeatEquation.density (gibbs V) v (y+w y)) := by
    let κ := ColdStartV13.HeatEquation.posterior μ v y
    let : IsMarkovKernel (posteriorKernel μ (Real.sqrt v)) :=
      posteriorKernel_markov μ (Real.sqrt_pos.mpr hv)
    let : IsProbabilityMeasure κ := by
      change IsProbabilityMeasure (ColdStartV13.HeatEquation.posterior μ v y)
      rw [← posteriorKernel_variance μ hv y]
      infer_instance
    have hi : Integrable (fun x => conclusionIntegrand U V ξ v x (G x) (w y)) κ :=
      posterior_integrable_of_prior μ hv y (hUG ▸
        conclusion_integrable_of_slope hU hV hIU hTail hm hSC hLip hG' ξ v (w y))
    have hlaw : κ.map id = ColdStartV13.HeatEquation.posterior (gibbs U) v y := by
      rw [Measure.map_id,hUG]
    have he := shifted_plane_of_source_tails (μ:=κ) hU hV hIU hIV hTail hm hSC hLip
      hv hξ hwindow y (w y) (X:=id) (G:=G) measurable_id hlaw hi
    simpa only [id_eq,hUG] using he
  refine ⟨U,hU,hIU,hUG,hTail,hX,hUG ▸ hF,hUG ▸ hFin,hUG ▸ hI,hp,?_⟩
  filter_upwards [canonical_posterior_eq_condKernel μ hv] with y hy
  rw [← hy]
  exact hp y

end
end ColdStartV13.PastShiftedPlane
