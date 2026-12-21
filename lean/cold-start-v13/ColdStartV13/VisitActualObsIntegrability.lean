import ColdStartV13.VisitHardActualAbsolute
import ColdStartV13.VisitHardRawDivergence
import ColdStartV13.VisitPrecisionSignSelection

namespace ColdStartV13.VisitActualObsIntegrability
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitPrecisionSignSelection
open ColdStartV13.VisitHardRawDivergence
open scoped MeasureTheory ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

omit [DecidableEq I] in
theorem observation_integrable (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (T : ℝ→S→ℝ) (hT : Measurable (Function.uncurry T)) (n : ℕ) {C : ℝ} (hC : 0≤C)
    (hG : ∀p∈Icc a (a+1), ∀z, ‖T p z‖≤C*(1+‖z‖)^n) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let E := fun p => ∫ z, T p z ∂(retainedLower μ (ouPrecisionClock c v p))
    Integrable E ζ ∧ (∀ᵐ p ∂ζ, Integrable (T p) (retainedLower μ (ouPrecisionClock c v p))) := by
  intro ζ E
  let F := fun s : ℝ×(S×X) => T s.1 (retainedRead (ouPrecisionClock c v s.1) s.2)
  have hF : Measurable F := by
    apply hT.comp (f:=fun s : ℝ×(S×X) => (s.1,retainedRead (ouPrecisionClock c v s.1) s.2))
    unfold retainedRead OUGradientBudget.observedPair OUIntegratedMark.clock ouPrecisionClock
      VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have eq (p : ℝ) : E p = ∫ z : S×X, F (p,z) ∂μ.prod Γ := by
    exact integral_map (retainedRead_fixed_measurable _).aemeasurable
      ((hT.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  have hOne : bumpLaw a (fun _ => 1)=ζ := by simp [bumpLaw,ζ]
  have h2 := raw_L2 μ hMom hc hc' ha hv (fun _ => 1) (fun _ => le_rfl) T n hC hG hF.aestronglyMeasurable
  change MemLp F 2 ((bumpLaw a (fun _ => 1)).prod (μ.prod Γ)) at h2
  rw [hOne] at h2
  have : IsFiniteMeasure ζ := by
    rw [←hOne]
    exact (bumpLaw_subprobability a (fun _ => 1) (fun _ => le_rfl)).1
  have hi : Integrable E ζ := by
    rw [show E = _ from funext eq]
    exact (h2.integrable (by norm_num)).integral_prod_left
  refine ⟨hi,?_⟩
  filter_upwards [(h2.integrable (by norm_num)).prod_right_ae] with p hp
  exact (integrable_map_measure ((hT.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (retainedRead_fixed_measurable _).aemeasurable).2 hp

end
end ColdStartV13.VisitActualObsIntegrability
#print axioms ColdStartV13.VisitActualObsIntegrability.observation_integrable

