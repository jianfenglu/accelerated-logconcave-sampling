import ColdStartV13.SourcePhaseRetained

/-! The zero-extra-heat source position Fisher comparison. In
particular the reference potential is exactly V rather than heat V. -/
namespace ColdStartV13.SourcePhaseFisher
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatNoiseScore
open ColdStartV13.HeatConditionalDissipation ColdStartV13.GibbsCurvature
open ColdStartV13.HeatPosteriorUpper ColdStartV13.RetainedHeatNoiseScore
open ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment
open ColdStartV13.SourceFisherProjection ColdStartV13.SourcePhaseRetained
open ColdStartV13.ComparisonPositionTail
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def retainedPositionScore (p : Measure (E×E)) [IsProbabilityMeasure p] (b ξ : ℝ)
    (V : E→ℝ) (z : E×E) : E :=
  logDensityScore ((retainedPrior p ξ).condKernel z.2) (b^2) z.1 + gradient V z.1

theorem noisyPhase_positionFisher_le (p : Measure (E×E)) [IsProbabilityMeasure p]
    (hp : HasMoment p) {b : ℝ} (hb : 0 < b) (ξ : ℝ)
    {V : E→ℝ} (hV : ContDiff ℝ 1 V) {C : NNReal}
    (hLip : LipschitzWith C (fderiv ℝ V)) :
    let Λ := noisyPhase p b ξ
    let U := HeatEquation.potential (retainedPrior p ξ).snd (b^2)
    ContDiff ℝ 1 U ∧ Integrable (fun x => Real.exp (-U x)) volume ∧ gibbs U = Λ.fst ∧
    Integrable (fun z => ‖retainedPositionScore p b ξ V z‖^2) Λ ∧
    (gibbsFisher U V Λ.fst).toReal ≤ ∫ z, ‖retainedPositionScore p b ξ V z‖^2 ∂Λ := by
  intro Λ U
  let ρ := retainedPrior p ξ
  let J := heatJoint ρ.fst ρ.condKernel (b^2)
  let : IsProbabilityMeasure Λ := noisyPhase_probability p b ξ
  have hv := sq_pos_of_pos hb
  have hJ : Λ.map Prod.swap = J := noisyPhase_eq_heatJoint_retained p hb.le ξ
  have hPos : J.snd = Λ.fst := by
    rw [← hJ]
    unfold Measure.snd Measure.fst
    rw [Measure.map_map measurable_snd measurable_swap]
    rfl
  have hX : MemLp (Prod.snd : E×E→E) 2 (ρ.fst ⊗ₘ ρ.condKernel) := by
    rw [ρ.disintegrate ρ.condKernel]
    obtain ⟨a,ha,hM⟩ := retainedPrior_hasMoment hp ξ
    apply (memLp_two_iff_integrable_sq_norm continuous_snd.aestronglyMeasurable).2
    refine (hM.const_mul a⁻¹).mono' (continuous_snd.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hZ := (show ‖z.2‖^2 ≤ ‖z‖^2 from pow_le_pow_left₀ (norm_nonneg z.2)
      (le_max_right _ _) 2)
    have h1 := Real.add_one_le_exp (a*‖z‖^2)
    exact hZ.trans (((le_div_iff₀ ha).mpr (by nlinarith only [h1])).trans_eq
      (div_eq_inv_mul _ _))
  have hB := heatJoint_score_projection ρ.fst ρ.condKernel hv hX hV hLip
  dsimp only at hB
  rw [ρ.disintegrate ρ.condKernel] at hB
  change Integrable (fun z : E×E => ‖logDensityScore (ρ.condKernel z.1) (b^2) z.2+gradient V z.2‖^2) J ∧
    (gibbsFisher U V J.snd).toReal ≤
      ∫ z : E×E, ‖logDensityScore (ρ.condKernel z.1) (b^2) z.2+gradient V z.2‖^2 ∂J at hB
  have hUL := actual_heat_gibbs ρ.snd hv
  have hExt : heatLaw ρ.snd (b^2) = Λ.fst := by
    rw [← hPos,heatJoint_snd,ρ.disintegrate ρ.condKernel]
  have hM (f : E×E→ℝ) (h : Integrable f J) :
      Integrable (f ∘ Prod.swap) Λ ∧
      (∫ z, f z ∂J) = ∫ z, (f ∘ Prod.swap) z ∂Λ := by
    rw [← hJ] at h ⊢
    exact ⟨(integrable_map_measure h.aestronglyMeasurable measurable_swap.aemeasurable).1 h,
      integral_map measurable_swap.aemeasurable h.aestronglyMeasurable⟩
  obtain ⟨hi,he⟩ := hM _ hB.1
  rw [hPos,he] at hB
  exact ⟨hUL.1,hUL.2.1,hUL.2.2.trans hExt,hi,hB.2⟩

end
end ColdStartV13.SourcePhaseFisher
