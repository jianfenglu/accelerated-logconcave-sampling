import ColdStartV13.SourcePhaseFisher
import ColdStartV13.PositionFisherRefresh
import ColdStartV13.PosteriorMoments
import ColdStartV13.VisitSparePhysical

/-! The true lower-precision source position Fisher is at most the
original joint position Fisher. This is not marginal position Fisher
and does not rely on imposing smoothness of the unnoised state. -/
namespace ColdStartV13.VisitActualPositionFisher
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.PositionFisherRefresh ColdStartV13.TwoNoiseScoreProjection
open ColdStartV13.TwoNoiseScoreLaws ColdStartV13.SourcePhaseRetained
open ColdStartV13.SourcePhaseFisher ColdStartV13.ComparisonMomentStep
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatNoiseScore
open ColdStartV13.VisitSparePhysical
open private lipschitz_memLp_of_id from ColdStartV13.PosteriorMoments
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => (stdGaussian E)

private theorem raw_position_mark_memLp (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : MemLp (Prod.fst : E×E→E) 2 ρ) (v : ℝ) {s : E→E} {L : NNReal}
    (hS : LipschitzWith L s) : MemLp (rawRelativeScore v s) 2 (ρ.prod γ) := by
  let μ := ρ.prod γ
  let Y := fun z : (E×E)×E => (earlyPhase v z).1
  have hG : MemLp (id : E→E) 2 γ := IsGaussian.memLp_two_id
  have hY : MemLp Y 2 μ := (hX.comp_fst γ).add ((hG.comp_snd ρ).const_smul (Real.sqrt v))
  have hYm : Continuous Y := by unfold Y earlyPhase; fun_prop
  let P := μ.map Y
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hYm.measurable.aemeasurable).2 inferInstance
  have hP : MemLp (id : E→E) 2 P := (memLp_map_measure_iff
    stronglyMeasurable_id.aestronglyMeasurable hYm.measurable.aemeasurable).2 hY
  have hLp := lipschitz_memLp_of_id hS hP
  have hL : MemLp (fun z => s (Y z)) 2 μ :=
    (memLp_map_measure_iff hLp.aestronglyMeasurable hYm.measurable.aemeasurable).1 hLp
  exact ((hG.comp_snd ρ).const_smul (-(Real.sqrt v)⁻¹)).sub hL

private theorem first_memLp_of_hasMoment {q : Measure (E×E)} (hq : HasMoment q) :
    MemLp (Prod.fst : E×E→E) 2 q := by
  obtain ⟨a,ha,hM⟩ := hq
  apply (memLp_two_iff_integrable_sq_norm continuous_fst.aestronglyMeasurable).2
  refine (hM.const_mul a⁻¹).mono' (continuous_fst.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hZ : ‖z.1‖^2 ≤ ‖z‖^2 := pow_le_pow_left₀ (norm_nonneg z.1) (le_max_left _ _) 2
  have h := Real.add_one_le_exp (a*‖z‖^2)
  exact hZ.trans (((le_div_iff₀ ha).mpr (by nlinarith only [h])).trans_eq (div_eq_inv_mul _ _))

theorem exact_precision_coefficients {p : ℝ} (hp : 0<p) :
    (Real.sqrt (1+p⁻¹))⁻¹ = precisionGain p ∧
    (Real.sqrt (1+p⁻¹))⁻¹ * Real.sqrt p⁻¹ = Real.sqrt (1-(precisionGain p)^2) := by
  have hD : 0<1+p⁻¹ := by positivity
  have hβ : 0<p/(1+p) := by positivity
  have hβeq : (precisionGain p)^2=p/(1+p) := Real.sq_sqrt hβ.le
  have hB0 : 0≤1-(precisionGain p)^2 := by
    rw [hβeq,sub_nonneg]
    exact (div_le_one (by positivity)).2 (by linarith)
  constructor
  · apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [inv_pow,Real.sq_sqrt hD.le,Real.sq_sqrt hβ.le]
    field_simp
    ring
  · apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [mul_pow,inv_pow,Real.sq_sqrt hD.le,Real.sq_sqrt (inv_nonneg.mpr hp.le),Real.sq_sqrt hB0,hβeq]
    field_simp
    ring

theorem actual_noisy_position_fisher_precision (q : Measure (E×E)) [IsProbabilityMeasure q]
    (hq : HasMoment q) {b : ℝ} (hb : 0<b) (ξ : ℝ) {p : ℝ} (hp : 0<p)
    {J : E→ℝ} {L : NNReal} (hJ : LipschitzWith L (gradient J)) :
    let Λ := retainedPrior q ξ
    let ρ := Λ.map Prod.swap
    let Ω := ((ρ.prod γ).prod γ)
    let Ξ := (ρ.prod γ).map (preheatLate p⁻¹)
    let Y := fun z : ((E×E)×E)×E => (earlyPhase (b^2) z.1).1
    let M := fun z : ((E×E)×E)×E =>
      precisionGain p • z.1.1.2+Real.sqrt (1-(precisionGain p)^2) • z.2
    (∫ z, ‖logDensityScore (Ξ.condKernel (M z)) (b^2) (Y z)+gradient J (Y z)‖^2 ∂Ω) ≤
      ∫ z, ‖logDensityScore (Λ.condKernel z.1.1.2) (b^2) (Y z)+gradient J (Y z)‖^2 ∂Ω := by
  intro Λ ρ Ω Ξ Y M
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hSw : LipschitzWith 1 (Prod.swap : E×E→E×E) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Prod.dist_eq,max_comm]
  have hm : HasMoment ρ := map_lipschitz hSw (retainedPrior_hasMoment hq ξ)
  have hX := first_memLp_of_hasMoment hm
  have hRaw := raw_position_mark_memLp ρ hX (b^2) (hJ.neg)
  have hf := position_fisher_refresh_le ρ (hX.integrable (by norm_num)) p⁻¹ (sq_pos_of_pos hb)
    hJ.neg.continuous.stronglyMeasurable hRaw
  dsimp only at hf
  have hΛ : ρ.map Prod.swap = Λ := by
    unfold ρ
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have hM (z : ((E×E)×E)×E) : (latePhase p⁻¹ (earlyPhase (b^2) z.1,z.2)).2=M z := by
    have hc := exact_precision_coefficients hp
    change (Real.sqrt (1+p⁻¹))⁻¹ • (z.1.1.2+Real.sqrt p⁻¹ • z.2) = _
    rw [smul_add,smul_smul,hc.2,hc.1]
  have hK {ν₁ ν₂ : Measure (E×E)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (h : ν₁=ν₂) :
      ν₁.condKernel=ν₂.condKernel := by subst ν₂; rfl
  rw [hK hΛ] at hf
  simp only [hM,Pi.neg_apply,sub_neg_eq_add] at hf
  exact hf

end
end ColdStartV13.VisitActualPositionFisher
open ColdStartV13.VisitActualPositionFisher
