import ColdStartV13.PastShiftedPlane
import ColdStartV13.HeatGapSmoothing
import Mathlib.Probability.Kernel.Disintegration.Integral

/-! The slope g_s in v13 is the conditional mean of the actual
(P-W)/b, not a supplied square-integrable test. -/
namespace ColdStartV13.ActualMeanSlope

open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.PastShiftedPlane ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.ComparisonTableTree ColdStartV13.ExponentialSquareMoment
open ColdStartV13.RandomLengthDisintegration ColdStartV13.VisitArrayConditioning
open ColdStartV13.HeatGapSmoothing
open scoped ENNReal
noncomputable section

theorem hasMoment_memLp_two {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure E) (hM : HasMoment μ) :
    MemLp (id : E→E) 2 μ := by
  obtain ⟨a,ha,hI⟩ := hM
  apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
  refine (hI.const_mul a⁻¹).mono' (continuous_norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [id_eq,Real.norm_of_nonneg (sq_nonneg _)]
  have h := Real.add_one_le_exp (a*‖z‖^2)
  have h' := (mul_le_mul_of_nonneg_left (show a*‖z‖^2 ≤ Real.exp (a*‖z‖^2) by linarith)
    (inv_nonneg.mpr ha.le))
  rwa [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at h'

variable {p d : ℕ} {q L : ℝ}

def slopeGraph (F : Frame p q L (Space d)) (depth : ℕ) (g₁ g₂ : ℝ)
    (z : Input p (depth+1) d) : Space d × Space d :=
  (z.1.1,(length g₁ g₂)⁻¹ • (z.1.2-frozenImpulse F depth g₁ g₂ z))

theorem slopeGraph_lipschitz (F : Frame p q L (Space d)) (depth : ℕ) (g₁ g₂ : ℝ) :
    ∃ C : NNReal, LipschitzWith C (slopeGraph F depth g₁ g₂) := by
  let E := Space d
  let A := NoiseBlock p (depth+1) d
  have hl := (projection_lipschitz (E:=E×E) A).1
  have hX := (projection_lipschitz (E:=E) E).1.comp hl
  have hP := (projection_lipschitz (E:=E) E).2.comp hl
  obtain ⟨_,hW⟩ := frozenImpulse_lipschitz F depth g₁ g₂
  exact ⟨_,hX.prodMk (smul_lipschitz (hP.sub hW) (length g₁ g₂)⁻¹)⟩

def slopeJoint (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (j : ℕ) : Measure (Space d×Space d) :=
  ((phaseLaw F depth ξ history j).prod (baseLaw p (depth+1) d)).map
    (slopeGraph F depth (history j).1 (history j).2)

instance slopeJoint_probability (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) : IsProbabilityMeasure (slopeJoint F depth ξ history j) := by
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) :=
    (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,h⟩ := slopeGraph_lipschitz F depth (history j).1 (history j).2
  exact (Measure.isProbabilityMeasure_map_iff h.continuous.measurable.aemeasurable).2 inferInstance

theorem slopeJoint_fst (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) :
    (slopeJoint F depth ξ history j).fst =
      pastPosition F depth ξ j (pastLengths j history) := by
  let μ := phaseLaw F depth ξ history j
  let γ := baseLaw p (depth+1) d
  obtain ⟨_,hg⟩ := slopeGraph_lipschitz F depth (history j).1 (history j).2
  unfold slopeJoint Measure.fst pastPosition
  rw [pastKernel_eq_frozenPhase F depth ξ j history,Measure.map_map measurable_fst hg.continuous.measurable]
  change (μ.prod γ).map (Prod.fst ∘ Prod.fst) = μ.map Prod.fst
  rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

theorem slopeJoint_hasMoment (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) : HasMoment (slopeJoint F depth ξ history j) := by
  obtain ⟨hp,hM⟩ := phaseLaw_hasMoment F depth ξ history j
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) := hp
  obtain ⟨_,hg⟩ := slopeGraph_lipschitz F depth (history j).1 (history j).2
  exact map_lipschitz hg (prod_hasMoment hM (baseLaw_exponential p (depth+1) d))

def meanSlope (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) (x : Space d) : Space d :=
  ∫ g, g ∂((slopeJoint F depth ξ history j).condKernel x)

theorem meanSlope_measurable (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) : Measurable (meanSlope F depth ξ history j) :=
  (continuous_id.stronglyMeasurable.integral_kernel
    (κ:=(slopeJoint F depth ξ history j).condKernel)).measurable

theorem meanSlope_memLp (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) :
    MemLp (meanSlope F depth ξ history j) 2
      (pastPosition F depth ξ j (pastLengths j history)) := by
  let ρ := slopeJoint F depth ξ history j
  let γ := ρ.condKernel
  have hMp : MemLp (id : Space d×Space d→Space d×Space d) 2 ρ :=
    hasMoment_memLp_two ρ (slopeJoint_hasMoment F depth ξ history j)
  have hm : MemLp (Prod.snd : Space d×Space d→Space d) 2 ρ := by
    apply hMp.norm.mono' continuous_snd.aestronglyMeasurable
    exact Eventually.of_forall fun z => le_max_right _ _
  have hI := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hJ := hI.integral_condKernel
  have hMean : AEStronglyMeasurable (meanSlope F depth ξ history j) ρ.fst :=
    (meanSlope_measurable F depth ξ history j).aestronglyMeasurable
  rw [← slopeJoint_fst F depth ξ history j]
  apply (memLp_two_iff_integrable_sq_norm hMean).2
  refine hJ.mono' (hMean.norm.pow 2) ?_
  filter_upwards [hI.condKernel_ae] with x hx
  have hg : MemLp (id : Space d→Space d) 2 (γ x) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_integral_sq_le hg

end
end ColdStartV13.ActualMeanSlope
