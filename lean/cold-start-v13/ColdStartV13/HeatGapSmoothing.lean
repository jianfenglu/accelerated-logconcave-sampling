import ColdStartV13.ShiftedPlaneAlgebra
import ColdStartV13.HeatFlowVelocity
import Mathlib.Analysis.Convex.Integral

/-! # Conjugate gap under Gaussian smoothing

Once the pure-reference shifted supporting plane is furnished, its
Legendre dual bound and the square Jensen step establish the exact factor
two. The actual Gaussian posterior mean is the smoothed gradient. -/
namespace ColdStartV13.HeatGapSmoothing

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open ColdStartV13.ScoreAlgebra ColdStartV13.ShiftedPlaneAlgebra
open ColdStartV13.HeatFlowVelocity ColdStartV13.GibbsCurvature
open ColdStartV13.HeatEquation ColdStartV13.HeatPosteriorScoreMean
open ColdStartV13.RelativeDeBruijn
open scoped RealInnerProductSpace ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem norm_integral_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} (hf : MemLp f 2 μ) :
    ‖∫ ω, f ω ∂μ‖^2 ≤ ∫ ω, ‖f ω‖^2 ∂μ := by
  have hi := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hnorm := convexOn_univ_norm.map_integral_le continuous_norm.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hi hi.norm
  have hs : ConvexOn ℝ (univ : Set ℝ) (fun x => x^2) := by
    refine ⟨convex_univ,?_⟩
    intro a ha b hb s t hs ht hst
    simp only [smul_eq_mul]
    have h := mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a-b))
    nlinarith only [h, congrArg (fun w : ℝ => w*s*a^2) hst,
      congrArg (fun w : ℝ => w*t*b^2) hst]
  have hj := hs.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hi.norm
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hj

/-- Abstract dual/Jensen implication, with finite-real conjugates on the
input side and a proved finite conjugate on the output mean. -/
theorem gap_after_supporting_plane {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V W : E → ℝ} {X G R : Ω → E} {z : E} {ξ : ℝ}
    (hξ : 0 < ξ) (hG : Integrable G μ) (hR : Integrable R μ)
    (hD : MemLp (fun ω => G ω-R ω) 2 μ)
    (hfin : ∀ᵐ ω ∂μ, finiteConjugate V (G ω))
    (hB : Integrable (fun ω => forceGap V (X ω) (R ω) (G ω) ξ) μ)
    (hplane : ∀ w : E,
      (∫ ω, inner ℝ (G ω) w - forceGap V (X ω) (R ω) (G ω) ξ ∂μ) ≤
        W (z+w)-W z) :
    finiteConjugate W (∫ ω, G ω ∂μ) ∧
      forceGap W z (∫ ω, R ω ∂μ) (∫ ω, G ω ∂μ) ξ ≤
        2 * (∫ ω, forceGap V (X ω) (R ω) (G ω) ξ ∂μ) := by
  let g := ∫ ω, G ω ∂μ
  let r := ∫ ω, R ω ∂μ
  let B := ∫ ω, forceGap V (X ω) (R ω) (G ω) ξ ∂μ
  let C := fun ω => ‖G ω-R ω‖^2/(2*ξ)
  have hcI : Integrable C μ := ((memLp_two_iff_integrable_sq_norm
    hD.aestronglyMeasurable).mp hD).div_const _
  have hcB : (∫ ω, C ω ∂μ) ≤ B := by
    refine integral_mono_ae hcI hB ?_
    filter_upwards [hfin] with ω hω
    have h := conjugate_support hω (X ω)
    unfold forceGap conjugate at *
    dsimp only [C]
    linarith only [h]
  have hJ := norm_integral_sq_le hD
  rw [integral_sub hG hR] at hJ
  have hc : ‖g-r‖^2/(2*ξ) ≤ B := by
    refine (div_le_div_of_nonneg_right hJ (by positivity)).trans ?_
    simpa only [C,integral_div] using hcB
  have hP (y : E) : inner ℝ g y - W y ≤ B - W z + inner ℝ g z := by
    have hp := hplane (y-z)
    rw [integral_sub (hG.inner_const _) hB] at hp
    have hInn : (∫ ω, inner ℝ (G ω) (y-z) ∂μ) = inner ℝ g (y-z) := by
      rw [← real_inner_comm g (y-z),← integral_inner hG]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => real_inner_comm _ _)
    rw [hInn,inner_sub_right,show z+(y-z)=y by abel] at hp
    dsimp only [B]
    linarith only [hp]
  have hb : finiteConjugate W g := by
    refine ⟨B-W z+inner ℝ g z,?_⟩
    rintro _ ⟨y,rfl⟩
    exact hP y
  have hs : conjugate W g ≤ B-W z+inner ℝ g z := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y,rfl⟩
    exact hP y
  refine ⟨hb,?_⟩
  change forceGap W z r g ξ ≤ 2*B
  unfold forceGap conjugate at *
  linarith only [hs,hc]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Source's conditional score at the heat-convolution point, with the
Riesz vector convention fixed (not a coordinate scalar form). -/
theorem heat_gradient_eq_posterior_mean {V : E → ℝ} {L : NNReal}
    (hV : Differentiable ℝ V) (hLip : LipschitzWith L (fderiv ℝ V))
    (hi : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {v : ℝ} (hv : 0 < v) (z : E)
    (hI : Integrable (gradient V) (posterior (gibbs V) v z)) :
    gradient (heatPotential (gibbs V) v) z =
      ∫ x, gradient V x ∂posterior (gibbs V) v z := by
  apply (toDual ℝ E).injective
  ext e
  rw [toDual_gradient]
  have hs := gaussian_logScore_eq_posterior_mean hV hLip hi hv z e
  unfold directional at hs
  have he : (∫ x, -(fderiv ℝ V x) e ∂posterior (gibbs V) v z) =
    -(inner ℝ e (∫ x, gradient V x ∂posterior (gibbs V) v z)) := by
    rw [← integral_inner hI,← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [← toDual_gradient (f:=V)]
    change -inner ℝ (gradient V x) e = -inner ℝ e (gradient V x)
    rw [real_inner_comm (gradient V x) e]
  rw [he] at hs
  unfold heatPotential
  change fderiv ℝ (-(fun y => Real.log (density (gibbs V) v y))) z e =
    inner ℝ (∫ x, gradient V x ∂posterior (gibbs V) v z) e
  rw [fderiv_neg,neg_apply,hs,neg_neg,real_inner_comm]

/-- The exact v13 gap smoothing consequence of the source supporting
plane, with the actual heat/Gaussian posterior score. The supporting plane
is an explicit input and is not inferred from this theorem. -/
theorem gap_heat_of_shifted_plane {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → ℝ} {L : NNReal} (hV : Differentiable ℝ V)
    (hLip : LipschitzWith L (fderiv ℝ V))
    (hi : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ)
    (z : E) {X G : Ω → E} (hX : Measurable X)
    (hL : μ.map X = posterior (gibbs V) v z)
    (hS : Integrable (gradient V) (posterior (gibbs V) v z)) (hG : Integrable G μ)
    (hD : MemLp (fun ω => G ω-gradient V (X ω)) 2 μ)
    (hfin : ∀ᵐ ω ∂μ, finiteConjugate V (G ω))
    (hB : Integrable (fun ω => forceGap V (X ω) (gradient V (X ω)) (G ω) ξ) μ)
    (hplane : ∀ w : E, (∫ ω, inner ℝ (G ω) w -
      forceGap V (X ω) (gradient V (X ω)) (G ω) ξ ∂μ) ≤
      heatPotential (gibbs V) v (z+w)-heatPotential (gibbs V) v z) :
    finiteConjugate (heatPotential (gibbs V) v) (∫ ω, G ω ∂μ) ∧
      forceGap (heatPotential (gibbs V) v) z (gradient (heatPotential (gibbs V) v) z)
        (∫ ω, G ω ∂μ) ξ ≤
      2*(∫ ω, forceGap V (X ω) (gradient V (X ω)) (G ω) ξ ∂μ) := by
  have hS' : Integrable (gradient V) (μ.map X) := hL ▸ hS
  have hR := hS'.comp_measurable hX
  have he := integral_map hX.aemeasurable hS'.aestronglyMeasurable
  rw [hL] at he
  rw [heat_gradient_eq_posterior_mean hV hLip hi hv z hS,he]
  exact gap_after_supporting_plane hξ hG hR hD hfin hB hplane

end
end ColdStartV13.HeatGapSmoothing
