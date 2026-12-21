import ColdStartV13.VisitRefreshedJointFourth
import ColdStartV13.VisitPostChartFourthUtilities
import ColdStartV13.VisitTerminalUnitSource
namespace ColdStartV13.VisitPostChartActualPhaseFourth
open MeasureTheory ProbabilityTheory Filter WithLp InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitRefreshedJointFourth ColdStartV13.VisitRefreshedJointDensity
open ColdStartV13.VisitActualSourceScoreFourth ColdStartV13.KineticSourcePhaseClock
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitController
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitJointPhaseDensityPullback
open ColdStartV13.VisitPostChartFourthTransport
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d grid : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem toLp_bound (w : X×X) : ‖WithLp.toLp 2 w‖≤2*‖w‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 w)
  change ‖WithLp.toLp 2 w‖^2=‖w.1‖^2+‖w.2‖^2 at h
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (show ‖w.1‖≤‖w‖ from le_max_left ..) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (show ‖w.2‖≤‖w‖ from le_max_right ..) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith only [h,h₁,h₂,sq_nonneg ‖w‖])

def sourceCap (d : ℕ) (ξ : ℝ) :=
  32*((64:ℝ)^4+((1+ξ)/ξ)^2)*(d:ℝ)^2*scalarGaussianFourth

theorem native [Nontrivial X] (F : Frame grid q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) :
    let P := phaseLaw F depth ξ history (j+1)
    let μ := actualShiftedPhase F depth ξ history j
    let b := length (history j).1 (history j).2
    let f := jointRefreshedDensity μ b ξ
    P=densityLaw ((volume : Measure X).prod volume) f ∧ ContDiff ℝ 2 f ∧ (∀z,0<f z) ∧
      P.map (WithLp.toLp 2)=densityLaw volume (f ∘ (@WithLp.ofLp 2 (X×X))) ∧
      fourth P f≤ENNReal.ofReal (sourceCap d ξ) := by
  intro P μ b f
  let : IsProbabilityMeasure μ := actualShiftedPhase_probability F depth ξ history j
  have hP : P=noisyPhase μ b ξ := rfl
  obtain ⟨hf,hf0,hd⟩ := actual_refreshed_joint_density μ (length_pos _ _) hξ
  have hD : P=densityLaw ((volume : Measure X).prod volume) f := hP.trans hd
  refine ⟨hD,hf,hf0,?_,?_⟩
  · let g : Joint X→ℝ := f ∘ WithLp.ofLp
    have hg : Measurable g := hf.continuous.measurable.comp (WithLp.measurable_ofLp 2 _)
    rw [hD]
    unfold densityLaw
    have h := map_density_pullback ((volume : Measure X).prod volume) (WithLp.measurable_toLp 2 (X×X)) hg.ennreal_ofReal
    have hvol : Measure.map (@WithLp.toLp 2 (X×X)) ((volume : Measure X).prod volume)=volume := (WithLp.volume_preserving_toLp X X).map_eq
    rw [hvol] at h
    exact h
  · let S := refreshedJointGradient μ b ξ
    obtain ⟨he,hM,hh⟩ := next_comparison_input_joint_gradient_fourth F depth hξ history j
    have hpoint : ∀ᵐ z ∂P,‖absScore f z‖≤2*‖S z‖ := by
      filter_upwards [he] with z hz
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w=>?_ )
      change ‖fderiv ℝ (fun x=>Real.log (jointRefreshedDensity μ b ξ x)) z w‖≤_
      rw [hz w]
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (toLp_bound w) (norm_nonneg _)).trans_eq (by ring))
    have hI := hM.integrable_norm_pow (p:=4) (by norm_num)
    unfold fourth
    calc
      _ ≤ ∫⁻ z,ENNReal.ofReal (16*‖S z‖^4) ∂P := lintegral_mono_ae (hpoint.mono (fun z hz=>by
        apply ENNReal.ofReal_le_ofReal
        exact (pow_le_pow_left₀ (norm_nonneg _) hz 4).trans_eq (by rw [mul_pow];norm_num)))
      _ = ENNReal.ofReal (16*∫z,‖S z‖^4 ∂P) := by
        rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul 16) (ae_of_all _ (fun _=>by positivity)),integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hh (by norm_num : 0≤(16:ℝ))).trans_eq (by unfold sourceCap;ring))
end
end ColdStartV13.VisitPostChartActualPhaseFourth
#print axioms ColdStartV13.VisitPostChartActualPhaseFourth.native
