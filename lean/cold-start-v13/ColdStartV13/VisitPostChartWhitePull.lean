import ColdStartV13.VisitPostChartHeatFourth
import ColdStartV13.VisitPostChartWhitening
namespace ColdStartV13.VisitPostChartWhitePull
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp Set Module
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartHeatFourth
open ColdStartV13.VisitPostChartWhitening ColdStartV13.VisitArrayConditioning ColdStartV13.VisitActualSourceScoreFourth
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
theorem pull (μ : Measure (X×X)) (ρ : Measure (Joint X)) [IsProbabilityMeasure ρ]
    (hρ : Integrable (id : Joint X→Joint X) ρ)
    (D : (X×X)→L[ℝ]Joint X) {a c:ℝ} (ha:0≤a) (hD:‖D‖≤a) (hc:c≠0)
    (hm:μ.map D=heatLaw ρ 1) :
    fourth μ (fun z=>c*density ρ 1 (D z))≤ENNReal.ofReal (a^4*(4*(d:ℝ)^2*scalarGaussianFourth)) := by
  let f := fun z=>c*density ρ 1 (D z)
  let g := Real.log ∘ density ρ 1
  obtain ⟨hr,hp⟩ := gaussian_density_contDiff_pos ρ (zero_lt_one:(0:ℝ)<1)
  have hg : Differentiable ℝ g := (hr.differentiable (by norm_num)).log (fun z=>(hp z).ne')
  have he : Real.log ∘ f = fun z=>Real.log c+g (D z) := by
    funext z;exact Real.log_mul hc (hp _).ne'
  have hh (z:X×X) : absScore f z=(fderiv ℝ g (D z)).comp D := by
    change fderiv ℝ (Real.log ∘ f) z=_
    rw [he];exact ((((hg (D z)).hasFDerivAt.comp z D.hasFDerivAt).const_add _)).fderiv
  have hme : Measurable (fun u:Joint X=>ENNReal.ofReal (‖fderiv ℝ g u‖^4)) := by
    let : MeasurableSpace (Joint X→L[ℝ]ℝ) := borel _
    let : BorelSpace (Joint X→L[ℝ]ℝ) := ⟨rfl⟩
    exact ((measurable_fderiv ℝ g).norm.pow_const 4).ennreal_ofReal
  change (∫⁻z,ENNReal.ofReal (‖absScore f z‖^4) ∂μ)≤_
  calc
    _ ≤ ∫⁻z,ENNReal.ofReal (a^4)*ENNReal.ofReal (‖fderiv ℝ g (D z)‖^4) ∂μ := by
      apply lintegral_mono;intro z
      have h := ((fderiv ℝ g (D z)).opNorm_comp_le D).trans (mul_le_mul_of_nonneg_left hD (fderiv ℝ g (D z)).opNorm_nonneg)
      dsimp only
      rw [hh,←ENNReal.ofReal_mul (pow_nonneg ha _)]
      apply ENNReal.ofReal_le_ofReal
      exact (pow_le_pow_left₀ ((fderiv ℝ g (D z)).comp D).opNorm_nonneg h 4).trans_eq (by rw [mul_pow,mul_comm])
    _ = ENNReal.ofReal (a^4)*(∫⁻u,ENNReal.ofReal (‖fderiv ℝ g u‖^4) ∂heatLaw ρ 1) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←hm,lintegral_map hme D.continuous.measurable]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (pow_nonneg ha _)]
      exact mul_le_mul_right ((heat_unit ρ hρ).trans (joint_gaussian d)) _
end
end ColdStartV13.VisitPostChartWhitePull
#print axioms ColdStartV13.VisitPostChartWhitePull.pull

