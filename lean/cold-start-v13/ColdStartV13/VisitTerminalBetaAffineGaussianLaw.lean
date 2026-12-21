import ColdStartV13.VisitComplementDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ColdStartV13.VisitTerminalBetaAffineGaussianLaw
open Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdGaussian_eq_densityLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Literal density of the actual fresh centered Gaussian rescaled by
sqrt(v) and shifted by the physical old-tape row. The exponent of v is
negative half of the exact dimension, so this is the density used by
the normalized moving-beta derivative, not just a ratio of weights. -/
theorem actual (x : E) {v : ℝ} (hv : 0<v) :
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    (stdGaussian E).map (fun g=>x+sqrt v • g) =
      densityLaw volume (fun y=>C*v^k*exp (-‖x-y‖^2/(2*v))) := by
  intro k C
  let a := sqrt v
  have ha : 0<a := sqrt_pos.mpr hv
  let T := fun z : E=>x+a • z
  let U := fun y : E=>a⁻¹ • (y-x)
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hU : Measurable U := by dsimp [U]; fun_prop
  have hUT (z : E) : U (T z)=z := by
    change a⁻¹ • (x+a • z-x)=z
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  have hVol : (volume : Measure E).map T =
      ENNReal.ofReal ((a^Module.finrank ℝ E)⁻¹) • volume := by
    let P := fun y:E=>x+y
    have hP : Measurable P := by dsimp [P];fun_prop
    have hh : T=P ∘ (a • ·) := rfl
    rw [hh,←Measure.map_map hP (measurable_const_smul a),map_addHaar_smul _ ha.ne',
      abs_of_nonneg (by positivity : 0≤(a^Module.finrank ℝ E)⁻¹),Measure.map_smul _ hP.aemeasurable]
    rw [show (volume : Measure E).map P=volume from map_add_left_eq_self _ _]
  let f := fun y=>stdDensity (U y)
  have hf : Measurable f := stdDensity_contDiff.continuous.measurable.comp hU
  have hM : (densityLaw volume (stdDensity (E:=E))).map T=densityLaw ((volume : Measure E).map T) f := by
    unfold densityLaw
    ext A hA
    rw [Measure.map_apply hT hA,withDensity_apply _ (hT hA),withDensity_apply _ hA,
      setLIntegral_map hA hf.ennreal_ofReal hT]
    apply setLIntegral_congr_fun (hT hA)
    intro z _
    change ENNReal.ofReal (stdDensity z)=ENNReal.ofReal (stdDensity (U (T z)))
    rw [hUT]
  rw [stdGaussian_eq_densityLaw,hM,hVol]
  unfold densityLaw
  rw [withDensity_smul_measure,←withDensity_smul _ hf.ennreal_ofReal]
  congr 1
  funext y
  rw [Pi.smul_apply,smul_eq_mul,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hA : (a^Module.finrank ℝ E)⁻¹=v^k := by
    dsimp only [a,k]
    rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul hv.le,←rpow_neg hv.le]
    congr 1
    ring
  have hEq : ‖U y‖^2=‖x-y‖^2/v := by
    rw [show U y=a⁻¹ • (y-x) by rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),mul_pow,
      inv_pow,show a^2=v from sq_sqrt hv.le,←norm_neg (y-x),neg_sub,div_eq_mul_inv,mul_comm]
  have hF : f y=C*exp (-‖U y‖^2/2) := rfl
  rw [hA,hF,hEq]
  rw [show -(‖x-y‖^2/v)/2=-‖x-y‖^2/(2*v) by ring]
  ring

end
end ColdStartV13.VisitTerminalBetaAffineGaussianLaw
#print axioms ColdStartV13.VisitTerminalBetaAffineGaussianLaw.actual
