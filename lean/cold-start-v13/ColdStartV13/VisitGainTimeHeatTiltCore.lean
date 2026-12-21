import ColdStartV13.CumulantTensorCanonical
import ColdStartV13.HeatSpatialJets

/-! The exact heat-tilt identities from the verified shared terminal
moment proof, with only their original heat/cumulant dependencies.
No terminal chart, no competing stack imports or alternate phase. -/
namespace ColdStartV13.VisitGainTimeHeatTiltCore
open Real Set Filter MeasureTheory ProbabilityTheory Finset
open ColdStartV13.HeatEquation (density weight normalizer prefactor)
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.PosteriorMixedJets ColdStartV13.PosteriorJets
open ColdStartV13.CumulantTensorCanonical ColdStartV13.CumulantAnalytic
open private wordMomentWeight integrable_weight_exp from ColdStartV13.CumulantTensorCanonical
open private integrable_weight from ColdStartV13.HeatEquation
open scoped ContDiff ENNReal
noncomputable section
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local notation "X" => V ι

omit [DecidableEq ι] in
theorem kernel_int (μ:Measure X)[IsProbabilityMeasure μ](y:X):
    Integrable (weight 1 y) μ := integrable_weight μ zero_lt_one y

omit [DecidableEq ι] in
theorem radial (μ:Measure X)[IsProbabilityMeasure μ](y:X):HasRadialEnvelopes (posterior μ 1 y):=by
  let T:Observable X:=⟨norm,continuous_norm.measurable,1,1,zero_le_one,fun a=>by simp [abs_of_nonneg (norm_nonneg a)]⟩
  intro n R hR
  have h:=integrable_poly_linear_envelope μ zero_lt_one y Observable.one T rfl n hR
  change Integrable (fun a:X=>abs (1:ℝ) * (abs ‖a‖)^n * Real.exp (R * abs ‖a‖)) (posterior μ 1 y) at h
  simpa only [abs_one,one_mul,abs_of_nonneg (norm_nonneg _)] using h

omit [DecidableEq ι] in
/-- Exact translation identity. In particular the logarithmic MGF is taken for the
same old phase tilt. Its value at the origin is 1 before taking the logarithm. -/
theorem shift (μ:Measure X)[IsProbabilityMeasure μ](y t:X):
    density μ 1 (y+t)=density μ 1 y*Real.exp (-inner ℝ y t-‖t‖^2/2)*vectorMoment (posterior μ 1 y) [] t:=by
  let A:=Real.exp (-inner ℝ y t-‖t‖^2/2)
  let Z:=normalizer μ 1 y
  have hz:0<Z:=integral_exp_pos (kernel_int μ y)
  have e(x:X):weight 1 (y+t) x=A*(weight 1 y x*Real.exp (inner ℝ x t)):=by
    dsimp [weight,A];rw [←Real.exp_add,←Real.exp_add]
    apply congrArg Real.exp
    rw [show x-(y+t)=(x-y)-t by abel,norm_sub_sq_real,inner_sub_left];ring
  have mg:vectorMoment (posterior μ 1 y) [] t=(∫x,weight 1 y x*Real.exp (inner ℝ x t) ∂μ)/Z:=by
    unfold vectorMoment; simp only [wordMomentWeight,List.map_nil,List.prod_nil,one_mul]
    rw [posterior,integral_tilted,←integral_div]
    apply integral_congr_ae (ae_of_all _ (fun x=>?_))
    simp only [one_pow,smul_eq_mul,Z,normalizer,weight];ring
  rw [mg]
  change prefactor X 1 * (∫x,weight 1 (y+t) x ∂μ)=prefactor X 1*Z*A*_
  simp_rw [e]; rw [integral_const_mul];field_simp [hz.ne']
omit [DecidableEq ι] in
theorem tilted_probability (μ:Measure X)[IsProbabilityMeasure μ](y:X):IsProbabilityMeasure (posterior μ 1 y):=by
  apply isProbabilityMeasure_tilted
  simp only [one_pow];exact kernel_int μ y

omit [DecidableEq ι] in
theorem M_pos (μ:Measure X)[IsProbabilityMeasure μ](y t:X):0<vectorMoment (posterior μ 1 y) [] t:=by
  let _:=tilted_probability μ y
  have he:=integrable_weight_exp _ (radial μ y) t []
  simp only [wordMomentWeight,List.map_nil,List.prod_nil,one_mul] at he
  simpa only [vectorMoment,wordMomentWeight,List.map_nil,List.prod_nil,one_mul] using integral_exp_pos he

#print axioms radial
#print axioms shift
#print axioms tilted_probability
#print axioms M_pos
end
end ColdStartV13.VisitGainTimeHeatTiltCore
