import ColdStartV13.ModerateInitializationMoments
import ColdStartV13.HeatLogMoment
import ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
import ColdStartV13.StandardAxiomAudit

/-! The same Gibbs partition function is retained on both sides of the
initial position shear. Its cancellation prevents a false O(d) rather
than O(a d) bound when the target is very wide. -/
namespace ColdStartV13.V0106SeedHeatLog
open Set Filter MeasureTheory ProbabilityTheory Real
open GibbsCurvature HeatEquation ApproxLMCTransfer
open Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
theorem normalized (F : E→ℝ) (hc : Continuous F)
    (hi : Integrable (fun x=>exp (-F x)) volume) (y : E) {v : ℝ} (hv : 0<v) :
    density (gibbs F) v y * partition F =
      ∫z:E,exp (-F (y+sqrt v • z)) ∂stdGaussian E := by
  let g := fun z:E=>exp (-F z)
  let S := fun z:E=>sqrt v • z
  let D := fun z:E=>prefactor E v*weight v 0 z
  have hZ := partition_pos hc hi
  have hD : Measurable D := by unfold D weight;fun_prop
  have h0 (z:E) : 0≤D z := by unfold D prefactor weight;positivity
  have hvol : (stdGaussian E).map S=volume.withDensity (fun z=>((D z).toNNReal : ℝ≥0∞)) := by
    simpa only [S,D,weight,prefactor,sub_zero,ENNReal.ofReal] using
      map_sqrt_smul_stdGaussian_eq_withDensity (E:=E) v hv
  have hS : Measurable S := measurable_id.const_smul _
  have hg : Measurable (fun z:E=>g (y+z)) := (Real.measurable_exp.comp hc.measurable.neg).comp
    (measurable_const.add measurable_id)
  have hkernel : (∫z:E,g (y+S z) ∂stdGaussian E)=∫z:E,D z*g (y+z) ∂volume := by
    rw [←integral_map hS.aemeasurable hg.aestronglyMeasurable,hvol,
      integral_withDensity_eq_integral_smul hD.real_toNNReal]
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (h0 _),smul_eq_mul]
  have htrans : (∫z:E,D z*g (y+z) ∂volume)=∫z:E,D (z-y)*g z ∂volume := by
    rw [←integral_add_right_eq_self (fun z:E=>D (z-y)*g z) y]
    have e (x:E) : y+x-y=x := by abel
    simp only [add_comm _ y,e]
  change density (gibbs F) v y*partition F=∫z:E,g (y+S z) ∂stdGaussian E
  rw [hkernel,htrans]
  unfold density normalizer gibbs
  rw [integral_tilted]
  change (prefactor E v*(∫z:E,(g z/partition F)*weight v y z ∂volume))*partition F=_
  have h1 (z:E) : g z/partition F*weight v y z=(g z*weight v y z)/partition F := by ring
  simp_rw [h1,integral_div]
  rw [mul_assoc,div_mul_cancel₀ _ hZ.ne',←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold D weight
  rw [sub_zero];ring

omit [CompleteSpace E] in
theorem sandwich {F : E→ℝ} (hc : Continuous F) (hi : Integrable (fun x=>exp (-F x)) volume)
    {a : ℝ} (ha : 0≤a) (h0 : ∀x,0≤F x) (hU : ∀x,F x≤a*‖x‖^2/2)
    (y : E) {v : ℝ} (hv : 0<v) :
    -log (partition F)-a*(‖y‖^2+v*(Module.finrank ℝ E:ℝ))≤log (density (gibbs F) v y) ∧
      log (density (gibbs F) v y)≤-log (partition F) := by
  let D : ℝ := Module.finrank ℝ E
  let T := fun z:E=>y+sqrt v • z
  let w := fun z:E=>F (T z)
  let B := fun z:E=>a*(‖y‖^2+v*‖z‖^2)
  have hZ := partition_pos hc hi
  have hT : Continuous T := continuous_const.add (continuous_id.const_smul _)
  have hw : Continuous w := hc.comp hT
  have hB (z:E) : w z≤B z := by
    have hn := norm_add_le y (sqrt v • z)
    rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)] at hn
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
    have hsq : ‖T z‖^2≤2*(‖y‖^2+v*‖z‖^2) := by
      dsimp [T]
      nlinarith only [hs,sq_nonneg (‖y‖-sqrt v*‖z‖),congrArg (fun u:ℝ=>u*‖z‖^2) (sq_sqrt hv.le)]
    have hb := mul_le_mul_of_nonneg_left hsq ha
    change F (T z)≤a*(‖y‖^2+v*‖z‖^2)
    linarith only [hU (T z),hb]
  obtain ⟨hn,hD⟩ := stdGaussian_squared_norm (E:=E)
  have hk : Integrable (fun z:E=>v*‖z‖^2) (stdGaussian E) := hn.const_mul v
  have hBi : Integrable B (stdGaussian E) := ((integrable_const (‖y‖^2)).add hk).const_mul a
  have hwi : Integrable w (stdGaussian E) := hBi.mono' hw.measurable.aestronglyMeasurable
    (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (h0 _)];exact hB z)
  have he1 (z:E) : exp (-w z)≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (h0 _))
  have heI : Integrable (fun z=>exp (-w z)) (stdGaussian E) := (integrable_const (1:ℝ)).mono'
    (Real.continuous_exp.comp hw.neg).measurable.aestronglyMeasurable (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (exp_nonneg _)];exact he1 z)
  have hJ := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun z:E=>Set.mem_univ (-w z))) hwi.neg heI
  have he := normalized F hc hi y hv
  change density (gibbs F) v y * partition F=∫z:E,exp (-w z) ∂stdGaussian E at he
  have hW := integral_mono hwi hBi hB
  change _≤∫z:E,a*(‖y‖^2+v*‖z‖^2) ∂stdGaussian E at hW
  rw [integral_const_mul,integral_add (integrable_const _) hk,integral_const_mul,
    integral_const,probReal_univ,one_smul,hD] at hW
  have hsmall : (∫z:E,exp (-w z) ∂stdGaussian E)≤1 := (integral_mono heI (integrable_const 1) he1).trans_eq (by simp)
  change exp (∫z:E,-w z ∂stdGaussian E)≤∫z:E,exp (-w z) ∂stdGaussian E at hJ
  rw [integral_neg,←he] at hJ
  rw [←he] at hsmall
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hi
  have hp := (gaussian_density_contDiff_pos (gibbs F) hv).2 y
  have h₁ := log_le_log (exp_pos _) hJ
  have h₂ := log_le_log (mul_pos hp hZ) hsmall
  rw [log_exp,log_mul hp.ne' hZ.ne'] at h₁
  rw [log_mul hp.ne' hZ.ne',log_one] at h₂
  constructor <;> linarith

end
end ColdStartV13.V0106SeedHeatLog
#assert_standard_axioms ColdStartV13.V0106SeedHeatLog.sandwich
