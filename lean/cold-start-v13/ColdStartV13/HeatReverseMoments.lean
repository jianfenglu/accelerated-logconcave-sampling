import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatReverseTheorem
import ColdStartV13.ConvexGibbsSecondMoment
import ColdStartV13.GibbsTransportAllLaws

/-! Eliminate the finite-second-moment premises from reverse heat.
Finite joint entropy controls the Gaussian displacement; the prescribed
second marginal then controls the first position. -/
namespace ColdStartV13.HeatReverseMoments
open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.BoundedBackwardHeat
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsTransportAllLaws
open ColdStartV13.HeatReverseDual ColdStartV13.HeatReverseTheorem ColdStartV13.ConvexGibbsSecondMoment
open ColdStartV13.TransportFromLSI
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianVariance (t : ℝ) : Measure E :=
  (stdGaussian E).map (fun z : E => Real.sqrt t • z)

instance (t : ℝ) : IsProbabilityMeasure (gaussianVariance (E:=E) t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem gaussianVariance_exp_quad {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E => Real.exp (‖x‖^2/(4*t))) (gaussianVariance t) := by
  unfold gaussianVariance
  rw [map_sqrt_smul_stdGaussian_eq_withDensity t ht]
  have hpf : 0 < prefactor E (2*t) := by unfold prefactor; positivity
  have hpf' : 0 ≤ prefactor E t := by unfold prefactor; positivity
  let w := fun x : E => ENNReal.ofReal (prefactor E t*Real.exp (-‖x‖^2/(2*t)))
  change Integrable _ ((volume : Measure E).withDensity w)
  have hw : Measurable w := by unfold w; fun_prop
  rw [integrable_withDensity_iff_integrable_smul₀' hw.aemeasurable
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have he (x : E) : (w x).toReal • Real.exp (‖x‖^2/(4*t)) =
      (prefactor E t/prefactor E (2*t))*density (.dirac (0:E)) (2*t) x := by
    rw [density_dirac_heat]
    unfold w weight
    rw [zero_sub,norm_neg,ENNReal.toReal_ofReal (mul_nonneg hpf' (Real.exp_pos _).le),smul_eq_mul,mul_assoc,← Real.exp_add]
    have h : -‖x‖^2/(2*t)+‖x‖^2/(4*t) = -‖x‖^2/(2*(2*t)) := by field_simp; ring
    rw [h,← mul_assoc (prefactor E t / prefactor E (2*t)) (prefactor E (2*t)),div_mul_cancel₀ _ hpf.ne']
  simp_rw [he]
  exact (density_integrable_volume (.dirac (0:E)) (show 0 < 2*t by positivity)).const_mul _

theorem gaussianVariance_second_moment {t : ℝ} (ht : 0 < t) :
    MemLp (fun x : E => x) 2 (gaussianVariance t) := by
  apply numerator_memLp_two_of_entropy_exp_moment
    (gaussianVariance t) (gaussianVariance t)
    (by rw [klDiv_self]; exact ENNReal.zero_ne_top)
    (show 0 < (4*t)⁻¹ by positivity) (0:E)
  refine (gaussianVariance_exp_quad ht).congr (Filter.Eventually.of_forall fun x => ?_)
  change Real.exp (‖x‖^2/(4*t)) = Real.exp ((4*t)⁻¹*‖x-0‖^2)
  rw [sub_zero,div_eq_inv_mul]

theorem heatLaw_second_moment_of (ρ : Measure E) [IsProbabilityMeasure ρ]
    (hρ : MemLp (fun x : E => x) 2 ρ) {t : ℝ} (_ht : 0 < t) :
    MemLp (fun x : E => x) 2 (heatLaw ρ t) := by
  have hγ : MemLp (fun x : E => x) 2 (stdGaussian E) := by
    simpa only [gaussianVariance,Real.sqrt_one,one_smul,Measure.map_id'] using
      (gaussianVariance_second_moment (E:=E) zero_lt_one)
  unfold heatLaw
  let Z := fun z : E×E => z.1+Real.sqrt t • z.2
  have hm : Measurable Z := by unfold Z; fun_prop
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hm.aemeasurable).mpr
    ((hρ.comp_fst (stdGaussian E)).add ((hγ.comp_snd ρ).const_smul (Real.sqrt t)))

theorem heatReferenceJoint_displacement (ρ : Measure E) [IsProbabilityMeasure ρ] (t : ℝ) :
    Measure.map (fun z : E×E => z.2-z.1) (heatReferenceJoint ρ t) = gaussianVariance t := by
  unfold heatReferenceJoint gaussianVariance
  have hZ : Measurable (fun z : E×E => (z.1,z.1+Real.sqrt t • z.2)) := by fun_prop
  have hD : Measurable (fun z : E×E => z.2-z.1) := by fun_prop
  have hS : Measurable (fun z : E => Real.sqrt t • z) := by fun_prop
  rw [Measure.map_map hD hZ,show ((fun z : E×E => z.2-z.1) ∘
      (fun z : E×E => (z.1,z.1+Real.sqrt t • z.2))) =
      ((fun z : E => Real.sqrt t • z) ∘ Prod.snd) from funext fun z => by
        simp only [Function.comp_apply,add_sub_cancel_left]]
  rw [← Measure.map_map hS measurable_snd,← Measure.snd,Measure.snd_prod]

theorem reverseHeat_first_marginal_second_moment (ρ : Measure E) [IsProbabilityMeasure ρ]
    (hρ : MemLp (fun x : E => x) 2 ρ) {t : ℝ} (ht : 0 < t)
    (Q : Measure (E×E)) [IsProbabilityMeasure Q] (hsnd : Q.snd = heatLaw ρ t)
    (hfin : klDiv Q (heatReferenceJoint ρ t) ≠ ⊤) :
    MemLp (fun x : E => x) 2 Q.fst := by
  let D := fun z : E×E => z.2-z.1
  let p := Q.map D
  have hDm : Measurable D := by unfold D; fun_prop
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hDm.aemeasurable).mpr inferInstance
  have hf := klDiv_map_le Q (heatReferenceJoint ρ t) hDm
  rw [heatReferenceJoint_displacement] at hf
  have h2 : MemLp (id : E → E) 2 p := by
    apply numerator_memLp_two_of_entropy_exp_moment p (gaussianVariance t)
      (ne_top_of_le_ne_top hfin hf) (show 0 < (4*t)⁻¹ by positivity) (0:E)
    simp_rw [sub_zero,mul_comm ((4*t)⁻¹),← div_eq_mul_inv]
    exact gaussianVariance_exp_quad ht
  have h2' : MemLp D 2 Q :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hDm.aemeasurable).mp h2
  have hs : MemLp (id : E → E) 2 Q.snd := by rw [hsnd]; exact heatLaw_second_moment_of ρ hρ ht
  have hs' : MemLp (Prod.snd : E×E → E) 2 Q :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_snd.aemeasurable).mp hs
  have hF : MemLp (Prod.fst : E×E → E) 2 Q := by
    simpa only [D,Pi.sub_def,sub_sub_cancel] using hs'.sub h2'
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_fst.aemeasurable).mpr hF

/-- Full manuscript Eq. (reverse-heat), with actual Gaussian transition
joint `ρ(dz) γ_t(dy-z)` and only the prescribed final marginal. The
first marginal is arbitrary; no finite moment or entropy assumption is
required. -/
theorem reverseHeat_gibbs {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (Q : Measure (E×E)) [IsProbabilityMeasure Q]
    (hsnd : Q.snd = heatLaw (gibbs U) t) :
    ENNReal.ofReal t⁻¹ * primalHalfW2Sq Q.fst (gibbs U) + klDiv Q.fst (gibbs U)/2 ≤
      klDiv Q (heatReferenceJoint (gibbs U) t) := by
  by_cases hfin : klDiv Q (heatReferenceJoint (gibbs U) t) = ⊤
  · rw [hfin]
    exact le_top
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  have hρ := convex_gibbs_second_moment hU.continuous hconv hi
  have hp := reverseHeat_first_marginal_second_moment (gibbs U) hρ ht Q hsnd hfin
  exact reverseHeat_gibbs_of_second_moments hU hconv hLip hi Q.fst hp hρ ht Q rfl hsnd

end
end ColdStartV13.HeatReverseMoments

#assert_standard_axioms ColdStartV13.HeatReverseMoments.heatReferenceJoint_displacement
#print axioms ColdStartV13.HeatReverseMoments.heatReferenceJoint_displacement
#assert_standard_axioms ColdStartV13.HeatReverseMoments.reverseHeat_first_marginal_second_moment
#print axioms ColdStartV13.HeatReverseMoments.reverseHeat_first_marginal_second_moment
#assert_standard_axioms ColdStartV13.HeatReverseMoments.reverseHeat_gibbs
#print axioms ColdStartV13.HeatReverseMoments.reverseHeat_gibbs
