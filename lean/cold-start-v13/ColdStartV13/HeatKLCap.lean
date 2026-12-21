import ColdStartV13.ComparisonPositionTail
import ColdStartV13.SourcePlaneIntegrability
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Entropy of a Gaussian-smoothed position relative to a fixed smooth
Gibbs reference is bounded by its second moment and a variance floor.
In particular the constants do not depend on where the latent law puts
a positive mass ball. -/
namespace ColdStartV13.HeatKLCap
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.HeatTail ColdStartV13.HeatEquation ColdStartV13.HeatDensitySourceTail ColdStartV13.HeatEndpoint
open ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper
open ColdStartV13.ComparisonPositionTail ColdStartV13.SourcePlaneIntegrability
open Lean Elab Term Meta in
local elab "kl_cap_atom%" nm:ident : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heat_kl_le_second (p : Measure E) [IsProbabilityMeasure p]
    {a v : ℝ} (ha : 0 < a) (hav : a ≤ v) {V : E→ℝ}
    (hV : ContDiff ℝ 1 V) {L : NNReal} (hLip : LipschitzWith L (fderiv ℝ V))
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hP : MemLp (id : E→E) 2 (heatLaw p v)) :
    let K := ‖V 0‖+‖fderiv ℝ V 0‖+(L:ℝ)
    let R := |Real.log (prefactor E a)|+|Real.log (partition V)|+2*K
    (klDiv (heatLaw p v) (gibbs V) ≠ ⊤) ∧
    (klDiv (heatLaw p v) (gibbs V)).toReal ≤
      R + 2*K*(∫ x, ‖x‖^2 ∂heatLaw p v) := by
  intro K R
  let μ := heatLaw p v
  let U := HeatEquation.potential p v
  have hv := lt_of_lt_of_le ha hav
  let : IsProbabilityMeasure μ := isProbabilityMeasure_heatLaw p v
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  obtain ⟨hU,hIU,hUG⟩ := actual_heat_gibbs p hv
  have hZ : partition U = 1 := by
    have hE : (fun x => Real.exp (-U x)) = density p v := by
      funext x
      unfold U HeatEquation.potential
      rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos p hv).2 x)]
    unfold partition
    rw [hE,heat_density_integral_one p hv]
  have hAE := gibbsLogRatio_ae U V hU.continuous hIU hIV
  rw [hUG] at hAE
  have hSmall (x : E) : Real.log (density p v x) ≤ Real.log (prefactor E a) :=
    Real.log_le_log ((gaussian_density_contDiff_pos p hv).2 x) ((kl_cap_atom% density_upper) p ha hav x)
  obtain ⟨C,hC,hLog⟩ := log_density_le_growth p hv (le_refl v)
  have hM2 : Integrable (fun x : E => ‖x‖^2) μ := hP.integrable_norm_pow' (p:=2)
  have hM : Integrable (fun x : E => (1+‖x‖)^2) μ := by
    have h := (integrable_const (2:ℝ)).add (hM2.const_mul 2)
    refine h.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    change ‖(1+‖x‖)^2‖ ≤ 2+2*‖x‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (‖x‖-1)]
  have hVL : Integrable V μ :=
    (hM.const_mul K).mono' hV.continuous.aestronglyMeasurable
      (Eventually.of_forall (reference_potential_envelope hV hLip))
  have hUL : Integrable U μ := by
    refine (hM.const_mul C).mono' hU.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h := hLog v ⟨le_rfl,le_rfl⟩ x
    simpa only [U,HeatEquation.potential,Real.norm_eq_abs,abs_neg,ColdStartV13.HeatTail.growth2,
      ColdStartV13.HeatTail.growth1] using h
  have hIrep : Integrable (gibbsLogRatio U V) μ :=
    (hVL.sub hUL).add (integrable_const _)
  have hI : Integrable (llr μ (gibbs V)) μ := hIrep.congr hAE.symm
  have hAC : μ ≪ gibbs V := by
    change heatLaw p v ≪ gibbs V
    rw [← hUG]
    exact (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hIV)
  have hB (x : E) : gibbsLogRatio U V x ≤ R+2*K*‖x‖^2 := by
    have hx := (le_abs_self (V x)).trans (reference_potential_envelope hV hLip x)
    have hK : 0 ≤ K := by unfold K; positivity
    have hQ : K*(1+‖x‖)^2 ≤ K*(2+2*‖x‖^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖x‖-1)]) hK
    have hq := hx.trans hQ
    unfold gibbsLogRatio U R
    rw [hZ,Real.log_one,sub_zero]
    change V x - -Real.log (density p v x) + Real.log (partition V) ≤ _
    linarith only [hq,hSmall x,le_abs_self (Real.log (prefactor E a)),le_abs_self (Real.log (partition V))]
  refine ⟨klDiv_ne_top hAC hI,?_⟩
  rw [toReal_klDiv hAC hI,integral_congr_ae hAE,probReal_univ,probReal_univ,add_sub_cancel_right]
  have hBint := integral_mono hIrep ((integrable_const R).add (hM2.const_mul (2*K))) hB
  change _ ≤ ∫ x : E, R+2*K*‖x‖^2 ∂μ at hBint
  rwa [integral_add (integrable_const _) (hM2.const_mul _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at hBint

end
end ColdStartV13.HeatKLCap

