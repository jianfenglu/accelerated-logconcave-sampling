import ColdStartV13.HeatTail
import Mathlib.Analysis.Convex.Integral

/-! A prior-independent absolute log-density bound from the actual
second moment. This is convenient for integrating endpoint log ratios
over arbitrary jointly measurable choices of couplings. -/
namespace ColdStartV13.HeatLogMoment
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.HeatTail ColdStartV13.HeatEquation
open Lean Elab Term Meta in
local elab "heat_log_atom%" nm:ident : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heat_log_density_bound_second (p : Measure E) [IsProbabilityMeasure p]
    (hP : MemLp (id : E→E) 2 p) {a v b : ℝ} (ha : 0<a) (hav : a≤v) (hvb : v≤b)
    (y : E) :
    |Real.log (density p v y)| ≤ |Real.log (prefactor E a)|+|Real.log (prefactor E b)|+
        ((∫ x, ‖x‖^2 ∂p)+‖y‖^2)/a := by
  have hv := lt_of_lt_of_le ha hav
  have hb := lt_of_lt_of_le hv hvb
  let f : E→ℝ := fun x => -(‖x-y‖^2)/(2*v)
  have hX : Integrable (fun x : E => ‖x‖^2) p := hP.integrable_norm_pow' (p:=2)
  have hY : Integrable (fun x : E => ‖x-y‖^2) p :=
    (hP.sub (memLp_const y)).integrable_norm_pow' (p:=2)
  have hf : Integrable f p := hY.neg.div_const _
  have hW : Integrable (fun x => Real.exp (f x)) p := (heat_log_atom% integrable_weight') p hv y
  have hJ0 := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun _ => Set.mem_univ (f _))) hf hW
  have hJ : Real.exp (∫ x, f x ∂p) ≤ normalizer p v y := hJ0
  have hSmall := Real.log_le_log ((gaussian_density_contDiff_pos p hv).2 y)
    ((heat_log_atom% density_upper) p ha hav y)
  have hp : 0 < prefactor E v := (heat_log_atom% prefactor_pos') hv
  have hp₂ : 0 < prefactor E b := (heat_log_atom% prefactor_pos') hb
  have hPrefB := Real.log_le_log hp₂ ((heat_log_atom% prefactor_anti') hv hvb :
    prefactor E b ≤ prefactor E v)
  have hLo := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp] at hLo
  have hNorm : 0 < normalizer p v y := (Real.exp_pos _).trans_le hJ
  have hLow : Real.log (prefactor E b)+(∫ x, f x ∂p) ≤ Real.log (density p v y) := by
    rw [density,Real.log_mul hp.ne' hNorm.ne']
    exact add_le_add hPrefB hLo
  have hPoint (x : E) : -(‖x‖^2+‖y‖^2)/a ≤ f x := by
    have hx : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      nlinarith only [sq_nonneg (‖x‖-‖y‖)]
    unfold f
    rw [neg_div,neg_div,neg_le_neg_iff]
    refine (div_le_div_of_nonneg_right hx (by positivity)).trans ?_
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_left (by positivity) ha hav
  have hInt := integral_mono ((hX.add (integrable_const (‖y‖^2))).neg.div_const a) hf hPoint
  change (∫ x : E, -(‖x‖^2+‖y‖^2)/a ∂p) ≤ _ at hInt
  rw [integral_div,integral_neg,integral_add hX (integrable_const _),integral_const,
    probReal_univ,one_smul] at hInt
  rw [neg_div] at hInt
  apply abs_le.mpr
  constructor
  · linarith only [hLow,hInt,le_abs_self (Real.log (prefactor E a)),abs_nonneg (Real.log (prefactor E a)),
      neg_abs_le (Real.log (prefactor E b))]
  · have hF : 0 ≤ ((∫ x, ‖x‖^2 ∂p)+‖y‖^2)/a := by
      have hI : 0 ≤ ∫ x, ‖x‖^2 ∂p := integral_nonneg fun _ => sq_nonneg _
      positivity
    linarith only [hSmall,le_abs_self (Real.log (prefactor E a)),abs_nonneg (Real.log (prefactor E b)),hF]

end
end ColdStartV13.HeatLogMoment

