import ColdStartV13.VisitPostChartTaggedFourth
namespace ColdStartV13.VisitPostChartWhitening
open MeasureTheory ProbabilityTheory WithLp Set Filter InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitObservedPhaseDensityEnvelope ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.VisitPostChartActualPhaseFourth ColdStartV13.VisitRefreshedJointFourth
open ColdStartV13.VisitPostChartFourthTransport
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
def diagCap (ξ : ℝ) := 2*(64+(1+ξ)/ξ)
theorem cap_pos {ξ:ℝ} (hξ:0<ξ) : 0≤diagCap ξ := by unfold diagCap;positivity

theorem diagonal {b ξ β:ℝ} (hb:(1/64:ℝ)≤b) (hξ:0<ξ) (hβ:0≤β) (hβ1:β≤1) (z:X×X) :
    let η:=Real.sqrt (1-β^2/(1+ξ))
    ‖observedWhite b η z‖≤diagCap ξ*‖z‖ := by
  intro η
  have hb₀ : 0<b := by linarith
  have hb1 : b⁻¹≤64 := (inv_anti₀ (by norm_num:(0:ℝ)<1/64) hb).trans_eq (by norm_num)
  have hη : 0<η := (physical_observation_variance hξ hβ hβ1).1
  have hη2 : η^2=1-β^2/(1+ξ) := Real.sq_sqrt (Real.sqrt_pos.mp hη).le
  have hD : 0<1+ξ := by positivity
  have hsq := pow_le_pow_left₀ hβ hβ1 2
  have he1 : η≤1 := by nlinarith [div_nonneg (sq_nonneg β) hD.le]
  have he2 : ξ/(1+ξ)≤η := by
    have he3 : ξ/(1+ξ)≤η^2 := by
      rw [hη2]; apply (le_sub_iff_add_le).2
      rw [←add_div];exact (div_le_one hD).2 (by nlinarith)
    exact he3.trans (by nlinarith only [he1,hη,mul_nonneg hη.le (sub_nonneg.mpr he1)])
  have he3 : η⁻¹≤(1+ξ)/ξ := (inv_anti₀ (div_pos hξ hD) he2).trans_eq (by rw [inv_div])
  have hM : max (‖b⁻¹ • z.1‖) (‖η⁻¹ • z.2‖) ≤ (64+(1+ξ)/ξ)*‖z‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb₀.le),abs_of_nonneg (inv_nonneg.mpr hη.le)]
    apply max_le
    · exact mul_le_mul (hb1.trans (le_add_of_nonneg_right (div_nonneg hD.le hξ.le))) (norm_fst_le z) (norm_nonneg _) (by positivity)
    · exact mul_le_mul (he3.trans (le_add_of_nonneg_left (by norm_num))) (norm_snd_le z) (norm_nonneg _) (by positivity)
  exact (toLp_bound (b⁻¹ • z.1,η⁻¹ • z.2)).trans ((mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ)≤2)).trans_eq (by unfold diagCap;ring))

theorem joint_gaussian (d : ℕ) :
    (∫⁻y:Joint (Space d),ENNReal.ofReal (‖y‖^4) ∂stdGaussian (Joint (Space d)))≤
      ENNReal.ofReal (4*(d:ℝ)^2*scalarGaussianFourth) := by
  let E := Space d
  let γ := stdGaussian E
  rw [←stdGaussian_product_toL2,lintegral_map (by fun_prop) (WithLp.measurable_toLp 2 (E×E))]
  have hF : Measurable (fun z:E=>ENNReal.ofReal (‖z‖^4)) := by fun_prop
  let F := fun z:E=>ENNReal.ofReal (‖z‖^4)
  have hI : Integrable (fun z:E=>‖z‖^4) γ := (IsGaussian.memLp_id γ 4 (by norm_num)).integrable_norm_pow (p:=4) (by norm_num)
  have hG : (∫⁻z,F z ∂γ)≤ENNReal.ofReal ((d:ℝ)^2*scalarGaussianFourth) := by
    dsimp only [F];rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun y=>by positivity))]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Fintype.card_fin] using stdGaussian_fourth_dim_bound (I:=Fin d))
  have h0 : (0:ℝ)≤(d:ℝ)^2*scalarGaussianFourth := mul_nonneg (sq_nonneg _) scalarGaussianFourth_nonneg
  calc
    _ ≤ ∫⁻z:E×E,(2:ℝ≥0∞)*(F z.1+F z.2) ∂γ.prod γ := by
      apply lintegral_mono;intro z
      have h := ENNReal.ofReal_le_ofReal (pair_fourth_le z.1 z.2)
      simpa only [F,ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2),ENNReal.ofReal_add (pow_nonneg (norm_nonneg z.1) 4) (pow_nonneg (norm_nonneg z.2) 4),ENNReal.ofReal_ofNat] using h
    _ = 2*((∫⁻z,F z ∂γ)+(∫⁻z,F z ∂γ)) := by
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (f:=fun z:E×E=>F z.1) (g:=fun z=>F z.2) (hF.comp measurable_fst),
        (measurePreserving_fst (μ:=γ) (ν:=γ)).lintegral_comp hF,(measurePreserving_snd (μ:=γ) (ν:=γ)).lintegral_comp hF]
    _ ≤ _ := by
      refine (mul_le_mul_right (add_le_add hG hG) 2).trans_eq ?_
      rw [←ENNReal.ofReal_add h0 h0,←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2)]
      congr 1;ring
end
end ColdStartV13.VisitPostChartWhitening
#print axioms ColdStartV13.VisitPostChartWhitening.diagonal
#print axioms ColdStartV13.VisitPostChartWhitening.joint_gaussian

