import ColdStartV13.HeatPosteriorScoreMean
import ColdStartV13.ModerateInitializationMoments

namespace ColdStartV13.VisitPosteriorDecoderMoment
open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.GibbsCurvature
open ColdStartV13.HeatPosteriorScoreMean
open ColdStartV13.RelativeDeBruijn
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open private posterior_moments from ColdStartV13.HeatTail
open private posterior_primal_score_memLp from ColdStartV13.HeatPosteriorScoreMean

/-- Sharp uncentered second moment: posterior bias squared plus at most t d.
This supplies the distinct posterior draw at the actual decoder comparison leaf. -/
theorem posterior_second_bias_dimension {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hmono : ∀ x y, 0 ≤ (fderiv ℝ U x-fderiv ℝ U y) (x-y))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y : E) :
    let P := posterior (gibbs U) t y
    (∫ x, ‖x-y‖^2 ∂P) ≤ t*(Module.finrank ℝ E : ℝ)+
      t^2*‖fderiv ℝ (potential (gibbs U) t) y‖^2 := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let P := posterior (gibbs U) t y
  obtain ⟨hP,hX,hM,_⟩ := posterior_moments (gibbs U) ht y
  let : IsProbabilityMeasure P := hP
  let m : E := ∫ x, x ∂P
  let v := m-y
  have hNeg : y-(∫ x, x ∂P) = -v := (neg_sub m y).symm
  let D := fderiv ℝ U
  have hD : MemLp D 2 P := posterior_primal_score_memLp hLip hi ht y
  have hInt (z : E) : Integrable (fun x => D x (x-z)) P := by
    have hXm := hX.sub (memLp_const z)
    exact (hD.norm.integrable_mul hXm.norm).mono'
      (hLip.continuous.clm_apply (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => (D x).le_opNorm (x-z))
  have hxI : Integrable (fun x : E => x) P := hX.integrable (by norm_num)
  have hConst : Integrable (fun x => D m (x-m)) P :=
    (D m).integrable_comp (hxI.sub (integrable_const m))
  have hCenter : 0 ≤ ∫ x, D x (x-m) ∂P := by
    have hC := (D m).integral_comp_comm (hxI.sub (integrable_const m))
    change (∫ x, D m (x-m) ∂P) = D m (∫ x, x-m ∂P) at hC
    rw [integral_sub hxI (integrable_const m),integral_const,probReal_univ,one_smul] at hC
    change (∫ x, D m (x-m) ∂P) = D m (m-m) at hC
    rw [sub_self,map_zero] at hC
    rw [← hC]
    exact integral_mono hConst (hInt m) (fun x => sub_nonneg.mp (by simpa only [sub_apply] using hmono x m))
  have hDv : Integrable (fun x => D x v) P :=
    (hD.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)).integrable (by norm_num)
  have hI : (∫ x, D x v ∂P) = -(‖v‖^2/t) := by
    have h := gaussian_logScore_eq_posterior_mean hU hLip hi ht y v
    have he : (fun y => Real.log (density (gibbs U) t y)) =
        -(potential (gibbs U) t) := funext fun y => (neg_neg _).symm
    rw [he] at h
    change fderiv ℝ (-(potential (gibbs U) t)) y v = ∫ x, -D x v ∂P at h
    rw [fderiv_neg, neg_apply, integral_neg, neg_inj] at h
    rw [← h,hM,hNeg]
    change inner ℝ (-v) v / t = -(‖v‖^2/t)
    rw [inner_neg_left,real_inner_self_eq_norm_sq,neg_div]
  have hSplit : (fun x : E => D x (x-y)) = (fun x => D x (x-m)+D x v) := by
    funext x
    rw [← (D x).map_add]
    congr 1
    dsimp [v]
    abel
  have hSt := posterior_radial_stein hU hLip hi ht y
  change t⁻¹*(∫ x, ‖x-y‖^2 ∂P)+(∫ x, D x (x-y) ∂P) = _ at hSt
  rw [hSplit,integral_add (hInt m) hDv,hI] at hSt
  have hB : (∫ x, ‖x-y‖^2 ∂P) ≤ t*(Module.finrank ℝ E : ℝ)+‖v‖^2 := by
    have h := congrArg (t * ·) hSt
    field_simp [ht.ne'] at h
    nlinarith only [h,mul_nonneg ht.le hCenter]
  change (∫ x, ‖x-y‖^2 ∂P) ≤ _
  refine hB.trans (add_le_add_right ?_ _)
  have hv : ‖v‖ ≤ t*‖fderiv ℝ (potential (gibbs U) t) y‖ := by
    by_cases hz : ‖v‖ = 0
    · rw [hz]
      positivity
    have hOp := (fderiv ℝ (potential (gibbs U) t) y).le_opNorm v
    rw [hM,hNeg] at hOp
    change ‖inner ℝ (-v) v / t‖ ≤ _ at hOp
    rw [inner_neg_left,real_inner_self_eq_norm_sq,neg_div,norm_neg,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at hOp
    have hh := (div_le_iff₀ ht).1 hOp
    have hpos := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hz)
    exact (le_of_mul_le_mul_right (by nlinarith only [hh]) hpos)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

/-- The exact radius-scale RMS bound in the point-query accuracy proof. -/
theorem posterior_decoder_leaf_rms {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hmono : ∀ x y, 0 ≤ (fderiv ℝ U x-fderiv ℝ U y) (x-y))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y : E) :
    let P := posterior (gibbs U) (r^2) y
    MemLp (fun x => x-y) 2 P ∧
      √(∫ x, ‖x-y‖^2 ∂P) ≤ r*√(Module.finrank ℝ E : ℝ)+
        r^2*‖fderiv ℝ (potential (gibbs U) (r^2)) y‖ := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  obtain ⟨hP,hX,_,_⟩ := posterior_moments (gibbs U) (sq_pos_of_pos hr) y
  let : IsProbabilityMeasure (posterior (gibbs U) (r^2) y) := hP
  refine ⟨hX.sub (memLp_const y),?_⟩
  have hb := posterior_second_bias_dimension hU hLip hmono hi (sq_pos_of_pos hr) y
  apply (Real.sqrt_le_left (by positivity)).2
  refine hb.trans ?_
  have hd : (√(Module.finrank ℝ E : ℝ))^2 = Module.finrank ℝ E :=
    Real.sq_sqrt (by positivity)
  have hprod : 0 ≤ r*√(Module.finrank ℝ E : ℝ)*
      (r^2*‖fderiv ℝ (potential (gibbs U) (r^2)) y‖) := by positivity
  rw [add_sq,mul_pow,mul_pow,hd]
  linarith only [hprod]


open private integrable_norm_le_rms from ColdStartV13.ModerateInitializationMoments

/-- L² cost of coupling a fixed terminal point and an actual posterior
draw. No independence assumption is needed at the fixed leaf. -/
theorem terminal_point_posterior_rms {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hmono : ∀ x y, 0 ≤ (fderiv ℝ U x-fderiv ℝ U y) (x-y))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y z : E) :
    let P := posterior (gibbs U) (r^2) y
    MemLp (fun x => x-z) 2 P ∧
      √(∫ x, ‖x-z‖^2 ∂P) ≤ ‖y-z‖ + (r*√(Module.finrank ℝ E : ℝ)+
        r^2*‖fderiv ℝ (potential (gibbs U) (r^2)) y‖) := by
  let P := posterior (gibbs U) (r^2) y
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  obtain ⟨hP,hX,_,_⟩ := posterior_moments (gibbs U) (sq_pos_of_pos hr) y
  let : IsProbabilityMeasure P := hP
  obtain ⟨hM,hY⟩ := posterior_decoder_leaf_rms hU hLip hmono hi hr y
  let b := ‖y-z‖
  let S := ∫ x, ‖x-y‖^2 ∂P
  have hZ := hX.sub (memLp_const z)
  have hIZ := (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ
  have hIY := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have hNY := hM.norm.integrable (by norm_num)
  have hb : 0 ≤ b := norm_nonneg _
  have hS : 0 ≤ S := integral_nonneg (fun _ => sq_nonneg _)
  have hSq : (∫ x, ‖x-z‖^2 ∂P) ≤ (b+√S)^2 := by
    have hJ : Integrable (fun x => ‖x-y‖^2 + 2*b*‖x-y‖) P :=
      hIY.add (hNY.const_mul _)
    have hh := integral_mono hIZ (hJ.add (integrable_const (b^2)))
      (fun x => by
        have hp : ‖x-z‖ ≤ ‖x-y‖+b := by
          rw [← sub_add_sub_cancel x y z]
          exact norm_add_le _ _
        have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
        change ‖x-z‖^2 ≤ ‖x-y‖^2+2*b*‖x-y‖+b^2
        nlinarith only [hp'])
    change (∫ x, ‖x-z‖^2 ∂P) ≤ ∫ x, (‖x-y‖^2 + 2*b*‖x-y‖)+b^2 ∂P at hh
    rw [integral_add hJ (integrable_const (b^2)),integral_add hIY (hNY.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at hh
    have hm := mul_le_mul_of_nonneg_left (integrable_norm_le_rms hM)
      (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hb)
    change 2*b*(∫ x, ‖x-y‖ ∂P) ≤ 2*b*√S at hm
    have he := Real.sq_sqrt hS
    change (∫ x, ‖x-z‖^2 ∂P) ≤ S + 2*b*(∫ x, ‖x-y‖ ∂P)+b^2 at hh
    nlinarith only [he,hm,hh]
  refine ⟨hZ,?_⟩
  have hR := (Real.sqrt_le_left (by positivity : 0 ≤ b+√S)).2 hSq
  exact hR.trans (add_le_add_right hY b)

end
end ColdStartV13.VisitPosteriorDecoderMoment
