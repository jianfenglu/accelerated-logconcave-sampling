import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatFlowVelocity

/-! # Genuine time-continuity of the heat probability-flow field
The short-time score estimate uses the actual posterior radial moment,
not a formal boundary value or a Gaussian-density limit assumption. -/
namespace ColdStartV13.HeatFlowVelocityTime
open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation
open ColdStartV13.HeatFlowVelocity ColdStartV13.HeatPosteriorScoreMean ColdStartV13.HeatMixedJets
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherZeroGibbs
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

open Lean Elab Term Meta in
local elab "time_checked_private%" ns:ident nm:ident : term => do
  let mod := `ColdStartV13 ++ ns.getId
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

omit [Nontrivial E] in
theorem heat_score_initial_bound {U : E → ℝ} (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ (Set.univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y e : E) :
    |fderiv ℝ (heatPotential (gibbs U) t) y e-fderiv ℝ U y e| ≤
      (L:ℝ)*‖e‖*Real.sqrt (2*t*(Module.finrank ℝ E : ℝ)+t^2*‖fderiv ℝ U y‖^2) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let P := HeatEquation.posterior (gibbs U) t y
  let C := 2*t*(Module.finrank ℝ E : ℝ)+t^2*‖fderiv ℝ U y‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsc : StrongConvexOn (univ : Set E) 0 U := by
    rw [strongConvexOn_iff_convex]
    simpa using hconv
  have hmono := monotone_fderiv_of_strongConvexOn (by norm_num : 0 ≤ (0:ℝ)) hU hsc
  have hr := posterior_radial_second_le hU hLip hmono hi ht y
  obtain ⟨hP,hX,_,_⟩ := (time_checked_private% HeatTail posterior_moments) (gibbs U) ht y
  let : IsProbabilityMeasure P := hP
  have hD : MemLp (fun x : E => ‖x-y‖) 2 P := (hX.sub (memLp_const y)).norm
  change (∫ x, ‖x-y‖^2 ∂P) ≤ C at hr
  have hD1 : Integrable (fun x => ‖x-y‖) P := hD.integrable (by norm_num)
  have hv := variance_nonneg (fun x => ‖x-y‖) P
  rw [variance_eq_sub hD] at hv
  change 0 ≤ (∫ x, ‖x-y‖^2 ∂P)-(∫ x, ‖x-y‖ ∂P)^2 at hv
  have hroot : (∫ x, ‖x-y‖ ∂P) ≤ Real.sqrt C := by
    apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
    rw [← pow_two,← pow_two,Real.sq_sqrt hC]
    linarith only [hv, hr]
  have hd := gaussian_logScore_eq_posterior_mean hU hLip hi ht y e
  change fderiv ℝ (fun z => Real.log (density (gibbs U) t z)) y e =
    (∫ x, -fderiv ℝ U x e ∂P) at hd
  have hS := (time_checked_private% HeatPosteriorScoreMean posterior_primal_score_memLp) hLip hi ht y
  have hSI : Integrable (fun x => fderiv ℝ U x e) P :=
    (hS.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ e)).integrable (by norm_num)
  change _ = ∫ x, (-(fun z => fderiv ℝ U z e)) x ∂P at hd
  simp only [Pi.neg_apply,integral_neg] at hd
  have hh : fderiv ℝ (heatPotential (gibbs U) t) y e = ∫ x, fderiv ℝ U x e ∂P := by
    rw [show heatPotential (gibbs U) t = -(fun z => Real.log (density (gibbs U) t z)) by rfl,
      fderiv_neg,neg_apply,hd,neg_neg]
  rw [hh, ← show (∫ _ : E, fderiv ℝ U y e ∂P) = fderiv ℝ U y e by simp,
    ← integral_sub hSI (integrable_const _)]
  have hb (x : E) : ‖fderiv ℝ U x e-fderiv ℝ U y e‖ ≤ (L:ℝ)*‖e‖*‖x-y‖ := by
    rw [← sub_apply]
    have h := (hLip.dist_le_mul x y)
    rw [dist_eq_norm,dist_eq_norm] at h
    exact (((fderiv ℝ U x-fderiv ℝ U y).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans_eq (by ring)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hD1.const_mul ((L:ℝ)*‖e‖))
    (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hroot (by positivity)

omit [Nontrivial E] in
theorem heatVelocity_time_continuousOn {U : E → ℝ} (hU : Differentiable ℝ U)
    (hconv : ConvexOn ℝ (Set.univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) (y : E) :
    ContinuousOn (fun t => heatVelocity U t y) (Ici 0) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let F (t : ℝ) := if 0 < t then fderiv ℝ (heatPotential (gibbs U) t) y else fderiv ℝ U y
  have hF : ContinuousOn F (Ici 0) := by
    rw [continuousOn_clm_apply]
    intro e t ht
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | htp
    · have heq : Ici (0:ℝ) \ {(0:ℝ)} = Ioi 0 := by
        ext x
        simp only [Set.mem_sdiff,mem_Ici,mem_singleton_iff,mem_Ioi]
        exact ⟨fun h => lt_of_le_of_ne h.1 (fun he => h.2 he.symm),fun h => ⟨h.le,h.ne'⟩⟩
      rw [← continuousWithinAt_sdiff_self, heq]
      change Tendsto (fun s => F s e) (𝓝[>] 0) (𝓝 (F 0 e))
      have hF0 : F 0 = fderiv ℝ U y := by simp [F]
      rw [hF0,tendsto_iff_dist_tendsto_zero]
      have hEv : ∀ᶠ s in 𝓝[>] (0:ℝ), dist (F s e) (fderiv ℝ U y e) ≤
          (L:ℝ)*‖e‖*Real.sqrt (2*s*(Module.finrank ℝ E : ℝ)+s^2*‖fderiv ℝ U y‖^2) := by
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
        have hs0 : 0 < s := hs
        rw [Real.dist_eq]
        simpa only [F,ite_eq_left hs0] using heat_score_initial_bound hU hconv hLip hi hs0 y e
      have hlim : Tendsto (fun s : ℝ => (L:ℝ)*‖e‖*Real.sqrt
          (2*s*(Module.finrank ℝ E : ℝ)+s^2*‖fderiv ℝ U y‖^2)) (𝓝[>] 0) (𝓝 0) := by
        let G (s : ℝ) := (L:ℝ)*‖e‖*Real.sqrt (2*s*(Module.finrank ℝ E : ℝ)+s^2*‖fderiv ℝ U y‖^2)
        have hc : Continuous G := by unfold G; fun_prop
        have hh : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hc.continuousAt.continuousWithinAt
        simpa only [G,mul_zero,zero_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0),
          zero_add,Real.sqrt_zero] using hh
      exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hEv hlim
    · apply ContinuousAt.continuousWithinAt
      have h := ((log_density_directional_time_hasDerivAt (gibbs U) htp y e).neg).continuousAt
      refine h.congr ?_
      filter_upwards [Ioi_mem_nhds htp] with s hs
      have hs0 : 0 < s := hs
      simp only [F,ite_eq_left hs0,directional,Pi.neg_apply]
      rw [show heatPotential (gibbs U) s =
        -(fun z => Real.log (density (gibbs U) s z)) by rfl, fderiv_neg,neg_apply]
  have H : (fun t => heatVelocity U t y) = fun t => (1/2:ℝ) • (toDual ℝ E).symm (F t) := by
    funext t
    by_cases ht : 0 < t <;> simp [heatVelocity,F,ht,gradient]
  rw [H]
  exact ((toDual ℝ E).symm.continuous.comp_continuousOn hF).const_smul _

end
end ColdStartV13.HeatFlowVelocityTime

#assert_standard_axioms ColdStartV13.HeatFlowVelocityTime.heat_score_initial_bound
#assert_standard_axioms ColdStartV13.HeatFlowVelocityTime.heatVelocity_time_continuousOn
