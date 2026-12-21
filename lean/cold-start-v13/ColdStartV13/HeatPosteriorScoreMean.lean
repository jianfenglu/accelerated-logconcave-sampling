import ColdStartV13.FisherHeatConsequences
import ColdStartV13.PosteriorMoments

/-!
# Actual Gaussian-posterior means of the initial Gibbs score

This analytic ingredient for the zero heat-time Fisher endpoint
requires only a differentiable potential with Lipschitz derivative.
The score is a literal Fréchet derivative, not a formal likelihood
representative.
-/

namespace ColdStartV13.HeatPosteriorScoreMean

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.GibbsCurvature
open ColdStartV13.RelativeDeBruijn
open scoped NNReal Topology ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "posterior_first_checked%" : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `posterior_moments))

open Lean Elab Term Meta in
local elab "lipschitzLp_checked%" : term => do
  let mod := `ColdStartV13.PosteriorMoments
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `lipschitz_memLp_of_id))

def posteriorPotential (U : E → ℝ) (t : ℝ) (y x : E) : ℝ :=
  U x + (t⁻¹/2)*‖x-y‖^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem posteriorPotential_hasFDerivAt {U : E → ℝ} (hU : Differentiable ℝ U)
    (t : ℝ) (y x : E) :
    HasFDerivAt (posteriorPotential U t y) (fderiv ℝ U x+t⁻¹ • innerSL ℝ (x-y)) x := by
  have h := (hU x).hasFDerivAt.add (((hasFDerivAt_id x).sub_const y).norm_sq.const_mul (t⁻¹/2))
  change HasFDerivAt (posteriorPotential U t y) _ x at h
  convert h using 1
  ext e
  simp only [add_apply,smul_apply,smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,id_eq]
  ring

theorem posteriorPotential_integrable {U : E → ℝ} (hU : Continuous U)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y : E) :
    Integrable (fun x => Real.exp (-posteriorPotential U t y x)) (volume : Measure E) := by
  have hc : Continuous (posteriorPotential U t y) := by unfold posteriorPotential; fun_prop
  refine hi.mono' (Real.continuous_exp.comp hc.neg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  unfold posteriorPotential
  exact neg_le_neg (le_add_of_nonneg_right (by positivity))

theorem posterior_eq_precision {U : E → ℝ}
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y : E) :
    posterior (gibbs U) t y = gibbs (posteriorPotential U t y) := by
  let r := Real.sqrt t
  have hr : r^2 = t := Real.sq_sqrt ht.le
  have he : posterior (gibbs U) t y = GaussianConvolution.posterior (gibbs U) r y := by
    unfold posterior GaussianConvolution.posterior
    rw [hr]
  rw [he]
  change GaussianConvolution.posterior (GaussianGibbsIBP.gibbs U) r y =
    GaussianGibbsIBP.gibbs (posteriorPotential U t y)
  rw [GaussianGibbsIBP.posterior_eq_gibbs_precision U hi r y,hr]
  rfl

private theorem posterior_primal_score_memLp {U : E → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y : E) :
    MemLp (fderiv ℝ U) 2 (posterior (gibbs U) t y) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  obtain ⟨hP,hX,_⟩ := (posterior_first_checked%) (gibbs U) ht y
  exact (lipschitzLp_checked%) hLip hX

private theorem posterior_total_score_memLp {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y e : E) :
    MemLp (fun x => fderiv ℝ (posteriorPotential U t y) x e) 2
      (posterior (gibbs U) t y) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  obtain ⟨hP,hX,_⟩ := (posterior_first_checked%) (gibbs U) ht y
  have hS := (posterior_primal_score_memLp hLip hi ht y).continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ ℝ e)
  have hT : MemLp (fun z => inner ℝ e (z-y)) 2 (posterior (gibbs U) t y) :=
    (hX.sub (memLp_const y)).const_inner e
  have hSC := hS.add (hT.const_smul t⁻¹)
  refine MemLp.ae_eq (Eventually.of_forall fun x => ?_) hSC
  change fderiv ℝ U x e+t⁻¹ * inner ℝ e (x-y) = fderiv ℝ (posteriorPotential U t y) x e
  rw [(posteriorPotential_hasFDerivAt hU t y x).fderiv]
  simp only [smul_eq_mul,add_apply,smul_apply,innerSL_apply_apply,real_inner_comm (x-y) e]

theorem gaussian_logScore_eq_posterior_mean {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y e : E) :
    directional (fun y => Real.log (density (gibbs U) t y)) e y =
      ∫ x, -fderiv ℝ U x e ∂(posterior (gibbs U) t y) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let W := posteriorPotential U t y
  let P := posterior (gibbs U) t y
  have hPd : P = GaussianGibbsIBP.gibbs W := posterior_eq_precision hi ht y
  obtain ⟨hP,hX,hM,_⟩ := (posterior_first_checked%) (gibbs U) ht y
  have hW : Differentiable ℝ W := fun x => (posteriorPotential_hasFDerivAt hU t y x).differentiableAt
  have hIW := posteriorPotential_integrable hU.continuous hi ht y
  have hS := posterior_total_score_memLp hU hLip hi ht y e
  change MemLp (fun x => fderiv ℝ W x e) 2 P at hS
  rw [hPd] at hS
  have hIBP := GaussianGibbsIBP.integral_fderiv_eq_integral_score_mul W (fun _ => 1) e hW
    (differentiable_const 1) hIW hS (by rw [← hPd]; exact memLp_const 1) (by simp)
  have h1 : (fun x : E => fderiv ℝ (fun _ : E => (1:ℝ)) x e) = (fun _ => 0) :=
    funext fun x => by rw [(hasFDerivAt_const (1:ℝ) x).fderiv]; rfl
  rw [h1,integral_zero] at hIBP
  simp only [mul_one] at hIBP
  change 0 = ∫ x, fderiv ℝ W x e ∂(GaussianGibbsIBP.gibbs W) at hIBP
  rw [← hPd] at hIBP
  have hB : MemLp (fun x => fderiv ℝ U x e) 2 P :=
    (posterior_primal_score_memLp hLip hi ht y).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ e)
  have hD : MemLp (fun z => inner ℝ e (z-y)) 2 P := (hX.sub (memLp_const y)).const_inner e
  have he : (fun x => fderiv ℝ W x e) =
      fun x => fderiv ℝ U x e+t⁻¹*inner ℝ e (x-y) := by
    funext x
    rw [(posteriorPotential_hasFDerivAt hU t y x).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_comm (x-y) e]
  rw [he,integral_add (hB.integrable (by norm_num))
    ((hD.integrable (by norm_num)).const_mul _),integral_const_mul] at hIBP
  have hE := integral_inner (𝕜:=ℝ) ((hX.integrable (by norm_num)).sub (integrable_const y)) e
  change (∫ x, inner ℝ e (x-y) ∂P) = inner ℝ e (∫ x, x-y ∂P) at hE
  rw [integral_sub (hX.integrable (by norm_num)) (integrable_const y),integral_const,
    probReal_univ,one_smul] at hE
  have hl : (fun z => Real.log (density (gibbs U) t z)) = -potential (gibbs U) t := by
    funext z
    exact (neg_neg _).symm
  unfold directional
  rw [hl,fderiv_neg,neg_apply,hM,← neg_div,← inner_neg_left,neg_sub,real_inner_comm,← hE,integral_neg]
  change (∫ x, inner ℝ e (x-y) ∂P)/t = -(∫ x, fderiv ℝ U x e ∂P)
  rw [div_eq_mul_inv]
  linarith only [hIBP]


theorem posterior_radial_stein {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y : E) :
    let P := posterior (gibbs U) t y
    t⁻¹*(∫ x, ‖x-y‖^2 ∂P) + (∫ x, fderiv ℝ U x (x-y) ∂P) = Module.finrank ℝ E := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let W := posteriorPotential U t y
  let P := posterior (gibbs U) t y
  have hPd : P = GaussianGibbsIBP.gibbs W := posterior_eq_precision hi ht y
  obtain ⟨hP,hX,_,_⟩ := (posterior_first_checked%) (gibbs U) ht y
  have hW : Differentiable ℝ W := fun x => (posteriorPotential_hasFDerivAt hU t y x).differentiableAt
  have hIW := posteriorPotential_integrable hU.continuous hi ht y
  let b := stdOrthonormalBasis ℝ E
  let Z := fun i (x : E) => inner ℝ (b i) (x-y)
  have hZ (i : Fin (Module.finrank ℝ E)) : MemLp (Z i) 2 P :=
    (hX.sub (memLp_const y)).const_inner (b i)
  have hS (i : Fin (Module.finrank ℝ E)) : MemLp (fun x => fderiv ℝ W x (b i)) 2 P :=
    posterior_total_score_memLp hU hLip hi ht y (b i)
  have hF := posterior_primal_score_memLp hLip hi ht y
  have hB (i : Fin (Module.finrank ℝ E)) : MemLp (fun x => fderiv ℝ U x (b i)) 2 P :=
    hF.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (b i))
  have hI (i : Fin (Module.finrank ℝ E)) :
      (∫ x, fderiv ℝ W x (b i)*Z i x ∂P) = 1 := by
    have hZ' (x : E) : HasFDerivAt (Z i) (innerSL ℝ (b i)) x := by
      simpa only [Z,Function.comp_def,id_eq,innerSL_apply_apply,ContinuousLinearMap.comp_id] using
        (innerSL ℝ (b i)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    have h1 : (fun x => fderiv ℝ (Z i) x (b i)) = (fun _ => (1:ℝ)) := by
      funext x
      rw [(hZ' x).fderiv,innerSL_apply_apply,real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one,one_pow]
    have hIB := GaussianGibbsIBP.integral_fderiv_eq_integral_score_mul W (Z i) (b i)
      hW (fun x => (hZ' x).differentiableAt) hIW (by rw [← hPd]; exact hS i)
      (by rw [← hPd]; exact hZ i) (by rw [h1, ← hPd]; exact integrable_const _)
    rw [h1,integral_const,← hPd,probReal_univ,one_smul] at hIB
    exact hIB.symm
  have hSum : (∑ i, ∫ x, fderiv ℝ W x (b i)*Z i x ∂P) = (Module.finrank ℝ E : ℝ) := by
    simp only [hI,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hSZ (i : Fin (Module.finrank ℝ E)) : Integrable (fun x => fderiv ℝ W x (b i)*Z i x) P :=
    (hS i).integrable_mul (hZ i)
  rw [← integral_finsetSum _ (fun i _ => hSZ i)] at hSum
  have hpoint (x : E) :
      ∑ i, fderiv ℝ W x (b i)*Z i x =
        t⁻¹*‖x-y‖^2 + fderiv ℝ U x (x-y) := by
    have hR : fderiv ℝ W x (x-y) = ∑ i, fderiv ℝ W x (b i)*Z i x := by
      conv_lhs => rw [← b.sum_repr' (x-y)]
      simp only [map_sum,map_smul,smul_eq_mul,Z,mul_comm]
    rw [← hR,(posteriorPotential_hasFDerivAt hU t y x).fderiv,add_apply,smul_apply,smul_eq_mul,
      innerSL_apply_apply,real_inner_self_eq_norm_sq,add_comm]
  simp_rw [hpoint] at hSum
  have hN : Integrable (fun x => ‖x-y‖^2) P :=
    (memLp_two_iff_integrable_sq_norm (hX.sub (memLp_const y)).aestronglyMeasurable).mp
    (hX.sub (memLp_const y))
  have hDU : Integrable (fun x => fderiv ℝ U x (x-y)) P := by
    have h := integrable_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E))) fun i _ =>
      (hB i).integrable_mul (hZ i)
    convert h using 1
    funext x
    conv_lhs => rw [← b.sum_repr' (x-y)]
    simp only [map_sum,map_smul,smul_eq_mul,Z,mul_comm,Pi.mul_apply]
  rw [integral_add (hN.const_mul _) hDU,integral_const_mul] at hSum
  exact hSum


/-- The actual conditional RMS displacement for a monotone Lipschitz
prior score. This bound is uniform in the observation, with the prior
score at the observation displayed explicitly. No prior moment is needed. -/
theorem posterior_radial_second_le {U : E → ℝ} {L : ℝ≥0}
    (hU : Differentiable ℝ U) (hLip : LipschitzWith L (fderiv ℝ U))
    (hmono : ∀ x y, 0 ≤ (fderiv ℝ U x-fderiv ℝ U y) (x-y))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y : E) :
    (∫ x, ‖x-y‖^2 ∂(posterior (gibbs U) t y)) ≤
      2*t*(Module.finrank ℝ E : ℝ) + t^2*‖fderiv ℝ U y‖^2 := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let P := posterior (gibbs U) t y
  let c := ‖fderiv ℝ U y‖
  obtain ⟨hP,hX,_,_⟩ := (posterior_first_checked%) (gibbs U) ht y
  have hS := posterior_primal_score_memLp hLip hi ht y
  have hXm := hX.sub (memLp_const y)
  have hN : Integrable (fun x => ‖x-y‖^2) P :=
    (memLp_two_iff_integrable_sq_norm hXm.aestronglyMeasurable).mp hXm
  have hPmeas : AEStronglyMeasurable (fun x => fderiv ℝ U x (x-y)) P :=
    (hLip.continuous.clm_apply (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hUintegrable : Integrable (fun x => fderiv ℝ U x (x-y)) P := by
    have h := hS.norm.integrable_mul hXm.norm
    exact h.mono' hPmeas (Eventually.of_forall fun x => (fderiv ℝ U x).le_opNorm (x-y))
  have hYoung (x : E) : -(‖x-y‖^2/(2*t)+t*c^2/2) ≤ fderiv ℝ U x (x-y) := by
    have h1 := hmono x y
    rw [sub_apply,sub_nonneg] at h1
    refine le_trans (b := -(c*‖x-y‖)) ?_ (le_trans ?_ h1)
    · have hs : 0 ≤ (‖x-y‖-t*c)^2/(2*t) := by positivity
      have he : (‖x-y‖-t*c)^2/(2*t) = ‖x-y‖^2/(2*t)+t*c^2/2-c*‖x-y‖ := by
        field_simp [ht.ne']; ring
      rw [he] at hs
      linarith only [hs]
    · exact (neg_le_neg ((fderiv ℝ U y).le_opNorm (x-y))).trans
        (neg_abs_le (fderiv ℝ U y (x-y)))
  have hY := integral_mono (((hN.div_const (2*t)).add (integrable_const (t*c^2/2))).neg)
    hUintegrable hYoung
  simp only [Pi.neg_apply,Pi.add_apply] at hY
  rw [integral_neg,integral_add (hN.div_const (2*t)) (integrable_const (t*c^2/2)),
    integral_div,integral_const,probReal_univ,one_smul] at hY
  have hSt := posterior_radial_stein hU hLip hi ht y
  change t⁻¹*(∫ x, ‖x-y‖^2 ∂P)+(∫ x, fderiv ℝ U x (x-y) ∂P) = _ at hSt
  have hEq : (∫ x, fderiv ℝ U x (x-y) ∂P) =
      (Module.finrank ℝ E : ℝ)-t⁻¹*(∫ x, ‖x-y‖^2 ∂P) := eq_sub_of_add_eq' hSt
  rw [hEq] at hY
  have hh := mul_le_mul_of_nonneg_left hY (show 0 ≤ 2*t by positivity)
  field_simp [ht.ne'] at hh
  change (∫ x, ‖x-y‖^2 ∂P) ≤ 2*t*(Module.finrank ℝ E : ℝ)+t^2*c^2
  change -((∫ x, ‖x-y‖^2 ∂P)+t^2*c^2) ≤
    2*(t*(Module.finrank ℝ E : ℝ)-(∫ x, ‖x-y‖^2 ∂P)) at hh
  nlinarith only [hh]

end
end ColdStartV13.HeatPosteriorScoreMean
