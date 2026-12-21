import ColdStartV13.WarmFreshFactor
import ColdStartV13.GainHeatCurvatureMixing
import ColdStartV13.GainHeatObservationTails

/-! The tested local momentum clock energy is priced by the actual
input Hessian. Fresh W remains Gaussian under the genuine warm row;
the scalar-axis readout has the verified tilted observation marginal. -/
namespace ColdStartV13.WarmClockCurvatureEnergy
open MeasureTheory ProbabilityTheory Set InnerProductSpace
open ColdStartV13.WarmFreshFactor ColdStartV13.WarmClockFibre ColdStartV13.WarmFibreTail
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.LocalZeroGainRN
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GainHeatCurvatureMixing ColdStartV13.GainHeatObservationTails ColdStartV13.GainHeatTiltLaw
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianObservation ColdStartV13.GainHeatTilt ColdStartV13.GaussianConvolution
open scoped ContDiff NNReal InnerProduct
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem actual_warm_fst_standard (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    {β c : ℝ} (hβ : β^2<1) (hc : c^2<1) (y : V ι) :
    (warm (ell μ β) y c).fst = stdGaussian (V ι) := by
  let Γ := stdGaussian (V ι)
  have hL := (ell_contDiff μ hβ).continuous.measurable
  obtain ⟨hZ,_⟩ := warm_normalizer_and_exp_moment _ hL y hc (ell_upper μ hβ)
  let f : V ι→ℝ := fun g => Real.exp (ell μ β (y+c • g))
  have hf : Integrable (fun z : V ι×V ι => f z.2) (Γ.prod Γ) := hZ
  have hI := hf.of_comp_snd (show Γ ≠ 0 from IsProbabilityMeasure.ne_zero Γ)
  have hPr : IsProbabilityMeasure (momentumFibre (ell μ β) y c) := isProbabilityMeasure_tilted hI
  rw [actual_warm_fresh_product μ hβ y c]
  change ((Γ.prod (momentumFibre (ell μ β) y c)).map Prod.fst) = Γ
  rw [Measure.map_fst_prod,measure_univ,one_smul]

set_option maxHeartbeats 1600000 in
theorem actual_warm_axis_momentum_energy {U : V ι→ℝ} {κ a r g s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hs : 0<s) (hvar : s^2+g^2=1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (x v : V ι) (δ : ℝ)
    (μ₀ : Measure (V ι)) [IsProbabilityMeasure μ₀]
    {β c : ℝ} (hβ : β^2<1) (hc : c^2<1) (y : V ι)
    (A : V ι→V ι) (hmA : Measurable A)
    (hA : let μ := gibbs (scaledPotential U a)
      (stdGaussian (V ι)).map A = (linearObservationJoint μ x r g s).fst) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let diff := fun W => δ • (f r x-f (r*s) (shiftedCenter x r g (A W)))
    (∫ z : V ι×V ι, (inner ℝ v (diff z.1))^2 ∂warm (ell μ₀ β) y c) ≤
      δ^2*(a*r^2)*smoothHessian μ r x v v := by
  intro F μ f diff
  let ν := (linearObservationJoint μ x r g s).fst
  let Q := fun z => f (r*s) (shiftedCenter x r g z)
  have hμZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hμZ
  have hs1 : s≤1 := by nlinarith only [hvar,sq_nonneg g,hs]
  let a₀ : NNReal := ⟨a,ha.le⟩
  have hLipF : LipschitzWith a₀ (f (r*s)) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode (r*s) (mul_pos hr hs)
      ((mul_le_of_le_one_right hr.le hs1).trans hr1)
  let c₀ : NNReal := ⟨|r*g|,abs_nonneg _⟩
  have hY : LipschitzWith c₀ (shiftedCenter x r g) := by
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    rw [dist_eq_norm,dist_eq_norm]
    change ‖x+(r*g) • u-(x+(r*g) • w)‖ ≤ |r*g| *‖u-w‖
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs]
  let : IsProbabilityMeasure (linearObservationJoint μ x r g s) := scalarObservation_probability μ x hr g s
  have hQ : MemLp Q 2 ν := by
    change MemLp Q 2 (linearObservationJoint μ x r g s).fst
    rw [(gain_tilted_observation_eq_gibbs μ x hr hs hvar).1]
    exact gain_tilted_observation_lipschitz_memLp μ x hr hs hvar (hLipF.comp hY)
  obtain ⟨hMean,_,hCov⟩ := v13_gain_curvature_mixing hk ha hr hr1 hs hvar hU hsc hLip x₀ hmode x
  have hMeasQ : Measurable Q := (hLipF.comp hY).continuous.measurable
  have hQ1 : Integrable Q ν := hQ.integrable (by norm_num)
  have hMeanScalar : (∫ z, inner ℝ v (Q z) ∂ν)=inner ℝ v (f r x) := by
    change (∫ z, innerSL ℝ v (Q z) ∂ν)=_
    rw [(innerSL ℝ v).integral_comp_comm hQ1,hMean]
    rfl
  let cost : V ι→ℝ := fun Z => (inner ℝ v (δ • (f r x-Q Z)))^2
  have hcm : Measurable cost := by unfold cost; fun_prop
  have hW : (∫ z : V ι×V ι, (inner ℝ v (diff z.1))^2 ∂warm (ell μ₀ β) y c) =
      ∫ Z,cost Z ∂ν := by
    have hh := actual_warm_fst_standard μ₀ hβ hc y
    change (warm (ell μ₀ β) y c).map Prod.fst = _ at hh
    have hA' : (stdGaussian (V ι)).map A=ν := hA
    rw [← hA',integral_map hmA.aemeasurable hcm.aestronglyMeasurable]
    rw [← hh]
    change (∫ z : V ι×V ι, (cost ∘ A) z.1 ∂warm (ell μ₀ β) y c) =
      ∫ Z, (cost ∘ A) Z ∂(warm (ell μ₀ β) y c).map Prod.fst
    exact (integral_map measurable_fst.aemeasurable (hcm.comp hmA).aestronglyMeasurable).symm
  rw [hW]
  have he (z : V ι) : cost z = δ^2*
      ((inner ℝ v (Q z)-(∫ Z,inner ℝ v (Q Z) ∂ν))*
        (inner ℝ v (Q z)-(∫ Z,inner ℝ v (Q Z) ∂ν))) := by
    rw [hMeanScalar]
    unfold cost
    rw [inner_smul_right,inner_sub_right]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change δ^2*covariance (fun z => inner ℝ v (Q z)) (fun z => inner ℝ v (Q z)) ν ≤ _
  exact (mul_le_mul_of_nonneg_left (hCov v) (sq_nonneg _)).trans_eq (by ring)

end
end ColdStartV13.WarmClockCurvatureEnergy
