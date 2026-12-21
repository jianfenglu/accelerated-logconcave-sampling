import ColdStartV13.VisitInitialObservationPotential
import ColdStartV13.ObservationDerivatives
import ColdStartV13.WeightedRowBochner
namespace ColdStartV13.VisitObservationBochner
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.ObservationDerivatives ColdStartV13.GaussianConvolution
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.VisitInitialObservationPotential ColdStartV13.ObservationVelocity
open ColdStartV13.VisitInitialMovingDivergence ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock
open scoped ENNReal NNReal ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
open private ColdStartV13.ObservationDerivatives.smoothedPotential_eq_log_value
  ColdStartV13.ObservationDerivatives.densityValue_pos from ColdStartV13.ObservationDerivatives
open private ColdStartV13.GaussianObservation.measurable_ratio from ColdStartV13.GaussianObservation

omit [DecidableEq ι] in
private theorem probability_gibbs {μ:Measure E} [IsProbabilityMeasure μ] {W:E→ℝ} {c:ℝ}
    (hc:0<c) (hm:Measurable W)
    (hμ : μ = volume.withDensity (fun x=>ENNReal.ofReal (c*Real.exp (-W x)))) :
    Integrable (fun x=>Real.exp (-W x)) volume ∧ μ=gibbs W := by
  let f := fun x:E=>c*Real.exp (-W x)
  have hf : Measurable f := measurable_const.mul (Real.measurable_exp.comp hm.neg)
  have hfpos (x:E) : 0≤f x := mul_nonneg hc.le (Real.exp_nonneg _)
  have hmass := measure_univ (μ:=μ)
  rw [hμ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hmass
  have hfin : HasFiniteIntegral f volume := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hfpos)]
    exact lt_of_eq_of_lt hmass ENNReal.one_lt_top
  have hI : Integrable f volume := ⟨hf.aestronglyMeasurable,hfin⟩
  have hW : Integrable (fun x=>Real.exp (-W x)) volume := by
    have h := hI.const_mul c⁻¹
    simpa [f,←mul_assoc,hc.ne'] using h
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hfpos)] at hmass
  have hInt : c*(∫ x,Real.exp (-W x))=1 := by
    have h := congrArg ENNReal.toReal hmass
    change (ENNReal.ofReal (∫ x,f x)).toReal=ENNReal.toReal 1 at h
    rw [ENNReal.toReal_ofReal (integral_nonneg hfpos),ENNReal.toReal_one] at h
    simpa [f,integral_const_mul] using h
  have hpart : (∫ x,Real.exp (-W x))=c⁻¹ := by
    field_simp [hc.ne']; linarith
  refine ⟨hW,?_⟩
  rw [hμ]
  unfold gibbs Measure.tilted
  rw [hpart]
  congr 1
  funext x
  simp [div_eq_mul_inv,mul_comm]

omit [DecidableEq ι] in
theorem observation_gibbs (μ:Measure E) [IsProbabilityMeasure μ] (X:E) {r g s:ℝ}
    (hr:0<r) (hs:0<s) (hg:s^2+g^2=1) :
    let W := fun z:E=>‖z‖^2/2+smoothedPotential μ (r*s) (shiftedCenter X r g z)
    Integrable (fun z=>Real.exp (-W z)) volume ∧ (linearObservationJoint μ X r g s).fst=gibbs W := by
  intro W
  let C := prefactor E 1 / densityValue μ r X
  have hC₀ : 0<prefactor E 1 := by unfold prefactor; positivity
  have hbase := ColdStartV13.ObservationDerivatives.densityValue_pos μ hr X
  have hC : 0<C := div_pos hC₀ hbase
  have hF := smoothedPotential_contDiff μ (mul_pos hr hs)
  have hY : Continuous (shiftedCenter X r g) := by unfold shiftedCenter; fun_prop
  have hW : Continuous W := (continuous_norm.pow 2 |>.div_const 2).add (hF.continuous.comp hY)
  let : IsProbabilityMeasure (linearObservationJoint μ X r g s) := scalarObservation_probability μ X hr g s
  apply probability_gibbs hC hW.measurable
  rw [linearObservation_marginal μ X g hr hs hg]
  let G := fun z:E=>ENNReal.ofReal (prefactor E 1 * weight 1 0 z)
  have hG : Measurable G := by unfold G weight; fun_prop
  have hγ : stdGaussian E=(volume:Measure E).withDensity G := by
    have h := Reuse.Samplinglib.IsotropicGaussianDensity.map_sqrt_smul_stdGaussian_eq_withDensity («E»:=E) 1 zero_lt_one
    simpa [G,prefactor,weight] using h
  rw [hγ,←MeasureTheory.withDensity_mul _ hG (ColdStartV13.GaussianObservation.measurable_ratio μ X r g s)]
  congr 1
  funext z
  let y := shiftedCenter X r g z
  have hp := ColdStartV13.ObservationDerivatives.densityValue_pos μ (mul_pos hr hs) y
  have hpos : 0≤prefactor E 1 * weight 1 0 z := mul_nonneg hC₀.le (Real.exp_nonneg _)
  change ENNReal.ofReal (prefactor E 1 * weight 1 0 z) * ENNReal.ofReal (densityValue μ (r*s) y /densityValue μ r X)= _
  rw [← ENNReal.ofReal_mul hpos]
  congr 1
  dsimp only [W,C]
  rw [neg_add_rev,Real.exp_add,ColdStartV13.ObservationDerivatives.smoothedPotential_eq_log_value μ (mul_pos hr hs),neg_neg,Real.exp_log hp]
  simp only [weight,sub_zero,one_pow,mul_one,neg_div,y]
  ring

def obsPotential (μ:Measure E) (X:E) (r g s:ℝ) (z:E) : ℝ :=
  ‖z‖^2/2+smoothedPotential μ (r*s) (shiftedCenter X r g z)
omit [DecidableEq ι] in
theorem obs_contDiff (μ:Measure E) [IsProbabilityMeasure μ] (X:E) {r s:ℝ} (g:ℝ)
    (hr:0<r) (hs:0<s) : ContDiff ℝ 2 (obsPotential μ X r g s) := by
  have hY : ContDiff ℝ 2 (shiftedCenter X r g) := by unfold shiftedCenter; fun_prop
  exact ((contDiff_norm_sq ℝ).div_const 2).add ((smoothedPotential_contDiff μ (mul_pos hr hs)).comp hY)

private theorem obs_partial (μ:Measure E) [IsProbabilityMeasure μ] (X:E) {r s:ℝ} (g:ℝ)
    (hr:0<r) (hs:0<s) (z:E) (j:ι) :
    let Φ := smoothedPotential μ (r*s)
    let y := shiftedCenter X r g
    partialD j (obsPotential μ X r g s) z =
      z j+(r*g)*(fderiv ℝ Φ (y z) (basisDir j)) := by
  intro Φ y
  let T : E→L[ℝ]E := (r*g) • ContinuousLinearMap.id ℝ E
  have hy : HasFDerivAt y T z := (T.hasFDerivAt.const_add X)
  have hD := ((smoothedPotential_contDiff μ (mul_pos hr hs)).differentiable (by norm_num) (y z)).hasFDerivAt.comp z hy
  have h₁ : HasFDerivAt (fun x:E=> (1/2:ℝ) * ‖x‖^2) _ z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1/2:ℝ)
  have h₂ : HasFDerivAt (fun x:E=>(1/2:ℝ)*‖x‖^2+Φ (y x)) _ z := h₁.add hD
  have h := h₂.fderiv
  have he : obsPotential μ X r g s=(fun x:E=>(1/2:ℝ)*‖x‖^2+Φ (y x)) := by
    funext x; unfold obsPotential; ring
  unfold partialD
  rw [he,h]
  simp [T,basisDir,EuclideanSpace.inner_single_right,innerSL_apply_apply,Φ]

private theorem obs_hess_slot (μ:Measure E) [IsProbabilityMeasure μ] (X:E) {r s:ℝ} (g:ℝ)
    (hr:0<r) (hs:0<s) (z:E) (i j:ι) :
    let Φ := smoothedPotential μ (r*s)
    let y := shiftedCenter X r g
    partialD i (partialD j (obsPotential μ X r g s)) z =
      (basisDir i) j+(r*g)^2*(fderiv ℝ (fderiv ℝ Φ) (y z) (basisDir i) (basisDir j)) := by
  intro Φ y
  let T : E→L[ℝ]E := (r*g) • ContinuousLinearMap.id ℝ E
  have hy : HasFDerivAt y T z := T.hasFDerivAt.const_add X
  have hφ := (smoothedPotential_contDiff μ (mul_pos hr hs)).contDiffAt (x:=y z)
  have hD := (hφ.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hL := ((ContinuousLinearMap.apply ℝ ℝ (basisDir j)).hasFDerivAt.comp _ (hD.hasFDerivAt.comp z hy)).const_mul (r*g)
  have h : HasFDerivAt (fun x:E=> x j+(r*g)*(fderiv ℝ Φ (y x) (basisDir j))) _ z := ((EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt (x:=z)).add hL
  rw [show partialD j (obsPotential μ X r g s) =
    (fun x:E=> x j+(r*g)*(fderiv ℝ Φ (y x) (basisDir j))) from funext (fun x=>obs_partial μ X g hr hs x j)]
  unfold partialD
  rw [h.fderiv]
  simp [T,Φ,pow_two,mul_assoc]

set_option maxHeartbeats 800000 in
/-- The curvature cost for the exact scalar posterior-observation
density, independent of priors or center: its Hessian is bounded above by
the inverse observation noise variance in quadratic form. -/
theorem actual_observation_hessian_cap (μ:Measure E) [IsProbabilityMeasure μ] (X:E)
    {r s g:ℝ} (hr:0<r) (hs:0<s) (hg:s^2+g^2=1) (z u:E) :
    (∑ i,∑ j,u i*(partialD i (partialD j (obsPotential μ X r g s)) z*u j)) ≤ s⁻¹^2*‖u‖^2 := by
  let y := shiftedCenter X r g z
  let H := fderiv ℝ (fderiv ℝ (smoothedPotential μ (r*s))) y
  have hu : ∑ i,u i • basisDir i=u := by
    simpa [basisDir,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun ι ℝ).sum_repr u
  have hzero (i:ι) : ∑ j,(basisDir i) j * u j=u i := by
    simp [basisDir]
  have hH (i:ι) : (∑ j,H (basisDir i) (basisDir j)*u j)=H (basisDir i) u := by
    conv_rhs => rw [←hu,map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm]
  have hUH : (∑ i,u i * H (basisDir i) u)=H u u := by
    conv_rhs => lhs; rw [←hu,map_sum]
    simp only [_root_.sum_apply,map_smul,smul_apply,smul_eq_mul]
  have hsum : (∑ i,∑ j,u i*(partialD i (partialD j (obsPotential μ X r g s)) z*u j)) =
      ‖u‖^2+(r*g)^2 * (H u u) := by
    simp_rw [obs_hess_slot μ X g hr hs]
    change (∑ i,∑ j,u i*(((basisDir i) j+(r*g)^2*H (basisDir i) (basisDir j))*u j))=_
    simp only [add_mul,mul_add,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
    simp_rw [hzero,hH]
    rw [EuclideanSpace.real_norm_sq_eq,←hUH,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [hsum]
  have hHH := posterior_hessian_eq μ (mul_pos hr hs) y u u
  rw [real_inner_self_eq_norm_sq] at hHH
  have hCov := covarianceBilin_self_nonneg (μ:=posterior μ (r*s) y) u
  have hh : H u u ≤ ((r*s)^2)⁻¹*‖u‖^2 := by
    change H u u=_ at hHH
    exact hHH.trans_le (sub_le_self _ (mul_nonneg (by positivity) hCov))
  calc
    _ ≤ ‖u‖^2+(r*g)^2*(((r*s)^2)⁻¹*‖u‖^2) := by gcongr
    _ = _ := by field_simp [hr.ne',hs.ne']; rw [hg,mul_one]

/-- The weighted divergence estimate on the actual, non-Gaussian
observation distribution, with the sharp noise-variance Hessian prefactor
and no dimension loss for the spatial derivative. -/
theorem actual_observation_bochner_compact (μ:Measure E) [IsProbabilityMeasure μ] (X:E)
    {r s g:ℝ} (hr:0<r) (hs:0<s) (hg:s^2+g^2=1)
    (U:ι→E→ℝ) (hU:∀ i,ContDiff ℝ 2 (U i)) (hUc:∀ i,HasCompactSupport (U i)) :
    let W := obsPotential μ X r g s
    let ν := (linearObservationJoint μ X r g s).fst
    (∫ z,(WeightedRowBochner.divergence W U z)^2 ∂ν) ≤
      s⁻¹^2*(∑ i, ∫ z,(U i z)^2 ∂ν) +
      ∑ i,∑ j, ∫ z,(partialD j (U i) z)^2 ∂ν := by
  intro W ν
  have hV := observation_gibbs μ X hr hs hg
  have hW := obs_contDiff μ X g hr hs
  have hW₀ : ν=gibbs W := hV.2
  rw [hW₀]
  let π := gibbs W
  let : IsProbabilityMeasure π := gibbs_probability hV.1
  let H := fun i j => partialD i (partialD j W)
  let T := fun i j (z:E) => U i z*(H i j z*U j z)
  have hH (i j:ι) : Continuous (H i j) := by
    have h₁ : ContDiff ℝ 1 (partialD j W) :=
      (hW.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
    exact ((h₁.fderiv_right (m:=0) (by norm_num)).clm_apply contDiff_const).continuous
  have hT (i j:ι) : Integrable (T i j) π :=
    ((hU i).continuous.mul ((hH i j).mul (hU j).continuous)).integrable_of_hasCompactSupport (hUc i).mul_right
  have hI (i:ι) : Integrable (fun z=>(U i z)^2) π :=
    by
      simp_rw [pow_two]
      change Integrable (U i * U i) π
      exact ((hU i).continuous.mul (hU i).continuous).integrable_of_hasCompactSupport (hUc i).mul_right
  have htrace (z:E) : (∑ i,∑ j,T i j z) ≤ s⁻¹^2 * ∑ i,(U i z)^2 := by
    let u:E := WithLp.toLp 2 (fun i=>U i z)
    have h := actual_observation_hessian_cap μ X hr hs hg z u
    rw [EuclideanSpace.real_norm_sq_eq] at h
    exact h
  have hbound := integral_mono (integrable_finsetSum univ (fun i _=>integrable_finsetSum univ (fun j _ =>hT i j)))
      ((integrable_finsetSum univ (fun i _=>hI i)).const_mul (s⁻¹^2)) htrace
  rw [integral_finsetSum univ (fun i _=>integrable_finsetSum univ (fun j _=>hT i j)),
    integral_const_mul,integral_finsetSum univ (fun i _=>hI i)] at hbound
  simp_rw [integral_finsetSum univ (fun j _=>hT _ j)] at hbound
  exact (WeightedRowBochner.weighted_row_bochner_le W hW hV.1 U hU hUc).trans (add_le_add_left hbound _)

end
end ColdStartV13.VisitObservationBochner
