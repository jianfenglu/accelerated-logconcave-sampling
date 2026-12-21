import ColdStartV13.VisitMomentumForm
import ColdStartV13.VisitMomentumClock
import ColdStartV13.HeatShortTimeDrops

/-! Regression lower bound on the actual momentum relative score Hessian. -/
namespace ColdStartV13.VisitMomentumRegression

open Finset Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianGibbsIBP ColdStartV13.GaussianConvolution
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.HeatTail ColdStartV13.HeatShortTimeDrops
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def absoluteGain (c p : ℝ) : ℝ := √(spareVariance c p)/√(1-c)
def physicalNoiseVariance (c p : ℝ) : ℝ := 1-(absoluteGain c p)^2

def scaledPrior (μ : Measure (V I)) (c p : ℝ) : Measure (V I) :=
  μ.map (fun y => absoluteGain c p • y)

def physicalMomentumLaw (μ : Measure (V I)) (c p : ℝ) : Measure (V I) :=
  heatLaw (scaledPrior μ c p) (physicalNoiseVariance c p)

def physicalMomentumPotential (μ : Measure (V I)) (c p : ℝ) : V I → ℝ :=
  smoothedPotential (scaledPrior μ c p) √(physicalNoiseVariance c p)

theorem physical_noise_lower {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) :
    1/(2*p) ≤ physicalNoiseVariance c p :=
  (spare_observation_bounds hc₀ hc₁ hp).2.2.1

omit [DecidableEq I] in
theorem physical_momentum_law_eq_gibbs (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) :
    Integrable (fun x => exp (-physicalMomentumPotential μ c p x)) (volume : Measure (V I)) ∧
      physicalMomentumLaw μ c p = gibbs (physicalMomentumPotential μ c p) := by
  let ν := scaledPrior μ c p
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : V I => absoluteGain c p • x) μ from by fun_prop)).mpr inferInstance
  have hP : 0 < p := by linarith
  have hV := (by positivity : 0 < 1/(2*p)).trans_le (physical_noise_lower hc₀ hc₁ hp)
  exact heatLaw_eq_gibbs_smoothed ν hV

omit [DecidableEq I] in
theorem physical_momentum_contDiff (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) :
    ContDiff ℝ 2 (physicalMomentumPotential μ c p) := by
  let ν := scaledPrior μ c p
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : V I => absoluteGain c p • x) μ from by fun_prop)).mpr inferInstance
  have hP : 0 < p := by linarith
  have hV := (by positivity : 0 < 1/(2*p)).trans_le (physical_noise_lower hc₀ hc₁ hp)
  exact smoothedPotential_contDiff ν (sqrt_pos.mpr hV)

omit [DecidableEq I] in
theorem physical_momentum_hessian_upper (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) (x z : V I) :
    fderiv ℝ (fderiv ℝ (physicalMomentumPotential μ c p)) x z z ≤ 2*p*‖z‖^2 := by
  let ν := scaledPrior μ c p
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : V I => absoluteGain c p • x) μ from by fun_prop)).mpr inferInstance
  have hP : 0 < p := by linarith
  let u := physicalNoiseVariance c p
  have hV : 0 < u := (by positivity : 0 < 1/(2*p)).trans_le (physical_noise_lower hc₀ hc₁ hp)
  have hInv : u⁻¹ ≤ 2*p := by
    have hh := (inv_le_inv₀ hV (by positivity : 0 < (2*p)⁻¹)).2
      (by simpa only [one_div] using physical_noise_lower hc₀ hc₁ hp)
    simpa only [inv_inv] using hh
  have h := posterior_hessian_eq ν (sqrt_pos.mpr hV) x z z
  change fderiv ℝ (fderiv ℝ (physicalMomentumPotential μ c p)) x z z =
    (√u^2)⁻¹ * ⟪z,z⟫ - (√u^4)⁻¹*covarianceBilin (posterior ν √u x) z z at h
  rw [Real.sq_sqrt hV.le,real_inner_self_eq_norm_sq] at h
  exact (h.trans_le (sub_le_self _ (mul_nonneg (by positivity) (covarianceBilin_self_nonneg z)))).trans
    (mul_le_mul_of_nonneg_right hInv (sq_nonneg _))

omit [DecidableEq I] in
theorem physical_law_is_absolute_observation (μ : Measure (V I)) [IsProbabilityMeasure μ] (c p : ℝ) :
    physicalMomentumLaw μ c p =
      (μ.prod (stdGaussian (V I))).map
        (fun z => absoluteGain c p • z.1+√(physicalNoiseVariance c p) • z.2) := by
  have hMe : Measurable (fun x : V I => absoluteGain c p • x) := by fun_prop
  have hN : Measurable (fun z : V I × V I => z.1+√(physicalNoiseVariance c p) • z.2) := by fun_prop
  unfold physicalMomentumLaw heatLaw scaledPrior
  let O := fun z : V I × V I => z.1+√(physicalNoiseVariance c p) • z.2
  change ((μ.map _).prod (stdGaussian (V I))).map O = _
  calc
    _ = ((μ.map (fun x : V I => absoluteGain c p • x)).prod
        ((stdGaussian (V I)).map id)).map O := by rw [Measure.map_id]
    _ = _ := by rw [Measure.map_prod_map _ _ hMe measurable_id,
      Measure.map_map hN (hMe.prodMap measurable_id)]; rfl

theorem qEntry_hessian_coords (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (i j : I) (x : V I) :
    qEntry W i j x = (if i=j then 1 else 0) -
      fderiv ℝ (fderiv ℝ W) x (basisDir i) (basisDir j) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (basisDir j)
  have hD : DifferentiableAt ℝ (fderiv ℝ W) x :=
    (hW.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  unfold qEntry partialD
  have hh : fderiv ℝ (L ∘ fderiv ℝ W) x (basisDir i) =
          fderiv ℝ (fderiv ℝ W) x (basisDir i) (basisDir j) := by
    rw [fderiv_comp x L.differentiableAt hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
    rfl
  exact congrArg (fun t : ℝ => (if i=j then 1 else 0)-t) hh

theorem q_uses_actual_hessian (W : V I → ℝ) (hW : ContDiff ℝ 2 W) (x z : V I) :
    ⟪z,toOperator (qCoordinates W x) z⟫ =
      ‖z‖^2 - fderiv ℝ (fderiv ℝ W) x z z := by
  let e := EuclideanSpace.basisFun I ℝ
  let H := fderiv ℝ (fderiv ℝ W) x
  have hCoord (i : I) : e i = basisDir i := EuclideanSpace.basisFun_apply I ℝ i
  have hD : H z z = ∑ i, ∑ j, z i*(H (basisDir i) (basisDir j)*z j) := by
    have hRep : z = ∑ i, z i • e i := by
      simpa only [e,EuclideanSpace.basisFun_repr] using (e.sum_repr z).symm
    conv_lhs =>
      rw (occs := .pos [1,2]) [hRep]
    simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,
      smul_eq_mul,hCoord,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hh := qEntry_symmetric W hW j i x
    rw [qEntry_hessian_coords W hW j i x,qEntry_hessian_coords W hW i j x] at hh
    have hs : (if j=i then (1:ℝ) else 0) = (if i=j then 1 else 0) := by
      by_cases h : i=j
      · subst j; rfl
      · simp only [h,Ne.symm h,ite_false]
    rw [hs] at hh
    have hSwap : H (basisDir j) (basisDir i) = H (basisDir i) (basisDir j) := by
      dsimp only [H]
      linarith
    rw [hSwap]
    ring
  rw [PiLp.inner_apply,EuclideanSpace.real_norm_sq_eq]
  simp only [Real.inner_apply,toOperator_apply,mul_sum]
  have ha (i j : I) : qCoordinates W x (i,j) = qEntry W i j x := rfl
  simp only [ha,qEntry_hessian_coords W hW,sub_mul,mul_sub,sum_sub_distrib]
  have hRe : (∑ i, ∑ j, z i*((if i=j then 1 else 0)*z j)) = ∑ i, (z i)^2 := by
    apply sum_congr rfl
    intro i _
    simp [mul_ite,pow_two]
  rw [hRe]
  exact congrArg (fun w : ℝ => (∑ i, (z i)^2)-w) hD.symm

theorem physical_momentum_Q_lower (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (hp : 10 ≤ p) (x z : V I) :
    -(2*p)*‖z‖^2 ≤
      ⟪z,toOperator (qCoordinates (physicalMomentumPotential μ c p) x) z⟫ := by
  rw [q_uses_actual_hessian _ (physical_momentum_contDiff μ hc₀ hc₁ hp)]
  linarith [physical_momentum_hessian_upper μ hc₀ hc₁ hp x z,sq_nonneg ‖z‖]

end
end ColdStartV13.VisitMomentumRegression
