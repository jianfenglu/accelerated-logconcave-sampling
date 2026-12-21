import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.V13PosteriorForce
import ColdStartV13.HeatPosteriorScoreMean
import ColdStartV13.GainFieldLipschitz
import ColdStartV13.ObservationLaw
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
namespace ColdStartV13.VisitGaussianV0704Step93TerminalPosteriorDraw
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianPosterior ColdStartV13.HeatPosteriorScoreMean
open ColdStartV13.GainFieldLipschitz ColdStartV13.PosteriorMoments
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem pointwise (C : Data d) (hmode₀ : ∀ y,C.U 0≤C.U y)
    [IsProbabilityMeasure (gibbs (scaledPotential C.U C.a))]
    {r : ℝ} (hr : 0<r) (x : E) :
    (∫ y,‖y-x‖^2 ∂posteriorKernel (gibbs (scaledPotential C.U C.a)) r x)≤
      2*r^2*(d:ℝ)+r^4*C.a^2*‖x‖^2 := by
  let F := scaledPotential C.U C.a
  let a : ℝ≥0 := ⟨C.a,C.pars.1.le⟩
  have hκ : 0<C.κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le C.hk)
  have hF₁ : ContDiff ℝ 1 F :=
    C.hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt C.a • z) by fun_prop)
  have hF := hF₁.differentiable_one
  have hSC : StrongConvexOn univ (C.a*C.κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  have hL : LipschitzWith a (fderiv ℝ F) :=
    lipschitz_fderiv_of_gradient (lipschitz_scaled_gradient C.hU.differentiable_one C.hlip a)
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode hκ C.hsc C.hU.continuous C.x₀ C.hmode)
  have h₀ : fderiv ℝ F (0:E)=0 := by
    refine ((show IsMinOn F univ (0:E) from fun z _=>?_).isLocalMin Filter.univ_mem).fderiv_eq_zero
    change F 0≤F z
    simpa only [F,scaledPotential,smul_zero] using hmode₀ (Real.sqrt C.a • z)
  have hm (x y : E) : 0≤(fderiv ℝ F x-fderiv ℝ F y) (x-y) := by
    have h := ProxEllipsoid.strong_gradient_monotone hSC hF y x
    rw [inner_sub_left,inner_gradient_left,inner_gradient_left] at h
    exact (mul_nonneg (mul_nonneg C.pars.1.le hκ.le) (sq_nonneg _)).trans h
  have hp := posterior_radial_second_le hF hL hm hZ (sq_pos_of_pos hr) x
  have he : posteriorKernel (gibbs F) r x=ColdStartV13.HeatEquation.posterior (gibbs F) (r^2) x :=
    posteriorKernel_apply _ _ _
  change (∫ y,‖y-x‖^2 ∂posteriorKernel (gibbs F) r x)≤_
  rw [he]
  refine hp.trans ?_
  have hX : ‖fderiv ℝ F x‖≤C.a*‖x‖ := by
    have h := hL.norm_sub_le x 0
    rw [h₀,sub_zero,sub_zero] at h
    exact h
  rw [finrank_euclideanSpace_fin]
  have hs := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ F x)) hX 2
  calc
    _ ≤ 2*r^2*(d:ℝ)+(r^2)^2*(C.a*‖x‖)^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs (sq_nonneg (r^2))) _
    _ = _ := by ring

/-- The original terminal posterior sample is obtained by composition
with its actual posterior kernel, on the same comparison leaf law. A
single explicit joint measure gives both marginals and the exact radius
budget; no arbitrary measurable choices of conditional draws. -/
theorem actual (C : Data d) (hmode₀ : ∀ y,C.U 0≤C.U y)
    [IsProbabilityMeasure (gibbs (scaledPotential C.U C.a))]
    {r : ℝ} (hr : 0<r) (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : MemLp (id : E→E) 2 ν) :
    let K := posteriorKernel (gibbs (scaledPotential C.U C.a)) r
    let J := ν ⊗ₘ K
    J.fst=ν ∧ J.snd=K ∘ₘ ν ∧ Integrable (fun z=>‖z.2-z.1‖^2) J ∧
      (∫ z,‖z.2-z.1‖^2 ∂J)≤2*r^2*(d:ℝ)+r^4*C.a^2*(∫ x,‖x‖^2 ∂ν) := by
  intro K J
  let p := gibbs (scaledPotential C.U C.a)
  let : IsMarkovKernel K := posteriorKernel_markov p hr
  let D := fun z : E×E=>‖z.2-z.1‖^2
  let b := fun x : E=>2*r^2*(d:ℝ)+r^4*C.a^2*‖x‖^2
  have hD : Continuous D := by unfold D;fun_prop
  have hb : Integrable b ν := by
    have h := (memLp_two_iff_integrable_sq_norm hν.aestronglyMeasurable).mp hν
    exact (integrable_const _).add (h.const_mul _)
  have hC (x : E) : Integrable (fun y=>D (x,y)) (K x) := by
    change Integrable (fun y=>‖y-x‖^2) (posteriorKernel p r x)
    rw [posteriorKernel_apply]
    obtain ⟨hP,hX⟩ := position_memLp p hr x
    let : IsProbabilityMeasure (ColdStartV13.GaussianConvolution.posterior p r x) := hP
    have h := hX.sub (memLp_const x)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hB (x : E) : (∫ y,D (x,y) ∂K x)≤b x := pointwise C hmode₀ hr x
  have hNN (x : E) : 0≤∫ y,D (x,y) ∂K x := integral_nonneg fun _=>sq_nonneg _
  have hM : StronglyMeasurable (fun x=>∫ y,D (x,y) ∂K x) :=
    hD.stronglyMeasurable.integral_kernel_prod_right'
  have hI : Integrable (fun x=>∫ y,D (x,y) ∂K x) ν :=
    hb.mono' hM.aestronglyMeasurable (ae_of_all _ fun x=>
      (Real.norm_of_nonneg (hNN x)).trans_le (hB x))
  have hJ : Integrable D J := (Measure.integrable_compProd_iff hD.aestronglyMeasurable).mpr
    ⟨ae_of_all _ hC,by simpa only [D,Real.norm_of_nonneg (sq_nonneg _)] using hI⟩
  refine ⟨Measure.fst_compProd ν K,Measure.snd_compProd ν K,hJ,?_⟩
  change (∫ z,D z ∂J)≤_
  rw [Measure.integral_compProd hJ]
  refine (integral_mono hI hb hB).trans_eq ?_
  have h : Integrable (fun x : E=>‖x‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm hν.aestronglyMeasurable).mp hν
  unfold b
  rw [integral_add (integrable_const _) (h.const_mul _),integral_const,probReal_univ,one_smul,integral_const_mul]

end
end ColdStartV13.VisitGaussianV0704Step93TerminalPosteriorDraw
#print axioms ColdStartV13.VisitGaussianV0704Step93TerminalPosteriorDraw.actual
