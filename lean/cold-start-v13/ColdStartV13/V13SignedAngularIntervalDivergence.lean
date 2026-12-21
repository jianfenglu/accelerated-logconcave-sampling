import ColdStartV13.V13SignedAngularCalibratedIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularSkewReinsert ColdStartV13.SignedAngularCalibratedIntegral
namespace ColdStartV13.SignedAngularIntervalDivergence
noncomputable section

section General
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Compact path interval turns continuity of the physical
first derivative into a uniform local differentiation bound. -/
theorem c1_interval {l b:ℝ} (F:ℝ→X→Y)
    (hF:Continuous (fun p:ℝ×X=>F p.1 p.2))
    (hD:Continuous (fun p:ℝ×X=>fderiv ℝ (F p.1) p.2))
    (hDiff:∀t,Differentiable ℝ (F t)) (x:X) :
    HasFDerivAt (fun p=>∫t in l..b,F t p)
      (∫t in l..b,fderiv ℝ (F t) x) x:=by
  let C:=Set.uIcc l b ×ˢ Metric.closedBall x 1
  have hC:IsCompact C:=isCompact_uIcc.prod (isCompact_closedBall x 1)
  obtain ⟨c,hc⟩:=hC.bddAbove_image hD.norm.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ:=volume) (bound:=fun _=>c) (s:=Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun p=>(hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hF.comp (continuous_id.prodMk continuous_const)).intervalIntegrable l b)
    ((hD.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht p hp=>hc ⟨(t,p),⟨Set.uIoc_subset_uIcc ht,Metric.ball_subset_closedBall hp⟩,rfl⟩)
    (intervalIntegrable_const) (Eventually.of_forall fun t _ p _=>(hDiff t p).hasFDerivAt)
end General

section Scalar
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

/-- Commute the genuine Gaussian adjoint with the compact time path
integral. This is a pointwise identity, not just a weak integral. -/
theorem scalar_interval (l b:ℝ) (U:ι→ℝ→W→ℝ) (w:W)
    (hU:∀i,Continuous (fun p:ℝ×W=>U i p.1 p.2))
    (hD:∀i,Continuous (fun p:ℝ×W=>fderiv ℝ (U i p.1) p.2))
    (hDiff:∀i t,Differentiable ℝ (U i t)) :
    noiseDiv univ (fun i p=>∫t in l..b,U i t p) w =
      ∫t in l..b,noiseDiv univ (fun i=>U i t) w :=by
  have hV(i:ι):Continuous (fun t=>U i t w):=(hU i).comp (continuous_id.prodMk continuous_const)
  have hP(i:ι):Continuous (fun t=>partialD i (U i t) w):=
    ((hD i).comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hd(i:ι):partialD i (fun p=>∫t in l..b,U i t p) w =
      ∫t in l..b,partialD i (U i t) w:=by
    unfold partialD
    rw [(c1_interval (l:=l) (b:=b) (U i) (hU i) (hD i) (hDiff i) w).fderiv]
    let Ev: (W→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (basisDir i)
    have hi:IntervalIntegrable (fun t=>fderiv ℝ (U i t) w) volume l b:=
      ((hD i).comp (continuous_id.prodMk continuous_const)).intervalIntegrable l b
    change Ev (∫t in l..b,fderiv ℝ (U i t) w)=∫t in l..b,Ev (fderiv ℝ (U i t) w)
    exact (Ev.intervalIntegral_comp_comm hi).symm
  unfold noiseDiv adjoint
  simp_rw [hd]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_sub (((hV i).const_mul (w i)).intervalIntegrable l b)
      ((hP i).intervalIntegrable l b),intervalIntegral.integral_const_mul]
  · intro i _
    exact (((hV i).const_mul (w i)).sub (hP i)).intervalIntegrable l b
end Scalar
end
end ColdStartV13.SignedAngularIntervalDivergence
#print axioms ColdStartV13.SignedAngularIntervalDivergence.c1_interval
#print axioms ColdStartV13.SignedAngularIntervalDivergence.scalar_interval

