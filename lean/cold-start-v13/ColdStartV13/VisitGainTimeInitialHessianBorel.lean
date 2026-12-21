import ColdStartV13.VisitGainTimeInitialHessian
import ColdStartV13.VisitInitialEntropyJointTimeKernel
import ColdStartV13.PosteriorHessianContinuity
import ColdStartV13.VisitMatrixKlein
import ColdStartV13.VisitPositionHessianRoot

/-! Joint literal time Hessian and its positive square root on the
actual native time window. Outside it, clip only to obtain a total
Borel observable. -/
namespace ColdStartV13.VisitGainTimeInitialHessianBorel
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitGainTimeInitialHessian (matrix)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitMeanForcePhysicalHessian (gradient_clm)
open ColdStartV13.VisitInitialEntropyJointTest (clipClock clipClock_continuous clipClock_mem)
open ColdStartV13.HeatFlowVelocity ColdStartV13.GaussianConvolution
open ColdStartV13.PosteriorHessianContinuity ColdStartV13.VisitMatrixKlein ColdStartV13.VisitPositionHessianRoot
open scoped RealInnerProductSpace
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "H" => X→L[ℝ]X
local notation "T" => (Set.prod (Icc (0:ℝ) (1/2)) (univ : Set X))

theorem continuousOn_matrix (C : Data d) :
    ContinuousOn (fun q : ℝ×X=>matrix C q.1 q.2) T := by
  let z := fun q : ℝ×X=>(Real.sqrt (1-q.1^2),q.2)
  let h := fun q : ℝ×X=>fderiv ℝ (fderiv ℝ (smoothedPotential (prior C) q.1)) q.2
  let S := {q : ℝ×X | 0<q.1}
  let R : (X→L[ℝ]ℝ)→L[ℝ]X := (toDual ℝ X).symm.toContinuousLinearMap
  have hz : Continuous z := ((continuous_const.sub (continuous_fst.pow 2)).sqrt).prodMk continuous_snd
  have hV (q : ℝ×X) (hq : q∈T) : 0<1-q.1^2 := by
    have hq₁ : q.1∈Icc (0:ℝ) (1/2) := hq.1
    nlinarith only [hq₁.1,hq₁.2,mul_nonneg hq₁.1 (sub_nonneg.mpr hq₁.2)]
  have hMaps : MapsTo z T S := fun q hq=>Real.sqrt_pos.mpr (hV q hq)
  have hh : ContinuousOn h S := fun q hq=>
    (smoothed_hessian_continuousAt (prior C) q hq).continuousWithinAt
  have hC := (continuousOn_const (s:=T) (c:=R)).clm_comp (hh.comp hz.continuousOn hMaps)
  apply hC.congr
  intro q hq
  have hv := heatPotential_eq_smoothed (prior C) (hV q hq)
  have hc : ContDiff ℝ 2 (heatPotential (prior C) (1-q.1^2)) := by
    rw [hv]
    exact smoothedPotential_contDiff (prior C) (hMaps hq)
  have hg := gradient_clm (heatPotential (prior C) (1-q.1^2)) hc q.2
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change inner ℝ (matrix C q.1 q.2 u) v=inner ℝ (R (h (z q) u)) v
  calc
    _ = fderiv ℝ (fderiv ℝ (heatPotential (prior C) (1-q.1^2))) q.2 u v := hg.2 u v
    _ = h (z q) u v := by
      change _ = fderiv ℝ (fderiv ℝ (smoothedPotential (prior C) (Real.sqrt (1-q.1^2)))) q.2 u v
      rw [hv]
    _ = _ := toDual_symm_apply.symm

def clipped (C : Data d) (q : ℝ×X) : H := matrix C (clipClock q.1) q.2

theorem clipped_continuous (C : Data d) : Continuous (clipped C) := by
  let f : ℝ×X→H := fun q=>matrix C q.1 q.2
  let e : ℝ×X→ℝ×X := fun q=>(clipClock q.1,q.2)
  have hc : Continuous (fun q : ℝ×X=>clipClock q.1) := clipClock_continuous.comp continuous_fst
  have he : Continuous e := hc.prodMk continuous_snd
  have hMap : MapsTo e univ T := fun q _=>⟨clipClock_mem q.1,mem_univ _⟩
  have hf : ContinuousOn f T := continuousOn_matrix C
  have hOn : ContinuousOn (f ∘ e) (univ : Set (ℝ×X)) := hf.comp he.continuousOn hMap
  change Continuous (f ∘ e)
  exact continuousOn_univ.mp hOn

def root (C : Data d) (q : ℝ×X) : H :=
  spectralRoot (clipped C q) (VisitGainTimeInitialHessian.actual C (clipClock_mem q.1) q.2).1

theorem root_continuous (C : Data d) : Continuous (root C) :=
  continuous_spectralRoot_psd (clipped C) (clipped_continuous C)
    (fun q=>(VisitGainTimeInitialHessian.actual C (clipClock_mem q.1) q.2).1)
    (fun q v=>((VisitGainTimeInitialHessian.actual C (clipClock_mem q.1) q.2).2.2 v).1)

#print axioms continuousOn_matrix
#print axioms root_continuous
end
end ColdStartV13.VisitGainTimeInitialHessianBorel
