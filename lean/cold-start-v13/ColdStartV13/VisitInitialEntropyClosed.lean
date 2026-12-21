import ColdStartV13.VisitInitialEntropyMaterial
import ColdStartV13.VisitFullArrayChart

namespace ColdStartV13.VisitInitialEntropyClosed
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitInitialEntropyMaterial
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

theorem time_zero (P : Measure X) (R : X→L[ℝ]ArraySpace n d) (T : ℝ×E→E)
    (hT : Differentiable ℝ T) (h₀ : ∀ y,T (0,y)=y) (y : E) :
    j P R T 0 y=0 := by
  have hJ := jac_slice hT 0 y
  rw [show (fun x=>T (0,x))=(_root_.id : E→E) from funext h₀,fderiv_id] at hJ
  have h1 : (ContinuousLinearMap.id ℝ E).det=1 := LinearMap.det_id
  simp [j,←hJ,h₀ y,h1]

theorem time_continuous (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]ArraySpace n d) (T : ℝ×E→E) (hT : ContDiff ℝ 2 T)
    (hdet : ∀t∈Icc (0:ℝ) (1/2),∀y,(jac T t y).det≠0) (y : E) :
    ContinuousOn (fun t=>j P R T t y) (Icc (0:ℝ) (1/2)) := by
  intro t ht
  let i : E→L[ℝ]ℝ×E := ContinuousLinearMap.inr ℝ ℝ E
  let K := (ContinuousLinearMap.compL ℝ E (ℝ×E) E).flip i
  have hS : Continuous (fun s : ℝ=>jac T s y) :=
    K.continuous.comp ((hT.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk continuous_const))
  have hD := (determinant_C2 (S:=E)).continuous.comp hS
  have hL : ContinuousAt (fun s=>Real.log |(jac T s y).det|) t := by
    simp only [Real.log_abs]
    exact ContinuousAt.comp' (f:=fun s : ℝ=>(jac T s y).det) (g:=Real.log)
      (Real.continuousAt_log (hdet t ht y)) hD.continuousAt
  have hv : 0<1-t^2 := by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hC : Continuous (fun s : ℝ=>(s,T (s,y))) := continuous_id.prodMk
    (hT.continuous.comp (continuous_id.prodMk continuous_const))
  have hR : ContinuousAt (fun s=>Real.log (rdens P R s (T (s,y)))) t :=
    ContinuousAt.comp' (g:=fun z : ℝ×E=>Real.log (rdens P R z.1 z.2))
      (f:=fun s : ℝ=>(s,T (s,y))) (ref_log_smooth P R t hv (T (t,y))).continuousAt hC.continuousAt
  exact ((continuousAt_const.sub hL).sub hR).continuousWithinAt

theorem space_continuous (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]ArraySpace n d) (T : ℝ×E→E) (hT : ContDiff ℝ 2 T)
    (hdet : ∀t∈Icc (0:ℝ) (1/2),∀y,(jac T t y).det≠0) {t:ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    Continuous (j P R T t) := by
  rw [continuous_iff_continuousAt]
  intro y
  let i : E→L[ℝ]ℝ×E := ContinuousLinearMap.inr ℝ ℝ E
  let K := (ContinuousLinearMap.compL ℝ E (ℝ×E) E).flip i
  have hS : Continuous (fun z : E=>jac T t z) :=
    K.continuous.comp ((hT.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id))
  have hD := (determinant_C2 (S:=E)).continuous.comp hS
  have hL : ContinuousAt (fun z=>Real.log |(jac T t z).det|) y := by
    simp only [Real.log_abs]
    exact ContinuousAt.comp' (f:=fun z : E=>(jac T t z).det) (g:=Real.log)
      (Real.continuousAt_log (hdet t ht y)) hD.continuousAt
  have hv : 0<1-t^2 := by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hC : Continuous (fun z : E=>(t,T (t,z))) := continuous_const.prodMk
    (hT.continuous.comp (continuous_const.prodMk continuous_id))
  have hR : ContinuousAt (fun z=>Real.log (rdens P R t (T (t,z)))) y :=
    ContinuousAt.comp' (g:=fun z : ℝ×E=>Real.log (rdens P R z.1 z.2))
      (f:=fun z : E=>(t,T (t,z))) (ref_log_smooth P R t hv (T (t,y))).continuousAt hC.continuousAt
  have hz : ContinuousAt (fun z=>Real.log (rdens P R 0 z)) y :=
    ContinuousAt.comp' (g:=fun z : ℝ×E=>Real.log (rdens P R z.1 z.2))
      (f:=fun z : E=>((0:ℝ),z)) (ref_log_smooth P R 0 (by norm_num) y).continuousAt
      (continuous_const.prodMk continuous_id).continuousAt
  exact (hz.sub hL).sub hR

#print axioms time_zero
#print axioms time_continuous
#print axioms space_continuous
end
end ColdStartV13.VisitInitialEntropyClosed
