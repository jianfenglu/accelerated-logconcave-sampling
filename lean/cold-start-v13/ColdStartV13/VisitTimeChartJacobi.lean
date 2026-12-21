import ColdStartV13.VisitChartContinuity
namespace ColdStartV13.VisitTimeChartJacobi
open Set Filter
open scoped Topology
open ColdStartV13.VisitCoordinateJacobi ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 600000

def vel (F : ℝ×E→E) (t : ℝ) (x : E) := fderiv ℝ F (t,x) (1,0)
def jac (F : ℝ×E→E) (t : ℝ) (x : E) := (fderiv ℝ F (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
def adv (F : ℝ×E→E) (e : E≃E) (t : ℝ) (y : E) := vel F t (e.symm y)

omit [FiniteDimensional ℝ E] in
theorem jac_slice {F : ℝ×E→E} (hF : Differentiable ℝ F) (t : ℝ) (x : E) :
    fderiv ℝ (fun u => F (t,u)) x = jac F t x :=
  ((hF _).hasFDerivAt.comp x (hasFDerivAt_prodMk_right _ _)).fderiv

theorem time_jacobi (F : ℝ×E→E) (hF : ContDiff ℝ 2 F) (t : ℝ) (x : E)
    (e : E≃E) (he : ∀ z,e z=F (t,z)) (hi : Differentiable ℝ e.symm) :
    HasDerivAt (fun u => Real.log |(jac F u x).det|) (div (adv F e t) (e x)) t := by
  let i : E→L[ℝ]ℝ×E := ContinuousLinearMap.inr ℝ ℝ E
  let a : ℝ×E := (1,0)
  let B := jac F t x
  let V := fderiv ℝ e.symm (e x)
  let H := fderiv ℝ (fderiv ℝ F) (t,x)
  let M := (H a).comp i
  have hFd := hF.differentiable (by norm_num)
  have heq : ⇑e = fun z => F (t,z) := funext he
  have hd : Differentiable ℝ e := heq ▸ hFd.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun z : E => (t,z))).differentiable_one)
  obtain ⟨h₁,h₂⟩ := pointwise_inverse e hd hi x
  have heB : fderiv ℝ e x = B := heq ▸ jac_slice hFd t x
  rw [heB] at h₁ h₂
  let A := ContinuousLinearEquiv.equivOfInverse' B V h₁ h₂
  have hn : B.det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hH := (hF.fderiv_right (m:=1) (by norm_num)).differentiable_one (t,x)
  have htime : HasDerivAt (fun u : ℝ => (u,x)) a t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  let K := (ContinuousLinearMap.compL ℝ E (ℝ×E) E).flip i
  have hJ : HasDerivAt (fun u => jac F u x) M t :=
    K.hasFDerivAt.comp_hasDerivAt t (hH.hasFDerivAt.comp_hasDerivAt t htime)
  have hdet := ColdStartV13.VisitFullArrayChart.determinant_C2 (S:=E) |>.differentiable (by norm_num)
  have hdetB : HasFDerivAt (fun D : E→L[ℝ]E => D.det) (fderiv ℝ (fun D : E→L[ℝ]E => D.det) A.toContinuousLinearMap)
      (jac F t x) := (hdet B).hasFDerivAt
  have hJdet : HasDerivAt (fun u => (jac F u x).det) (fderiv ℝ (fun D : E→L[ℝ]E => D.det) A.toContinuousLinearMap M) t := HasFDerivAt.comp_hasDerivAt (l := fun D : E→L[ℝ]E => D.det) (f := fun u => jac F u x) t hdetB hJ
  have h := hJdet.log hn
  rw [fderiv_det_eq] at h
  have hlog : HasDerivAt (fun u => Real.log |(jac F u x).det|)
      (LinearMap.trace ℝ E (V.comp M).toLinearMap) t := by
    simpa only [Real.log_abs,Function.comp_apply,show A.toContinuousLinearMap.det=B.det from rfl,
      show A.symm.toContinuousLinearMap=V from rfl,show (jac F t x).det=B.det from rfl,mul_div_cancel_left₀ _ hn] using h
  let ev : ((ℝ×E)→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.apply ℝ E a
  have hvel : HasFDerivAt (vel F t) ((ev.comp H).comp i) x :=
    (ev.hasFDerivAt.comp _ hH.hasFDerivAt).comp x (hasFDerivAt_prodMk_right _ _)
  have hM : (ev.comp H).comp i = M := by
    ext v
    exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  rw [hM] at hvel
  have hvel' : HasFDerivAt (vel F t) M (e.symm (e x)) := by simpa only [Equiv.symm_apply_apply] using hvel
  have ha := (hvel'.comp (e x) (hi (e x)).hasFDerivAt).fderiv
  change HasDerivAt _ (LinearMap.trace ℝ E (fderiv ℝ (vel F t ∘ e.symm) (e x)).toLinearMap) t
  rw [ha,show (M.comp (fderiv ℝ e.symm (e x))).toLinearMap=M.toLinearMap.comp V.toLinearMap from rfl,
    LinearMap.trace_comp_comm']
  exact hlog
end
end ColdStartV13.VisitTimeChartJacobi
#print axioms ColdStartV13.VisitTimeChartJacobi.time_jacobi
