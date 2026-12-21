import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTimeChartJacobi
import ColdStartV13.VisitNativePairAdjoints
import Mathlib.Analysis.Normed.Ring.Units

/-! Pull the genuine Eulerian covector to the fixed raw draw. The
forward Jacobian expression is continuous right through the real
endpoints; it does not use any totalized open-clock score. -/
namespace ColdStartV13.V0808ClosedClockCovector
open Set Filter ContinuousLinearMap
open ColdStartV13.VisitTimeChartJacobi (jac jac_slice)
open ColdStartV13.VisitChartDivergence (logdet pointwise_inverse)
open ColdStartV13.VisitChartContinuity (obs log_pull det_inverse)
open ColdStartV13.VisitNativePairAdjoints (dir)
open scoped Topology Ring
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

def preLog (T : ℝ×E→E) (f : E→ℝ) (R : ℝ×E→ℝ) (z : ℝ×E) : ℝ :=
  Real.log (f z.2)-Real.log (jac T z.1 z.2).det-R (z.1,T z)

def covector (T : ℝ×E→E) (f : E→ℝ) (R : ℝ×E→ℝ)
    (u : E) (z : ℝ×E) : ℝ :=
  fderiv ℝ (preLog T f R) z
    (0,(Ring.inverse (jac T z.1 z.2)) u)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem jac_smooth (T : ℝ×E→E) (hT : ContDiff ℝ 3 T) :
    ContDiff ℝ 2 (fun z : ℝ×E=>jac T z.1 z.2) := by
  let J := (ContinuousLinearMap.compL ℝ E (ℝ×E) E).flip (inr ℝ ℝ E)
  have hJ := J.contDiff.comp (hT.fderiv_right (m:=2) (by norm_num))
  exact hJ

omit [CompleteSpace E] in
theorem pre_smooth (T : ℝ×E→E) (hT : ContDiff ℝ 3 T)
    (f : E→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀y,0<f y) (R : ℝ×E→ℝ)
    (z : ℝ×E) (hJ : (jac T z.1 z.2).det≠0)
    (hR : ContDiffAt ℝ 2 R (z.1,T z)) : ContDiffAt ℝ 2 (preLog T f R) z := by
  have hF := ((hf.log (fun y=>(hfP y).ne')).comp contDiff_snd).contDiffAt (x:=z)
  have hj := (VisitFullArrayChart.determinant_C2 (S:=E)).comp (jac_smooth T hT)
  have hJ' := (hj.contDiffAt (x:=z)).log hJ
  have hR' := hR.comp z ((contDiff_fst.prodMk (hT.of_le (by norm_num))).contDiffAt)
  exact (hF.sub hJ').sub hR'

omit [CompleteSpace E] in
theorem direction (T : ℝ×E→E) (hT : ContDiff ℝ 3 T)
    (f : E→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀y,0<f y) (R : ℝ×E→ℝ)
    (t : ℝ) (e : E≃E) (he : ∀y,e y=T (t,y))
    (hs : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hR : ∀y,ContDiffAt ℝ 2 R (t,y)) (u x : E) :
    dir (fun y=>Real.log (obs e f y)-R (t,y)) u (T (t,x)) =
      covector T f R u (t,x) := by
  let J := jac T t x
  let V := fderiv ℝ e.symm (e x)
  have hD := hT.differentiable (by norm_num)
  have hE : (e : E→E)=(fun y=>T (t,y)) := funext he
  have hEq (y : E) : fderiv ℝ e y=jac T t y := by
    rw [hE]
    exact jac_slice hD t y
  have hCd := hs.differentiable (by norm_num)
  have hId := hi.differentiable (by norm_num)
  obtain ⟨hL,hR'⟩ := pointwise_inverse e hCd hId x
  rw [hEq x] at hL hR'
  let W : (E→L[ℝ]E)ˣ := ⟨J,V,hL,hR'⟩
  have hInv : Ring.inverse J=V := Ring.inverse_unit W
  let L := fun y=>Real.log (obs e f y)-R (t,y)
  let P := preLog T f R
  have hPull (y : E) : L (e y)=P (t,y) := by
    have hp := congrFun (log_pull hCd hId f (fun a=>(hfP a).ne')) y
    change Real.log (obs e f (e y))=Real.log (f y)-logdet e y at hp
    rw [show logdet e y=Real.log (jac T t y).det from by
      unfold logdet
      rw [hEq y,Real.log_abs]] at hp
    unfold L P preLog
    rw [←he y,hp]
  have hpJ := (det_inverse hCd hId x).1
  rw [hEq x] at hpJ
  have hPs := (pre_smooth T hT f hf hfP R (t,x) hpJ (hR (T (t,x)))).differentiableAt (by norm_num)
  have hL' : L = (fun y=>P (t,y)) ∘ e.symm := by
    funext y
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hPull (e.symm y)
  have hp := hPs.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hv := (hId (e x)).hasFDerivAt
  have hp' : HasFDerivAt (fun y=>P (t,y)) ((fderiv ℝ P (t,x)).comp (inr ℝ ℝ E))
      (e.symm (e x)) := by simpa only [Equiv.symm_apply_apply, Function.comp_def, P] using hp
  have h := (hp'.comp (e x) hv).fderiv
  change fderiv ℝ ((fun y=>P (t,y)) ∘ e.symm) (e x)=
    ((fderiv ℝ P (t,x)).comp (inr ℝ ℝ E)).comp V at h
  rw [←he x]
  unfold dir covector
  change fderiv ℝ L (e x) u=fderiv ℝ P (t,x) (0,(Ring.inverse J) u)
  simp only [hL',h,hInv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]

theorem continuous_covector (T : ℝ×E→E) (hT : ContDiff ℝ 3 T)
    (f : E→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀y,0<f y) (R : ℝ×E→ℝ)
    (S : Set (ℝ×E)) (hJ : ∀z∈S,IsUnit (jac T z.1 z.2))
    (hD : ∀z∈S,(jac T z.1 z.2).det≠0)
    (hR : ∀z∈S,ContDiffAt ℝ 2 R (z.1,T z)) (u : E) :
    ContinuousOn (covector T f R u) S := by
  intro z hz
  have hc := (jac_smooth T hT).continuous.continuousAt (x:=z)
  obtain ⟨J,hJu⟩ := hJ z hz
  have hi : ContinuousAt (Ring.inverse : (E→L[ℝ]E)→(E→L[ℝ]E)) (jac T z.1 z.2) :=
    hJu ▸ NormedRing.inverse_continuousAt J
  have ha0 : ContinuousAt (fun p : ℝ×E => Ring.inverse (jac T p.1 p.2)) z :=
    ContinuousAt.comp' hi hc
  have ha := ha0.continuousWithinAt.clm_apply
    (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ×E=>u) S z)
  have hp := ((pre_smooth T hT f hf hfP R z (hD z hz) (hR z hz)).fderiv_right
    (m:=1) (by norm_num)).continuousAt
  have hVec := (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ×E=>(0:ℝ)) S z).prodMk ha
  exact hp.continuousWithinAt.clm_apply hVec

end
end ColdStartV13.V0808ClosedClockCovector

#assert_standard_axioms ColdStartV13.V0808ClosedClockCovector.jac_smooth
#print axioms ColdStartV13.V0808ClosedClockCovector.jac_smooth
#assert_standard_axioms ColdStartV13.V0808ClosedClockCovector.pre_smooth
#print axioms ColdStartV13.V0808ClosedClockCovector.pre_smooth
#assert_standard_axioms ColdStartV13.V0808ClosedClockCovector.direction
#print axioms ColdStartV13.V0808ClosedClockCovector.direction
#assert_standard_axioms ColdStartV13.V0808ClosedClockCovector.continuous_covector
#print axioms ColdStartV13.V0808ClosedClockCovector.continuous_covector
