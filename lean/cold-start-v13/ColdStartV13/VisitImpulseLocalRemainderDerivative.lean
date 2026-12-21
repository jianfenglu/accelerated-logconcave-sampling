import ColdStartV13.VisitImpulseLocalResidualRegularity
import ColdStartV13.VisitImpulseTestIntegrability

/-! The derivative inside the native tested residual is the derivative
in the physical W,G pair, not in the entering ancestral center. -/
namespace ColdStartV13.VisitImpulseLocalRemainderDerivative
open Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseLocalResidualRegularity
open scoped NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem read (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) (x:E) (w v:Z) :
    fderiv ℝ (fun q:Z=>localResidual C.frame hr hr1 t (x,q)) w v=
      fderiv ℝ (localResidual C.frame hr hr1 t) (x,w) (0,v) := by
  let R:=localResidual C.frame hr hr1 t
  let J:=ContinuousLinearMap.inr ℝ E Z
  have hJ:HasFDerivAt (fun q:Z=>(x,q)) J w:=by
    simpa only [J,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
      using ((J.hasFDerivAt (x:=w)).const_add (x,0))
  have hR:HasFDerivAt R (fderiv ℝ R (x,w)) (x,w):=
    ((joint C hr hr1 t).differentiable (by norm_num) (x,w)).hasFDerivAt
  exact congrArg (fun L:Z→L[ℝ]E=>L v) (hR.comp w hJ).fderiv

theorem continuous (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) :
    Continuous (fun a:(E×Z)×Z=>
      fderiv ℝ (fun q:Z=>localResidual C.frame hr hr1 t (a.1.1,q)) a.1.2 a.2) := by
  let R:=localResidual C.frame hr hr1 t
  let J:=ContinuousLinearMap.inr ℝ E Z
  simp_rw [read C hr hr1 t]
  have hR:Continuous (fderiv ℝ R):=(((joint C hr hr1 t).fderiv_right (m:=1) (by norm_num)).continuous)
  exact (hR.comp continuous_fst).clm_apply (J.continuous.comp continuous_snd)

theorem bound (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) :
    ∃K:ℝ≥0,∀x:E,∀w:Z,‖fderiv ℝ (fun q:Z=>localResidual C.frame hr hr1 t (x,q)) w‖≤K := by
  obtain ⟨K,hK⟩:=lipschitz C hr hr1 t
  refine ⟨K,?_⟩
  intro x w
  have hI:LipschitzWith 1 (fun v:Z=>(x,v)) := LipschitzWith.prodMk_left x
  have hR:LipschitzWith K (fun q:Z=>localResidual C.frame hr hr1 t (x,q)) := by
    simpa only [mul_one,Function.comp_def] using hK.comp hI
  exact norm_fderiv_le_of_lipschitz ℝ hR

end
end ColdStartV13.VisitImpulseLocalRemainderDerivative
#print axioms ColdStartV13.VisitImpulseLocalRemainderDerivative.read
#print axioms ColdStartV13.VisitImpulseLocalRemainderDerivative.continuous
#print axioms ColdStartV13.VisitImpulseLocalRemainderDerivative.bound
