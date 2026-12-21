import ColdStartV13.VisitStackMixedCorrection

namespace ColdStartV13.VisitStackMixedChronology
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackMixedCorrection
open ColdStartV13.VisitStackRawObservedEquation
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem array_conjugacy {n : ℕ} (R : Radii n) (P : Program E n) (x : E) (a : Array E n) :
    observedArray (scaled R P) (x,forward R a)=forward R (observedArray P (x,a)) := by
  unfold observedArray
  rw [pack_forward,(center_and_chart_conjugate R P).2,packed_chart_split,←pack_forward]
  simp only [unpack_pack]

/-- Exact native equation with unscaled raw and observed outputs.
The ancestor is read using the original physical radius via the
same contraction as the observed chronological chart. -/
theorem native_equation {n : ℕ} (R : Radii n) (P : Program E n) (y : E×Array E n) :
    let p := scaled R P
    let F := observedArray P
    F y=y.2+primitive R P (routed (Lx p) ((La p).comp (forward R))
      ((Lb p).comp (forward R)) F y) := by
  intro p F
  have he := exact_routed_equation p (y.1,forward R y.2)
  change observedArray p (y.1,forward R y.2)=forward R y.2+_ at he
  rw [array_conjugacy] at he
  have hh : routed (Lx p) (La p) (Lb p) (observedArray p) (y.1,forward R y.2) =
    routed (Lx p) ((La p).comp (forward R)) ((Lb p).comp (forward R)) F y := by
    change Lx p y.1+La p (forward R y.2)+Lb p (observedArray p (y.1,forward R y.2))=_
    rw [array_conjugacy]
    rfl
  rw [hh,←primitive_scale_exact,←map_add] at he
  have h := congrArg (fun z=>VisitStackArrayScale.inverse R z) he
  simpa only [backward_forward,F] using h

theorem derivative_native_equation {n : ℕ} (R : Radii n) (P : Program E n)
    (hp : smooth 1 P) (hg : Differentiable ℝ (primitive R P)) (x : E) (a v : Array E n) :
    let p := scaled R P
    let L₀ := (La p).comp (forward R)
    let L₁ := (Lb p).comp (forward R)
    let F := observedArray P
    let J := fderiv ℝ (fun b=>F (x,b)) a
    let D := fderiv ℝ (primitive R P) (routed (Lx p) L₀ L₁ F (x,a))
    let w := J v-v
    w=D ((L₀+L₁) v)+(D.comp L₁) w := by
  intro p L₀ L₁ F J D w
  exact vertical_equation (Lx p) L₀ L₁ F (primitive R P)
    ((observed_reg P hp).differentiable one_ne_zero) hg (native_equation R P) x a v

#print axioms native_equation
#print axioms derivative_native_equation
end
end ColdStartV13.VisitStackMixedChronology
