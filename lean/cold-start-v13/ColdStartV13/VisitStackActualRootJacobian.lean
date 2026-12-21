import ColdStartV13.VisitStackNativeInitialJoint
import ColdStartV13.VisitPositionFixedStackChart
import Mathlib.Analysis.Normed.Operator.Banach

namespace ColdStartV13.VisitStackActualRootJacobian
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackInitialOnlyAdjoint ColdStartV13.VisitPositionFixedStackChart
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open scoped ContDiff
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => Array E n
local notation "Z" => V (Idx n×Fin d)

def flatEquiv : A≃L[ℝ]Z := ContinuousLinearEquiv.equivOfInverse flatten VisitStackFlatRows.splitCLM split_flatten flatten_split

def fullJacobian (h : E×A≃E×A) (hp : ∀ y,(h y).1=y.1)
    (he : ContDiff ℝ 1 h) (hi : ContDiff ℝ 1 h.symm) (x : E) (a : A) : Z≃L[ℝ]Z :=
  flatEquiv.symm.trans ((arrayJacobian h hp he hi x a).trans flatEquiv)

theorem fullJacobian_eq (P : Program E n) (h : E×A≃E×A) (hp : ∀ y,(h y).1=y.1)
    (he : ContDiff ℝ 1 h) (hi : ContDiff ℝ 1 h.symm)
    (hObs : ∀ y,(h y).2=observedArray P y) (x : E) (a : A) (u : Z) :
    fullJacobian h hp he hi x a u=flatJacobian P x a u := by
  change flatten ((arrayJacobian h hp he hi x a).toContinuousLinearMap
    (VisitStackFlatRows.splitCLM u)) = _
  rw [(arrayJacobian_original h hp he hi x a).1]
  have hx : output h x=(fun b=>observedArray P (x,b)) := funext fun b=>hObs (x,b)
  rw [hx]
  rfl

def rootDerivative (P : Program E n) (x : E) (a : A) : E→L[ℝ]E :=
  fderiv ℝ (fun b=>rootFun P (x,b)) (read (rootIdx n) a)

theorem root_commutes (P : Program E n) (hP : smooth 1 P)
    (h : E×A≃E×A) (hp : ∀ y,(h y).1=y.1)
    (he : ContDiff ℝ 1 h) (hi : ContDiff ℝ 1 h.symm) (hObs : ∀ y,(h y).2=observedArray P y)
    (x : E) (a : A) (u : Z) :
    projectBlock (rootIdx n) (fullJacobian h hp he hi x a u) =
      rootDerivative P x a (projectBlock (rootIdx n) u) := by
  classical
  rw [fullJacobian_eq P h hp he hi hObs]
  exact native_root_J P hP x a u

/-- The exact root factor is invertible: it is the finite
dimensional surjective quotient of the invertible native chart,
and the quotient map has its physical first-row inclusion. -/
theorem root_surjective (P : Program E n) (hP : smooth 1 P)
    (h : E×A≃E×A) (hp : ∀ y,(h y).1=y.1)
    (he : ContDiff ℝ 1 h) (hi : ContDiff ℝ 1 h.symm) (hObs : ∀ y,(h y).2=observedArray P y)
    (x : E) (a : A) : Function.Surjective (rootDerivative P x a) := by
  classical
  let j := fullJacobian h hp he hi x a
  let b := rootIdx n
  intro w
  let u : Z := j.symm (includeBlock b w)
  refine ⟨projectBlock b u,?_⟩
  rw [←root_commutes P hP h hp he hi hObs x a u]
  change projectBlock b (j (j.symm (includeBlock b w)))=w
  rw [j.apply_symm_apply]
  apply PiLp.ext
  intro k
  simp

def rootJacobian (P : Program E n) (hP : smooth 1 P)
    (h : E×A≃E×A) (hp : ∀ y,(h y).1=y.1)
    (he : ContDiff ℝ 1 h) (hi : ContDiff ℝ 1 h.symm) (hObs : ∀ y,(h y).2=observedArray P y)
    (x : E) (a : A) : E≃L[ℝ]E := by
  have hs := root_surjective P hP h hp he hi hObs x a
  have hi' : Function.Injective (rootDerivative P x a) :=
    (LinearMap.injective_iff_surjective (f:=(rootDerivative P x a).toLinearMap)).2 hs
  exact ContinuousLinearEquiv.ofBijective (rootDerivative P x a)
    (LinearMap.ker_eq_bot.mpr hi') (LinearMap.range_eq_top.mpr hs)

theorem rootJacobian_eq (P : Program E n) (hP : smooth 1 P)
    (h : E×A≃E×A) (hp : ∀ y,(h y).1=y.1)
    (he : ContDiff ℝ 1 h) (hi : ContDiff ℝ 1 h.symm) (hObs : ∀ y,(h y).2=observedArray P y)
    (x : E) (a : A) (v : E) :
    rootJacobian P hP h hp he hi hObs x a v=rootDerivative P x a v := rfl

#print axioms rootJacobian_eq
#print axioms root_commutes
end
end ColdStartV13.VisitStackActualRootJacobian
