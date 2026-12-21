import ColdStartV13.VisitStackInitialFibreInverse
import ColdStartV13.VisitStackNativeLeaves
import ColdStartV13.VisitStackInitialBankMatch

namespace ColdStartV13.VisitStackNativeInitialJoint
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackInitialOnlyAdjoint
open ColdStartV13.VisitStackInitialBankMatch ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitInitialPhysicalMarks
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open scoped ContDiff
noncomputable section
variable {d p n : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)
local notation "W" => V (Bool×Fin d)

def paddedCorrection (F : Frame p q L E) (t : ℝ) : W→W :=
  includeBlock true ∘ VisitInitialPhysicalMarks.read F t false

theorem realized_root (F : Frame p q L E) (hp : 1≤p)
    {R : Radii n} {P : Program E n} (hP : Realized F hp R P) :
    ∃ t ∈ Icc (0:ℝ) (1/2),∀ u : E×E,
      rootFun P u=u.2+VisitInitialPhysicalMarks.read F t false (twoBlock u) := by
  induction hP with
  | root v hv f hf =>
    refine ⟨v/2,⟨by linarith [hv.1],by linarith [hv.2]⟩,?_⟩
    intro u
    change f u=u.2+VisitInitialPhysicalMarks.read F (v/2) false (twoBlock u)
    have h := root_primitive F hp v f hf u
    change f u-u.2=VisitInitialPhysicalMarks.read F (v/2) false (twoBlock u) at h
    rw [←h]
    abel
  | append hP r hr hr₁ u a b f hf ih =>
    exact ih

/-- Inserting a test in the original momentum slot commutes with
the true joint Gaussian Jacobian and the exact initial fibre
Jacobian. The position column is still present in the joint map. -/
theorem joint_insertion (F : Frame p q L E) (t : ℝ)
    (hS : ContDiff ℝ 1 (paddedCorrection F t)) {P : Program E n} (hP : smooth 1 P)
    (hh : ∀ u : E×E,rootFun P u=u.2+VisitInitialPhysicalMarks.read F t false (twoBlock u))
    (x a z : E) :
    (ContinuousLinearMap.id ℝ W+fderiv ℝ (paddedCorrection F t) (twoBlock (x,a)))
      (includeBlock true z) =
      includeBlock true (fderiv ℝ (fun b=>rootFun P (x,b)) a z) := by
  let I := includeBlock (ι:=Fin d) true
  let O := includeBlock (ι:=Fin d) false
  let T := fun w : W=>w+paddedCorrection F t w
  let G := fun b : E=>rootFun P (x,b)
  have hTw : DifferentiableAt ℝ T (twoBlock (x,a)) :=
    differentiableAt_id.add (hS.differentiable one_ne_zero (twoBlock (x,a)))
  have hG : ContDiff ℝ 1 G := (root_smooth P hP).comp ((contDiff_const (c:=x)).prodMk contDiff_id)
  have hMap : T ∘ (fun b : E=>O x+I b)=(fun b : E=>O x+I (G b)) := by
    funext b
    have hJ : O x+I b=twoBlock (x,b) := rfl
    change T (O x+I b)=O x+I (G b)
    rw [hJ]
    change (O x+I b)+I (VisitInitialPhysicalMarks.read F t false (twoBlock (x,b))) =
      O x+I (rootFun P (x,b))
    rw [hh (x,b),map_add,add_assoc]
  have hInsert : HasFDerivAt (fun b : E=>O x+I b) I a :=
    I.hasFDerivAt.const_add (O x)
  have hLeft := (hTw.hasFDerivAt.comp a hInsert).fderiv
  rw [hMap] at hLeft
  have hRight := ((I.hasFDerivAt.comp a ((hG.differentiable one_ne_zero a).hasFDerivAt)).const_add (O x)).fderiv
  have e : (fderiv ℝ T (twoBlock (x,a))).comp I=I.comp (fderiv ℝ G a) := hLeft.symm.trans hRight
  have hT := ((hasFDerivAt_id (𝕜:=ℝ) (twoBlock (x,a))).add
    ((hS.differentiable one_ne_zero (twoBlock (x,a))).hasFDerivAt)).fderiv
  change fderiv ℝ T (twoBlock (x,a))=_ at hT
  rw [←hT]
  exact DFunLike.congr_fun e z

#print axioms realized_root
#print axioms joint_insertion
end
end ColdStartV13.VisitStackNativeInitialJoint
