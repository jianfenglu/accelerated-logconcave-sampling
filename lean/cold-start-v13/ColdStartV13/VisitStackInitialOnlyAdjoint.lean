import ColdStartV13.VisitWeightedStackInversePosition
import ColdStartV13.VisitStackFlatRows
import ColdStartV13.VisitStackProgramRegularity
import ColdStartV13.ImplicitRowBlockHessian

namespace ColdStartV13.VisitStackInitialOnlyAdjoint
open ContinuousLinearMap
open ColdStartV13.VisitGramGeometry
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackFlatRows ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open scoped ContDiff
noncomputable section

section Algebra
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Solving the transposed chronological Jacobian with a root-only
column does not create a later row. This holds for the whole
invertible Jacobian, not just the first term of a perturbative series. -/
theorem inverse_root (P : Z→L[ℝ]Y) (J : Z≃L[ℝ]Z) (J₀ : Y≃L[ℝ]Y)
    (h : ∀ y,P (J y)=J₀ (P y)) (z : Y) :
    J.symm.toContinuousLinearMap.adjoint (P.adjoint z)=P.adjoint (J₀.symm.toContinuousLinearMap.adjoint z) := by
  have he : P.comp J.symm.toContinuousLinearMap=J₀.symm.toContinuousLinearMap.comp P := by
    ext y
    change P (J.symm y)=J₀.symm (P y)
    apply J₀.injective
    rw [←h, J.apply_symm_apply, J₀.apply_symm_apply]
  have he' := congrArg (fun K : Z→L[ℝ]Y=>K.adjoint) he
  rw [adjoint_comp,adjoint_comp] at he'
  exact DFunLike.congr_fun he' z

/-- Spatial differentiation of the full inverse transpose at
fixed observations reduces to the literal root derivative. -/
theorem derivative_root (P : Z→L[ℝ]Y) (J : X→Z≃L[ℝ]Z) (J₀ : X→Y≃L[ℝ]Y)
    (h : ∀ x y,P (J x y)=J₀ x (P y)) (z : Y) (x : X)
    (hd : DifferentiableAt ℝ (fun y=>(J₀ y).symm.toContinuousLinearMap.adjoint z) x) :
    fderiv ℝ (fun y=>(J y).symm.toContinuousLinearMap.adjoint (P.adjoint z)) x =
      P.adjoint.comp (fderiv ℝ (fun y=>(J₀ y).symm.toContinuousLinearMap.adjoint z) x) := by
  have he : (fun y=>(J y).symm.toContinuousLinearMap.adjoint (P.adjoint z)) =
      P.adjoint ∘ (fun y=>(J₀ y).symm.toContinuousLinearMap.adjoint z) :=
    funext fun y=>inverse_root P (J y) (J₀ y) (h y) z
  rw [he]
  exact (P.adjoint.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
end Algebra

section Native
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => Array E n
local notation "Z" => V (Idx n×Fin d)

def rootIdx : (n : ℕ)→Idx n
  | 0=>()
  | n+1=>Sum.inl (rootIdx n)

def rootFun : {n : ℕ}→Program E n→E×E→E
  | _,.root _ f=>f
  | _,.block P _ _ _=>rootFun P

theorem observed_root (P : Program E n) (x : E) (a : A) :
    read (rootIdx n) (observedArray P (x,a))=rootFun P (x,read (rootIdx n) a) := by
  induction P with
  | root _ f => rfl
  | @block n P b c f ih =>
    change read (rootIdx n) (observedArray P (x,a.1))=
      rootFun P (x,read (rootIdx n) a.1)
    exact ih a.1

theorem root_smooth (P : Program E n) {k : Reg} (h : smooth k P) :
    ContDiff ℝ k (rootFun P) := by
  induction P with
  | root _ f => exact h
  | block P _ _ _ ih => exact ih h.1

def flatJacobian (P : Program E n) (x : E) (a : A) : Z→L[ℝ]Z :=
  flatten.comp ((fderiv ℝ (fun b=>observedArray P (x,b)) a).comp (VisitStackFlatRows.splitCLM (n:=n) (d:=d)))

/-- The first row of the actual Euclidean Jacobian is the
physical root derivative and sees no later raw Gaussian slot. -/
theorem native_root_J (P : Program E n) (hP : smooth 1 P) (x : E) (a : A) (z : Z) :
    projectBlock (rootIdx n) (flatJacobian P x a z)=
      fderiv ℝ (fun b=>rootFun P (x,b)) (read (rootIdx n) a) (projectBlock (rootIdx n) z) := by
  classical
  let R : A→L[ℝ]E := VisitStackArrayRows.read (rootIdx n)
  let S := projectBlock (ι:=Fin d) (rootIdx n)
  let F := fun b : A=>observedArray P (x,b)
  let G := fun b : E=>rootFun P (x,b)
  have hd₀ : ContDiff ℝ 1 F := (observed_reg P hP).comp ((contDiff_const (c:=x)).prodMk contDiff_id)
  have hd₁ : ContDiff ℝ 1 G := (root_smooth P hP).comp ((contDiff_const (c:=x)).prodMk contDiff_id)
  have hEqu : R ∘ F=G ∘ R := funext (observed_root P x)
  have hL := (R.hasFDerivAt.comp a ((hd₀.differentiable one_ne_zero a).hasFDerivAt)).fderiv
  have hR := (((hd₁.differentiable one_ne_zero (R a)).hasFDerivAt).comp a R.hasFDerivAt).fderiv
  have hDiff : R.comp (fderiv ℝ F a)=(fderiv ℝ G (R a)).comp R := by
    rw [hEqu] at hL
    exact hL.symm.trans hR
  have hFlat (w : A) : S (flatten w)=R w := by
    apply PiLp.ext
    intro k
    exact (projectBlock_apply (rootIdx n) (flatten w) k).trans (flatten_coord w (rootIdx n) k)
  have hSplit : R (VisitStackFlatRows.splitCLM z)=S z := by
    exact (hFlat (split z)).symm.trans (congrArg S (flatten_split z))
  change S (flatten ((fderiv ℝ F a) (VisitStackFlatRows.splitCLM z)))=fderiv ℝ G (R a) (S z)
  rw [hFlat,←comp_apply,hDiff,comp_apply,hSplit]

#print axioms inverse_root
#print axioms derivative_root
#print axioms native_root_J
end Native
end
end ColdStartV13.VisitStackInitialOnlyAdjoint
