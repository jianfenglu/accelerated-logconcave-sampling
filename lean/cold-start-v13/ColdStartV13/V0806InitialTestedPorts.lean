import ColdStartV13.V0806NativeRootResidual
import ColdStartV13.V0806PaddedRelativeScore
import ColdStartV13.VisitFreshOutputEnergy
import ColdStartV13.StandardAxiomAudit

/-! On the original one-row lift, testing a physical pair of directions only
requires the inverse differential of the *small* forward chart. The same
formula includes the horizontal and vertical residual, including a zero
retained length. No entropy or time-averaged chart selector enters. -/
namespace ColdStartV13.V0806InitialTestedPorts
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches logChart)
open ColdStartV13.VisitCoefficientInitialPiola (tape)
open ColdStartV13.VisitCoefficientInitialPiolaLift (split)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitCoefficientInitialZeroFibre (gaussianScore)
open ColdStartV13.VisitFreshOutputEnergy (liftMap liftMap_apply)
open ColdStartV13.VisitFreshPiola (jac lift_right)
open ColdStartV13.ImplicitRowBlockLift (projectBlock projectBlock_basis)
open scoped RealInnerProductSpace
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => X×A

/-- Differentiate the exact relative likelihood along the preimage of a
small test under the *same* fitted map; there is no derivative of a
different marginal or independent copy. -/
theorem tested (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (C : S→S) (F : X×X→X)
    (hC : ∀y,C y=(y.1,y.2+R (F (y.1,R.adjoint y.2)-R.adjoint y.2))) (hF : Differentiable ℝ F)
    (L L₀ : S→ℝ) (J : X×X→ℝ) (hL : Differentiable ℝ L) (h₀ : Differentiable ℝ L₀)
    (hJ : Differentiable ℝ J) (hPull : ∀y,L (C y)=L₀ y+J (y.1,R.adjoint y.2))
    (y : S) (zβ : X) (s : ℝ) (hJac : (jac F (y.1,R.adjoint y.2)).det≠0)
    (hRaw : ∀a,fderiv ℝ L₀ y (0,R a)=s*inner ℝ zβ a) (v : X×X) :
    let K := liftMap F (y.1,R.adjoint y.2)
    (fderiv ℝ L (C y)-fderiv ℝ L₀ y) (v.1,R v.2)=
      fderiv ℝ J (y.1,R.adjoint y.2) (K v)+s*inner ℝ zβ ((K v).2-v.2) := by
  intro K
  let P := fst ℝ X A
  let B := snd ℝ X A
  let Q := P.prod (R.adjoint.comp B)
  let dF := (fderiv ℝ F (Q y)).comp Q
  let T := P.prod (B+R.comp (dF-R.adjoint.comp B))
  have hDC : HasFDerivAt C T y := by
    rw [funext hC]
    exact P.hasFDerivAt.prodMk (B.hasFDerivAt.add (R.hasFDerivAt.comp y
      (((hF (Q y)).hasFDerivAt.comp y Q.hasFDerivAt).sub (R.adjoint.comp B).hasFDerivAt)))
  let w := K v
  let u : S := (v.1,R w.2)
  have hw : w.1=v.1 := rfl
  have hQR : R.adjoint (R w.2)=w.2 := DFunLike.congr_fun hR _
  have hQ : Q u=w := Prod.ext hw.symm hQR
  have hFv : fderiv ℝ F (Q y) w=v.2 := lift_right F _ v hJac
  have hT : T u=(v.1,R v.2) := by
    refine Prod.ext rfl ?_
    change R w.2+R (fderiv ℝ F (Q y) (Q u)-R.adjoint (R w.2))=R v.2
    rw [hQ,hFv,hQR,map_sub]
    abel
  have hEq : (L ∘ C)=(fun z=>L₀ z+J (Q z)) := funext hPull
  have h₁ := ((hL (C y)).hasFDerivAt.comp y hDC).fderiv
  have h₂ := ((h₀ y).hasFDerivAt.add ((hJ (Q y)).hasFDerivAt.comp y Q.hasFDerivAt)).fderiv
  rw [hEq] at h₁
  have H := DFunLike.congr_fun (h₁.symm.trans h₂) u
  change fderiv ℝ L (C y) (T u)=fderiv ℝ L₀ y u+fderiv ℝ J (Q y) (Q u) at H
  rw [hT,hQ] at H
  have hu : u=(v.1,R v.2)+(0,R (w.2-v.2)) := by
    refine Prod.ext (by simp [u]) ?_
    change R w.2=R v.2+R (w.2-v.2)
    rw [map_sub]
    abel
  rw [hu,map_add,hRaw] at H
  have hh : fderiv ℝ L (C y) (v.1,R v.2)-fderiv ℝ L₀ y (v.1,R v.2)=
      fderiv ℝ J (Q y) w+s*inner ℝ zβ (w.2-v.2) := by
    linarith only [H]
  exact hh

def port (b : Bool) : X→L[ℝ](X×X) := if b then inr ℝ X X else inl ℝ X X

/-- Riesz identification for either genuine row of the original physical
initial chart. Unlike a finite-dimensional norm comparison, it is an
equality of actual covectors at the actual point. -/
theorem row (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (θ : X→X≃ᵐX)
    (hθ : Matches C t θ) (x z₀ zβ : X) (s : ℝ) (b : Bool) (v : X) :
    let K := liftMap (fun q : X×X=>θ q.1 q.2) (x,z₀)
    let M := fderiv ℝ (logChart C t θ) (x,z₀)
    let a := port b v
    M (K a)+s*inner ℝ zβ ((K a).2-a.2)=
      inner ℝ (V0806NativeRootResidual.side C t x s z₀ zβ b) v := by
  intro K₀ M₀ a₀
  let sndX := snd ℝ X X
  let I := port (d:=d) b
  let L : X→L[ℝ]ℝ := (M₀.comp K₀).comp I+s • (innerSL ℝ zβ).comp ((sndX.comp K₀-sndX).comp I)
  have hL (w : X) : L w=M₀ (K₀ (I w))+s*inner ℝ zβ ((K₀ (I w)).2-(I w).2) := rfl
  have hV (i : Fin d) : split (basisDir (b,i))=I (basisDir i) := by
    cases b <;> simp [I,port,split,projectBlock_basis]
  have hRow (i : Fin d) : L (basisDir i)=V0806NativeRootResidual.side C t x s z₀ zβ b i := by
    have hR : M₀ (K₀ (split (basisDir (b,i))))=gaussianScore C t x z₀ (b,i) :=
      (VisitCoefficientInitialNativeLag.row C ht hθ (b,i) x z₀).symm
    have hT : (K₀ (split (basisDir (b,i)))).2-(split (basisDir (b,i))).2=
        tape (VisitCoefficientConcreteInitial.matrix C t) (b,i) x z₀ :=
      (VisitCoefficientInitialNativeLag.tape_eq C ht hθ (b,i) x z₀).symm
    rw [hV] at hR hT
    rw [hL,hR,hT]
    rfl
  have hX : ∑ j : Fin d,v j • basisDir j=v := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,basisDir]
      using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  rw [show M₀ (K₀ a₀)+s*inner ℝ zβ ((K₀ a₀).2-a₀.2)=L v from rfl,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  calc
    L v=L (∑ j : Fin d,v j • basisDir j) := congrArg L hX.symm
    _=∑ j : Fin d,v j*V0806NativeRootResidual.side C t x s z₀ zβ b j := by
      rw [map_sum]
      simp only [map_smul,hRow,smul_eq_mul]
    _=_ := by simp only [Pi.star_apply,star_trivial]

end
end ColdStartV13.V0806InitialTestedPorts
#assert_standard_axioms ColdStartV13.V0806InitialTestedPorts.tested
#assert_standard_axioms ColdStartV13.V0806InitialTestedPorts.row
