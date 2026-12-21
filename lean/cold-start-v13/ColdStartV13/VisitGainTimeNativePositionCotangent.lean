import ColdStartV13.VisitGainTimeInitialInversePath

/-! The actual initial position covector at fixed observed array,
not at fixed raw tape. The difference from the raw position score
is the true left inverse-root chart adjoint. -/
namespace ColdStartV13.VisitGainTimeNativePositionCotangent
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitFullArrayChart (replaceRow rowEquiv read_replaceRow)
open ColdStartV13.VisitChartDivergence (pointwise_inverse)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitFreshPiola (jac)
open ColdStartV13.VisitGainTimeInitialInversePath (pair inverse)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem replace_left (R : X→L[ℝ]A) (G : X×X→X) (hG : Differentiable ℝ G)
    (y : S) (v : X) :
    fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y (v,0)=
      (v,R (fderiv ℝ G (y.1,R.adjoint y.2) (v,0))) := by
  let Q : S→L[ℝ](X×X) := (fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))
  let Z := fderiv ℝ G (Q y)
  have h := (((fst ℝ X A).hasFDerivAt).prodMk ((snd ℝ X A).hasFDerivAt.add
    (R.hasFDerivAt.comp y (((hG (Q y)).hasFDerivAt.comp y Q.hasFDerivAt).sub
      (R.adjoint.comp (snd ℝ X A)).hasFDerivAt)))).fderiv
  change fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y =
    (fst ℝ X A).prod (snd ℝ X A+R.comp (Z.comp Q-R.adjoint.comp (snd ℝ X A))) at h
  rw [h]
  change (v,0+R (Z (v,R.adjoint 0)-R.adjoint 0))=(v,R (Z (v,0)))
  simp only [map_zero,sub_zero,zero_add]

theorem inverse_left (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hS : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (e : S≃S) (hE : ∀ y,e y=replaceRow R (fun x z=>D x z) y) (y : S) (v : X)
    (hJ : (jac (fun z : X×X=>D z.1 z.2) (y.1,R.adjoint y.2)).det≠0) :
    let K := liftMap (fun z : X×X=>D z.1 z.2) (y.1,R.adjoint y.2)
    fderiv ℝ e.symm (e y) (v,0)=(v,R (K (v,0)).2) := by
  intro K
  let g := fun z : X×X=>(D z.1).symm z.2
  have he : e=rowEquiv R hR D := Equiv.ext hE
  have hInv : ⇑e.symm=replaceRow R (fun x z=>g (x,z)) := by rw [he]; rfl
  have hPos : (e y).1=y.1 := by simp only [hE,replaceRow]
  have hRoot : R.adjoint (e y).2=D y.1 (R.adjoint y.2) := by
    rw [hE,read_replaceRow R hR]
  let p := (y.1,D y.1 (R.adjoint y.2))
  have hPair : fderiv ℝ (pair D).symm p=(fst ℝ X X).prod (fderiv ℝ g p) :=
    ((fst ℝ X X).hasFDerivAt.prodMk (hI p).hasFDerivAt).fderiv
  have hK : fderiv ℝ (pair D).symm p=K :=
    inverse D hS hI y.1 (R.adjoint y.2) hJ
  have hv : fderiv ℝ g p (v,0)=(K (v,0)).2 := by
    rw [hPair] at hK
    exact congrArg (fun Z : (X×X)→L[ℝ](X×X)=>(Z (v,0)).2) hK
  rw [hInv,replace_left R g hI,hPos,hRoot,hv]

theorem exact_left (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hS : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (e : S≃S) (hE : ∀ y,e y=replaceRow R (fun x z=>D x z) y)
    (he : Differentiable ℝ e) (hi : Differentiable ℝ e.symm)
    (L L₀ J : S→ℝ) (hL : Differentiable ℝ L) (hL₀ : Differentiable ℝ L₀)
    (hJ : Differentiable ℝ J) (hPull : L ∘ e=fun y=>L₀ y+J y)
    (y : S) (v z : X) (s : ℝ)
    (hJac : (jac (fun z : X×X=>D z.1 z.2) (y.1,R.adjoint y.2)).det≠0)
    (hRaw : ∀w,fderiv ℝ L₀ y (0,R w)=s*inner ℝ z w) :
    let K := liftMap (fun z : X×X=>D z.1 z.2) (y.1,R.adjoint y.2)
    let w := (K (v,0)).2
    fderiv ℝ L (e y) (v,0)=
      fderiv ℝ L₀ y (v,0)+(fderiv ℝ J y (v,R w)+s*inner ℝ z w) := by
  intro K w
  have hI₀ : fderiv ℝ e.symm (e y) (v,0)=(v,R w) := inverse_left R hR D hS hI e hE y v hJac
  have hv := congrArg (fun Z : S→L[ℝ]S=>Z (v,0)) (pointwise_inverse e he hi y).1
  change fderiv ℝ e y (fderiv ℝ e.symm (e y) (v,0))=(v,0) at hv
  rw [hI₀] at hv
  have hL₁ := ((hL (e y)).hasFDerivAt.comp y (he y).hasFDerivAt).fderiv
  have hR₁ : fderiv ℝ (L ∘ e) y=fderiv ℝ L₀ y+fderiv ℝ J y := by
    rw [hPull]
    exact ((hL₀ y).hasFDerivAt.add (hJ y).hasFDerivAt).fderiv
  have h := congrArg (fun Z : S→L[ℝ]ℝ=>Z (v,R w)) (hL₁.symm.trans hR₁)
  change fderiv ℝ L (e y) (fderiv ℝ e y (v,R w))=
    fderiv ℝ L₀ y (v,R w)+fderiv ℝ J y (v,R w) at h
  rw [hv] at h
  have hEq : (v,R w)=(v,0)+(0,R w) := by exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [h,hEq,map_add,hRaw]
  ring

#print axioms replace_left
#print axioms inverse_left
#print axioms exact_left
end
end ColdStartV13.VisitGainTimeNativePositionCotangent

