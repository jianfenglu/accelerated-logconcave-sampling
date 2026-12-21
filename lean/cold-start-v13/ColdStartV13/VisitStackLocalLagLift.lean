import ColdStartV13.VisitFreshScheduledLag

namespace ColdStartV13.VisitStackLocalLagLift
open ContinuousLinearMap
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshOutputEnergy
noncomputable section
variable {X B S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "P" => X×B

def chart (θ : X→B≃B) : P≃P :=
  { toFun := fun z=>(z.1,θ z.1 z.2)
    invFun := fun z=>(z.1,(θ z.1).symm z.2)
    left_inv := fun z=>Prod.ext rfl ((θ z.1).symm_apply_apply z.2)
    right_inv := fun z=>Prod.ext rfl ((θ z.1).apply_symm_apply z.2) }

/-- The exact inverse differential of a native local row is Fresh's
lift, including its center derivative. Not just D_A Θ⁻¹ at fixed x. -/
theorem inverse_lift (θ : X→B≃B) (y : P)
    (hF : DifferentiableAt ℝ (chart θ) y)
    (hI : DifferentiableAt ℝ (chart θ).symm (chart θ y))
    (hD : (jac (fun z : P=>θ z.1 z.2) y).det≠0) :
    fderiv ℝ (chart θ).symm (chart θ y)=liftMap (fun z : P=>θ z.1 z.2) y := by
  let ψ := fun z : P=>θ z.1 z.2
  have hψ : DifferentiableAt ℝ ψ y :=
    (ContinuousLinearMap.snd ℝ X B).differentiableAt.comp y hF
  have hF' : fderiv ℝ (chart θ) y=(ContinuousLinearMap.fst ℝ X B).prod (fderiv ℝ ψ y) :=
    ((hasFDerivAt_fst (𝕜:=ℝ) (p:=y)).prodMk hψ.hasFDerivAt).fderiv
  have hcomp := fderiv_comp y hI hF
  have hId : ((chart θ).symm ∘ (chart θ))=(id : P→P) := funext (chart θ).symm_apply_apply
  rw [hId,fderiv_id] at hcomp
  apply ContinuousLinearMap.ext
  intro v
  have hR : fderiv ℝ (chart θ) y (liftMap ψ y v)=v := by
    rw [hF',liftMap_apply]
    exact Prod.ext rfl (lift_right ψ y v hD)
  have H := congrArg (fun L : P→L[ℝ]P=>L (liftMap ψ y v)) hcomp
  change liftMap ψ y v=fderiv ℝ (chart θ).symm (chart θ y)
    (fderiv ℝ (chart θ) y (liftMap ψ y v)) at H
  rw [hR] at H
  exact H.symm

/-- The true row mark in observed directions; p_A is retained in
the adjoint and the separate coboundary is not hidden in the norm. -/
def mark (θ : X→B≃B) (j : P→ℝ) (z : P) (pA : B→L[ℝ]ℝ) : P→L[ℝ]ℝ :=
  let L := liftMap (fun z : P=>θ z.1 z.2) z
  let P₂ := ContinuousLinearMap.snd ℝ X B
  (fderiv ℝ j z).comp L+pA.comp (P₂.comp L-P₂)

theorem pull (θ : X→B≃B) (j : P→ℝ) (out : S→P) (z : S) (pA : B→L[ℝ]ℝ)
    (hO : DifferentiableAt ℝ out z)
    (hF : DifferentiableAt ℝ (chart θ) ((chart θ).symm (out z)))
    (hI : DifferentiableAt ℝ (chart θ).symm (out z))
    (hJ : DifferentiableAt ℝ j ((chart θ).symm (out z)))
    (hD : (jac (fun y : P=>θ y.1 y.2) ((chart θ).symm (out z))).det≠0) :
    let inp := (chart θ).symm ∘ out
    ∀ v, fderiv ℝ (j ∘ inp) z v =
      mark θ j (inp z) pA (fderiv ℝ out z v) +
        pA ((fderiv ℝ out z v).2-(fderiv ℝ inp z v).2) := by
  intro inp v
  let y := (chart θ).symm (out z)
  have hy : chart θ y=out z := (chart θ).apply_symm_apply (out z)
  have hL : fderiv ℝ (chart θ).symm (out z)=liftMap (fun a : P=>θ a.1 a.2) y := by
    have hI' : DifferentiableAt ℝ (chart θ).symm ((chart θ) y) := hy.symm ▸ hI
    simpa only [hy] using inverse_lift θ y hF hI' hD
  have hInp : fderiv ℝ inp z=(liftMap (fun a : P=>θ a.1 a.2) y).comp (fderiv ℝ out z) :=
    (fderiv_comp z hI hO).trans (congrArg (fun L => L.comp (fderiv ℝ out z)) hL)
  have hIC : DifferentiableAt ℝ inp z := hI.comp z hO
  have hJ' : DifferentiableAt ℝ j (inp z) := hJ
  rw [fderiv_comp z hJ' hIC,hInp]
  have hsnd (w : P) : (ContinuousLinearMap.snd ℝ X B) w=w.2 := rfl
  simp only [mark,Function.comp_apply,ContinuousLinearMap.comp_apply,_root_.add_apply,
    _root_.sub_apply,hsnd,map_sub,y,inp]
  ring
end
end ColdStartV13.VisitStackLocalLagLift
#print axioms ColdStartV13.VisitStackLocalLagLift.inverse_lift
#print axioms ColdStartV13.VisitStackLocalLagLift.pull
