import ColdStartV13.VisitFreshOutputEnergy
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace ColdStartV13.VisitStackAuxiliaryBPNativeRowDifferential
open ContinuousLinearMap ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.VisitFreshPiola (jac lift_right)
noncomputable section
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "P" => X×E

def forward (ψ : P→E) : P→P := fun a=>(a.1,ψ a)

/-- The exact Piola lift is the derivative of the genuine joint
inverse, also in center directions. -/
theorem inverse (ψ : P→E) (G : P→P) (h : G ∘ forward ψ=id)
    (a v : P) (hψ : DifferentiableAt ℝ ψ a)
    (hG : DifferentiableAt ℝ G (forward ψ a))
    (hJ : (jac ψ a).det≠0) :
    fderiv ℝ G (forward ψ a) v=liftMap ψ a v := by
  have hF : HasFDerivAt (forward ψ)
      ((ContinuousLinearMap.fst ℝ X E).prod (fderiv ℝ ψ a)) a :=
    (hasFDerivAt_fst (𝕜:=ℝ) (p:=a)).prodMk hψ.hasFDerivAt
  have Hd := fderiv_comp a hG hF.differentiableAt
  rw [h,fderiv_id] at Hd
  have H := DFunLike.congr_fun Hd (liftMap ψ a v)
  have hv : fderiv ℝ (forward ψ) a (liftMap ψ a v)=v := by
    rw [hF.fderiv,liftMap_apply]
    exact Prod.ext rfl (lift_right ψ a v hJ)
  change liftMap ψ a v=fderiv ℝ G (forward ψ a)
    (fderiv ℝ (forward ψ) a (liftMap ψ a v)) at H
  rw [hv] at H
  exact H.symm

/-- Literal covector underlying the native radius-paid row tests,
before rescaling its input by (w₀,r⁻¹w₁). -/
def mark (ψ : P→E) (j : P→ℝ) (a : P) (Q : E→L[ℝ]ℝ) (v : P) : ℝ :=
  (fderiv ℝ j a) (liftMap ψ a v)+Q ((liftMap ψ a v).2-v.2)

/-- Actual observed-coordinate row dlog identity. The evaluation
point a is the original raw row, the observation is the matching
post-chart row, and both terms use the very same raw covector Q.
The correction is explicitly the transported physical component
difference; it is not a new likelihood derivative. -/
theorem pull (ψ : P→E) (G : P→P) (h : G ∘ forward ψ=id)
    (raw obs : V→P) (hh : raw=G ∘ obs) (y v : V)
    (ha : obs y=forward ψ (raw y))
    (hψ : DifferentiableAt ℝ ψ (raw y))
    (hG : DifferentiableAt ℝ G (obs y))
    (hJ : (jac ψ (raw y)).det≠0)
    (hobs : DifferentiableAt ℝ obs y)
    (j : P→ℝ) (hj : DifferentiableAt ℝ j (raw y)) (Q : E→L[ℝ]ℝ) :
    let W := fderiv ℝ obs y v
    let A := fderiv ℝ raw y v
    fderiv ℝ (j ∘ raw) y v = mark ψ j (raw y) Q W+Q (W.2-A.2) := by
  intro W A
  have hraw : DifferentiableAt ℝ raw y := hh.symm ▸ hG.comp y hobs
  have hi : fderiv ℝ G (obs y) W=liftMap ψ (raw y) W := by
    have hG' : DifferentiableAt ℝ G (forward ψ (raw y)) := ha ▸ hG
    exact (congrArg (fun z : P=>fderiv ℝ G z W) ha).trans
      (inverse ψ G h (raw y) W hψ hG' hJ)
  have hA : A=fderiv ℝ G (obs y) W := by
    dsimp only [A,W]
    conv_lhs => rw [hh]
    rw [fderiv_comp y hG hobs,ContinuousLinearMap.comp_apply]
  have hAL : A=liftMap ψ (raw y) W := hA.trans hi
  rw [fderiv_comp y hj hraw,ContinuousLinearMap.comp_apply]
  change fderiv ℝ j (raw y) A=_
  rw [hAL,mark,map_sub,map_sub]
  abel

end
end ColdStartV13.VisitStackAuxiliaryBPNativeRowDifferential
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeRowDifferential.inverse
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeRowDifferential.pull

namespace ColdStartV13.VisitStackAuxiliaryBPTrueRowPull
open ContinuousLinearMap
open ColdStartV13.VisitFreshPiola (jac)
open ColdStartV13.VisitStackAuxiliaryBPNativeRowDifferential
noncomputable section
variable {X E T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [MeasurableSpace E] [BorelSpace E]
local notation "P" => X×E

def observed (C : T≃T) (c : T→X) (R : T→L[ℝ]E) : T→P :=
  fun y=>(c (C.symm y),R y)

def unobserved (C : T≃T) (c : T→X) (R : T→L[ℝ]E) : T→P :=
  fun y=>(c (C.symm y),R (C.symm y))

omit [BorelSpace E] in
/-- Differentiating the exact pointwise native row relation replaces
the structural mark premise in each leg of the full telescope. Old
and new rows are readings of one genuine chart inverse, no chosen
conditional version or independently realized centre. -/
theorem actual (C : T≃T) (c : T→X) (R : T→L[ℝ]E) (θ : X→E≃ᵐE)
    (hrow : ∀y,R y=θ (c (C.symm y)) (R (C.symm y)))
    (y : T) (hI : DifferentiableAt ℝ C.symm y) (hc : DifferentiableAt ℝ c (C.symm y))
    (hθ : Differentiable ℝ (fun w : P=>θ w.1 w.2))
    (hθi : Differentiable ℝ (fun w : P=>(θ w.1).symm w.2))
    (hJ : ∀a,(jac (fun w : P=>θ w.1 w.2) a).det≠0)
    (j : P→ℝ) (hj : DifferentiableAt ℝ j (unobserved C c R y))
    (Q : E→L[ℝ]ℝ) (v : T) :
    fderiv ℝ (j ∘ unobserved C c R) y v=
      mark (fun w : P=>θ w.1 w.2) j (unobserved C c R y) Q
        (fderiv ℝ (observed C c R) y v)+Q (R (v-fderiv ℝ C.symm y v)) := by
  let raw := unobserved C c R
  let obs := observed C c R
  let G : P→P := fun z=>(z.1,(θ z.1).symm z.2)
  let ψ : P→E := fun z=>θ z.1 z.2
  have hG : G ∘ forward ψ=id := by
    funext z
    exact Prod.ext rfl ((θ z.1).symm_apply_apply z.2)
  have hF (z : T) : obs z=forward ψ (raw z) := Prod.ext rfl (hrow z)
  have hRG : raw=G ∘ obs := by
    funext z
    change raw z=G (obs z)
    rw [hF]
    exact (congrFun hG (raw z)).symm
  have hobs : DifferentiableAt ℝ obs y := (hc.comp y hI).prodMk R.differentiableAt
  have hraw : DifferentiableAt ℝ raw y :=
    (hc.comp y hI).prodMk (R.differentiableAt.comp y hI)
  have hGi : DifferentiableAt ℝ G (obs y) := differentiableAt_fst.prodMk (hθi _)
  have h₁ := congrArg (fun D : T→L[ℝ]E=>D v) hobs.hasFDerivAt.snd.fderiv
  change fderiv ℝ (⇑R) y v=(fderiv ℝ obs y v).2 at h₁
  rw [R.fderiv] at h₁
  have h₂ := congrArg (fun D : T→L[ℝ]E=>D v) hraw.hasFDerivAt.snd.fderiv
  change fderiv ℝ ((⇑R) ∘ (⇑C.symm)) y v=(fderiv ℝ raw y v).2 at h₂
  rw [fderiv_comp y R.differentiableAt hI,R.fderiv,ContinuousLinearMap.comp_apply] at h₂
  have H := pull ψ G hG raw obs hRG y v (hF y) (hθ _) hGi (hJ _) hobs j hj Q
  change fderiv ℝ (j ∘ raw) y v=mark ψ j (raw y) Q (fderiv ℝ obs y v)+
    Q ((fderiv ℝ obs y v).2-(fderiv ℝ raw y v).2) at H
  rw [←h₁,←h₂,←map_sub] at H
  exact H

end
end ColdStartV13.VisitStackAuxiliaryBPTrueRowPull
#print axioms ColdStartV13.VisitStackAuxiliaryBPTrueRowPull.actual
