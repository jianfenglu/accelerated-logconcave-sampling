import ColdStartV13.VisitInitialEntropyScoreDot

/-! The initial transported score split for an arbitrary native
root-block test, rather than only the entropy velocity Δ. This
is what permits testing against H_* e_i in the time pair-column. -/
namespace ColdStartV13.VisitGainTimeNativeRootCovector
open Finset ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitInitialEntropyScoreSplit
open ColdStartV13.VisitInitialEntropyScoreDot
open ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.ClockScheduledHstarPrice
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

def retainedCovector (C₀ : Data d) (t : ℝ) (θ : X→X≃ᵐX) (x z₀ zβ : X) (s : ℝ) :
    X→L[ℝ]ℝ :=
  let ψ := fun w : X×X=>θ w.1 w.2
  let K := liftMap ψ (x,z₀)
  let M := fderiv ℝ (logChart C₀ t θ) (x,z₀)
  let I := inr ℝ X X
  let S := snd ℝ X X
  (M.comp K).comp I+s • (innerSL ℝ zβ).comp ((S.comp K-S).comp I)

theorem pointwise (C₀ : Data d) (t : ℝ) (θ : X→X≃ᵐX)
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hθ : ∀x z,D x z=θ x z)
    (hD : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hiD : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (C : E≃E) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (he : ∀y,C y=replaceRow R (fun x z=>D x z) y)
    (L L₀ J : E→ℝ) (hL : Differentiable ℝ L) (hL₀ : Differentiable ℝ L₀)
    (hJ : Differentiable ℝ J) (HP : L ∘ C=fun y=>L₀ y+J y)
    (hGauge : ∀y,J y=logChart C₀ t θ (y.1,R.adjoint y.2))
    (hLog : Differentiable ℝ (logChart C₀ t θ)) (y : E) (zβ : X) (s : ℝ)
    (hRaw : ∀v,fderiv ℝ L₀ y (0,R v)=s*inner ℝ zβ v) (v : X) :
    fderiv ℝ L (C y) (0,R v)=s*inner ℝ zβ v+
      retainedCovector C₀ t θ y.1 (R.adjoint y.2) zβ s v := by
  let z₀ := R.adjoint y.2
  let ψ := fun w : X×X=>θ w.1 w.2
  let K := liftMap ψ (y.1,z₀)
  let M := fderiv ℝ (logChart C₀ t θ) (y.1,z₀)
  let P := (fst ℝ X (ArraySpace n d)).prod (R.adjoint.comp (snd ℝ X (ArraySpace n d)))
  let w := fderiv ℝ (D y.1).symm (D y.1 z₀) v
  have hLift := lift_vertical D hD hiD y.1 z₀ v
  rw [show (fun a : X×X=>D a.1 a.2)=ψ from funext (fun a=>hθ a.1 a.2)] at hLift
  change K (0,v)=(0,w) at hLift
  have hJv : fderiv ℝ J y (0,R w)=M (0,w) := by
    have hh := ((hLog (P y)).hasFDerivAt.comp y P.hasFDerivAt).fderiv
    change fderiv ℝ (logChart C₀ t θ ∘ P) y=M.comp P at hh
    rw [show J=logChart C₀ t θ ∘ P from funext hGauge,hh]
    change M (0,R.adjoint (R w))=_
    rw [←ContinuousLinearMap.comp_apply,hR,ContinuousLinearMap.id_apply]
  have hSplit := VisitInitialEntropyScoreSplit.split R hR D hD hiD C hC hi he L L₀ J
    hL hL₀ hJ HP y v zβ s hRaw
  change fderiv ℝ L (C y) (0,R v)=s*inner ℝ zβ v+(fderiv ℝ J y (0,R w)+s*inner ℝ zβ (w-v)) at hSplit
  rw [hSplit,hJv]
  change s*inner ℝ zβ v+(M (0,w)+s*inner ℝ zβ (w-v))=
    s*inner ℝ zβ v+(M (K (0,v))+s*inner ℝ zβ ((K (0,v)).2-v))
  rw [hLift]

#print axioms pointwise
end
end ColdStartV13.VisitGainTimeNativeRootCovector
