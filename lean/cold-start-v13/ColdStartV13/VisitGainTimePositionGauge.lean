import ColdStartV13.VisitGainTimeNativePositionCotangent
import ColdStartV13.VisitGainTimeInitialPositionRead

/-! The native left covector is tested against the exact position
lag vector, with the original chart log-Jacobian and the true raw
momentum derivative. The raw position component is retained literally. -/
namespace ColdStartV13.VisitGainTimePositionGauge
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitFreshOutputEnergy (liftMap liftMap_apply)
open ColdStartV13.VisitFreshPiola (jac lift)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches logChart)
open ColdStartV13.VisitGainTimeInitialPositionLag (position)
open ColdStartV13.VisitGainTimeNativePositionCotangent (exact_left)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (θ : X→X≃ᵐX)
    (hθ : Matches C t θ)
    (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hD : ∀x z,D x z=θ x z)
    (hS : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (e : S≃S) (hE : ∀ y,e y=replaceRow R (fun x z=>D x z) y)
    (he : Differentiable ℝ e) (hi : Differentiable ℝ e.symm)
    (L L₀ J : S→ℝ) (hL : Differentiable ℝ L) (hL₀ : Differentiable ℝ L₀)
    (hJ : Differentiable ℝ J) (hPull : L ∘ e=fun y=>L₀ y+J y)
    (hGauge : ∀y,J y=logChart C t θ (y.1,R.adjoint y.2))
    (hLog : Differentiable ℝ (logChart C t θ))
    (y : S) (v zβ : X) (s : ℝ)
    (hJac : (jac (fun z : X×X=>D z.1 z.2) (y.1,R.adjoint y.2)).det≠0)
    (hRaw : ∀w,fderiv ℝ L₀ y (0,R w)=s*inner ℝ zβ w) :
    fderiv ℝ L (e y) (v,0)=fderiv ℝ L₀ y (v,0)+
      inner ℝ (position C t y.1 s (R.adjoint y.2) zβ) v := by
  let z₀ := R.adjoint y.2
  let G := fun q : X×X=>θ q.1 q.2
  let K := liftMap G (y.1,z₀)
  let M := fderiv ℝ (logChart C t θ) (y.1,z₀)
  let U : S→L[ℝ](X×X) := (fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))
  let w := (K (v,0)).2
  have hJet : fderiv ℝ J y = M.comp U := by
    rw [show J=logChart C t θ ∘ U from funext hGauge]
    exact ((hLog (U y)).hasFDerivAt.comp y U.hasFDerivAt).fderiv
  have hRead (a : X) : R.adjoint (R a)=a := DFunLike.congr_fun hR a
  have hKf : (K (v,0)).1=v := by rw [show K=liftMap G (y.1,z₀) from rfl,liftMap_apply]; rfl
  have hK : (v,w)=K (v,0) := Prod.ext hKf.symm rfl
  have hGaugeRead : fderiv ℝ J y (v,R w)=M (K (v,0)) := by
    rw [hJet]
    change M (v,R.adjoint (R w))=_
    rw [hRead,hK]
  have h := exact_left R hR D hS hI e hE he hi L L₀ J hL hL₀ hJ hPull y v zβ s hJac hRaw
  have hEq : (fun q : X×X=>D q.1 q.2)=G := funext fun q=>hD q.1 q.2
  simp only [hEq] at h
  change fderiv ℝ L (e y) (v,0)=
    fderiv ℝ L₀ y (v,0)+(fderiv ℝ J y (v,R w)+s*inner ℝ zβ w) at h
  rw [h,hGaugeRead]
  exact congrArg (fun q=>fderiv ℝ L₀ y (v,0)+q)
    (VisitGainTimeInitialPositionRead.actual C ht θ hθ y.1 z₀ zβ v s)

#print axioms actual
end
end ColdStartV13.VisitGainTimePositionGauge

