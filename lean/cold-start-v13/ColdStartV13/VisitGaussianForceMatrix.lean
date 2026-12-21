import ColdStartV13.VisitGaussianFixedCenter
import ColdStartV13.V13SignedAngularMatrixJetCurry
namespace ColdStartV13.VisitGaussianForceMatrix
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitGaussianInverseSlots ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open ColdStartV13.SignedAngularMatrixJetJoin ColdStartV13.SignedAngularMatrixJetCurry
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.VisitGaussianJointFrozen ColdStartV13.VisitGaussianClockKernel
open ColdStartV13.ImplicitRowStarCML
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "Op"=>E→L[ℝ]E

def reorder (n:ℕ):Slots (Fin n)≃OpenSlots n⊕PUnit.{1}:=
  Equiv.sumCongr (Equiv.sumComm (Fin n) PUnit.{1}) (Equiv.refl _)

private theorem raw_curry (M:E→Op) (x:E) (n:ℕ) (w:Slots (Fin n)→ι):
    matrixTensor (rawBank M x n) w=(n.factorial:ℝ)*leftTensor (ColdStartV13.ImplicitRowTaylor.jet M x n) (w ∘ (reorder n).symm):=by
  let d:=fun k:Fin n=>basisDir (w (.inl (.inl k)))
  let i:=w (.inl (.inr PUnit.unit));let j:=w (.inr PUnit.unit)
  change (iteratedFDeriv ℝ n M x d) (basisDir j) i=(n.factorial:ℝ)*((((n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n M x) d) (basisDir j) i)
  simp [_root_.smul_apply,PiLp.smul_apply,smul_eq_mul, Nat.factorial_ne_zero]

/-- Convert the normalized (j+1)-th force coefficient to the true frozen
j-th derivative matrix of (ar)^(-1) DQ. All scalings and the distinguished
last input slot are exact, even at j=0. -/
theorem force_bank (ρ c:ℝ) (F:E→E) (hF:ContDiff ℝ ∞ F) (x:E) (n:ℕ) {C:ℝ}
    (h:allSplits (fun v=>((n+1).factorial:ℝ)*(ρ^n*c)*coeffTensor (ColdStartV13.ImplicitRowTaylor.jet F x (n+1)) v) C):
    Split (jetMatrix ρ x (entries (fun w=>c • fderiv ℝ F w)) n) C:=by
  let e:Slots (Fin n)≃PUnit.{1}⊕Fin (n+1):=(reorder n).trans (SignedAngularMatrixJetCurry.slots n)
  have H:=allSplits_rename e.symm h
  let f:=fderiv ℝ F
  have hf:ContDiff ℝ ∞ f:=hF.fderiv_right (by simp)
  have he:matrixTensor (jetMatrix ρ x (entries (fun w=>c • f w)) n)=
      rename e.symm (fun v=>((n+1).factorial:ℝ)*(ρ^n*c)*coeffTensor (ColdStartV13.ImplicitRowTaylor.jet F x (n+1)) v):=by
    funext w
    let d:Fin n→ι:=fun j=>w (.inl (.inl j))
    let i:=w (.inl (.inr PUnit.unit));let j:=w (.inr PUnit.unit)
    have hs:ContDiff ℝ ∞ (fun v=>entry (f v) i j):=(EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp (hf.clm_apply (contDiff_const (c:=basisDir j)))
    have hraw:=congrFun (congrFun (congrFun (frozen_raw ρ f hf n x) d) i) j
    have h₁:=raw_curry f x n w
    have h₂:=congrFun (b_tensor_rename F x n) (w ∘ (reorder n).symm)
    change scaledDerivatives ρ (List.ofFn d) (fun y=>c*entry (f y) i j) x=_
    rw [scale_jet ρ c _ hs]
    change c*jetMatrix ρ x (entries f) n d i j=_
    rw [hraw]
    change c*(ρ^n*matrixTensor (rawBank f x n) w)=_
    rw [h₁]
    change c*(ρ^n*((n.factorial:ℝ)*leftTensor (ColdStartV13.ImplicitRowTaylor.jet (fderiv ℝ F) x n) (w ∘ (reorder n).symm)))=_
    rw [h₂]
    change c*(ρ^n*((n.factorial:ℝ)*((↑(n+1:ℕ):ℝ)*_)))=((n+1).factorial:ℝ)*(ρ^n*c)*_
    change c*(ρ^n*((n.factorial:ℝ)*((↑(n+1:ℕ):ℝ)*coeffTensor _ (w ∘ e.symm))))=((n+1).factorial:ℝ)*(ρ^n*c)*coeffTensor _ (w ∘ e.symm)
    rw [Nat.factorial_succ,Nat.cast_mul];ring
  change allSplits (matrixTensor (jetMatrix ρ x (entries (fun w=>c • f w)) n)) C
  rw [he];exact H
end
end ColdStartV13.VisitGaussianForceMatrix
#print axioms ColdStartV13.VisitGaussianForceMatrix.force_bank
