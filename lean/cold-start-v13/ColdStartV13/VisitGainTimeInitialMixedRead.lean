import ColdStartV13.VisitGainTimeOriginalRootScore
import ColdStartV13.VisitInitialMixedCancellation

/-! Algebraic spare derivative in the actual initial-time root block.
On the true raw affine spare translate, the reference/Jacobian
correction is constant; all that remains is the original normalized
momentum score tested through the inverse root derivative. -/
namespace ColdStartV13.VisitGainTimeInitialMixedRead
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialPureCancellation (I)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitCoefficientInitialNativeLag (logChart)
open ColdStartV13.VisitInitialMixedCancellation
open ColdStartV13.VisitCoefficientInitialPiolaLift ColdStartV13.VisitCoefficientInitialPiola
open ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitGainTimeNativeRootCovector (retainedCovector)
open ColdStartV13.VisitNativePairAdjoints (dir)
open scoped RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

theorem combine (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) (x u z v : X) (s : ℝ) :
    let ψ := fun y : X×X=>θ y.1 y.2
    let Q := liftMap ψ (x,u)
    let M := fderiv ℝ (logChart C t θ) (x,u)
    s*inner ℝ z v+retainedCovector C t θ x u z s v =
      M (Q (0,v))+s*inner ℝ z (Q (0,v)).2 := by
  intro ψ Q M
  change s*inner ℝ z v+(M (Q (0,v))+s*inner ℝ z ((Q (0,v)).2-v))=_
  rw [inner_sub_right]
  ring

theorem derivative_on_spare (C : Data d) (t : ℝ) (θ : X→X≃ᵐX)
    (L : E→ℝ) (R : X→L[ℝ]ArraySpace n d)
    (e : E≃E) (y w : E) (u v : X) (s : ℝ)
    (Z : E→X) (hZ : DifferentiableAt ℝ Z y)
    (hL : DifferentiableAt ℝ (dir L (I R v)) (e y))
    (hRow : ∀ r : ℝ, fderiv ℝ L (e y+r • w) (0,R v)=
      s*inner ℝ (Z (y+r • w)) v+retainedCovector C t θ y.1 u (Z (y+r • w)) s v) :
    fderiv ℝ (dir L (I R v)) (e y) w =
      s*inner ℝ (fderiv ℝ Z y w) ((liftMap
        (fun a : X×X=>θ a.1 a.2) (y.1,u)) (0,v)).2 := by
  let Q := liftMap (fun a : X×X=>θ a.1 a.2) (y.1,u)
  let M := fderiv ℝ (logChart C t θ) (y.1,u)
  let W := fun r : ℝ=>e y+r • w
  let W' := fun r : ℝ=>y+r • w
  have hW' : HasDerivAt W' w 0 := by
    simpa only [W',one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add y
  have hW : HasDerivAt W w 0 := by
    simpa only [W,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (e y)
  have hAt : W 0=e y := by simp [W]
  have hAt' : W' 0=y := by simp [W']
  have hL' : DifferentiableAt ℝ (dir L (I R v)) (W 0) := hAt.symm ▸ hL
  have hZ' : DifferentiableAt ℝ Z (W' 0) := hAt'.symm ▸ hZ
  have h₁ := hL'.hasFDerivAt.comp_hasDerivAt 0 hW
  have h₂ := hZ'.hasFDerivAt.comp_hasDerivAt 0 hW'
  have hWZ : HasDerivAt (fun r : ℝ=> Z (W' r)) (fderiv ℝ Z y w) 0 := by
    change HasDerivAt (Z ∘ W') _ _
    simpa only [hAt'] using h₂
  have hC : HasDerivAt (fun _ : ℝ=>(Q (0,v)).2) 0 0 := hasDerivAt_const 0 _
  have h₄ : HasDerivAt (fun r=>inner ℝ (Z (W' r)) (Q (0,v)).2)
      (inner ℝ (fderiv ℝ Z y w) (Q (0,v)).2) 0 := by
    simpa only [inner_zero_right,zero_add] using hWZ.inner ℝ hC
  have hh := (h₄.const_mul s).const_add (M (Q (0,v)))
  have hEq : (dir L (I R v)) ∘ W=
      fun r=>M (Q (0,v))+s*inner ℝ (Z (W' r)) (Q (0,v)).2 := by
    funext r
    change fderiv ℝ L (e y+r • w) (0,R v)=_
    rw [hRow r]
    exact combine C t θ y.1 u (Z (W' r)) v s
  have h₁' : HasDerivAt ((dir L (I R v)) ∘ W)
      (fderiv ℝ (dir L (I R v)) (e y) w) 0 := by simpa only [hAt] using h₁
  rw [hEq] at h₁'
  exact h₁'.unique hh

#print axioms combine
#print axioms derivative_on_spare
end
end ColdStartV13.VisitGainTimeInitialMixedRead
