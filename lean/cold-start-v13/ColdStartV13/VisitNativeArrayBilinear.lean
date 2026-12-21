import ColdStartV13.VisitInitialMixedCancellation
namespace ColdStartV13.VisitNativeArrayBilinear
open InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitJointPairAdjoint ColdStartV13.VisitInitialMixedCancellation
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
noncomputable section
set_option maxHeartbeats 950000
def G {d n : ℕ} (L : State d n→ℝ) (x : State d n) : ArraySpace n d :=
  (toDual ℝ (ArraySpace n d)).symm ((fderiv ℝ L x).comp (ContinuousLinearMap.inr ℝ _ _))
theorem array_covector {d n : ℕ} (L : State d n→ℝ) (x : State d n) (v : ArraySpace n d) :
    ⟪G L x,v⟫_ℝ= fderiv ℝ L x ((0:Space d),v) := by
  change ((toDual ℝ _ (G L x)) v) = _
  unfold G
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl
theorem grad_D {d n : ℕ} (L : State d n→ℝ) (hL : ContDiff ℝ 2 L) (x u : State d n) (v : ArraySpace n d) :
    ⟪fderiv ℝ (G L) x u,v⟫_ℝ = fderiv ℝ (fderiv ℝ L) x u (0,v) := by
  let I := (ContinuousLinearMap.inr ℝ (Space d) (ArraySpace n d))
  let M := ((toDual ℝ (ArraySpace n d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (ArraySpace n d) (State d n) ℝ).flip I)
  have h : G L=M ∘ fderiv ℝ L := rfl
  rw [h,(M.hasFDerivAt.comp x ((hL.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt).fderiv]
  change (toDual ℝ _ ((toDual ℝ _).symm _)) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl
def B {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g f : E→F) (x u v : E) :=
  ⟪fderiv ℝ g x v,fderiv ℝ f x u⟫_ℝ + ⟪fderiv ℝ g x u,fderiv ℝ f x v⟫_ℝ
theorem mixed {d n : ℕ} (L : State d n→ℝ) (hL : ContDiff ℝ 2 L) (V : State d n→State d n) (hV : Differentiable ℝ V)
    (hv : ∀x,(V x).1=0) (x u v : State d n) :
    bil L V u v x + bil L V v u x = B (G L) (fun x=>(V x).2) x u v := by
  have h0 : ∀w,(fderiv ℝ V x w).1=0 := by
    have hp := (hasFDerivAt_fst (p:=V x)).comp x (hV x).hasFDerivAt
    have H : Prod.fst ∘ V=(fun _=>0) := funext hv
    have HH : fderiv ℝ (Prod.fst ∘ V) x=0 := by rw [H]; exact (hasFDerivAt_const (0:Space d) x).fderiv
    intro w
    exact congrArg (fun M : State d n→L[ℝ]Space d=>M w) (hp.fderiv.symm.trans HH)
  have h1 (w : State d n) : fderiv ℝ V x w=(0,(fderiv ℝ (fun y=>(V y).2) x) w) := by
    apply Prod.ext
    · exact h0 w
    · exact congrArg (fun T : State d n→L[ℝ]ArraySpace n d=>T w) ((hasFDerivAt_snd (p:=V x)).comp x (hV x).hasFDerivAt).fderiv.symm
  unfold bil B
  rw [dir_hess hL,dir_hess hL,h1 u,h1 v,grad_D L hL,grad_D L hL]
  rw [hL.contDiffAt.isSymmSndFDerivAt (by simp) ((0,(fderiv ℝ (fun y=>(V y).2) x) u)) v,
    hL.contDiffAt.isSymmSndFDerivAt (by simp) ((0,(fderiv ℝ (fun y=>(V y).2) x) v)) u]
end
end ColdStartV13.VisitNativeArrayBilinear
#print axioms ColdStartV13.VisitNativeArrayBilinear.mixed
