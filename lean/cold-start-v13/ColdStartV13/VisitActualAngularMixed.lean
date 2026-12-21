import ColdStartV13.VisitAngularMixedSplit
import ColdStartV13.VisitReducedGainPairFormula
namespace ColdStartV13.VisitActualAngularMixed
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitAngularMixedSplit ColdStartV13.VisitNativeArrayBilinear ColdStartV13.VisitJointPairAdjoint
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitGainPureCancellation ColdStartV13.VisitAmbientGainPDE
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitFixedGainContinuity
noncomputable section
set_option maxHeartbeats 1000000
def Z {d n : ℕ} (k : Joint (Space d)→ℝ) (c : Fin n→ℝ) (C : State d n≃State d n) :=
  momentum k c ∘ C.symm
def correction {d n : ℕ} (k : Joint (Space d)→ℝ) (c v : Fin n→ℝ) (C : State d n≃State d n) (x : State d n) :=
  (push C (full k c v) x).2-lift v (Z k c C x)
def arrayJac {d n : ℕ} (C : State d n≃State d n) (x : State d n) : ArraySpace n d→L[ℝ]ArraySpace n d :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((fderiv ℝ C x).comp (ContinuousLinearMap.inr ℝ _ _))
theorem correction_literal {d n : ℕ} (k : Joint (Space d)→ℝ) (c v : Fin n→ℝ) (C : State d n≃State d n) (x : State d n) :
    correction k c v C x =
      ((arrayJac C (C.symm x)-ContinuousLinearMap.id ℝ (ArraySpace n d)) : ArraySpace n d→L[ℝ]ArraySpace n d) (lift v (Z k c C x)) := by
  rfl
theorem mixed {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀x,0<k x) (c v : Fin n→ℝ)
    (hc : ∑ i,c i*v i=0) (C : State d n≃State d n) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm)
    (hX : ∀x,(C x).1=x.1) (L : State d n→ℝ) (hL : ContDiff ℝ 2 L)
    (x u w : State d n) :
    let V := push C (full k c v)
    let z := Z k c C
    let h := fun y=>G L y-lift c (z y)
    let ω := correction k c v C
    bil L V u w x + bil L V w u x =
      B z (fun y=>(lift c).adjoint (ω y)+(lift v).adjoint (h y)) x u w + B h ω x u w := by
  intro V z h ω
  have hraw : Differentiable ℝ (full k c v) := (differentiable_const _).prodMk (vector_diff k hk hpos c v)
  have hV : Differentiable ℝ V := by
    let I := ⇑C.symm
    have hI := hi.differentiable (by norm_num)
    have hD := (hC.fderiv_right (m:=1) (by norm_num)).differentiable_one.comp hI
    exact hD.clm_apply (hraw.comp hI)
  have hv : ∀x,(V x).1=0 := by
    intro y
    simpa only [C.apply_symm_apply,full,V] using fst_push C (hC.differentiable (by norm_num)) hX (full k c v) (C.symm y)
  have hz : Differentiable ℝ z := by
    let G := mid k
    let I0 := ContinuousLinearMap.inr ℝ (Space d) (Space d)
    let U := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
    have hG : ContDiff ℝ 2 G := (hk.log (fun x=>(hpos x).ne')).comp U.contDiff
    have eq (x y : Space d) : fderiv ℝ (fun b=>G (x,b)) y=(fderiv ℝ G (x,y)).comp I0 := by
      exact ((hG.differentiable (by norm_num) (x,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right _ _)).fderiv
    let M := (toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let J := (ContinuousLinearMap.compL ℝ (Space d) (Space d×Space d) ℝ).flip I0
    let hF := fun y : State d n=>(y.1,(lift c).adjoint y.2)
    have hf : Differentiable ℝ hF := differentiable_fst.prodMk ((lift c).adjoint.differentiable.comp differentiable_snd)
    have hEq : momentum k c=M ∘ J ∘ fderiv ℝ G ∘ hF := by
      funext y; unfold momentum gradient
      change M (fderiv ℝ (fun b=>G (y.1,b)) ((lift c).adjoint y.2))=_
      rw [eq]; rfl
    change Differentiable ℝ (momentum k c ∘ C.symm)
    rw [hEq]
    exact M.differentiable.comp (J.differentiable.comp ((hG.fderiv_right (m:=1) (by norm_num)).differentiable_one.comp
      (hf.comp (hi.differentiable (by norm_num)))))
  have hG : Differentiable ℝ (G L) := by
    let I := ContinuousLinearMap.inr ℝ (Space d) (ArraySpace n d)
    let M := ((toDual ℝ (ArraySpace n d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (ArraySpace n d) (State d n) ℝ).flip I)
    exact M.differentiable.comp ((hL.fderiv_right (m:=1) (by norm_num)).differentiable_one)
  have hh : Differentiable ℝ h := hG.sub ((lift c).differentiable.comp hz)
  have hW : Differentiable ℝ ω := (differentiable_snd.comp hV).sub ((lift v).differentiable.comp hz)
  rw [VisitNativeArrayBilinear.mixed L hL V hV hv]
  have e₁ : G L=fun y=>lift c (z y)+h y := funext fun y=>by dsimp [h]; abel
  have e₂ : (fun y=>(V y).2)=(fun y=>lift v (z y)+ω y) := funext fun y=>by dsimp [ω,correction,V,z]; abel
  rw [e₁,e₂]
  exact decompose (lift c) (lift v) (lift_cross_zero c v hc) z h ω hz hh hW x u w
end
end ColdStartV13.VisitActualAngularMixed
#print axioms ColdStartV13.VisitActualAngularMixed.mixed
