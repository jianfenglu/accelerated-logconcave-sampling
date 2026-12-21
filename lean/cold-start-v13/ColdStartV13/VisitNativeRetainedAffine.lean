import ColdStartV13.VisitNativeArrayAffineScore
namespace ColdStartV13.VisitNativeRetainedAffine
open Set Filter MeasureTheory InnerProductSpace
open ColdStartV13.VisitChartContinuity ColdStartV13.FisherHeatPointwise
open scoped RealInnerProductSpace
open ColdStartV13.VisitNativeArrayAffineScore ColdStartV13.VisitNativeArrayBilinear ColdStartV13.VisitAngularZeroSpare
open ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitActualAngularMixed ColdStartV13.VisitTranslatedReferenceHessian
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitSpareTranslation ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 2500000
def erase {d n : ℕ} (j : Fin n) (x : State d n) := x-atom j (peek j x)
theorem differentiated_fixed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E→F) (hf : Differentiable ℝ f)
    (b x : E) (h : ∀y,f (y+b)=f y) :
    fderiv ℝ f (x+b)=fderiv ℝ f x := by
  have hd := (hf (x+b)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const b)
  change HasFDerivAt (f ∘ (fun y=>y+b)) ((fderiv ℝ f (x+b)).comp (ContinuousLinearMap.id ℝ E)) x at hd
  rw [show f ∘ (fun y=>y+b)=f from funext h,ContinuousLinearMap.comp_id] at hd
  exact hd.unique (hf x).hasFDerivAt
theorem pull_invariant {d n : ℕ} (C : State d n≃State d n) (hi : Differentiable ℝ C.symm) (j : Fin n)
    (h : ∀x w,C (x+atom j w)=C x+atom j w) (x : State d n) (w : Space d) :
    pull C (x+atom j w)=pull C x := by
  unfold pull arrayJac
  rw [derivative_invariant C.symm hi _ (inverse_atom C _ (fun x=>h x w)) x]
theorem adjoint_pull_spare {d n : ℕ} (C : State d n≃State d n) (hi : Differentiable ℝ C.symm) (j : Fin n)
    (hS : ∀x,peek j (C x)=peek j x) (x : State d n) (w : Space d) :
    (pull C x).adjoint ((atom j w).2)=(atom j w).2 := by
  have hS' (x : State d n) : peek j (C.symm x)=peek j x := (hS (C.symm x)).symm.trans (congrArg (peek j) (C.apply_symm_apply x))
  have hi' := ((peek j).hasFDerivAt.comp x (hi x).hasFDerivAt).fderiv
  rw [show ⇑(peek j) ∘ ⇑C.symm=⇑(peek j) from funext hS',(peek j).fderiv] at hi'
  have hout (y : ArraySpace n d) : peek j ((0:Space d),pull C x y)=peek j ((0:Space d),y) :=
    congrArg (fun T : State d n→L[ℝ]Space d=>T (0,y)) hi'.symm
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,
    show ⟪(atom j w).2,(pull C x) y⟫_ℝ=⟪(pull C x) y,(atom j w).2⟫_ℝ from real_inner_comm _ _,
    show ⟪(atom j w).2,y⟫_ℝ=⟪y,(atom j w).2⟫_ℝ from real_inner_comm _ _]
  rw [show ⟪(pull C x) y,(atom j w).2⟫_ℝ=⟪peek j ((0:Space d),pull C x y),w⟫_ℝ from inner_atom (d:=d) j ((0:Space d),pull C x y) w,
    show ⟪y,(atom j w).2⟫_ℝ=⟪peek j ((0:Space d),y),w⟫_ℝ from inner_atom (d:=d) j ((0:Space d),y) w,hout]
theorem offset_invariant {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (C : State d n≃State d n) (hC : Differentiable ℝ C)
    (hi : ContDiff ℝ 2 C.symm) (j : Fin n) (hD : ∀v,D (atom j v).2=0)
    (hS : ∀x,peek j (C x)=peek j x) (h : ∀x w,C (x+atom j w)=C x+atom j w) (x : State d n) (w : Space d) :
    offset P r D C (x+atom j w)=offset P r D C x := by
  let v := atom j w
  have hi' := hi.differentiable (by norm_num)
  have hJ : Differentiable ℝ (logJac C) := ColdStartV13.VisitChartContinuity.logdet_diff hi hC
  have hE (y : State d n) : logJac C (y+v)=logJac C y :=
    congrArg (fun T : State d n→L[ℝ]State d n=>Real.log |T.det|)
      (derivative_invariant C.symm hi' v (inverse_atom C v (fun z=>h z w)) y)
  have H := differentiated_fixed (logJac C) hJ v x hE
  have hg : G (logJac C) (x+v)=G (logJac C) x := by unfold G; rw [H]
  unfold offset
  change G (logJac C) (x+v)-(pull C (x+atom j w)).adjoint (C.symm (x+atom j w)).2-
    G (Real.log ∘ ref P r D) (x+v)=_
  rw [hg,pull_invariant C hi' j h,inverse_atom C _ (fun z=>h z w)]
  change G (logJac C) x-(pull C x).adjoint ((C.symm x).2+v.2)-G (Real.log ∘ ref P r D) (x+v)=_
  rw [map_add,adjoint_pull_spare C hi' j hS,ref_array P hr D,ref_array P hr D]
  have hc : center D (x+v)=center D x := by
    change x.1+0+D (x.2+(atom j w).2)=x.1+D x.2
    rw [map_add,hD,add_zero,add_zero]
  rw [hc]
  change G (logJac C) x-((pull C x).adjoint (C.symm x).2+v.2)-
    (D.adjoint (gradient (ColdStartV13.FisherHeatPointwise.logDensity P r) (center D x))-(x.2+v.2))=_
  abel
theorem offset_retained {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (C : State d n≃State d n) (hC : Differentiable ℝ C)
    (hi : ContDiff ℝ 2 C.symm) (j : Fin n) (hD : ∀v,D (atom j v).2=0)
    (hS : ∀x,peek j (C x)=peek j x) (h : ∀x w,C (x+atom j w)=C x+atom j w) :
    offset P r D C = offset P r D C ∘ erase j := by
  funext x
  have h' := offset_invariant P hr D C hC hi j hD hS h x (-peek j x)
  rw [map_neg,← sub_eq_add_neg] at h'
  exact h'.symm
end
end ColdStartV13.VisitNativeRetainedAffine
#print axioms ColdStartV13.VisitNativeRetainedAffine.offset_retained
