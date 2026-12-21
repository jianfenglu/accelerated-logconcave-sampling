import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.VisitGainSpareScalar
namespace ColdStartV13.VisitGainPureCancellation
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Topology
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitTranslatedReferenceHessian ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitJointPairAdjoint
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitGainSpareScalar
noncomputable section
set_option maxHeartbeats 900000
theorem peek_push {d n : ℕ} (C : State d n≃State d n) (hC : Differentiable ℝ C)
    (j : Fin n) (hS : ∀x,peek j (C x)=peek j x) (G : State d n→State d n) (w : State d n) :
    peek j (push C G (C w))=peek j (G w) := by
  have h := ((peek j).hasFDerivAt.comp w (hC w).hasFDerivAt).fderiv
  rw [show ⇑(peek j) ∘ ⇑C = ⇑(peek j) from funext hS,(peek j).fderiv] at h
  unfold push; rw [C.symm_apply_apply]
  exact congrArg (fun F : State d n→L[ℝ]Space d=>F (G w)) h.symm
theorem fst_push {d n : ℕ} (C : State d n≃State d n) (hC : Differentiable ℝ C)
    (hX : ∀x,(C x).1=x.1) (G : State d n→State d n) (w : State d n) :
    (push C G (C w)).1=(G w).1 := by
  let p := ContinuousLinearMap.fst ℝ (Space d) (ArraySpace n d)
  have h := (p.hasFDerivAt.comp w (hC w).hasFDerivAt).fderiv
  rw [show ⇑p ∘ ⇑C = ⇑p from funext hX,p.fderiv] at h
  unfold push; rw [C.symm_apply_apply]
  exact congrArg (fun F : State d n→L[ℝ]Space d=>F (G w)) h.symm
theorem peek_vel {d n : ℕ} (k : Joint (Space d)→ℝ) (c v : Fin n→ℝ) (j : Fin n) (x : State d n) :
    peek j (full k c v x)=v j • momentum k c x := by
  ext i
  change (lift v (momentum k c x)) (j,i)=_
  rw [lift_apply]; rfl
theorem point {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀x,0<k x)
    (c v : Fin n→ℝ) (C : State d n≃State d n) (hC : ContDiff ℝ 3 C) (hi : ContDiff ℝ 3 C.symm)
    (j : Fin n) (hD : ∀v,D (atom j v).2=0)
    (hS : ∀x,peek j (C x)=peek j x) (hShift : ∀ x w,C (x+atom j w)=C x+atom j w)
    (hX : ∀x,(C x).1=x.1) {a da : ℝ} (hcancel : da*c j+a*v j=0)
    (x : State d n) (e : Space d) :
    let L := fun y=>Real.log (obs C (raw k c) y / ref P r D y)
    let W := push C (full k c v)
    let u : State d n := (e,0)
    let lam := a • atom j e
    let dl := da • atom j e
    let y := C x
    purePart L (ref P r D) W u 0 lam dl y =
      dir L lam y * hess P r (center D y) e (D (W y).2) := by
  intro L W u lam dl y
  have hF := fst_push C (hC.differentiable (by norm_num)) hX (full k c v) x
  have hE := peek_push C (hC.differentiable (by norm_num)) j hS (full k c v) x
  rw [peek_vel] at hE
  have hy : center D (W y)=D (W y).2 := by change (W y).1+D (W y).2=_; rw [show (W y).1=0 from hF,zero_add]
  have hu : center D u=e := by change e+D 0=e; rw [map_zero,add_zero]
  have hlam : center D lam=0 := by rw [show lam=atom j (a • e) from (map_smul (atom j) a e).symm]; change 0+D (atom j (a • e)).2=0; rw [hD,add_zero]
  have H₁ := native P hr D y u (W y)
  have H₂ := native P hr D y lam (W y)
  rw [hu,hy] at H₁
  change _ = _+⟪(0:ArraySpace n d),(W y).2⟫_ℝ at H₁
  simp only [inner_zero_left,add_zero] at H₁
  rw [hlam] at H₂
  have hh : hess P r (center D y) 0 (center D (W y))=0 := by unfold hess; simp
  rw [hh,zero_add] at H₂
  have h₂ : ⟪lam.2,(W y).2⟫_ℝ=a*(v j*⟪momentum k c x,e⟫_ℝ) := by
    change ⟪a • (atom j e).2,(W y).2⟫_ℝ=_
    rw [real_inner_smul_left,show ⟪(atom j e).2,(W y).2⟫_ℝ=⟪(W y).2,(atom j e).2⟫_ℝ from real_inner_comm _ _,inner_atom,hE,real_inner_smul_left]
  have h₁ : dir L dl y=da*(c j*⟪momentum k c x,e⟫_ℝ) := by
    rw [dir,show dl=da • atom j e from rfl,map_smul,smul_eq_mul,← dir]
    rw [score P hr D k hk hpos c C hC hi j hD hS hShift x e]
  unfold purePart
  rw [H₁,H₂,h₂,h₁]
  have hz : dir L 0 y=0 := by simp [dir]
  rw [hz,zero_mul,zero_add]
  nlinarith only [congrArg (fun z : ℝ=>z*(dir L u y*⟪momentum k c x,e⟫_ℝ)) hcancel]
end
end ColdStartV13.VisitGainPureCancellation
#print axioms ColdStartV13.VisitGainPureCancellation.point
