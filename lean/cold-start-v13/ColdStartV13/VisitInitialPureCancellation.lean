import ColdStartV13.VisitInitialSpareInvariance
namespace ColdStartV13.VisitInitialPureCancellation
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitTranslatedReferenceHessian ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitJointPairAdjoint
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 920000
def I {d n : ℕ} (R : Space d→L[ℝ]ArraySpace n d) : Space d→L[ℝ]State d n :=
  (ContinuousLinearMap.inr ℝ _ _).comp R
def Hvec {d : ℕ} (P : Measure (Space d)) (r : ℝ) (x u : Space d) : Space d :=
  (toDual ℝ (Space d)).symm (-(fderiv ℝ (fderiv ℝ (logDensity P r)) x u))
theorem ref_derivative {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {t : ℝ} (ht : 0<1-t^2)
    (R : Space d→L[ℝ]ArraySpace n d) (x v : State d n) :
    let C := VisitTranslatedReferenceHessian.center (t • R.adjoint)
    fderiv ℝ (initVel (logDensity P (1-t^2)) R t) x v =
      -I R (Hvec P (1-t^2) (C x) (C v)) := by
  intro C
  let Z := (toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f := logDensity P (1-t^2)
  let M := (I R).comp Z
  have he : initVel f R t = M ∘ (fderiv ℝ f) ∘ C := rfl
  rw [he]
  have hf := (logDensity_contDiff P ht 2).fderiv_right (m:=1) (by norm_num)
  have h₁ := ((hf.differentiable_one (C x)).hasFDerivAt.comp x C.hasFDerivAt)
  have h := (M.hasFDerivAt.comp x h₁).fderiv
  have H : fderiv ℝ (⇑M ∘ fderiv ℝ f ∘ ⇑C) x=(M.comp ((fderiv ℝ (fderiv ℝ f) (C x)).comp C)) := h
  rw [H]
  change I R (Z (fderiv ℝ (fderiv ℝ f) (C x) (C v))) = -I R (Z (-(fderiv ℝ (fderiv ℝ f) (C x) (C v))))
  rw [map_neg,map_neg,neg_neg]
theorem direct {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {t : ℝ} (ht : 0<1-t^2)
    (R : Space d→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ (Space d))
    (j : Fin n) (hS : ∀v,R.adjoint (atom j v).2=0) (L : State d n→ℝ) (x : State d n)
    (Δ : State d n→Space d) (a : ℝ) (e : Space d) :
    let B := initVel (logDensity P (1-t^2)) R t
    let V := fun y=>I R (Δ y)
    let D := t • R.adjoint
    let C := VisitTranslatedReferenceHessian.center D
    let q := ref P (1-t^2) D
    let u : State d n := (e,0)
    let lam := a • atom j e
    purePart L q V u 0 lam 0 x - extra L B u lam x =
      dir L lam x * (t*hess P (1-t^2) (C x) e (Δ x)
        + dir L (I R (Hvec P (1-t^2) (C x) e)) x) := by
  intro B V D C q u lam
  have h₁ : C u=e := by change e+D 0=e; rw [map_zero,add_zero]
  have h₂ : C lam=0 := by
    rw [show lam=atom j (a • e) from (map_smul _ _ _).symm]
    change 0+t • R.adjoint (atom j (a • e)).2=0
    rw [hS,smul_zero,add_zero]
  have h₃ : C (V x)=t • Δ x := by
    change 0+t • R.adjoint (R (Δ x))=_
    rw [show R.adjoint (R (Δ x))=Δ x from DFunLike.congr_fun hR _,zero_add]
  have h₄ : ⟪lam.2,(V x).2⟫_ℝ=0 := by
    change ⟪a • (atom j e).2,R (Δ x)⟫_ℝ=0
    rw [real_inner_smul_left,← ContinuousLinearMap.adjoint_inner_left,hS,inner_zero_left,mul_zero]
  have hhU := native P ht D x u (V x)
  have hhS := native P ht D x lam (V x)
  change -fderiv ℝ (fderiv ℝ (Real.log ∘ q)) x u (V x)=hess P (1-t^2) (C x) (C u) (C (V x))+_ at hhU
  change -fderiv ℝ (fderiv ℝ (Real.log ∘ q)) x lam (V x)=hess P (1-t^2) (C x) (C lam) (C (V x))+_ at hhS
  rw [h₁,h₃,show u.2=(0 : ArraySpace n d) from rfl,inner_zero_left,add_zero] at hhU
  rw [h₂,h₄,add_zero] at hhS
  have h0 : hess P (1-t^2) (C x) 0 (C (V x))=0 := by simp [hess]
  rw [h0] at hhS
  have hb₁ := ref_derivative P ht R x u
  have hb₂ := ref_derivative P ht R x lam
  change fderiv ℝ B x u= -I R (Hvec P (1-t^2) (C x) (C u)) at hb₁
  change fderiv ℝ B x lam= -I R (Hvec P (1-t^2) (C x) (C lam)) at hb₂
  rw [h₁] at hb₁
  have hh₀ : Hvec P (1-t^2) (C x) 0=0 := by simp [Hvec]
  rw [h₂,hh₀,map_zero,neg_zero] at hb₂
  have h_s : hess P (1-t^2) (C x) e (t • Δ x)=t*hess P (1-t^2) (C x) e (Δ x) := by
    unfold hess; rw [map_smul,smul_eq_mul]; ring
  rw [h_s] at hhU
  have hz : dir L 0 x=0 := by simp [dir]
  unfold purePart extra
  rw [hhU,hhS,hb₁,hb₂,hz]
  change _ - (dir L lam x * (fderiv ℝ L x) (-I R (Hvec P (1-t^2) (C x) e)) + _) = _
  rw [map_neg,map_zero]
  unfold dir
  ring
end
end ColdStartV13.VisitInitialPureCancellation
#print axioms ColdStartV13.VisitInitialPureCancellation.direct
