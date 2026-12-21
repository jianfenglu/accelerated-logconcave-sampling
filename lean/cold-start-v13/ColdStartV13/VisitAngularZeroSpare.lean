import ColdStartV13.VisitActualAngularMixed
namespace ColdStartV13.VisitAngularZeroSpare
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitActualAngularMixed ColdStartV13.VisitNativeArrayBilinear ColdStartV13.VisitGainNativeSpare
open ColdStartV13.VisitGainPureCancellation ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitAmbientGainPDE
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 900000
theorem correction_spare {d n : ℕ} (C : State d n≃State d n) (hC : Differentiable ℝ C) (j : Fin n)
    (hS : ∀x,peek j (C x)=peek j x) (k : Joint (Space d)→ℝ) (c v : Fin n→ℝ) (x : State d n) :
    readBlock j (correction k c v C x)=0 := by
  have hh := peek_push C hC j hS (full k c v) (C.symm x)
  rw [C.apply_symm_apply,peek_vel] at hh
  change peek j (push C (full k c v) x)-readBlock j (lift v (Z k c C x))=0
  rw [hh,show readBlock j (lift v (Z k c C x))=v j • Z k c C x from peek_vel k c v j (C.symm x)]
  exact sub_self _
theorem score_spare {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀x,0<k x)
    (c : Fin n→ℝ) (C : State d n≃State d n) (hC : ContDiff ℝ 3 C) (hi : ContDiff ℝ 3 C.symm)
    (j : Fin n) (hD : ∀v,D (atom j v).2=0)
    (hS : ∀x,peek j (C x)=peek j x) (hShift : ∀x w,C (x+atom j w)=C x+atom j w) (y : State d n) :
    let L := fun x=>Real.log (obs C (raw k c) x/ref P r D x)
    readBlock j (G L y-lift c (Z k c C y))=0 := by
  intro L
  rw [map_sub]
  have H : ∀w,⟪readBlock j (G L y),w⟫_ℝ=⟪readBlock j (lift c (Z k c C y)),w⟫_ℝ := by
    intro w
    have e := VisitGainNativeSpare.score P hr D k hk hpos c C hC hi j hD hS hShift (C.symm y) w
    dsimp only at e
    rw [C.apply_symm_apply] at e
    have he₁ : ⟪readBlock j (G L y),w⟫_ℝ = dir L (atom j w) y := by
      have h := inner_atom j ((0:Space d),G L y) w
      have h' := array_covector L y (atom j w).2
      exact h.symm.trans h'
    have he₂ : readBlock j (lift c (Z k c C y))=c j • Z k c C y := peek_vel k c c j (C.symm y)
    rw [he₁,he₂,real_inner_smul_left]
    exact e
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [inner_sub_left,H,sub_self]
theorem adjoint_spare_drop {d n : ℕ} (j : Fin n) (c : Fin n→ℝ) (y : ArraySpace n d) (hy : readBlock j y=0) :
    (lift c).adjoint y=(lift (fun i=>if i=j then 0 else c i)).adjoint y := by
  ext i
  rw [adjoint_apply_coord,adjoint_apply_coord]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l=j
  · subst l
    have hzero : y (j,i)=0 := by
      have H := congrArg (fun x : Space d=>x i) hy
      exact H
    simp only [hzero,mul_zero]
  · simp [h]
end
end ColdStartV13.VisitAngularZeroSpare
#print axioms ColdStartV13.VisitAngularZeroSpare.score_spare
#print axioms ColdStartV13.VisitAngularZeroSpare.correction_spare
