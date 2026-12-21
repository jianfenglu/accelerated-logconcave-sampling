import ColdStartV13.VisitChartDivergence
import ColdStartV13.VisitChartContinuity

/-! The original chart-density formula is smooth at every finite order
provided by the same actual fitted inverse. Nonzero determinant follows
from the genuine two-sided derivative identities. -/
namespace ColdStartV13.VisitGainTimeHigherChartDensity
open Filter Set ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitChartContinuity (obs)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem determinant (m : ℕ) : ContDiff ℝ (m:WithTop ℕ∞) (fun U : E→L[ℝ]E=>U.det) := by
  classical
  let b := Module.finBasis ℝ E
  have h (i j : Fin (Module.finrank ℝ E)) :
      ContDiff ℝ (m:WithTop ℕ∞) (fun U : E→L[ℝ]E=>LinearMap.toMatrix b b U.toLinearMap i j) := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.contDiff.comp (ContinuousLinearMap.apply ℝ E (b j)).contDiff
  simp only [ContinuousLinearMap.det,← LinearMap.det_toMatrix b,Matrix.det_apply]
  exact ContDiff.sum (fun σ _=>(contDiff_prod (fun j _=>h (σ j) j)).const_smul _)

theorem actual (m : ℕ) (e : E≃E) (hE : Differentiable ℝ e)
    (hI : ContDiff ℝ ((m+1:ℕ):WithTop ℕ∞) e.symm)
    (f : E→ℝ) (hF : ContDiff ℝ (m:WithTop ℕ∞) f) (hPos : ∀y,0<f y) :
    ContDiff ℝ (m:WithTop ℕ∞) (obs e f) ∧ (∀y,0<obs e f y) ∧
      ContDiff ℝ (m:WithTop ℕ∞) (Real.log ∘ obs e f) := by
  have hm : ((m+1:ℕ):WithTop ℕ∞)≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm₂ : (m:WithTop ℕ∞)+1≤((m+1:ℕ):WithTop ℕ∞) := by norm_cast
  have hV := hI.fderiv_right (m:=(m:WithTop ℕ∞)) hm₂
  have hD : ContDiff ℝ (m:WithTop ℕ∞) (fun y=> (fderiv ℝ e.symm y).det) :=
    (determinant (E:=E) m).comp hV
  have hN (y : E) : (fderiv ℝ e.symm y).det≠0 := by
    let V := fderiv ℝ e.symm y
    let B := fderiv ℝ e (e.symm y)
    have h := VisitChartDivergence.pointwise_inverse e.symm (hI.differentiable hm) hE y
    have h₁ : V.comp B=ContinuousLinearMap.id ℝ E := h.1
    have h₂ : B.comp V=ContinuousLinearMap.id ℝ E := h.2
    let M := ContinuousLinearEquiv.equivOfInverse' V B h₁ h₂
    exact M.toLinearEquiv.isUnit_det'.ne_zero
  have hP (y : E) : 0<obs e f y := mul_pos (abs_pos.mpr (hN y)) (hPos _)
  have hi : ContDiff ℝ (m:WithTop ℕ∞) e.symm := hI.of_le (by exact_mod_cast Nat.le_succ m)
  have hA : ContDiff ℝ (m:WithTop ℕ∞) (fun y=> |(fderiv ℝ e.symm y).det|) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    rcases lt_or_gt_of_ne (hN y) with h | h
    · apply hD.neg.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hD.continuous.continuousAt (Iio_mem_nhds h)] with q hq
      exact abs_of_neg hq
    · apply hD.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hD.continuous.continuousAt (Ioi_mem_nhds h)] with q hq
      exact abs_of_pos hq
  have ht : ContDiff ℝ (m:WithTop ℕ∞) (obs e f) := hA.mul (hF.comp hi)
  exact ⟨ht,hP,ht.log (fun y=>(hP y).ne')⟩

#print axioms determinant
#print axioms actual
end
end ColdStartV13.VisitGainTimeHigherChartDensity
