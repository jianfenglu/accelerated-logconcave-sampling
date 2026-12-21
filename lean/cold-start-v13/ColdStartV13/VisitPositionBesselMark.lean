import ColdStartV13.VisitSelectedDerivativeWindow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Native Appendix B Bessel mark g=(H_N^{1/2}w, D_x w). The selected
precision-window inequality is applied to this mark, not to a new
independent copy of the projected score. -/
namespace ColdStartV13.VisitPositionBesselMark

open MeasureTheory ProbabilityTheory Real Finset Set InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedDerivativeBudget ColdStartV13.VisitDerivativeWindowBudget
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitSelectedDerivativeWindow
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I
local notation "Mark" => I ⊕ (I×I)
local notation "B" => (EuclideanSpace.basisFun I ℝ)

def posDir (i : I) : S := (B i,0)
def momDir (i : I) : S := (0,B i)
def posDeriv (w : S → V I) (z : S) (i : I) : V I := fderiv ℝ w z (posDir i)

def marks (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I)
    (p : ℝ) (k : Mark) (z : S) : ℝ :=
  match k with
  | Sum.inl i => ⟪B i,M z.1 (w p z)⟫_ℝ
  | Sum.inr (j,i) => ⟪B i,posDeriv (w p) z j⟫_ℝ

omit [DecidableEq I] in
theorem mark_energy (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I) (p : ℝ) (z : S) :
    (∑ k : Mark, (marks M w p k z)^2) =
      ‖M z.1 (w p z)‖^2+∑ i, ‖posDeriv (w p) z i‖^2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [marks,(EuclideanSpace.basisFun I ℝ).sum_sq_inner_right]

omit [DecidableEq I] in
theorem mark_spatial_continuous (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I)
    (hM : Continuous M) (p : ℝ) (hW : ContDiff ℝ 2 (w p)) (k : Mark) :
    Continuous (marks M w p k) := by
  rcases k with i | ⟨j,i⟩
  · exact continuous_const.inner ((hM.comp continuous_fst).clm_apply hW.continuous)
  · exact continuous_const.inner
      ((ContinuousLinearMap.apply ℝ (V I) (posDir j)).continuous.comp
        ((hW.fderiv_right (m:=1) (by norm_num)).continuous))

omit [DecidableEq I] in
theorem mark_momentum_smooth (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I)
    (p : ℝ) (hW : ContDiff ℝ 2 (w p)) (k : Mark) (x : V I) :
    ContDiff ℝ 1 (fun o => marks M w p k (x,o)) := by
  have hP : ContDiff ℝ 1 (fun o : V I => (x,o)) := contDiff_const.prodMk contDiff_id
  rcases k with i | ⟨j,i⟩
  · let C := (innerSL ℝ (B i)).comp (M x)
    exact C.contDiff.comp ((hW.of_le (by norm_num) : ContDiff ℝ 1 (w p)).comp hP)
  · let C := (innerSL ℝ (B i)).comp (ContinuousLinearMap.apply ℝ (V I) (posDir j))
    exact C.contDiff.comp ((hW.fderiv_right (m:=1) (by norm_num)).comp hP)

private theorem mom_axis (i : I) : momDir i = (0,VisitGaussianBesselDerivative.axis i) := by
  simp [momDir,VisitGaussianBesselDerivative.axis,EuclideanSpace.basisFun_apply]

omit [DecidableEq I] in
private theorem mom_section (x o : V I) :
    HasFDerivAt (fun v : V I => (x,v))
      (ContinuousLinearMap.inr ℝ (V I) (V I)) o := by
  exact (hasFDerivAt_const x o).prodMk (hasFDerivAt_id o)

theorem mark_derivative_curvature (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I)
    (p : ℝ) (hW : ContDiff ℝ 2 (w p)) (z : S) (i k : I) :
    readDerivative (marks M w p) (Sum.inl i) k z =
      ⟪B i,M z.1 (fderiv ℝ (w p) z (momDir k))⟫_ℝ := by
  let C := (innerSL ℝ (B i)).comp (M z.1)
  have hD := C.hasFDerivAt.comp z.2
    (((hW.differentiable (by decide) z).hasFDerivAt).comp z.2 (mom_section z.1 z.2))
  change fderiv ℝ (C ∘ w p ∘ (fun o => (z.1,o))) z.2 (VisitGaussianBesselDerivative.axis k) = _
  rw [hD.fderiv,mom_axis]
  rfl

theorem mark_derivative_spatial_commute (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I)
    (p : ℝ) (hW : ContDiff ℝ 2 (w p)) (z : S) (j i k : I) :
    readDerivative (marks M w p) (Sum.inr (j,i)) k z =
      ⟪B i,fderiv ℝ (fderiv ℝ (w p)) z (posDir j) (momDir k)⟫_ℝ := by
  let C := (innerSL ℝ (B i)).comp (ContinuousLinearMap.apply ℝ (V I) (posDir j))
  have hw' := (hW.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hD := C.hasFDerivAt.comp z.2
    (((hw' z).hasFDerivAt).comp z.2 (mom_section z.1 z.2))
  change fderiv ℝ (C ∘ fderiv ℝ (w p) ∘ (fun o => (z.1,o))) z.2 (VisitGaussianBesselDerivative.axis k) = _
  rw [hD.fderiv]
  change ⟪B i,fderiv ℝ (fderiv ℝ (w p)) z (0,VisitGaussianBesselDerivative.axis k) (posDir j)⟫_ℝ = _
  rw [←mom_axis]
  have he := (hW.contDiffAt (x:=z)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) (momDir k) (posDir j)
  rw [he]

set_option maxHeartbeats 250000 in
theorem source_selected_position_mark_budget (ν : Measure S) [IsProbabilityMeasure ν]
    {c v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hv : v ∈ Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I) (hM : Continuous M)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (hNorm : ∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (marks M w p j) 2
      (retainedLower ν (ouPrecisionClock c v p)))
    (hD : ∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : Ω =>
      readDerivative (marks M w p) j i (retainedRead (ouPrecisionClock c v p) z)) (ν.prod Γ))
    (hKernel : ∀ k : Mark×I, MemLp
      (fun q : ℝ×S => windowDerivative (marks M w) c v q.1 k q.2) 2 ((bumpLaw a χ).prod ν))
    (hInt : Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+∑ i, ‖posDeriv (w p) o i‖^2
      ∂retainedLower ν (ouPrecisionClock c v p)) (bumpLaw a χ)) :
    (∫ y, ∑ k : Mark×I, (∫ p in Icc a (a+1), χ p*windowDerivative (marks M w) c v p k y)^2 ∂ν) ≤
      (4*v^2)*(∫ p in Icc a (a+1),
        χ p*(∫ o, ‖M o.1 (w p o)‖^2+∑ i, ‖posDeriv (w p) o i‖^2
          ∂retainedLower ν (ouPrecisionClock c v p))) := by
  have hG : ∀ᵐ p ∂bumpLaw a χ, (∀ j, StronglyMeasurable (marks M w p j)) ∧
      ∀ j x, ContDiff ℝ 1 (fun o => marks M w p j (x,o)) := by
    filter_upwards [hw] with p hp
    exact ⟨fun j => (mark_spatial_continuous M w hM p hp j).stronglyMeasurable,
      mark_momentum_smooth M w p hp⟩
  simpa only [mark_energy] using selected_retained_derivative_budget ν hc₀ hc₁ ha hv χ hχM hχ
    (marks M w) hG hNorm hD hKernel (by simpa only [mark_energy] using hInt)

end
end ColdStartV13.VisitPositionBesselMark
