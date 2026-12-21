import ColdStartV13.VisitTimeComparisonBounds
namespace ColdStartV13.VisitPathAnchorAssembly
open Set Filter MeasureTheory
open scoped Interval
open ColdStartV13.VisitPathLengthFTC ColdStartV13.VisitLengthOmega ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitLengthHazard ColdStartV13.VisitPathComparisonScalar
noncomputable section
set_option maxHeartbeats 800000
/-- For one true controller length law, the passage from the differentiated
angular comparison to the initial-clock pairing. All four error budgets
remain visible: angular residual, zero start, scaled-zero fresh anchor,
and geometry-angle discrepancy. -/
theorem angular_anchor (d j : ℕ) (C F Cdot : ℝ→ℝ) (t base M E L Z G : ℝ)
    (ht : 0≤t)
    (hC : ContinuousOn C (Icc (0:ℝ) hi))
    (hdot : ∀s∈Ioo (0:ℝ) hi,HasDerivAt C (Cdot s) s)
    (hm : Measurable Cdot) (hi₁ : IntervalIntegrable Cdot volume 0 hi) (hi₂ : IntegrableOn Cdot (Ioo 0 hi))
    (hInt : Integrable C (law d j)) (hF : Integrable F (law d j))
    (hr : |t*omega d j Cdot-M|≤E+G)
    (hzero : |C 0-base|≤Z)
    (hfresh : |∫ s,C s-F s ∂law d j|≤L) :
    |M-t*((∫s,F s ∂law d j)-base)|≤E+G+t*(L+Z) := by
  have h := angular_FTC d j C Cdot hC hdot hm hi₁ hi₂ hInt
  have h' : M-t*((∫s,F s ∂law d j)-base) =
      -(t*omega d j Cdot-M)+t*(∫ s,C s-F s ∂law d j)-t*(C 0-base) := by
    rw [h,integral_sub hInt hF]; ring
  rw [h']
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg ht]
  nlinarith only [hr,mul_le_mul_of_nonneg_left hfresh ht,mul_le_mul_of_nonneg_left hzero ht]

/-- The sup over all (including continuously chosen) genuine paths need
not be attained. Pointwise clock controls pass to the original supremum. -/
theorem supremum {J : Type*} [Nonempty J] (K : J→ℝ) (T : J→ℝ) (B e : ℝ)
    (ht : ∀j,0≤T j ∧ T j≤1/2) (hB : 0≤B)
    (H : ∀j,K j≤T j*B+e) :
    sSup (range K)≤B/2+e := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨j,rfl⟩
  exact (H j).trans (by linarith only [mul_le_mul_of_nonneg_right (ht j).2 hB])
end
end ColdStartV13.VisitPathAnchorAssembly
#print axioms ColdStartV13.VisitPathAnchorAssembly.angular_anchor
