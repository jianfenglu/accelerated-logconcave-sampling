import ColdStartV13.VisitGrid

/-! The actual graded node angles fit the unexposed exact gain-flow window. -/
namespace ColdStartV13.FreshChartWidth
open Set ColdStartV13.VisitGrid
noncomputable section

theorem graded_angle_width {R L : ℝ} (hR : 0<R) (hR1 : R≤1/2) (hL : 16≤L) :
    let s := ColdStartV13.VisitShift.endpoint R
    let e := (1-s)/16
    let b := (s+1)/2
    0<s ∧ s<1 ∧ s<b ∧ 0<e ∧ e<b ∧ s^2+e^2<1 ∧
      0<R^2/L ∧ ∀ z∈Icc (0:ℝ) 1, |tilt R L z|≤e := by
  intro s e b
  have hR2 : R^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR1) (by positivity : 0≤1/2+R)]
  have hs0 : 0<s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s^2=1-R^2 := Real.sq_sqrt (by linarith)
  have hs1 : s<1 := by
    by_contra! h
    nlinarith [sq_pos_of_ne_zero hR.ne',mul_nonneg (sub_nonneg.mpr h) (by positivity : 0≤s+1)]
  have he : 0<e := by dsimp [e]; linarith
  have hsum : s+e<1 := by dsimp [e]; linarith
  have hDisk : s^2+e^2<1 := by
    nlinarith [mul_pos hs0 he, mul_pos (sub_pos.mpr hsum) (by positivity : 0<1+(s+e))]
  have hL0 : 0<L := by linarith
  have hψ : 0<R^2/L := by positivity
  have hsize : R^2≤2*(1-s) := by nlinarith [sq_nonneg (1-s)]
  refine ⟨hs0,hs1,by dsimp [b]; linarith,he,by dsimp [e,b]; linarith,hDisk,hψ,?_⟩
  intro z hz
  have hz' : |1/2-z|≤(1/2:ℝ) := abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have ht : |tilt R L z|≤(R^2/L)*(1/2) := by
    rw [tilt,abs_mul,abs_of_nonneg hψ.le]
    exact mul_le_mul_of_nonneg_left hz' hψ.le
  calc
    _ ≤ (R^2/L)*(1/2) := ht
    _ ≤ (2*(1-s)/L)*(1/2) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsize hL0.le) (by norm_num)
    _ = (1-s)/L := by ring
    _ ≤ e := div_le_div_of_nonneg_left (sub_nonneg.mpr hs1.le) (by norm_num) hL

end
end ColdStartV13.FreshChartWidth

#print axioms ColdStartV13.FreshChartWidth.graded_angle_width
