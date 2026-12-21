import ColdStartV13.VisitLengthSurvival

/-!
# Differential form of the sampled step length survival

This gives the exact interior derivative and hazard ratio for the
actual length draw of the controller (not a surrogate length law).
-/

namespace ColdStartV13.VisitLengthHazard

open MeasureTheory Set Real
open VisitLengthSurvival VisitGaussianSupply VisitScheduledDriver VisitOuterArithmetic

noncomputable section

def lengthX (S s : ℝ) : ℝ := 2*s/S-1

def survivalX (x : ℝ) : ℝ := exp (-(x^2/(1-x^2)))

def hazardX (S x : ℝ) : ℝ := 4*x/(S*(1-x^2)^2)

def interiorDensity (S s : ℝ) : ℝ := hazardX S (lengthX S s)*survivalX (lengthX S s)

def actualSurvival (d t : ℕ) (S s : ℝ) : ℝ :=
  (baseMeasure d).real {ω | s < sampleLength S (readScalar ω t 0) (readScalar ω t 1)}

theorem lengthX_interval {S s : ℝ} (hS : 0 < S) (hs : s ∈ Ioo (S/2) S) :
    0 < lengthX S s ∧ lengthX S s < 1 := by
  unfold lengthX
  have h₁ := (lt_div_iff₀ hS).mpr (show 1*S < 2*s by linarith [hs.1])
  have h₂ := (div_lt_iff₀ hS).mpr (show 2*s < 2*S by linarith [hs.2])
  constructor <;> linarith

theorem actualSurvival_eq_X {d t : ℕ} {S s : ℝ} (hS : 0 < S)
    (hs : s ∈ Ioo (S/2) S) :
    actualSurvival d t S s = survivalX (lengthX S s) := by
  have h := lengthX_interval hS hs
  unfold actualSurvival survivalX
  convert sampledLength_survival (d:=d) t hS h.1.le h.2 using 1
  have hE : s = (S/2)*(1+lengthX S s) := by
    unfold lengthX
    field_simp
    ring
  rw [← hE]

private theorem survivalX_hasDerivAt {x : ℝ} (hx : 1-x^2 ≠ 0) :
    HasDerivAt survivalX (-(2*x)/(1-x^2)^2*survivalX x) x := by
  have hA : HasDerivAt (fun r : ℝ => r^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2) using 1
    · rfl
    · norm_num
  have hB : HasDerivAt (fun r : ℝ => 1-r^2) (-(2*x)) x := by
    convert ((hasDerivAt_const x (1:ℝ)).sub hA) using 1
    exact (zero_sub _).symm
  have hQ := ((hA.div hB hx).neg).exp
  convert hQ using 1
  · rfl
  · change -(2*x)/(1-x^2)^2*exp (-(x^2/(1-x^2))) =
      exp (-(x^2/(1-x^2)))*-((2*x*(1-x^2)-x^2*-(2*x))/(1-x^2)^2)
    field_simp
    ring

private theorem lengthX_hasDerivAt (S s : ℝ) : HasDerivAt (lengthX S) (2/S) s := by
  have hm := (hasDerivAt_id s).const_mul (2:ℝ)
  convert ((hm.div_const S).sub_const 1) using 1
  · rfl
  · simp

theorem actualSurvival_hasDerivAt {d t : ℕ} {S s : ℝ} (hS : 0 < S)
    (hs : s ∈ Ioo (S/2) S) :
    HasDerivAt (actualSurvival d t S) (-interiorDensity S s) s := by
  have h := lengthX_interval hS hs
  have hU : 1-(lengthX S s)^2 ≠ 0 := ne_of_gt
    (sub_pos.mpr (by simpa using pow_lt_pow_left₀ h.2 h.1.le (by decide : 2 ≠ 0)))
  have hc := (survivalX_hasDerivAt hU).comp s (lengthX_hasDerivAt S s)
  have hE : HasDerivAt (fun r : ℝ => survivalX (lengthX S r)) (-interiorDensity S s) s := by
    convert hc using 1
    · rfl
    · unfold interiorDensity hazardX
      field_simp
      ring
  refine hE.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  exact actualSurvival_eq_X hS hr

theorem actualSurvival_hazard {d t : ℕ} {S s : ℝ} (hS : 0 < S)
    (hs : s ∈ Ioo (S/2) S) :
    (-deriv (actualSurvival d t S) s) / actualSurvival d t S s = hazardX S (lengthX S s) := by
  rw [(actualSurvival_hasDerivAt hS hs).deriv, neg_neg, actualSurvival_eq_X hS hs]
  unfold interiorDensity
  apply mul_div_cancel_right₀
  exact Real.exp_ne_zero _

end
end ColdStartV13.VisitLengthHazard
