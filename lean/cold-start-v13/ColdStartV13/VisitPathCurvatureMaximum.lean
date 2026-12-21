import ColdStartV13.VisitPrecisionAverage

namespace ColdStartV13.VisitPathCurvatureMaximum
open MeasureTheory Set Real
open ColdStartV13.VisitPrecisionAverage
open scoped Interval

noncomputable section

/-- The truncated precision distribution has a uniform first moment;
using the right endpoint would incorrectly cost polynomial L. -/
theorem precision_first_moment {L : ℝ} (hL : 1≤L) :
    VisitPrecisionAverage.average L (fun p => p) ≤ 11*Real.exp 1 := by
  let U := endPoint L
  have hU : (10:ℝ)≤U := by unfold U endPoint; linarith
  have hN := normalization_pos hL
  have hN' := normalization_lower hL
  let J := fun p : ℝ => -(p+1)*Real.exp (-p)
  have hJ (p : ℝ) : HasDerivAt J (Real.exp (-p)*p) p := by
    have hh := (((hasDerivAt_id' p).add_const (1:ℝ)).neg.mul ((hasDerivAt_id' p).neg.exp))
    convert hh using 1
    simp only [Pi.neg_apply]
    ring
  have hI : (∫ p in (10:ℝ)..U, Real.exp (-p)*p) = J U-J 10 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hJ p)
      ((by fun_prop : Continuous (fun p : ℝ => Real.exp (-p)*p)).intervalIntegrable _ _)
  have hJ0 : J U ≤ 0 := by dsimp [J]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  unfold VisitPrecisionAverage.average
  change (∫ p in (10:ℝ)..U, Real.exp (-p)*p)/normalization L ≤ _
  rw [hI]
  apply (div_le_iff₀ hN).2
  have he : 11*Real.exp 1*Real.exp (-11) = 11*Real.exp (-10) := by
    rw [mul_assoc,← Real.exp_add]
    norm_num
  have hB := mul_le_mul_of_nonneg_left hN' (show 0 ≤ 11*Real.exp 1 by positivity)
  rw [he] at hB
  have hE : -(J 10) = 11*Real.exp (-10) := by simp only [J]; ring
  linarith only [hJ0,hE,hB]

/-- Pointwise nonnegative moment price on the true precision window
passes to brackets with an absolute, rather than L-dependent constant. -/
theorem average_of_linear_price {L B : ℝ} (hL : 1≤L) (hB : 0≤B) {k : ℝ→ℝ}
    (hI : IntervalIntegrable (fun p => Real.exp (-p)*k p) volume 10 (endPoint L))
    (h : ∀ p∈Icc (10:ℝ) (endPoint L), k p ≤ B*p) :
    VisitPrecisionAverage.average L k ≤ (11*Real.exp 1)*B := by
  have hR : (10:ℝ)≤endPoint L := by unfold endPoint; linarith
  have hP : ∀ p∈Icc (10:ℝ) (endPoint L), Real.exp (-p)*k p ≤ B*(Real.exp (-p)*p) := by
    intro p hp
    have hh := mul_le_mul_of_nonneg_left (h p hp) (Real.exp_nonneg (-p))
    exact hh.trans_eq (by ring)
  have hB' : IntervalIntegrable (fun p : ℝ => B*(Real.exp (-p)*p)) volume 10 (endPoint L) :=
    (by fun_prop : Continuous (fun p : ℝ => B*(Real.exp (-p)*p))).intervalIntegrable _ _
  have hM := intervalIntegral.integral_mono_on hR hI hB' hP
  unfold VisitPrecisionAverage.average
  rw [intervalIntegral.integral_const_mul] at hM
  calc
    _ ≤ (B*(∫ p in (10:ℝ)..endPoint L,Real.exp (-p)*p))/normalization L :=
      div_le_div_of_nonneg_right hM (normalization_pos hL).le
    _ = B*VisitPrecisionAverage.average L (fun p=>p) := by unfold VisitPrecisionAverage.average; ring
    _ ≤ _ := by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (precision_first_moment hL) hB

/-- Exact curved path maximum assembly: the supplied pointwise score
price is independent of the path and the retained column. No maximum
needs to be attained and the continuous initial path is allowed. -/
theorem maximum_curvature {Paths : Type*} [Nonempty Paths] {L S a K C : ℝ}
    (hL : 1≤L) (hS : 0≤S) (hS₁ : S≤1) (ha : 0≤a) (hK : 0≤K) (hC : 0≤C)
    (survival : ℝ→ℝ) (hSurv : ∀ s, 0≤survival s ∧ survival s≤1)
    (t : Paths→ℝ) (ht : ∀ j, (t j)^2≤1) (k : Paths→ℝ→ℝ→ℝ)
    (hInt : ∀ j s, IntervalIntegrable (fun p => Real.exp (-p)*k j s p) volume 10 (endPoint L))
    (hTime : ∀ j, IntervalIntegrable (fun s => survival s * VisitPrecisionAverage.average L (k j s)) volume 0 S)
    (hK₀ : ∀ j s p, 0≤k j s p)
    (hpoint : ∀ j s p, p∈Icc (10:ℝ) (endPoint L) → k j s p≤(a*C*K)*p) :
    sSup (Set.range (fun j => (t j)^2*(∫ s in (0:ℝ)..S, survival s*VisitPrecisionAverage.average L (k j s)))) ≤
      (11*Real.exp 1)*a*C*K := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨j,rfl⟩
  let B := (11*Real.exp 1)*(a*C*K)
  have hB : 0≤B := by dsimp [B]; positivity
  have hKbase (s : ℝ) : 0≤VisitPrecisionAverage.average L (k j s) := by
    unfold VisitPrecisionAverage.average
    apply div_nonneg _ (normalization_pos hL).le
    apply intervalIntegral.integral_nonneg (by unfold endPoint; linarith)
    exact fun p _=>mul_nonneg (Real.exp_nonneg _) (hK₀ j s p)
  have hSup (s : ℝ) : survival s*VisitPrecisionAverage.average L (k j s) ≤ B := by
    have hP := average_of_linear_price hL (show 0≤a*C*K by positivity) (hInt j s)
      (fun p hp=>hpoint j s p hp)
    exact (mul_le_of_le_one_left (hKbase s) (hSurv s).2).trans hP
  have h₁ := intervalIntegral.integral_mono_on (a:=0) (b:=S) hS (hTime j)
    (intervalIntegrable_const (c:=B)) (fun s _=>hSup s)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h₁
  have h₀ := intervalIntegral.integral_nonneg (μ:=volume) (f:=fun s=>survival s*VisitPrecisionAverage.average L (k j s))
    hS (fun s _=>mul_nonneg (hSurv s).1 (hKbase s))
  calc
    _ ≤ ∫ s in (0:ℝ)..S, survival s*VisitPrecisionAverage.average L (k j s) := mul_le_of_le_one_left h₀ (ht j)
    _ ≤ S*B := h₁
    _ ≤ B := mul_le_of_le_one_left hB hS₁
    _ = _ := by dsimp [B]; ring

#print axioms precision_first_moment
#print axioms maximum_curvature
end
end ColdStartV13.VisitPathCurvatureMaximum
