import ColdStartV13.VisitInitialActualForceAffine
import ColdStartV13.VisitInitialSignedBound
import ColdStartV13.VisitInitialSignedPairFTC

namespace ColdStartV13.VisitInitialForceAffineIntegral
open Set Finset MeasureTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.GaussianSobolev
noncomputable section

variable {d : ℕ} {E : Type*} [MeasurableSpace E]
local notation "X" => Space d

/-- Distribute precisely the four true components of the original
tested force identity after proving each one integrable. This lemma
does not assign a value to an improperly split Bochner integral. -/
theorem actual (μ : Measure E) (z U U₀ F F₀ : E→X) (C : E→ℝ) (s : ℝ)
    (hU : Integrable (fun y=>inner ℝ (z y) (U y)) μ)
    (hU₀ : Integrable (fun y=>inner ℝ (z y) (U₀ y)) μ)
    (hF : Integrable (fun y=>inner ℝ (z y) (F y)) μ)
    (hF₀ : Integrable (fun y=>inner ℝ (z y) (F₀ y)) μ)
    (h : (∫ y,∑i : Fin d,(z y) i*((U y) i-(U₀ y) i-((F y) i-(F₀ y) i)) ∂μ)
      =s*∫ y,C y ∂μ) :
    (∫ y,inner ℝ (z y) (U y) ∂μ) =
      (∫ y,inner ℝ (z y) (F y) ∂μ)+s*(∫ y,C y ∂μ)+
      ((∫ y,inner ℝ (z y) (U₀ y) ∂μ)-∫ y,inner ℝ (z y) (F₀ y) ∂μ) := by
  have hDiff (y : E) :
      (∑i : Fin d,(z y) i*((U y) i-(U₀ y) i-((F y) i-(F₀ y) i))) =
        inner ℝ (z y) (U y)-inner ℝ (z y) (U₀ y)-
          (inner ℝ (z y) (F y)-inner ℝ (z y) (F₀ y)) := by
    simp only [PiLp.inner_apply,Real.inner_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hDiff] at h
  have hA : Integrable (fun y=>inner ℝ (z y) (U y)-inner ℝ (z y) (U₀ y)) μ := hU.sub hU₀
  have hB : Integrable (fun y=>inner ℝ (z y) (F y)-inner ℝ (z y) (F₀ y)) μ := hF.sub hF₀
  rw [integral_sub hA hB,integral_sub hU hU₀,integral_sub hF hF₀] at h
  linarith

#print axioms actual
end
end ColdStartV13.VisitInitialForceAffineIntegral

namespace ColdStartV13.VisitInitialSignedForceScalar
open Set MeasureTheory Finset
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSignedBound
open ColdStartV13.VisitInitialSignedPairFTC
noncomputable section

theorem signed_affine {m : ℕ} (hm : 1≤m) (F C : ℝ→ℝ) (s k : ℝ)
    (hF : IntervalIntegrable F volume 0 (1/2)) (hC : IntervalIntegrable C volume 0 (1/2)) :
    signedFejer m (fun t=>F t+s*C t+k)=signedFejer m F+s*signedFejer m C := by
  have hk := signed_const hm k
  unfold signedFejer at hk ⊢
  rw [intervalIntegral.integral_add (hF.add (hC.const_mul s)) intervalIntegrable_const,
    intervalIntegral.integral_add hF (hC.const_mul s),intervalIntegral.integral_const_mul]
  simp only [mul_add]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have he : (∑ i ∈ range ((2^m)^2+1), ((1/2:ℝ)*ColdStartV13.Quadrature.fejer
      (ColdStartV13.VisitController.gridN m) i)*(s*C (ColdStartV13.Quadrature.node ((2^m)^2) i/2)))=
       s*(∑ i ∈ range ((2^m)^2+1), ((1/2:ℝ)*ColdStartV13.Quadrature.fejer
      (ColdStartV13.VisitController.gridN m) i)*C (ColdStartV13.Quadrature.node ((2^m)^2) i/2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  rw [he]
  linear_combination hk

/-- Exact signed arithmetic from the genuine-tested initial force
expectation and the strictly priced original chart contraction. -/
theorem rejoin {m : ℕ} (hm : 1≤m) (Epair F C : ℝ→ℝ) (s k ε : ℝ)
    (hF : IntervalIntegrable F volume 0 (1/2)) (hC : IntervalIntegrable C volume 0 (1/2))
    (hRead : ∀t∈Ioo (0:ℝ) (1/2),Epair t=F t+s*C t+k)
    (hRisk : |signedFejer m C|≤ε^4) :
    |s*signedFejer m F-s*signedFejer m Epair|≤s^2*ε^4 := by
  rw [signed_open_congr hm Epair (fun t=>F t+s*C t+k) hRead,signed_affine hm F C s k hF hC]
  have h : s*signedFejer m F-s*(signedFejer m F+s*signedFejer m C)=
      -(s^2*signedFejer m C) := by ring
  rw [h,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left hRisk (sq_nonneg s)

#print axioms signed_affine
#print axioms rejoin
end
end ColdStartV13.VisitInitialSignedForceScalar
