import ColdStartV13.VisitPathComparisonScalar
namespace ColdStartV13.VisitTimeComparisonBounds
open Set Filter MeasureTheory
open scoped Interval
open ColdStartV13.VisitPathComparisonScalar
noncomputable section
set_option maxHeartbeats 800000
/-- For the actual signed quadrature discrepancy, the residual derivative
is charged with its L¹ integral, not with its pointwise supremum. -/
theorem error (μ : Measure ℝ) {c α : ℝ} (hc : 0≤c) (ν : Measure ℝ) (E : ℝ→ℝ→ℝ)
    (hs : ∀ᵐ s ∂μ,∀t∈Icc (0:ℝ) c, |s*massMismatch ν t|≤α/4)
    (hg : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>s*massMismatch ν t*E t s) volume 0 c)
    (hi : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>|E t s|) volume 0 c)
    (hg' : Integrable (fun s=>∫ t in (0:ℝ)..c,s*massMismatch ν t*E t s) μ)
    (hi' : Integrable (fun s=>∫ t in (0:ℝ)..c,|E t s|) μ) :
    |timeAvg μ c (fun t s=>s*massMismatch ν t*E t s)| ≤ (α/4)*timeAvg μ c (fun t s=>|E t s|) := by
  unfold timeAvg
  rw [← integral_const_mul]
  have hn : |∫ s, (∫ t in (0:ℝ)..c,s*massMismatch ν t*E t s) ∂μ| ≤
      ∫ s, |∫ t in (0:ℝ)..c,s*massMismatch ν t*E t s| ∂μ :=
    norm_integral_le_integral_norm (μ:=μ) (fun s : ℝ=>∫ t in (0:ℝ)..c,s*massMismatch ν t*E t s)
  refine hn.trans ?_
  apply integral_mono_ae hg'.norm (hi'.const_mul _)
  filter_upwards [hs,hg,hi] with s hs hg hi
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hc).trans ?_
  exact intervalIntegral.integral_mono_on hc hg.norm (hi.const_mul _) (fun t ht=>by
    rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_right (hs t ht) (abs_nonneg _))

theorem integrate_clock (μ : Measure ℝ) [IsFiniteMeasure μ] (c t : ℝ) (ht : t∈Icc (0:ℝ) c)
    (J : ℝ→ℝ→ℝ) (J₀ : ℝ) (K E : ℝ→ℝ→ℝ)
    (h₀ : ∀ᵐ s ∂μ,J 0 s=J₀)
    (hcont : ∀ᵐ s ∂μ,ContinuousOn (fun t=>J t s) (Icc 0 c))
    (hd : ∀ᵐ s ∂μ,∀r∈Ioo (0:ℝ) c,HasDerivAt (fun u=>J u s) (s*K r s+E r s) r)
    (hi : ∀ᵐ s ∂μ,IntervalIntegrable (fun r=>s*K r s) volume 0 t ∧
      IntervalIntegrable (fun r=>E r s) volume 0 t ∧ IntervalIntegrable (fun r=>|E r s|) volume 0 t)
    (hk' : Integrable (fun s=>∫ r in (0:ℝ)..t,s*K r s) μ)
    (he' : Integrable (fun s=>∫ r in (0:ℝ)..t,E r s) μ)
    (ha' : Integrable (fun s=>∫ r in (0:ℝ)..t,|E r s|) μ) :
    |(∫ s,J t s-J₀ ∂μ)-timeAvg μ t (fun r s=>s*K r s)| ≤ timeAvg μ t (fun r s=>|E r s|) := by
  have hJ : (fun s=>J t s-J₀)=ᵐ[μ] fun s=>(∫ r in (0:ℝ)..t,s*K r s)+(∫ r in (0:ℝ)..t,E r s) := by
    filter_upwards [h₀,hcont,hd,hi] with s hz hC hD hI
    have hsub : Icc (0:ℝ) t⊆Icc 0 c := fun r hr=>⟨hr.1,hr.2.trans ht.2⟩
    have hsub' : Ioo (0:ℝ) t⊆Ioo 0 c := fun r hr=>⟨hr.1,hr.2.trans_le ht.2⟩
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hC.mono hsub)
      (fun r hr=>hD r (hsub' hr)) (hI.1.add hI.2.1)
    rw [intervalIntegral.integral_add hI.1 hI.2.1,hz] at hf
    exact hf.symm
  unfold timeAvg
  rw [integral_congr_ae hJ,integral_add hk' he',add_sub_cancel_left]
  have hn : |∫ s,(∫ r in (0:ℝ)..t,E r s) ∂μ|≤∫ s,|∫ r in (0:ℝ)..t,E r s| ∂μ :=
    norm_integral_le_integral_norm (μ:=μ) (fun s : ℝ=>∫ r in (0:ℝ)..t,E r s)
  refine hn.trans ?_
  apply integral_mono_ae he'.norm ha'
  filter_upwards [hi] with s _
  exact intervalIntegral.norm_integral_le_integral_norm ht.1
end
end ColdStartV13.VisitTimeComparisonBounds
#print axioms ColdStartV13.VisitTimeComparisonBounds.error
#print axioms ColdStartV13.VisitTimeComparisonBounds.integrate_clock
