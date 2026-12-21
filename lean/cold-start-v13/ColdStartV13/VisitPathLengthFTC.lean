import ColdStartV13.VisitLengthOmega
namespace ColdStartV13.VisitPathLengthFTC
open Set Filter MeasureTheory
open scoped Interval
open ColdStartV13.VisitLengthOmega ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthHazard
open ColdStartV13.VisitGaussianDirection ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver
noncomputable section
set_option maxHeartbeats 750000
theorem support (d j : ℕ) : ∀ᵐ s ∂law d j,s∈Icc (0:ℝ) hi := by
  change ∀ᵐ s ∂law d j, 0≤s ∧ s≤hi
  rw [law,ae_map_iff (sample_measurable j).aemeasurable measurableSet_Icc]
  apply ae_of_all
  intro ω
  have h := sampleLength_small (readScalar ω j 0) (readScalar ω j 1)
  exact ⟨h.1,h.2⟩

/-- Unlike the previous bounded lemma, this applies to locally singular
angular derivatives provided the exact derivative is L¹ on the length window. -/
theorem omega_eq (d t : ℕ) (k : ℝ→ℝ) (hk : Measurable k) (hInt : IntegrableOn k (Ioo 0 hi)) :
    (∫ s,(∫ r in (0:ℝ)..s,k r) ∂law d t) = omega d t k := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 hi)
  let μ := law d t
  let f := fun s r=>(Iio s).indicator k r
  have hf_m : Measurable (Function.uncurry f) := by
    change Measurable (fun x : ℝ×ℝ=>if x.2<x.1 then k x.2 else 0)
    exact (hk.comp measurable_snd).ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (hInt.norm.comp_snd μ).mono' hf_m.aestronglyMeasurable (ae_of_all _ (fun x=>?_))
    change ‖(Iio x.1).indicator k x.2‖ ≤ ‖k x.2‖
    by_cases hs : x.2∈Iio x.1
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs,norm_zero]; positivity
  calc
    _ = ∫ s,(∫ r,f s r ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [support d t] with s hs
      rw [intervalIntegral.integral_of_le hs.1,integral_Ioc_eq_integral_Ioo]
      change (∫ r in Ioo 0 s,k r) = ∫ r in Ioo 0 hi,(Iio s).indicator k r
      rw [setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,min_eq_right hs.2]
    _ = ∫ r,(∫ s,f s r ∂μ) ∂ν := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro r
      have he : (fun s=>f s r)=(Ioi r).indicator (fun _=>k r) := by funext s; rfl
      change (∫ s,f s r ∂μ)=timeWeight d t r*k r
      rw [he,integral_indicator measurableSet_Ioi,setIntegral_const]; rfl

theorem angular_FTC (d t : ℕ) (F k : ℝ→ℝ) (hFk : ContinuousOn F (Icc (0:ℝ) hi))
    (hder : ∀s∈Ioo (0:ℝ) hi,HasDerivAt F (k s) s) (hk : Measurable k)
    (hki : IntervalIntegrable k volume 0 hi) (hko : IntegrableOn k (Ioo 0 hi))
    (hf : Integrable F (law d t)) :
    omega d t k = (∫ s,F s ∂law d t)-F 0 := by
  rw [← omega_eq d t k hk hko]
  have h : (fun s=>∫ r in (0:ℝ)..s,k r) =ᵐ[law d t] fun s=>F s-F 0 := by
    filter_upwards [support d t] with s hs
    have hsub : Icc (0:ℝ) s⊆Icc 0 hi := fun r hr=>⟨hr.1,hr.2.trans hs.2⟩
    have hsub' : Ioo (0:ℝ) s⊆Ioo 0 hi := fun r hr=>⟨hr.1,hr.2.trans_le hs.2⟩
    have hP := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).2 (hki.1.mono_set (Ioc_subset_Ioc_right hs.2))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hFk.mono hsub)
      (fun r hr=>hder r (hsub' hr)) hP
  rw [integral_congr_ae h,integral_sub hf (integrable_const _),integral_const]
  simp
end
end ColdStartV13.VisitPathLengthFTC
#print axioms ColdStartV13.VisitPathLengthFTC.angular_FTC
