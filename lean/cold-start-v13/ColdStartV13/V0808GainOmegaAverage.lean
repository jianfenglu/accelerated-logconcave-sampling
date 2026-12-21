import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockSurvivalTablePrice
import ColdStartV13.VisitPathLengthFTC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The gain path needs the original survival identity at exactly the
paid L¹ envelope, not a separate uniform bound on the signed mixed
rate. Tonelli identifies the total absolute integrability on the same
triangular sampled-length tape before the signed Bochner interchange. -/
namespace ColdStartV13.V0808GainOmegaAverage
open Set Filter MeasureTheory
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthOmega (timeWeight omega timeWeight_measurable)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal Interval
noncomputable section

theorem expected (d step : ℕ) (k : ℝ→ℝ) (hk : Measurable k)
    (hI : Integrable k (survivalMeasure d step)) :
    (∫s, (∫ r in Ioo 0 s,k r) ∂law d step)=omega d step k := by
  let μ := law d step
  let ν := (volume : Measure ℝ).restrict (Ioo 0 hi)
  let f := fun (q : ℝ×ℝ)=>(Iio q.1).indicator k q.2
  have hfm : Measurable f := by
    change Measurable (fun q : ℝ×ℝ=>if q.2<q.1 then k q.2 else 0)
    exact (hk.comp measurable_snd).ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hAbs (r : ℝ) :
      (∫⁻ s,ENNReal.ofReal ‖f (s,r)‖ ∂μ)=
        ENNReal.ofReal (timeWeight d step r)*ENNReal.ofReal ‖k r‖ := by
    have he : (fun s=>ENNReal.ofReal ‖f (s,r)‖)=
        (Ioi r).indicator (fun _=>ENNReal.ofReal ‖k r‖) := by
      funext s
      by_cases hs : r<s
      · simp [f,hs]
      · simp [f,hs]
    rw [he,lintegral_indicator_const measurableSet_Ioi,timeWeight,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _),mul_comm]
  have hInt : Integrable f (μ.prod ν) := by
    refine ⟨hfm.aestronglyMeasurable,(hasFiniteIntegral_iff_norm f).2 ?_⟩
    have he := (hasFiniteIntegral_iff_norm k).1 hI.2
    rw [survivalMeasure,lintegral_withDensity_eq_lintegral_mul _ (timeWeight_measurable d step).ennreal_ofReal hk.norm.ennreal_ofReal] at he
    rw [lintegral_prod_symm _ hfm.norm.ennreal_ofReal.aemeasurable]
    simp_rw [hAbs]
    exact he
  have hs : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) hi := VisitPathLengthFTC.support d step
  calc
    _=∫s,∫ r,f (s,r) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with s h
      change (∫r in Ioo 0 s,k r)=∫r in Ioo 0 hi,(Iio s).indicator k r
      rw [setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,min_eq_right h.2]
    _=∫r,∫s,f (s,r) ∂μ ∂ν := integral_integral_swap hInt
    _=_ := by
      unfold omega
      change (∫r,(∫s,f (s,r) ∂μ) ∂ν)=∫r,timeWeight d step r*k r ∂ν
      apply integral_congr_ae
      refine ae_of_all _ (fun r=>?_ )
      have he : (fun s=>f (s,r))=(Ioi r).indicator (fun _=>k r) := rfl
      change (∫s,f (s,r) ∂μ)=timeWeight d step r*k r
      rw [he,integral_indicator measurableSet_Ioi,setIntegral_const]
      rfl

/-- Closure of the genuine sampled length primitive. Endpoint and signed
precision-window integrability are inputs proved at the original row. -/
theorem primitive (d step : ℕ) (F k : ℝ→ℝ) (hk : Measurable k)
    (hI : Integrable k (survivalMeasure d step))
    (hC : ContinuousOn F (Icc (0:ℝ) hi))
    (hD : ∀s∈Ioo (0:ℝ) hi,HasDerivAt F (k s) s)
    (hLoc : ∀ᵐ s ∂law d step,IntervalIntegrable k volume 0 s) :
    (∫s,F s-F 0 ∂law d step)=omega d step k := by
  rw [←expected d step k hk hI]
  apply integral_congr_ae
  filter_upwards [VisitPathLengthFTC.support d step,hLoc] with s hs hLoc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hC.mono fun y hy=>⟨hy.1,hy.2.trans hs.2⟩)
    (fun y hy=>hD y ⟨hy.1,hy.2.trans_le hs.2⟩) hLoc
  rw [intervalIntegral.integral_of_le hs.1,integral_Ioc_eq_integral_Ioo] at h
  exact h.symm

theorem exact_omega (d step : ℕ) (k : ℝ→ℝ) :
    omega d step k=∫s,k s ∂survivalMeasure d step := by
  rw [survivalMeasure,integral_withDensity_eq_integral_toReal_smul
    (timeWeight_measurable d step).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  unfold omega
  simp only [ENNReal.toReal_ofReal (VisitLengthOmega.timeWeight_nonneg _ _ _),smul_eq_mul]

/-- Exact native curvature/error split, using the equal survival law
and the actual closed sampled-length primitive. -/
theorem split (d step : ℕ) (F K E : ℝ→ℝ) (δ : ℝ)
    (hK : Measurable K) (hE : Measurable E)
    (hKi : Integrable K (survivalMeasure d step))
    (hEi : Integrable E (survivalMeasure d step)) (hF : Integrable F (law d step))
    (hC : ContinuousOn F (Icc (0:ℝ) hi))
    (hD : ∀s∈Ioo (0:ℝ) hi,HasDerivAt F (δ*K s+E s) s)
    (hLoc : ∀ᵐ s ∂law d step,IntervalIntegrable (fun u=>δ*K u+E u) volume 0 s) :
    δ*omega d step K=(∫s,F s ∂law d step)-F 0-omega d step E := by
  have he := primitive d step F (fun u=>δ*K u+E u) ((measurable_const.mul hK).add hE)
    ((hKi.const_mul δ).add hEi) hC hD hLoc
  rw [integral_sub hF (integrable_const _),integral_const,probReal_univ,one_smul] at he
  rw [exact_omega d step (fun u=>δ*K u+E u),integral_add (hKi.const_mul δ) hEi,
    integral_const_mul,←exact_omega d step K,←exact_omega d step E] at he
  linarith only [he]

end
end ColdStartV13.V0808GainOmegaAverage

#assert_standard_axioms ColdStartV13.V0808GainOmegaAverage.expected
#assert_standard_axioms ColdStartV13.V0808GainOmegaAverage.primitive
#print axioms ColdStartV13.V0808GainOmegaAverage.expected
#print axioms ColdStartV13.V0808GainOmegaAverage.primitive

#assert_standard_axioms ColdStartV13.V0808GainOmegaAverage.exact_omega
#assert_standard_axioms ColdStartV13.V0808GainOmegaAverage.split
#print axioms ColdStartV13.V0808GainOmegaAverage.exact_omega
#print axioms ColdStartV13.V0808GainOmegaAverage.split
