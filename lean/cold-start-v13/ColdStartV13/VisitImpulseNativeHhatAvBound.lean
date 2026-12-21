import ColdStartV13.VisitImpulseNativeHhatAvMajorant
import ColdStartV13.VisitImpulseNativeAvLengthSupport

namespace ColdStartV13.VisitImpulseNativeHhatAvBound
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitPrecisionAverage
open ColdStartV13.VisitImpulseNativeMixedBill ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
open ColdStartV13.VisitImpulseNativeHhatLocalPoint ColdStartV13.VisitImpulseNativeHhatAvMajorant
open ColdStartV13.VisitLengthDensity
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section

/-- The literal absolute mixed hhat·Δ on the actual sampled original
length, history and bracket. The phase KL is never replaced by a
uniform fibre assumption, and the Ω→Av change pays its true tail. -/
theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d) (_hA : Amin ≤ C.A)
    (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤) (Ipos : ℝ≥0∞)
    {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H),
    (∫⁻ s,∫⁻ x,∫⁻ p,cross C u Λ x i a ζ s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst
      ∂law d step) ≤ ENNReal.ofReal (VisitLengthEnds.cutoffConstant C.L)*
        (2*width C+mult C*bill C step Λ ν Ipos)+
        ENNReal.ofReal hi*(ENNReal.ofReal (VisitLengthEnds.tailConstant C.L)*cap C Λ ν) := by
  obtain ⟨A,hA⟩ := VisitImpulseNativeHhatLocalPoint.actual
  obtain ⟨B,hB⟩ := VisitImpulseNativeHhatFixedLengthCap.actual
  refine ⟨max A B,?_⟩
  intro d C hAB step Λ _ ν _ hKL Ipos t ht u i a ζ
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let j := nodeSlot C i a
  refine le_trans ?_ (VisitImpulseNativeHhatAvMajorant.budget C step ht u Λ ν hKL Ipos ζ j)
  apply lintegral_mono_ae
  filter_upwards [VisitImpulseNativeAvLengthSupport.length_positive d step] with s hs
  apply le_min _ (hB C ((le_max_right _ _).trans hAB) Λ ν hKL ht u i a ζ hs)
  let M : (ℝ×Space d)×ℝ → ℝ≥0∞ := W C t u Λ ζ j
  let K := mult C
  let D := 2*width C
  have hM : Measurable M := W_meas C ht u Λ ζ j
  have hKx : Measurable fun q : ℝ×Space d=>∫⁻ p,M (q,p) ∂π := hM.lintegral_prod_right'
  have hK : K≠⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ x,∫⁻ p,D+K*M ((s,x),p) ∂π ∂Λ.fst := by
      apply lintegral_mono_ae
      filter_upwards [fibre_finite Λ ν hKL] with x hx
      apply lintegral_mono_ae
      filter_upwards [supportP C] with p hp
      rw [max_eq_right hp.1.le]
      exact hA C ((le_max_left _ _).trans hAB) Λ x hx ht u i a ζ hs hp
    _ = D+K*Q C t u Λ ζ j s := by
      have he (x : Space d) : (∫⁻ p,D+K*M ((s,x),p) ∂π)=
          D+K*(∫⁻ p,M ((s,x),p) ∂π) := by
        have hF : Measurable (fun p=>M ((s,x),p)) :=
          hM.comp (measurable_const.prodMk measurable_id)
        have hKF : Measurable (fun p=>K*M ((s,x),p)) := measurable_const.mul hF
        rw [lintegral_add_right (μ:=π) (fun _ : ℝ=>D) hKF,
          lintegral_const,measure_univ,mul_one,lintegral_const_mul' K _ hK]
      have hi : Measurable (fun x : Space d=>∫⁻ p,M ((s,x),p) ∂π) :=
        hKx.comp (measurable_const.prodMk measurable_id)
      have hKi : Measurable (fun x : Space d=>K*(∫⁻ p,M ((s,x),p) ∂π)) :=
        measurable_const.mul hi
      simp_rw [he]
      rw [lintegral_add_right (μ:=Λ.fst) (fun _ : Space d=>D) hKi,
        lintegral_const,measure_univ,mul_one,lintegral_const_mul' K _ hK]
      rfl

end
end ColdStartV13.VisitImpulseNativeHhatAvBound
#print axioms ColdStartV13.VisitImpulseNativeHhatAvBound.actual
