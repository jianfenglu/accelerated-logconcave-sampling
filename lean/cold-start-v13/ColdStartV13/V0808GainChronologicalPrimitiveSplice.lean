import ColdStartV13.V0808GainChronologicalReceiver
import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Integral.Prod

/-! Swap precision and the genuine sampled-length/angle primitive. A
verified fixed-precision FTC needs no extra derivative-under-bracket
premise: its rate is integrated against the same original Ω or Av law.
The supplied integrability is exactly the paid original positive
leading term plus the separately paid absolute error. -/
namespace ColdStartV13.V0808GainChronologicalPrimitiveSplice
open Set Filter MeasureTheory
open VisitLengthDensity (law hi)
open VisitLengthOmega (omega timeWeight timeWeight_measurable)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open V0808GainChronologicalReceiver (angleLaw)
open scoped ENNReal Interval
noncomputable section

theorem length (d step : ℕ) (ρ : Measure ℝ) [SFinite ρ]
    (D R : ℝ×ℝ→ℝ) (mD : Measurable D) (mR : Measurable R)
    (iR : Integrable R ((survivalMeasure d step).prod ρ))
    (hFTC : ∀ᵐ p ∂ρ,∀s∈Icc (0:ℝ) hi,
      IntervalIntegrable (fun u=>R (u,p)) volume 0 s ∧ D (s,p)=∫u in (0:ℝ)..s,R (u,p)) :
    Integrable D ((law d step).prod ρ) ∧
      (∫s,∫p,D (s,p) ∂ρ ∂law d step)=omega d step (fun u=>∫p,R (u,p) ∂ρ) := by
  let μ := law d step
  let ω := survivalMeasure d step
  let ν := (volume : Measure ℝ).restrict (Ioo 0 hi)
  let : IsFiniteMeasure ω :=
    ⟨(survivalMeasure_mass_le_one d step).trans_lt (by norm_num)⟩
  let B := fun (p : ℝ) (q : ℝ×ℝ)=>
    (Iio q.1).indicator (fun u=>ENNReal.ofReal ‖R (u,p)‖) q.2
  have mB (p : ℝ) : Measurable (B p) := by
    change Measurable (fun q : ℝ×ℝ=>if q.2<q.1 then ENNReal.ofReal ‖R (q.2,p)‖ else 0)
    exact ((mR.comp (measurable_snd.prodMk measurable_const)).norm.ennreal_ofReal).ite
      (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hB (p s : ℝ) (hs : s∈Icc (0:ℝ) hi)
      (h : IntervalIntegrable (fun u=>R (u,p)) volume 0 s ∧ D (s,p)=∫u in (0:ℝ)..s,R (u,p)) :
      ENNReal.ofReal ‖D (s,p)‖≤∫⁻u,B p (s,u) ∂ν := by
    have hiR : IntegrableOn (fun u=>R (u,p)) (Ioo (0:ℝ) s) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mp h.1
    rw [h.2,intervalIntegral.integral_of_le hs.1,integral_Ioc_eq_integral_Ioo]
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hiR.norm (ae_of_all _ (fun u=>norm_nonneg (R (u,p))))]
    change (∫⁻ u in Ioo (0:ℝ) s,ENNReal.ofReal ‖R (u,p)‖)=
      ∫⁻ u in Ioo (0:ℝ) hi,(Iio s).indicator (fun u=>ENNReal.ofReal ‖R (u,p)‖) u
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,inter_comm,
      Ioo_inter_Iio,min_eq_right hs.2]
  have hAbs (p : ℝ) (hp : ∀s∈Icc (0:ℝ) hi,
      IntervalIntegrable (fun u=>R (u,p)) volume 0 s ∧ D (s,p)=∫u in (0:ℝ)..s,R (u,p)) :
      (∫⁻s,ENNReal.ofReal ‖D (s,p)‖ ∂μ)≤∫⁻u,ENNReal.ofReal ‖R (u,p)‖ ∂ω := by
    calc
      _ ≤ ∫⁻s,∫⁻u,B p (s,u) ∂ν ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [VisitPathLengthFTC.support d step] with s hs
        exact hB p s hs (hp s hs)
      _ = ∫⁻u,∫⁻s,B p (s,u) ∂μ ∂ν := lintegral_lintegral_swap (mB p).aemeasurable
      _ = _ := by
        have mRp : Measurable (fun u : ℝ=>ENNReal.ofReal ‖R (u,p)‖) :=
          (mR.comp (measurable_id.prodMk (measurable_const (a:=p)))).norm.ennreal_ofReal
        rw [show ω=ν.withDensity (fun u=>ENNReal.ofReal (timeWeight d step u)) from rfl,
          lintegral_withDensity_eq_lintegral_mul _ (timeWeight_measurable d step).ennreal_ofReal mRp]
        apply lintegral_congr
        intro u
        have he : (fun s=>B p (s,u))=(Ioi u).indicator (fun _=>ENNReal.ofReal ‖R (u,p)‖) := by
          funext s
          by_cases hs : u<s
          · simp [B,hs]
          · simp [B,hs]
        rw [he,lintegral_indicator_const measurableSet_Ioi]
        change ENNReal.ofReal ‖R (u,p)‖ * μ (Ioi u) =
          ENNReal.ofReal (μ (Ioi u)).toReal * ENNReal.ofReal ‖R (u,p)‖
        rw [ENNReal.ofReal_toReal (measure_ne_top μ _),mul_comm]
  have hDI : Integrable D (μ.prod ρ) := by
    refine ⟨mD.aestronglyMeasurable,(hasFiniteIntegral_iff_norm D).2 ?_⟩
    have hi := (hasFiniteIntegral_iff_norm R).1 iR.2
    rw [lintegral_prod_symm _ mR.norm.ennreal_ofReal.aemeasurable] at hi
    rw [lintegral_prod_symm _ mD.norm.ennreal_ofReal.aemeasurable]
    exact (lintegral_mono_ae (hFTC.mono hAbs)).trans_lt hi
  refine ⟨hDI,?_⟩
  rw [V0808GainOmegaAverage.exact_omega,←integral_prod _ hDI,←integral_prod _ iR,
    integral_prod_symm _ hDI,integral_prod_symm _ iR]
  apply integral_congr_ae
  filter_upwards [hFTC,iR.prod_left_ae] with p hp hR
  have hMp : Measurable (fun u=>R (u,p)) := mR.comp (measurable_id.prodMk measurable_const)
  rw [←V0808GainOmegaAverage.exact_omega,←V0808GainOmegaAverage.expected d step _ hMp hR]
  apply integral_congr_ae
  filter_upwards [VisitPathLengthFTC.support d step] with s hs
  have h := (hp s hs).2
  rw [intervalIntegral.integral_of_le hs.1,integral_Ioc_eq_integral_Ioo] at h
  exact h

/-- The chronological receiver's exact length identity after paid
precision integration. The surviving coefficient is the leading
`τ+δ`, and the error is still signed before averaging. -/
theorem splitLength (d step : ℕ) (ρ : Measure ℝ) [SFinite ρ]
    (F R : ℝ×ℝ→ℝ) (mF : Measurable F) (mR : Measurable R)
    (i0 : Integrable (fun p=>F (0,p)) ρ)
    (iR : Integrable R ((survivalMeasure d step).prod ρ))
    (hFTC : ∀ᵐ p ∂ρ,∀s∈Icc (0:ℝ) hi,IntervalIntegrable (fun u=>R (u,p)) volume 0 s ∧
      F (s,p)-F (0,p)=∫u in (0:ℝ)..s,R (u,p))
    (K E : ℝ→ℝ) (a : ℝ)
    (iK : Integrable K (survivalMeasure d step)) (iE : Integrable E (survivalMeasure d step))
    (hSplit : ∀ᵐ u ∂survivalMeasure d step,(∫p,R (u,p) ∂ρ)=a*K u+E u) :
    let pairing := fun s=>∫p,F (s,p) ∂ρ
    Integrable pairing (law d step) ∧
      a*omega d step K=(∫s,pairing s ∂law d step)-pairing 0-omega d step E := by
  intro pairing
  let μ := law d step
  let D := fun q : ℝ×ℝ=>F q-F (0,q.2)
  have mD : Measurable D := mF.sub (mF.comp (measurable_const.prodMk measurable_snd))
  obtain ⟨iD,h⟩ := length d step ρ D R mD mR iR hFTC
  have hD : (fun s=>∫p,D (s,p) ∂ρ)=ᵐ[μ] fun s=>pairing s-pairing 0 := by
    filter_upwards [iD.prod_right_ae] with s hs
    have hi : Integrable (fun p=>F (s,p)) ρ := by
      have he : (fun p=>D (s,p))+(fun p=>F (0,p))=(fun p=>F (s,p)) := by
        funext p
        exact sub_add_cancel _ _
      exact he ▸ hs.add i0
    exact integral_sub hi i0
  have iP : Integrable pairing μ := by
    have hI : Integrable (fun s=>pairing s-pairing 0) μ := iD.integral_prod_left.congr hD
    have he : (fun s=>pairing s-pairing 0)+(fun _=>pairing 0)=pairing := by
      funext s
      exact sub_add_cancel _ _
    exact he ▸ hI.add (integrable_const (pairing 0))
  rw [integral_congr_ae hD,integral_sub iP (integrable_const _),integral_const,probReal_univ,one_smul,
    V0808GainOmegaAverage.exact_omega,integral_congr_ae hSplit,integral_add (iK.const_mul a) iE,
    integral_const_mul,←V0808GainOmegaAverage.exact_omega,←V0808GainOmegaAverage.exact_omega] at h
  exact ⟨iP,by linarith only [h]⟩

/-- Integrate the exact angular endpoint difference against the original
length/precision tape. The endpoint difference itself is now integrable,
not a separate premise. -/
theorem angular (d step : ℕ) (ρ : Measure ℝ) [SFinite ρ]
    (D : ℝ×ℝ→ℝ) (R : ℝ×(ℝ×ℝ)→ℝ)
    (iR : Integrable R (angleLaw.prod ((law d step).prod ρ)))
    (hFTC : ∀ᵐ z ∂(law d step).prod ρ,D z=∫θ,R (θ,z) ∂angleLaw) :
    Integrable D ((law d step).prod ρ) ∧
      (∫s,∫p,D (s,p) ∂ρ ∂law d step)=∫θ,∫s,∫p,R (θ,(s,p)) ∂ρ ∂law d step ∂angleLaw := by
  let γ := (law d step).prod ρ
  have hI : Integrable (fun z=>∫θ,R (θ,z) ∂angleLaw) γ := iR.swap.integral_prod_left
  have hDI : Integrable D γ := hI.congr (hFTC.mono (fun _ hz=>hz.symm))
  refine ⟨hDI,?_⟩
  calc
    _ = ∫z,D z ∂γ := (integral_prod _ hDI).symm
    _ = ∫z,∫θ,R (θ,z) ∂angleLaw ∂γ := integral_congr_ae hFTC
    _ = ∫θ,∫z,R (θ,z) ∂γ ∂angleLaw := (integral_prod_symm _ iR).symm.trans (integral_prod _ iR)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [iR.prod_right_ae] with θ hθ
      exact integral_prod _ hθ

/-- Exact decomposition of the final angular mean. This integrates the
pre-priced signed error, never the absolute value as a substitute. -/
theorem removeLeading (d step : ℕ) (ρ : Measure ℝ) [SFinite ρ]
    (D : ℝ×ℝ→ℝ) (R : ℝ×(ℝ×ℝ)→ℝ)
    (iR : Integrable R (angleLaw.prod ((law d step).prod ρ)))
    (hFTC : ∀ᵐ z ∂(law d step).prod ρ,D z=∫θ,R (θ,z) ∂angleLaw)
    (A E : ℝ→ℝ) (iA : Integrable A angleLaw) (iE : Integrable E angleLaw)
    (hSplit : ∀ᵐ θ ∂angleLaw,
      (∫s,∫p,R (θ,(s,p)) ∂ρ ∂law d step)=A θ+E θ) :
    (∫s,∫p,D (s,p) ∂ρ ∂law d step)=(∫θ,A θ ∂angleLaw)+(∫θ,E θ ∂angleLaw) := by
  rw [(angular d step ρ D R iR hFTC).2,integral_congr_ae hSplit,integral_add iA iE]

end
end ColdStartV13.V0808GainChronologicalPrimitiveSplice
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPrimitiveSplice.length
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPrimitiveSplice.splitLength
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPrimitiveSplice.angular
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPrimitiveSplice.removeLeading
