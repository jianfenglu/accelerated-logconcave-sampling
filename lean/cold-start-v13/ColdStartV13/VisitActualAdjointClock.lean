import ColdStartV13.VisitParametricSecondJet
import ColdStartV13.VisitDerivativeBump
import ColdStartV13.OUGradientBudget
import ColdStartV13.VisitSparePrecisionSpeed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace ColdStartV13.VisitAdjointWindowJet

open MeasureTheory Filter Set ProbabilityTheory VisitParametricSecondJet
open scoped Topology ContDiff ENNReal
noncomputable section

variable {E F N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] [MeasurableSpace P]

omit [CompleteSpace F] in
/-- Common local envelopes for the selected OU precision/noise law follow
from ordinary Gaussian moments, even though the field need not be globally bounded. -/
theorem gaussian_window_has_two_jets (ρ : Measure P) [IsFiniteMeasure ρ]
    (γ : Measure N) [IsGaussian γ] (G : E → P × N → F)
    (hSmooth : ∀ᵐ w ∂ρ.prod γ, ContDiff ℝ 2 (fun x => G x w))
    (hM : ∀ x, AEStronglyMeasurable (G x) (ρ.prod γ) ∧
      AEStronglyMeasurable (firstJet G x) (ρ.prod γ) ∧
      AEStronglyMeasurable (secondJet G x) (ρ.prod γ))
    (hGrowth : ∀ x, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ᵐ w ∂ρ.prod γ, ∀ y ∈ s,
        ‖G y w‖ ≤ C * (1 + ‖w.2‖ ^ n) ∧
        ‖firstJet G y w‖ ≤ C * (1 + ‖w.2‖ ^ n) ∧
        ‖secondJet G y w‖ ≤ C * (1 + ‖w.2‖ ^ n)) :
    (∀ x, HasFDerivAt (fun y => ∫ w, G y w ∂ρ.prod γ)
      (∫ w, firstJet G x w ∂ρ.prod γ) x) ∧
    (∀ x, HasFDerivAt (fun y => ∫ w, firstJet G y w ∂ρ.prod γ)
      (∫ w, secondJet G x w ∂ρ.prod γ) x) ∧
    ContDiff ℝ 2 (fun y => ∫ w, G y w ∂ρ.prod γ) ∧
    (∀ x, Integrable (G x) (ρ.prod γ)) := by
  have hEnv : ∀ x, localJetEnvelope (ρ.prod γ) G x := by
    intro x
    obtain ⟨s, hs, C, n, hC, hb⟩ := hGrowth x
    let B : P × N → ℝ := fun w => C * (1 + ‖w.2‖ ^ n)
    have hPow : Integrable (fun z : N => ‖z‖ ^ n) γ :=
      (IsGaussian.memLp_id γ n (by simp)).integrable_norm_pow'
    have hI : Integrable B (ρ.prod γ) :=
      (((integrable_const (1 : ℝ)).add hPow).const_mul C).comp_snd ρ
    exact ⟨s, B, B, hs, (fun y _ => hM y),
      hI.mono' (hM x).1 (hb.mono fun w hw => (hw x (mem_of_mem_nhds hs)).1),
      hI, hI, hb.mono fun w hw y hy => (hw y hy).2⟩

  obtain ⟨hA,hB,hCD⟩ := integrated_field_has_two_jets _ G hSmooth hEnv
  refine ⟨hA,hB,hCD,fun x => ?_⟩
  obtain ⟨s,b₁,b₂,hs,hM,hI,hb₁,hb₂,hDom⟩ := hEnv x
  exact hI

end
end ColdStartV13.VisitAdjointWindowJet


namespace ColdStartV13.VisitActualAdjointClock

open MeasureTheory Filter Set ProbabilityTheory VisitParametricSecondJet
open ColdStartV13.OUGradientBudget (observedPair observedPair_eq_ou)
open ColdStartV13.VisitSparePrecisionSpeed (spareLogGain)
open scoped Topology ContDiff ENNReal
noncomputable section

variable {E F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N]

def clockRead (c v p : ℝ) (o z : N) : N :=
  observedPair (spareLogGain c v - spareLogGain c p) (o,z)

def clockField (c v : ℝ) (o : N) (Q : E → ℝ × N → F)
    (x : E) (w : ℝ × N) : F :=
  Q x (w.1, clockRead c v w.1 o w.2)

omit [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] in
theorem norm_clockRead_le {c v p : ℝ} (h : 0 ≤ spareLogGain c v - spareLogGain c p)
    (o z : N) : ‖clockRead c v p o z‖ ≤ ‖o‖ + ‖z‖ := by
  unfold clockRead
  rw [observedPair_eq_ou h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hr : Real.exp (-(spareLogGain c v - spareLogGain c p)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  have hs : Real.sqrt (1-Real.exp (-2*(spareLogGain c v - spareLogGain c p))) ≤ 1 := by
    exact (Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-2*(spareLogGain c v - spareLogGain c p))])).trans_eq Real.sqrt_one
  exact add_le_add ((mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_eq (one_mul _))
    ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_eq (one_mul _))

def clock (ρ : Measure ℝ) (γ : Measure N) (c v : ℝ) (o : N)
    (Q : E → ℝ × N → F) (x : E) : F :=
  ∫ w, clockField c v o Q x w ∂ρ.prod γ

omit [CompleteSpace F] in
/-- The actual selected precision law is `ρ` (Lebesgue precision with the
bump and sign indicator). The upper observed momentum `o` stays fixed in
the spatial derivative. Polynomial bounds on the unaveraged spatial jets
supply the complete dominated-differentiation envelope. -/
theorem actual_selected_clock_C2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (γ : Measure N)
    [IsGaussian γ] (c v : ℝ) (o : N) (Q : E → ℝ × N → F)
    (ht : ∀ᵐ p ∂ρ, 0 ≤ spareLogGain c v - spareLogGain c p)
    (hSmooth : ∀ w, ContDiff ℝ 2 (fun x => Q x w))
    (hM : ∀ x, StronglyMeasurable (Q x) ∧ StronglyMeasurable (firstJet Q x) ∧
      StronglyMeasurable (secondJet Q x))
    (hGrowth : ∀ x, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ᵐ p ∂ρ, ∀ y ∈ s, ∀ o' : N,
        ‖Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n ∧
        ‖firstJet Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n ∧
        ‖secondJet Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n) :
    (∀ x, HasFDerivAt (clock ρ γ c v o Q)
      (∫ w, firstJet (clockField c v o Q) x w ∂ρ.prod γ) x) ∧
    (∀ x, HasFDerivAt
      (fun y => ∫ w, firstJet (clockField c v o Q) y w ∂ρ.prod γ)
      (∫ w, secondJet (clockField c v o Q) x w ∂ρ.prod γ) x) ∧
    ContDiff ℝ 2 (clock ρ γ c v o Q) ∧
    (∀ x, Integrable (clockField c v o Q x) (ρ.prod γ)) := by
  apply VisitAdjointWindowJet.gaussian_window_has_two_jets ρ γ (clockField c v o Q)
  · exact ae_of_all _ fun w => hSmooth _
  · have hm : Measurable (fun w : ℝ × N => (w.1, clockRead c v w.1 o w.2)) := by
      unfold clockRead observedPair spareLogGain
        ColdStartV13.VisitSparePrecisionSpeed.spareVariance ColdStartV13.OUIntegratedMark.clock
      fun_prop
    intro x
    exact ⟨((hM x).1.comp_measurable hm).aestronglyMeasurable,
      ((hM x).2.1.comp_measurable hm).aestronglyMeasurable,
      ((hM x).2.2.comp_measurable hm).aestronglyMeasurable⟩
  · intro x
    obtain ⟨s, hs, C, n, hC, hp⟩ := hGrowth x
    let A := 2 + ‖o‖
    refine ⟨s, hs, C * A ^ n, n, by positivity, ?_⟩
    have hF (P : ℝ → Prop) (hP : ∀ᵐ p ∂ρ, P p) : ∀ᵐ w : ℝ × N ∂ρ.prod γ, P w.1 :=
      (measurePreserving_fst (μ:=ρ) (ν:=γ)).quasiMeasurePreserving.ae hP
    filter_upwards [hF _ ht, hF _ hp] with w hw hj
    intro y hy
    have hzz : 1 + ‖clockRead c v w.1 o w.2‖ ≤ A * max 1 ‖w.2‖ := by
      have h := norm_clockRead_le hw o w.2
      have hm : 0 ≤ max 1 ‖w.2‖ - 1 := sub_nonneg.mpr (le_max_left _ _)
      unfold A
      nlinarith only [h, hm, le_max_right (1:ℝ) ‖w.2‖,
        mul_nonneg (show 0 ≤ 1 + ‖o‖ by positivity) hm]
    have hmax : (max 1 ‖w.2‖)^n ≤ 1 + ‖w.2‖^n := by
      by_cases hh : ‖w.2‖ ≤ 1
      · rw [max_eq_left hh, one_pow]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _) 
      · rw [max_eq_right (le_of_not_ge hh)]; linarith
    have hpow : C * (1 + ‖clockRead c v w.1 o w.2‖)^n ≤ C * A^n * (1 + ‖w.2‖^n) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzz n) hC).trans ?_
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hmax (by positivity)
    obtain ⟨h₀,h₁,h₂⟩ := hj y hy _
    exact ⟨h₀.trans hpow, h₁.trans hpow, h₂.trans hpow⟩

theorem selected_precision_time_nonneg {c a p v : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hp : p ∈ Icc a (a+1)) (hv : v ∈ Icc (a+2) (a+3)) :
    0 ≤ spareLogGain c v - spareLogGain c p := by
  have hp₀ : 10 ≤ p := ha.trans hp.1
  have hv₀ : 10 ≤ v := by linarith [hv.1]
  have hdenp : 0 < 1+p := by linarith
  have hdenv : 0 < 1+v := by linarith
  have hVp : 0 < ColdStartV13.VisitSparePrecisionSpeed.spareVariance c p := by
    linarith [(ColdStartV13.VisitSparePrecisionSpeed.spare_variance_bounds hc₀ hc₁ hp₀).1]
  have hV : ColdStartV13.VisitSparePrecisionSpeed.spareVariance c p ≤
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance c v := by
    unfold ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    apply sub_le_sub_right
    rw [div_le_div_iff₀ hdenp hdenv]
    nlinarith only [hp.2, hv.1]
  have hD : 0 < Real.sqrt (1-c) := Real.sqrt_pos.mpr (by linarith)
  unfold spareLogGain
  apply sub_nonneg.mpr
  exact Real.log_le_log (div_pos (Real.sqrt_pos.mpr hVp) hD)
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hV) hD.le)

omit [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] in
theorem clock_attenuation_exact (o z : N) {c a p v : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hp : p ∈ Icc a (a+1)) (hv : v ∈ Icc (a+2) (a+3)) :
    let gain := fun t => Real.sqrt (ColdStartV13.VisitSparePrecisionSpeed.spareVariance c t) /
      Real.sqrt (1-c)
    clockRead c v p o z = (gain p / gain v) • o +
      Real.sqrt (1 - (gain p / gain v)^2) • z := by
  dsimp only
  have hp₀ : 10 ≤ p := ha.trans hp.1
  have hv₀ : 10 ≤ v := by linarith [hv.1]
  have hD : 0 < Real.sqrt (1-c) := Real.sqrt_pos.mpr (by linarith)
  have hVp : 0 < ColdStartV13.VisitSparePrecisionSpeed.spareVariance c p := by
    linarith [(ColdStartV13.VisitSparePrecisionSpeed.spare_variance_bounds hc₀ hc₁ hp₀).1]
  have hVv : 0 < ColdStartV13.VisitSparePrecisionSpeed.spareVariance c v := by
    linarith [(ColdStartV13.VisitSparePrecisionSpeed.spare_variance_bounds hc₀ hc₁ hv₀).1]
  have hGp := div_pos (Real.sqrt_pos.mpr hVp) hD
  have hGv := div_pos (Real.sqrt_pos.mpr hVv) hD
  have he := congrArg Real.exp (Real.log_div hGp.ne' hGv.ne')
  rw [Real.exp_log (div_pos hGp hGv)] at he
  unfold clockRead
  rw [observedPair_eq_ou (selected_precision_time_nonneg hc₀ hc₁ ha hp hv)]
  have hrew : -(spareLogGain c v - spareLogGain c p) =
      Real.log (Real.sqrt (ColdStartV13.VisitSparePrecisionSpeed.spareVariance c p) / Real.sqrt (1-c)) -
      Real.log (Real.sqrt (ColdStartV13.VisitSparePrecisionSpeed.spareVariance c v) / Real.sqrt (1-c)) := by
    unfold spareLogGain
    ring
  rw [show -2*(spareLogGain c v - spareLogGain c p) =
    -(spareLogGain c v - spareLogGain c p) + -(spareLogGain c v - spareLogGain c p) by ring,
    Real.exp_add, hrew, ← he, pow_two]

omit [CompleteSpace F] in
/-- The exact spare clock is genuinely forward on the entire unit window. -/
theorem actual_selected_window_C2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (γ : Measure N)
    [IsGaussian γ] {c a v : ℝ} (o : N) (Q : E → ℝ × N → F)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a) (hv : v ∈ Icc (a+2) (a+3))
    (hρ : ∀ᵐ p ∂ρ, p ∈ Icc a (a+1))
    (hSmooth : ∀ w, ContDiff ℝ 2 (fun x => Q x w))
    (hM : ∀ x, StronglyMeasurable (Q x) ∧ StronglyMeasurable (firstJet Q x) ∧
      StronglyMeasurable (secondJet Q x))
    (hGrowth : ∀ x, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ p ∈ Icc a (a+1), ∀ y ∈ s, ∀ o' : N,
        ‖Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n ∧
        ‖firstJet Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n ∧
        ‖secondJet Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n) :
    (∀ x, HasFDerivAt (clock ρ γ c v o Q)
      (∫ w, firstJet (clockField c v o Q) x w ∂ρ.prod γ) x) ∧
    (∀ x, HasFDerivAt
      (fun y => ∫ w, firstJet (clockField c v o Q) y w ∂ρ.prod γ)
      (∫ w, secondJet (clockField c v o Q) x w ∂ρ.prod γ) x) ∧
    ContDiff ℝ 2 (clock ρ γ c v o Q) ∧
    (∀ x, Integrable (clockField c v o Q x) (ρ.prod γ)) :=
  actual_selected_clock_C2 ρ γ c v o Q
    (hρ.mono fun _ hp => selected_precision_time_nonneg hc₀ hc₁ ha hp hv)
    hSmooth hM (fun x => by
      obtain ⟨s, hs, C, n, hC, h⟩ := hGrowth x
      exact ⟨s, hs, C, n, hC, hρ.mono h⟩)

end
end ColdStartV13.VisitActualAdjointClock



namespace ColdStartV13.VisitActualAdjointClock

open MeasureTheory Filter Set ProbabilityTheory VisitParametricSecondJet VisitDerivativeBump
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance)
open scoped Topology ContDiff ENNReal
noncomputable section

variable {E F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N]

/-- Literal `∫_D χ P_(α(p)/α(v)) Q_p dp` from Appendix B. -/
def literalClock (a c v : ℝ) (χ : ℝ → ℝ) (γ : Measure N) (o : N)
    (Q : E → ℝ × N → F) (x : E) : F :=
  ∫ p in Icc a (a+1), χ p • ∫ z, Q x (p, clockRead c v p o z) ∂γ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace F]
  [FiniteDimensional ℝ N] [BorelSpace N] in
theorem clock_eq_literal (a c v : ℝ) (χ : ℝ → ℝ) (γ : Measure N) [SFinite γ]
    (o : N) (Q : E → ℝ × N → F) (x : E)
    (hχm : Measurable χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hI : Integrable (clockField c v o Q x) ((bumpLaw a χ).prod γ)) :
    clock (bumpLaw a χ) γ c v o Q x = literalClock a c v χ γ o Q x := by
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ hχ₁).1
  unfold clock literalClock
  rw [integral_prod _ hI]
  have he : (fun p => ENNReal.ofReal (χ p)) =
      (fun p => (Real.toNNReal (χ p) : ℝ≥0∞)) := rfl
  rw [bumpLaw, he, integral_withDensity_eq_integral_smul hχm.real_toNNReal]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hχ₀ _), clockField]

omit [CompleteSpace F] in
theorem actual_literal_selected_clock_C2 (γ : Measure N) [IsGaussian γ]
    {c a v : ℝ} (χ : ℝ → ℝ) (o : N) (Q : E → ℝ × N → F)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a) (hv : v ∈ Icc (a+2) (a+3))
    (hχm : Measurable χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hSmooth : ∀ w, ContDiff ℝ 2 (fun x => Q x w))
    (hM : ∀ x, StronglyMeasurable (Q x) ∧ StronglyMeasurable (firstJet Q x) ∧
      StronglyMeasurable (secondJet Q x))
    (hGrowth : ∀ x, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ p ∈ Icc a (a+1), ∀ y ∈ s, ∀ o' : N,
        ‖Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n ∧
        ‖firstJet Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n ∧
        ‖secondJet Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n) :
    let μ := (bumpLaw a χ).prod γ
    (∀ x, HasFDerivAt (literalClock a c v χ γ o Q)
      (∫ w, firstJet (clockField c v o Q) x w ∂μ) x) ∧
    (∀ x, HasFDerivAt (fun y => ∫ w, firstJet (clockField c v o Q) y w ∂μ)
      (∫ w, secondJet (clockField c v o Q) x w ∂μ) x) ∧
    ContDiff ℝ 2 (literalClock a c v χ γ o Q) := by
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ hχ₁).1
  obtain ⟨hA, hB, hC, hI⟩ := actual_selected_window_C2 (bumpLaw a χ) γ o Q hc₀ hc₁ ha hv
    (bumpLaw_supported a χ) hSmooth hM hGrowth
  have hEq : clock (bumpLaw a χ) γ c v o Q = literalClock a c v χ γ o Q :=
    funext fun x => clock_eq_literal a c v χ γ o Q x hχm hχ₀ hχ₁ (hI x)
  rw [hEq] at hA hC
  exact ⟨hA,hB,hC⟩

end
end ColdStartV13.VisitActualAdjointClock


