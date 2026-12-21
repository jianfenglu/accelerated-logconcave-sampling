import ColdStartV13.VisitAdjointPhysicalMoments
import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitPositionClockOUPrice

namespace ColdStartV13.VisitActualBesselPriceInputs

open MeasureTheory ProbabilityTheory Set Filter Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitPositionBesselMark
open scoped ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Mark" => I ⊕ (I × I)
local notation "Γ" => stdGaussian X

omit [DecidableEq I] in
private theorem actual_mark_integrals_measurable (μ : Measure S) [IsProbabilityMeasure μ]
    (G : ℝ → S → ℝ) (M : X → X →L[ℝ] X) (t : ℝ → ℝ)
    (_hG : ∀ p, ContDiff ℝ 2 (G p)) (ht : Measurable t)
    (hM : Continuous M)
    (h1 : Measurable (fun q : ℝ × S => momScore (G q.1) q.2))
    (h2 : Measurable (fun q : ℝ × S => fderiv ℝ (momScore (G q.1)) q.2)) :
    let w := fun p => momScore (G p)
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (t p)
    let Q := fun p => ∫ o, mixedEnergy (G p) o ∂retainedLower μ (t p)
    Measurable H ∧ Measurable Q := by
  intro w H Q
  have hm1 : Measurable (fun q : ℝ × S => ‖M q.2.1 (w q.1 q.2)‖^2) := by
    have hm : Measurable (fun q : ℝ × S => M q.2.1) := hM.measurable.comp (measurable_fst.comp measurable_snd)
    exact (((continuous_fst.clm_apply continuous_snd).measurable.comp (hm.prodMk h1)).norm).pow_const 2
  have hQeq (p : ℝ) (q : S) : mixedEnergy (G p) q = ∑ i : I, ‖posDeriv (w p) q i‖^2 :=
    rfl
  have hm2 : Measurable (fun q : ℝ × S => mixedEnergy (G q.1) q.2) := by
    simp_rw [hQeq]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (((ContinuousLinearMap.apply ℝ X (posDir i)).continuous.measurable.comp h2).norm).pow_const 2
  have integMeas (F : ℝ × S → ℝ) (hF : Measurable F) :
      Measurable (fun p => ∫ o, F (p,o) ∂retainedLower μ (t p)) := by
    let u := fun q : ℝ × (S × X) => (q.1,retainedRead (t q.1) q.2)
    have hu : Measurable u := measurable_fst.prodMk
      (retainedRead_measurable.comp ((ht.comp measurable_fst).prodMk measurable_snd))
    have hZ : StronglyMeasurable (Function.uncurry (fun p z => F (p,retainedRead (t p) z))) := (hF.comp hu).stronglyMeasurable
    have h := hZ.integral_prod_right (ν:=μ.prod Γ)
    have he (p : ℝ) : (∫ o, F (p,o) ∂retainedLower μ (t p)) =
        ∫ z, F (p,retainedRead (t p) z) ∂μ.prod Γ := by
      apply integral_map (retainedRead_fixed_measurable (t p)).aemeasurable
      exact (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simp_rw [he]
    exact h.measurable
  exact ⟨integMeas _ hm1,integMeas _ hm2⟩

end
end ColdStartV13.VisitActualBesselPriceInputs





namespace ColdStartV13.VisitActualBesselPriceInputs
open MeasureTheory ProbabilityTheory Set Filter Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitPositionBesselMark
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitAdjointPhysicalMoments (actual_source_bessel_moments)
open scoped ENNReal ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Mark" => I ⊕ (I × I)
local notation "Γ" => stdGaussian X

theorem actual_bessel_price_inputs (μ : Measure S) [IsProbabilityMeasure μ] (hμ : HasMoment μ)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : X → X →L[ℝ] X) (hM : Continuous M) (G : ℝ → S → ℝ)
    (hG : ∀ p, ContDiff ℝ 2 (G p))
    (nM nW : ℕ) {CM CW : ℝ} (hCM : 0≤CM) (hCW : 0≤CW)
    (hMG : ∀ x, ‖M x‖≤CM*(1+‖x‖)^nM) :
    let w := fun p => momScore (G p)
    let t := ouPrecisionClock c v
    let B := bumpLaw a χ
    let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (t p)
    let Q := fun p => ∫ o, mixedEnergy (G p) o ∂retainedLower μ (t p)
    (∀ p, ContDiff ℝ 2 (w p)) →
    Measurable (fun q : ℝ×S => w q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ p∈Icc a (a+1), ∀ z : S, ‖w p z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (w p) z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤CW*(1+‖z‖)^nW) →
    (∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j, MemLp (marks M w p j) 2 (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j i, Integrable (fun z : S×X =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (μ.prod Γ)) ∧
    (∀ k : Mark×I, MemLp (fun q : ℝ×S => windowDerivative (marks M w) c v q.1 k q.2) 2
      (B.prod μ)) ∧
    Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o
      ∂retainedLower μ (t p)) B ∧
    Integrable (fun p => χ p*H p) ρ ∧ Integrable (fun p => χ p*Q p) ρ := by
  intro w t B ρ H Q hW h0 h1 h2 hWG
  have ht : Measurable t := by
    dsimp only [t]
    unfold ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  obtain ⟨hHm,hQm⟩ := actual_mark_integrals_measurable μ G M t hG ht hM h0 h1
  have he (p : ℝ) (z : S) : ∑ j : Mark, (marks M w p j z)^2 =
      ‖M z.1 (w p z)‖^2+mixedEnergy (G p) z := mark_energy M w p z
  obtain ⟨hN,hD,hK,hI⟩ := actual_source_bessel_moments μ hμ hc₀ hc₁ ha hv χ
    (fun p => (hχ p).2) M w hM hW h0 h1 h2 nM nW hCM hCW hMG hWG
  obtain ⟨hN1,_,_,hI1⟩ := actual_source_bessel_moments μ hμ hc₀ hc₁ ha hv
    (fun _ => (1:ℝ)) (fun _ => le_rfl) M w hM hW h0 h1 h2 nM nW hCM hCW hMG hWG
  have hb1 : bumpLaw a (fun _ => 1) = ρ := by
    unfold bumpLaw
    rw [show (fun _ : ℝ => ENNReal.ofReal (1:ℝ)) = (1 : ℝ → ℝ≥0∞) from funext fun _ => ENNReal.ofReal_one]
    exact withDensity_one
  rw [hb1] at hN1 hI1
  simp_rw [he] at hI hI1
  have hMixed (p : ℝ) (z : S) : 0 ≤ mixedEnergy (G p) z :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFibre : ∀ᵐ p ∂ρ, Integrable (fun o => ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o)
      (retainedLower μ (t p)) := by
    filter_upwards [hN1] with p hp
    have hSum := integrable_finsetSum Finset.univ (fun j _ => (hp j).integrable_sq)
    simpa only [he] using hSum
  have hQF : ∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p)) := by
    filter_upwards [hFibre] with p hp
    have hsm : Measurable (mixedEnergy (G p)) := by
      unfold mixedEnergy posDeriv
      apply Finset.measurable_sum
      intro i _
      exact (((ContinuousLinearMap.apply ℝ X (posDir i)).continuous.comp
        (((hW p).fderiv_right (m:=1) (by norm_num)).continuous)).norm).measurable.pow_const 2
    refine hp.mono' hsm.aestronglyMeasurable (.of_forall fun o => ?_)
    rw [Real.norm_of_nonneg (hMixed p o)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hBnd : ∀ᵐ p ∂ρ, χ p*H p ≤ (∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o ∂retainedLower μ (t p)) ∧
      χ p*Q p ≤ (∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o ∂retainedLower μ (t p)) := by
    filter_upwards [hFibre] with p hp
    have hh : 0≤H p := integral_nonneg fun _ => sq_nonneg _
    have hq : 0≤Q p := integral_nonneg (hMixed p)
    exact ⟨(mul_le_of_le_one_left hh (hχ p).2).trans
      (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hp
        (.of_forall fun o => le_add_of_nonneg_right (hMixed p o))),
      (mul_le_of_le_one_left hq (hχ p).2).trans
      (integral_mono_of_nonneg (.of_forall (hMixed p)) hp
        (.of_forall fun o => le_add_of_nonneg_left (sq_nonneg _)))⟩
  refine ⟨hQF,hN,hD,hK,hI,
    hI1.mono' (hχM.mul hHm).aestronglyMeasurable ?_,
    hI1.mono' (hχM.mul hQm).aestronglyMeasurable ?_⟩
  · filter_upwards [hBnd] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (hχ p).1 (integral_nonneg fun _ => sq_nonneg _))]
    exact hp.1
  · filter_upwards [hBnd] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (hχ p).1 (integral_nonneg (hMixed p)))]
    exact hp.2

end
end ColdStartV13.VisitActualBesselPriceInputs
