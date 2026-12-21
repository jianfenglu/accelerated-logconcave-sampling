import ColdStartV13.HeatShortTimeDrops
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Exact right derivative of heat KL without prior moments

Positive-time posterior bounds force relative Fisher to decrease. The
already checked Fatou lower semicontinuity makes it right-continuous.
This proves the actual right derivative at h=0 as well as h>0, without
silently promoting it to the two-sided derivative.
-/

namespace ColdStartV13.HeatRightDeBruijn

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatEntropyDrop ColdStartV13.HeatPosteriorLowerOnly
open ColdStartV13.HeatPositiveCurvatureDeBruijn ColdStartV13.HeatFisherLimit
open ColdStartV13.HeatShortTimeDrops ColdStartV13.RelativeDeBruijn
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_heat_deBruijn%" nm:ident : term => do
  let mod := `ColdStartV13.HeatPositiveCurvatureDeBruijn
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

/-- Extended Fisher is literally the observation-law integral, not just a
real-valued replacement whose infinite case would be ambiguous. -/
theorem extendedHeatFisher_eq_observed (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {t : ℝ} (ht : 0 < t) :
    extendedHeatFisher p q t = observedFisher p q (Real.sqrt t) := by
  let r := Real.sqrt t
  have hr := Real.sqrt_pos.mpr ht
  have hRatio : logRatio (density p t) (density q t) =
      smoothedPotential q r - smoothedPotential p r := by
    rw [← (checked_heat_deBruijn% actual_negLogDensity_eq) q ht,
      ← (checked_heat_deBruijn% actual_negLogDensity_eq) p ht]
    funext y
    simp [logRatio,sub_eq_add_neg,add_comm]
  have hG : Measurable (fun y => ENNReal.ofReal
      (‖fderiv ℝ (smoothedPotential q r) y-fderiv ℝ (smoothedPotential p r) y‖^2)) :=
    (((((smoothedPotential_contDiff q hr).continuous_fderiv (by norm_num)).sub
      ((smoothedPotential_contDiff p hr).continuous_fderiv (by norm_num))).norm.pow 2).measurable).ennreal_ofReal
  have hP := gaussian_density_contDiff_pos p ht
  have hmeas := hP.1.continuous.measurable.ennreal_ofReal
  have ho : observedLaw p r = heatLaw p t := observedLaw_eq_map p r
  rw [extendedHeatFisher,ite_eq_left ht,observedFisher,ho,
    heatLaw_eq_densityLaw p ht,densityLaw,lintegral_withDensity_eq_lintegral_mul _ hmeas hG]
  apply lintegral_congr
  intro y
  rw [fisherDensity,hRatio,fderiv_sub
    ((smoothedPotential_contDiff q hr).differentiable (by norm_num) y)
    ((smoothedPotential_contDiff p hr).differentiable (by norm_num) y)]
  exact ENNReal.ofReal_mul (hP.2 y).le

/-- True relative Fisher is decreasing for the actual Gaussian evolution
of an arbitrary numerator with finite KL against a log-concave Gibbs q. -/
theorem heatFisher_antitone [Nontrivial E] (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h : ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (hK : klDiv p (gibbs W) ≠ ∞) :
    AntitoneOn (relativeFisher p (gibbs W)) (Ioi (0:ℝ)) := by
  intro t ht u _ htu
  rcases htu.eq_or_lt with he | hlt
  · rw [he]
  have ht' : 0 < t := ht
  have hs : 0 < u-t := sub_pos.mpr hlt
  obtain ⟨hl,hu⟩ := ct_heat_shortTime_drops p hW hIW hh hsc ht' hs hK
  have ha : 0 ≤ h/(1+h*t) := by positivity
  have ha' : 1 ≤ 1+(h/(1+h*t))*(u-t) := le_add_of_nonneg_right (mul_nonneg ha hs.le)
  have hI (s : ℝ) : 0 ≤ relativeFisher p (gibbs W) s := integral_nonneg (fun _ => sq_nonneg _)
  have hL : (u-t)/2*relativeFisher p (gibbs W) u ≤
      (klDiv (heatLaw p t) (heatLaw (gibbs W) t)).toReal -
      (klDiv (heatLaw p u) (heatLaw (gibbs W) u)).toReal := by
    have he : t+(u-t)=u := by ring
    rw [he] at hl
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right ha' hs.le)
        (by norm_num)) (hI u)).trans hl
  have hD : (u-t)/(2*(1+h/(1+h*t)*(u-t))) ≤ (u-t)/2 := by
    apply div_le_div_of_nonneg_left hs.le (by norm_num)
    linarith only [ha']
  rw [show t+(u-t)=u by ring] at hu
  have hlast := (hL.trans hu).trans (mul_le_mul_of_nonneg_right hD (hI t))
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (u-t)/2)).mp hlast

/-- Right-continuity is obtained without a second-moment hypothesis, via
Fatou lower semicontinuity and the checked monotonicity. -/
theorem heatFisher_tendsto_right [Nontrivial E] (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h t : ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (ht : 0 < t)
    (hK : klDiv p (gibbs W) ≠ ∞) :
    Tendsto (relativeFisher p (gibbs W)) (𝓝[>] t) (𝓝 (relativeFisher p (gibbs W) t)) := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let I := extendedHeatFisher p q
  have hIt (u : ℝ) (hu : 0 < u) : I u ≠ ∞ := by
    change extendedHeatFisher p q u ≠ ∞
    rw [extendedHeatFisher_eq_observed p q hu]
    exact (ct_heat_lowerOnly p hW hIW hh hsc hu hK).1
  have hReal (u : ℝ) (hu : 0 < u) : (I u).toReal = relativeFisher p q u :=
    (congrArg ENNReal.toReal (extendedHeatFisher_eq_observed p q hu)).trans
      (observedFisher_eq_heatFisher p q hu)
  have hMono := heatFisher_antitone p hW hIW hh hsc hK
  have hLSC : LowerSemicontinuousAt I t := extendedHeatFisher_lowerSemicontinuousAt p q ht
  have hLim : Tendsto I (𝓝[>] t) (𝓝 (I t)) := by
    apply tendsto_order.2
    refine ⟨fun a ha => (hLSC a ha).filter_mono nhdsWithin_le_nhds,?_⟩
    intro a ha
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : t < u := hu
    have hu₀ : 0 < u := ht.trans hu'
    have h := hMono ht hu₀ hu'.le
    rw [← hReal _ hu₀,← hReal _ ht] at h
    exact ((ENNReal.toReal_le_toReal (hIt _ hu₀) (hIt _ ht)).mp h).trans_lt ha
  have h := (ENNReal.tendsto_toReal (hIt t ht)).comp hLim
  rw [hReal t ht] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hReal u (ht.trans (show t < u from hu))

/-- The no-prior-moment de Bruijn identity as a right derivative. At h=0
this is deliberately not a two-sided HasDerivAt statement. -/
theorem relative_deBruijn_right_noMoments [Nontrivial E] (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h t : ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (ht : 0 < t)
    (hK : klDiv p (gibbs W) ≠ ∞) :
    HasDerivWithinAt (fun u => (klDiv (heatLaw p u) (heatLaw (gibbs W) u)).toReal)
      (-(relativeFisher p (gibbs W) t)/2) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)]
  let D := fun u => (klDiv (heatLaw p u) (heatLaw (gibbs W) u)).toReal
  let I := relativeFisher p (gibbs W)
  have hi : Tendsto (fun u => -(I u)/2) (𝓝[>] t) (𝓝 (-(I t)/2)) :=
    (heatFisher_tendsto_right p hW hIW hh hsc ht hK).neg.div_const 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : t < u := hu
    have hs : 0 < u-t := sub_pos.mpr hu'
    obtain ⟨_,hUp⟩ := ct_heat_shortTime_drops p hW hIW hh hsc ht hs hK
    change D t-D (t+(u-t)) ≤ (u-t)/(2*(1+h/(1+h*t)*(u-t)))*I t at hUp
    rw [show t+(u-t)=u by ring] at hUp
    have hcoef : (u-t)/(2*(1+h/(1+h*t)*(u-t))) ≤ (u-t)/2 := by
      apply div_le_div_of_nonneg_left hs.le (by norm_num)
      have ha : 0 ≤ h/(1+h*t) := by positivity
      have h1 : 0 ≤ h/(1+h*t)*(u-t) := mul_nonneg ha hs.le
      linarith
    have hI : 0 ≤ I t := integral_nonneg (fun _ => sq_nonneg _)
    have hE := hUp.trans (mul_le_mul_of_nonneg_right hcoef hI)
    change -(I t)/2 ≤ slope D t u
    rw [slope_def_field,le_div_iff₀ hs]
    linarith only [hE, show -(I t)/2*(u-t) = -((u-t)/2*I t) by ring]
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : t < u := hu
    have hs : 0 < u-t := sub_pos.mpr hu'
    obtain ⟨hLo,_⟩ := ct_heat_shortTime_drops p hW hIW hh hsc ht hs hK
    change (1+h/(1+h*t)*(u-t))*(u-t)/2*I (t+(u-t)) ≤ D t-D (t+(u-t)) at hLo
    rw [show t+(u-t)=u by ring] at hLo
    have ha : 0 ≤ h/(1+h*t) := by positivity
    have h1 : 1 ≤ 1+h/(1+h*t)*(u-t) := le_add_of_nonneg_right (mul_nonneg ha hs.le)
    have hcoef : (u-t)/2 ≤ (1+h/(1+h*t)*(u-t))*(u-t)/2 := by
      exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right h1 hs.le) (by norm_num)
    have hI : 0 ≤ I u := integral_nonneg (fun _ => sq_nonneg _)
    have hE := (mul_le_mul_of_nonneg_right hcoef hI).trans hLo
    change slope D t u ≤ -(I u)/2
    rw [slope_def_field,div_le_iff₀ hs]
    linarith only [hE, show -(I u)/2*(u-t) = -((u-t)/2*I u) by ring]

end
end ColdStartV13.HeatRightDeBruijn
