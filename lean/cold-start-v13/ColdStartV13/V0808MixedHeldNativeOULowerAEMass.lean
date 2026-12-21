import ColdStartV13.V0808MixedHeldNativeOUBayes
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! The exact lower position-spare Haar mass is the actual OU integral,
first as an a.e. identity under the original lower Haar reference.
A separate continuity upgrade preserves the very same functions. -/
namespace ColdStartV13.V0808MixedHeldNativeOULowerAEMass
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation (weight prefactor)
open ColdStartV13.V0808MixedHeldNativeOUTransition (alpha variance positive_variance)
open ColdStartV13.V0808MixedHeldNativeOUTriple (triple dropHigh)
open ColdStartV13.V0808MixedHeldNativeOUHaarJoint (densityLo densityLo_measurable)
open ColdStartV13.V0808MixedHeldNativeOUBayes (mass transition_bound measurable_mass)
noncomputable section
variable {n : ℕ}
local notation "X" => VisitArrayConditioning.Space n
local notation "S" => X×X
local notation "V" => (volume : Measure X)

def w (s : ℝ) (y o : X) : ℝ :=
  prefactor X (variance s)*weight (variance s) y (alpha s •o)

theorem w_positive {s : ℝ} (hs : 0<s) (y o : X) : 0<w s y o := by
  have hv := positive_variance hs
  unfold w prefactor weight
  positivity

theorem w_bound {s : ℝ} (hs : 0<s) (y o : X) : w s y o≤prefactor X (variance s) :=
  (ENNReal.ofReal_le_ofReal_iff (by have := positive_variance hs;unfold prefactor;positivity)).mp
    (transition_bound hs o y).2

theorem w_continuous (s : ℝ) : Continuous (fun z : S=>w s z.1 z.2) := by
  unfold w weight
  fun_prop

def lowerDensity (s : ℝ) (f : S→ℝ) (q : S) : ℝ :=
  ∫ o,w s q.2 o*f (q.1,o) ∂V

theorem weighted_integrable {s : ℝ} (hs : 0<s) (f : S→ℝ) (hf : Measurable f)
    (hP : ∀z,0<f z) (hSec : ∀x : X,(∫⁻ o,ENNReal.ofReal (f (x,o)) ∂V)≠⊤)
    (q : S) : Integrable (fun o : X=>w s q.2 o*f (q.1,o)) V := by
  let F := fun z : S=>ENNReal.ofReal (f z)
  let D := densityLo s F
  let Y := fun o : X=>w s q.2 o*f (q.1,o)
  have hd : Measurable D := densityLo_measurable s F hf.ennreal_ofReal
  have hPos (o : X) : 0≤Y o := mul_nonneg (w_positive hs _ _).le (hP _).le
  have hEq (o : X) : D (q,o)=ENNReal.ofReal (Y o) := by
    change ENNReal.ofReal (f (q.1,o))*ENNReal.ofReal (w s q.2 o)=_
    rw [←ENNReal.ofReal_mul (hP _).le,mul_comm]
  have hm : Measurable (fun o : X=>D (q,o)) := hd.comp measurable_prodMk_left
  have hm' : Measurable Y := by
    have hTo : Measurable (fun o : X=>(D (q,o)).toReal) := hm.ennreal_toReal
    have hYe (o : X) : (D (q,o)).toReal=Y o := by
      rw [hEq,ENNReal.toReal_ofReal (hPos o)]
    simpa only [hYe] using hTo
  have hT := (V0808MixedHeldNativeOUBayes.native_mass hs F hf.ennreal_ofReal
    (fun z=>ENNReal.ofReal_pos.mpr (hP z)) hSec q).2
  have hY : (∫⁻ o,ENNReal.ofReal (Y o) ∂V)<⊤ := by
    simp_rw [←hEq]
    exact lt_top_iff_ne_top.mpr hT
  exact ⟨hm'.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hPos)).mpr hY⟩

theorem mass_eq {s : ℝ} (hs : 0<s) (f : S→ℝ) (hP : ∀q,0≤f q) (q : S)
    (hI : Integrable (fun o=>w s q.2 o*f (q.1,o)) V) :
    mass V (densityLo s (fun z=>ENNReal.ofReal (f z))) q=
      ENNReal.ofReal (lowerDensity s f q) := by
  rw [mass,lowerDensity,ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ (fun o=>mul_nonneg (w_positive hs _ _).le (hP _)))]
  apply lintegral_congr
  intro o
  change ENNReal.ofReal (f (q.1,o))*ENNReal.ofReal (w s q.2 o)=_
  rw [←ENNReal.ofReal_mul (hP _),mul_comm]

/-- The density g is the original lower output law from the exact
scheduled marginal, not a replacement case of the gain model. -/
theorem actual {s : ℝ} (hs : 0<s) (f g : S→ℝ)
    (hf : Continuous f) (hg : Continuous g) (hP : ∀q,0<f q) (hG : ∀q,0≤g q)
    (hSec : ∀x : X,Integrable (fun o : X=>f (x,o)) V) :
    let hi := ((V).prod V).withDensity (fun z=>ENNReal.ofReal (f z))
    let τ := (hi.prod (stdGaussian X)).map (triple s)
    τ.map dropHigh=((V).prod V).withDensity (fun z=>ENNReal.ofReal (g z)) →
    g=ᵐ[(V).prod V] lowerDensity s f := by
  intro hi τ hLo
  let F := fun z : S=>ENNReal.ofReal (f z)
  have hF : Measurable F := hf.measurable.ennreal_ofReal
  have hFinite (x : X) : (∫⁻ o,F (x,o) ∂V)≠⊤ := by
    change (∫⁻ o,ENNReal.ofReal (f (x,o)) ∂V)≠⊤
    rw [←ofReal_integral_eq_lintegral_ofReal (hSec x) (ae_of_all _ (fun o=>(hP (x,o)).le))]
    exact ENNReal.ofReal_ne_top
  obtain ⟨_,hM,_⟩ := V0808MixedHeldNativeOUBayes.actual V hs F hF
    (fun q=>ENNReal.ofReal_pos.mpr (hP q)) hFinite
  change τ.map dropHigh=((V).prod V).withDensity (mass V (densityLo s F)) at hM
  have hE : ((V).prod V).withDensity (fun q=>ENNReal.ofReal (g q))=
      ((V).prod V).withDensity (mass V (densityLo s F)) := hLo.symm.trans hM
  have hμ := measurable_mass V (densityLo s F) (densityLo_measurable s F hF)
  have hAe : (fun q=>ENNReal.ofReal (g q))=ᵐ[(V).prod V] mass V (densityLo s F) :=
    (withDensity_eq_iff_of_sigmaFinite hg.measurable.ennreal_ofReal.aemeasurable hμ.aemeasurable).mp hE
  have hI (q : S) : Integrable (fun o : X=>w s q.2 o*f (q.1,o)) V :=
    weighted_integrable hs f hf.measurable hP hFinite q
  exact hAe.mono (fun q hq=>by
    change ENNReal.ofReal (g q)=mass V (densityLo s (fun z=>ENNReal.ofReal (f z))) q at hq
    rw [mass_eq hs f (fun z=>(hP z).le) q (hI q)] at hq
    have hL : 0≤lowerDensity s f q := integral_nonneg
      (fun o=>mul_nonneg (w_positive hs _ _).le (hP _).le)
    simpa only [ENNReal.toReal_ofReal (hG q),ENNReal.toReal_ofReal hL] using
      congrArg ENNReal.toReal hq)

theorem pointwise (s : ℝ) (f g : S→ℝ) (hg : Continuous g)
    (hC : Continuous (lowerDensity s f)) (h : g=ᵐ[(V).prod V] lowerDensity s f) :
    ∀q,g q=lowerDensity s f q :=
  congrFun (Measure.eq_of_ae_eq h hg hC)

end
end ColdStartV13.V0808MixedHeldNativeOULowerAEMass
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOULowerAEMass.pointwise
#print axioms ColdStartV13.V0808MixedHeldNativeOULowerAEMass.pointwise
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOULowerAEMass.actual
#print axioms ColdStartV13.V0808MixedHeldNativeOULowerAEMass.actual
