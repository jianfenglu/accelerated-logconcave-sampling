import ColdStartV13.StandardAxiomAudit
import ColdStartV13.Reuse.TauCeti.EntropyDual

/-! # Entropy part of the reverse-heat transport estimate

V13, "Transport with a prescribed final marginal". The analytic estimate is
the square-root-weighted exponential test bound below. The conclusion is the
entropy duality step, not a proof of the heat-flow estimate or OT duality.
-/

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

namespace ColdStartV13

/-- A test against the reference joint law extracts half the marginal entropy.
Use `X := Prod.fst` and `g (z,y) := ψ₀ z - ψₜ y`. No positivity assumption on
the density is needed: restrict the exponential to its positive set. -/
theorem half_entropy_test {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {Q R : Measure Ω} {p ρ : Measure E}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    [IsProbabilityMeasure p] [IsProbabilityMeasure ρ]
    {X : Ω → E} (hX : Measurable X) (hp : Q.map X = p) (hfin : klDiv p ρ ≠ ∞)
    {g : Ω → ℝ} (hg : Integrable g Q)
    (hint : Integrable (fun ω ↦ √(p.rnDeriv ρ (X ω)).toReal * exp (g ω)) R)
    (htest : (∫ ω, √(p.rnDeriv ρ (X ω)).toReal * exp (g ω) ∂R) ≤ 1) :
    ENNReal.ofReal ((klDiv p ρ).toReal / 2 + ∫ ω, g ω ∂Q) ≤ klDiv Q R := by
  obtain ⟨hac, hll⟩ := klDiv_ne_top_iff.mp hfin
  let s := {ω | 0 < (p.rnDeriv ρ (X ω)).toReal}
  let F (ω : Ω) := llr p ρ (X ω) / 2 + g ω
  have hs : ∀ᵐ ω ∂Q, ω ∈ s := by
    apply ae_of_ae_map (p := fun x ↦ 0 < (p.rnDeriv ρ x).toReal) hX.aemeasurable
    rw [hp]
    filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top p ρ)] with x hx hy
    exact ENNReal.toReal_pos hx.ne' hy.ne
  have hi : Integrable (fun ω ↦ llr p ρ (X ω)) Q :=
    (show Integrable (llr p ρ) (Q.map X) by rwa [hp]).comp_measurable hX
  have hF : Integrable F Q := (hi.div_const _).add hg
  have htr : s.indicator (fun ω ↦ exp (F ω)) =
      (fun ω ↦ √(p.rnDeriv ρ (X ω)).toReal * exp (g ω)) := by
    ext ω
    by_cases h : ω ∈ s
    · rw [indicator_of_mem h, show F ω = log (p.rnDeriv ρ (X ω)).toReal / 2 + g ω from rfl,
        exp_add, exp_half, exp_log h]
    · have hz : (p.rnDeriv ρ (X ω)).toReal = 0 :=
        le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
      simp [indicator_of_notMem h, hz]
  have ht := TauCetiPort.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
    hs hF (ν := R) (by rwa [htr])
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) ht
  have hLL : (klDiv p ρ).toReal = ∫ ω, llr p ρ (X ω) ∂Q := by
    rw [toReal_klDiv_of_measure_eq hac (by simp)]
    exact (congrArg (fun m ↦ ∫ x, llr p ρ x ∂m) hp.symm).trans
      (integral_map hX.aemeasurable (measurable_llr _ _).aestronglyMeasurable)
  unfold F
  rw [integral_add (hi.div_const 2) hg, integral_div, ← hLL]
  refine le_sub_iff_add_le.mpr (add_le_of_nonpos_right ?_)
  change ∫ ω, (s.indicator (fun x ↦ exp (F x)) ω - 1) ∂R ≤ 0
  rw [htr, integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul]
  exact sub_nonpos.mpr htest

end ColdStartV13

#assert_standard_axioms ColdStartV13.half_entropy_test
#print axioms ColdStartV13.half_entropy_test
