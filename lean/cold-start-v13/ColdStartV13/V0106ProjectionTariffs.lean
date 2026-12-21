import ColdStartV13.V0106OriginalTerminalProjection
import ColdStartV13.V0106ClockShrink

/-! Calibrate the two checked V09 price polynomials without absorbing the
independent gain/time remainder into them. The small gain/time share remains
a claim about the actual V08 coefficient on exactly the same price record. -/
namespace ColdStartV13.V0106ProjectionTariffs
open VisitArrayConditioning ClockScheduledHstarPrice V0106PrefixReceiver
open V0106Growth V0903OriginalProjectionAll V0903QuantitativePricePolynomial
open V0903QuantitativeOriginalProjection (qCost)
open VisitImpulseClockQEnvelope (qEnvelope)
open scoped ENNReal
noncomputable section

private theorem erg {f : ℝ → ℝ≥0∞} (hf : EG f) : RG (fun x=>(f x).toReal) := by
  obtain ⟨c,n,hc,h⟩ := hf
  refine ⟨c,n,hc,fun x hx=>?_⟩
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x hx)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hc (pow_nonneg (zero_le_one.trans hx) _)))

macro "tariff_growth" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact rx
    | apply rc
    | (apply ec; finiteness)
    | apply er
    | apply ra
    | apply rm
    | apply rp
    | apply ea
    | apply ColdStartV13.V0106Growth.em)

private theorem coeffGrowth (B : ℕ) : RG (coeff B) := by
  unfold coeff mixed first time ou y VisitGeneralMixedNormalize.price VisitGeneralMixedNormalize.priceCore
    VisitGeneralSelectedBudget.cap VisitSpectralTailDecay.threshold
    VisitPrecisionAverage.endPoint VisitLengthEnds.cutoffConstant
  tariff_growth

private theorem lengthGrowth (B : ℕ) : RG (polynomialL B) := by
  have hc : RG (coeff B) := coeffGrowth B
  unfold polynomialL V0903SeedAssembleTariff.coef
  tariff_growth

private theorem qGrowth (B : ℕ) : RG (fun x=>polynomialQ B x⁻¹) := by
  have hClock := erg V0106ClockShrink.clock
  have hc := coeffGrowth B
  have hd := V0106ClockShrink.price
  have hCoeff : RG (fun x=>coeff B (120*x^3)) := by
    obtain ⟨c,n,hn,H⟩ := hc
    refine ⟨c*120^n,3*n,by positivity,?_⟩
    intro x hx
    have hxn : 0≤x := zero_le_one.trans hx
    have hx3 : 1≤x^3 := one_le_pow₀ hx
    have h := H (120*x^3) (by nlinarith only [hx3])
    rw [mul_pow,←pow_mul] at h
    simpa only [mul_assoc] using h
  have hCost : EG (fun x=>qCost x⁻¹) := by
    dsimp only [qCost,VisitTerminalAllMarkOmega.charge,VisitTerminalAllMarkOmega.initialPolynomial,
      VisitTerminalAllMarkOmega.localPolynomial,VisitScheduledInverseScore.priceC,VisitSkewMarkPolynomial.P]
    simp only [inv_inv]
    tariff_growth
  have eqg := erg hCost
  dsimp only [polynomialQ,V0903SeedAssembleTariff.clock]
  simp only [inv_inv]
  tariff_growth

/-- `δ` is chosen by the original final consumer. One absolute threshold
works for all d, ε, κ and both projection tariff expressions. -/
theorem actual (B : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∃ N : ℕ,∀ {d : ℕ} (C : Data d),N≤C.A →
      alpha C*polynomialL B C.L ≤ δ ∧ polynomialQ B C.q*Real.sqrt C.a≤δ := by
  obtain ⟨a,u,ha,A⟩ := lengthGrowth B
  obtain ⟨b,v,hb,H⟩ := qGrowth B
  obtain ⟨N,F⟩ := V0106Scale.shrink a b δ ha hb hδ u v
  refine ⟨N,fun {d} C hN=>?_⟩
  have hh := F hN C.k16 (s:=C.s) rfl C.cut
  have hα : V0106Scale.alpha C.A C.k=alpha C := by
    rw [alpha_dyadic]
    exact V0106Scale.alpha_native C.A C.s
  have hL : 1≤(C.L:ℝ) := by exact_mod_cast C.pars.2.2
  have hq : 1≤C.q⁻¹ := (one_le_inv₀ C.frame.q_pos).2 (by nlinarith only [C.frame.q_ceil,sq_nonneg (C.q-1)])
  have hα₀ : 0≤alpha C := by rw [alpha_dyadic]; positivity
  have hα₁ : alpha C≤1 := by
    rw [alpha_dyadic]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [hα] at hh
  constructor
  · calc
      _ ≤ alpha C*(a*(C.L:ℝ)^u) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (A C.L hL)) hα₀
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hL) (by linarith : (C.L:ℝ)≤1+C.L) _) ha) hα₀).trans hh.1
  · calc
      _ ≤ (b*C.q⁻¹^v)*Real.sqrt C.a := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (by simpa only [inv_inv] using H C.q⁻¹ hq)) (Real.sqrt_nonneg _)
      _ ≤ δ*alpha C := hh.2
      _ ≤ δ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hα₁ hδ.le

end
end ColdStartV13.V0106ProjectionTariffs
#assert_standard_axioms ColdStartV13.V0106ProjectionTariffs.actual
#print axioms ColdStartV13.V0106ProjectionTariffs.actual
