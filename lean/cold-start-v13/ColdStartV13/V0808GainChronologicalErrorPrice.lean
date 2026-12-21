import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainIntegratedSignedOuter
import ColdStartV13.V0808GainChronologicalMixedWindowActual
import ColdStartV13.V0808GainChronologicalLeadingAll
import ColdStartV13.V0808GainChronologicalDirectPrices
import ColdStartV13.V0808GainChronologicalLengthB2

/-! Final triangle and two-measure gain derivative price. The signed
mean is integrated before the absolute value, and the physical clock
is put on the high score factor, not the mark factor. This is the
quantity in the original derivative-price formula, not abs-before-side. -/
namespace ColdStartV13.V0808GainChronologicalErrorPrice
open Set Filter MeasureTheory ProbabilityTheory Real
open VisitGeneralMixedNormalize (price)
open V0808GainIntegratedSignedOuter (Price WindowData price_bound)
open ClockSurvivalTablePrice (survivalMeasure)
open VisitLengthDensity (law)
open OuterTableColumns (bracketMeasure)
open scoped ENNReal
noncomputable section

/-- Put the original nonnegative clock on the high second square;
the spare factor ten-ninths is the same one in the fixed window. -/
theorem clockScaled {_a τ B A ε Q : ℝ}
    (hτ : 0≤τ) (_he : 0≤B+ε)
    (h : Q≤A*√(B+ε)) :
    τ*Q≤A*√(τ^2*(B+ε)) := by
  rw [Real.sqrt_mul (sq_nonneg τ),Real.sqrt_sq hτ]
  exact (mul_le_mul_of_nonneg_left h hτ).trans_eq (by ring)

/-- A shared payment profile for one of the two actual length laws.
All witness coefficients are for the independently proved high
squares, not a bound on either signed gain error. -/
structure SquareBill (μ : Measure ℝ) (L : ℕ) (K a T : ℝ)
    (Q : ℝ×ℝ→ℝ) where
  F : ℝ×ℝ→ℝ
  G : ℝ×ℝ→ℝ
  BF : ℝ→ℝ
  BG : ℝ→ℝ
  XF : ℝ
  XG : ℝ
  YF : ℝ
  YG : ℝ
  PF : ℝ
  PG : ℝ
  mQ : Measurable Q
  mF : Measurable F
  mG : Measurable G
  mBF : Measurable BF
  mBG : Measurable BG
  nF : ∀z,0≤F z
  nG : ∀z,0≤G z
  nBF : ∀z,0≤BF z
  nBG : ∀z,0≤BG z
  nXF : 0≤XF
  nXG : 0≤XG
  nYF : 0≤YF
  nYG : 0≤YG
  nPF : 0≤PF
  nPG : 0≤PG
  billXF : (∫⁻z,∫⁻p,ENNReal.ofReal (F (z,p)) ∂bracketMeasure L ∂μ)≤ENNReal.ofReal XF
  billXG : (∫⁻z,∫⁻p,ENNReal.ofReal (G (z,p)) ∂bracketMeasure L ∂μ)≤ENNReal.ofReal XG
  billYF : (∫⁻z,ENNReal.ofReal (BF z) ∂μ)≤ENNReal.ofReal YF
  billYG : (∫⁻z,ENNReal.ofReal (BG z) ∂μ)≤ENNReal.ofReal YG
  windows : ∀ᵐ z ∂μ,WindowData L K Q F G BF BG z
  marked : XF+2*exp (1-100*(L:ℝ))*YF≤(a*PF)*T
  score : XG+2*exp (1-100*(L:ℝ))*YG≤PG*T

def constant {μ : Measure ℝ} {L : ℕ} {K a T : ℝ} {Q : ℝ×ℝ→ℝ}
    (B : SquareBill μ L K a T Q) :=
  K*exp 3*√B.PF*√B.PG

theorem oneLaw (μ : Measure ℝ) [SFinite μ] (L : ℕ) (hL : 1≤L)
    {K a T : ℝ} (hK : 0≤K) (ha : 0≤a) (hT : 0≤T) (Q : ℝ×ℝ→ℝ)
    (B : SquareBill μ L K a T Q) :
    let χ := fun s=>∫p,Q (s,p) ∂bracketMeasure L
    Integrable χ μ ∧ (∫s,|χ s| ∂μ)≤constant B*√a*T := by
  intro χ
  obtain ⟨_,hI,hPrice,_⟩ := V0808GainIntegratedSignedOuter.actual μ L hL hK Q B.F B.G B.mQ B.mF B.mG
    B.nF B.nG B.BF B.BG B.mBF B.mBG B.nBF B.nBG B.nXF B.nXG B.nYF B.nYG
    B.billXF B.billXG B.billYF B.billYG B.windows
  exact ⟨hI,hPrice.trans
    (price_bound L K a T B.XF B.XG B.YF B.YG B.PF B.PG hK ha hT B.nPF B.nPG B.marked B.score)⟩

/-- Use the two actual length laws, with their separately priced
columns. The premise hIdentity uses the exact leading subtraction
from LeadingAll and the actual signed mixed/direct readbacks. No
equality of the two length distributions or curvature tariffs occurs. -/
theorem both (d step L : ℕ) (hL : 1≤L)
    {τ K₁ K₂ a T D₁ D₂ : ℝ} (hτ : 0≤τ) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (ha : 0≤a) (hT : 0≤T)
    (Q₁ Q₂ : ℝ×ℝ→ℝ)
    (B₁ : SquareBill (survivalMeasure d step) L K₁ a T Q₁)
    (B₂ : SquareBill (law d step) L K₂ a T Q₂)
    (direct₁ direct₂ Eₛ Eζ : ℝ→ℝ)
    (hD₁ : Integrable direct₁ (survivalMeasure d step))
    (hD₂ : Integrable direct₂ (law d step))
    (p₁ : (∫s,|direct₁ s| ∂survivalMeasure d step)≤D₁*√a*T)
    (p₂ : (∫s,|direct₂ s| ∂law d step)≤D₂*√a*T)
    (hIdentity₁ : ∀ᵐ s ∂survivalMeasure d step,
      τ*Eₛ s=(∫p,Q₁ (s,p) ∂bracketMeasure L)+direct₁ s)
    (hIdentity₂ : ∀ᵐ s ∂law d step,
      τ*Eζ s=(∫p,Q₂ (s,p) ∂bracketMeasure L)+direct₂ s) :
    τ*((∫s,|Eₛ s| ∂survivalMeasure d step)+(∫s,|Eζ s| ∂law d step))≤
      (constant B₁+constant B₂+D₁+D₂)*√a*T := by
  let μ := survivalMeasure d step
  let ν := law d step
  let : IsFiniteMeasure μ :=
    ⟨(ClockSurvivalTablePrice.survivalMeasure_mass_le_one d step).trans_lt (by norm_num)⟩
  obtain ⟨i₁,b₁⟩ := oneLaw μ L hL hK₁ ha hT Q₁ B₁
  obtain ⟨i₂,b₂⟩ := oneLaw ν L hL hK₂ ha hT Q₂ B₂
  let X₁ := fun s=>∫p,Q₁ (s,p) ∂bracketMeasure L
  let X₂ := fun s=>∫p,Q₂ (s,p) ∂bracketMeasure L
  have hI₁ : (fun s=>τ*|Eₛ s|)=ᵐ[μ] fun s=>|X₁ s+direct₁ s| := by
    filter_upwards [hIdentity₁] with s hs
    rw [←hs,abs_mul,abs_of_nonneg hτ]
  have hI₂ : (fun s=>τ*|Eζ s|)=ᵐ[ν] fun s=>|X₂ s+direct₂ s| := by
    filter_upwards [hIdentity₂] with s hs
    rw [←hs,abs_mul,abs_of_nonneg hτ]
  rw [mul_add,←integral_const_mul,←integral_const_mul,integral_congr_ae hI₁,integral_congr_ae hI₂]
  have hu : (∫s,|X₁ s+direct₁ s| ∂μ)≤(constant B₁+D₁)*√a*T := by
    have h := integral_mono (i₁.add hD₁).abs (i₁.abs.add hD₁.abs) (fun s=>abs_add_le (X₁ s) (direct₁ s))
    have iX : Integrable X₁ μ := i₁
    change (∫s,|X₁ s+direct₁ s| ∂μ)≤(∫s,|X₁ s|+|direct₁ s| ∂μ) at h
    rw [integral_add iX.abs hD₁.abs] at h
    exact h.trans ((add_le_add b₁ p₁).trans_eq (by ring))
  have hv : (∫s,|X₂ s+direct₂ s| ∂ν)≤(constant B₂+D₂)*√a*T := by
    have h := integral_mono (i₂.add hD₂).abs (i₂.abs.add hD₂.abs) (fun s=>abs_add_le (X₂ s) (direct₂ s))
    have iX : Integrable X₂ ν := i₂
    change (∫s,|X₂ s+direct₂ s| ∂ν)≤(∫s,|X₂ s|+|direct₂ s| ∂ν) at h
    rw [integral_add iX.abs hD₂.abs] at h
    exact h.trans ((add_le_add b₂ p₂).trans_eq (by ring))
  exact (add_le_add hu hv).trans_eq (by ring)

#assert_standard_axioms ColdStartV13.V0808GainChronologicalErrorPrice.clockScaled
#assert_standard_axioms ColdStartV13.V0808GainChronologicalErrorPrice.oneLaw
#assert_standard_axioms ColdStartV13.V0808GainChronologicalErrorPrice.both
end
end ColdStartV13.V0808GainChronologicalErrorPrice
