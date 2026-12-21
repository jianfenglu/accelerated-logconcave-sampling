import ColdStartV13.V0808TimeOriginalPriceScalars
import ColdStartV13.V0808GainTimeSharedCoefficient
import ColdStartV13.V0106EndToEndReceiver

/-! Polynomial envelope on the original time tariff, not on a modified
tariff or on an independently chosen entropy-loss coefficient. -/
namespace ColdStartV13.V0808OriginalTimePriceEnvelope
open scoped ENNReal
open ClockScheduledHstarPrice (Data)
open V0808TimeOriginalPriceScalars (price pricePoly gramPoly windowPoly)
open VisitLengthDensity (hi)
open VisitLengthEnds (cutoffConstant)
open VisitScheduledInverseScore (priceC)
open V0808DirectT4OuterCoefficient (cap)
open VisitSpectralTailDecay (threshold)
open VisitPrecisionAverage (endPoint)
noncomputable section

private def Poly (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (D : ℝ), 0≤D ∧ ∀ x≥1, 0≤f x ∧ f x≤D*x^m

private theorem constant (c : ℝ) (hc : 0≤c) : Poly (fun _=>c) :=
  ⟨0,c,hc,fun _ _=>⟨hc,by simp⟩⟩

private theorem identity : Poly (fun x=>x) := ⟨1,1,zero_le_one,fun x hx=>
  ⟨zero_le_one.trans hx,by simp⟩⟩

private theorem plus {f g : ℝ→ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun x=>f x+g x) := by
  obtain ⟨m,F,hF,Hf⟩ := hf
  obtain ⟨n,G,hG,Hg⟩ := hg
  refine ⟨max m n,F+G,add_nonneg hF hG,?_⟩
  intro x hx
  obtain ⟨nf,bf⟩ := Hf x hx
  obtain ⟨ng,bg⟩ := Hg x hx
  refine ⟨add_nonneg nf ng,?_⟩
  rw [add_mul]
  exact add_le_add
    (bf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left _ _)) hF))
    (bg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right _ _)) hG))

private theorem times {f g : ℝ→ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun x=>f x*g x) := by
  obtain ⟨m,F,hF,Hf⟩ := hf
  obtain ⟨n,G,hG,Hg⟩ := hg
  refine ⟨m+n,F*G,mul_nonneg hF hG,?_⟩
  intro x hx
  obtain ⟨nf,bf⟩ := Hf x hx
  obtain ⟨ng,bg⟩ := Hg x hx
  refine ⟨mul_nonneg nf ng,?_⟩
  calc
    _ ≤ (F*x^m)*(G*x^n) := mul_le_mul bf bg ng (mul_nonneg hF (pow_nonneg (zero_le_one.trans hx) _))
    _ = _ := by rw [pow_add]; ring

private theorem power {f : ℝ→ℝ} (h : Poly f) (k : ℕ) : Poly (fun x=>f x^k) := by
  induction k with
  | zero => simpa only [pow_zero] using constant 1 zero_le_one
  | succ k hk => simpa only [pow_succ] using times hk h

private theorem maximum {f g : ℝ→ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun x=>max (f x) (g x)) := by
  obtain ⟨m,D,hD,H⟩ := plus hf hg
  obtain ⟨m₁,D₁,hD₁,H₁⟩ := hf
  obtain ⟨m₂,D₂,hD₂,H₂⟩ := hg
  refine ⟨m,D,hD,fun x hx=>?_⟩
  have h₁ := (H₁ x hx).1
  have h₂ := (H₂ x hx).1
  exact ⟨h₁.trans (le_max_left _ _),
    (max_le (le_add_of_nonneg_right h₂) (le_add_of_nonneg_left h₁)).trans (H x hx).2⟩

macro "close_original_time_price_poly" : tactic =>
  `(tactic| repeat' first
    | exact identity
    | exact constant _ (by positivity)
    | apply plus
    | apply times
    | apply power
    | apply maximum)

private def table (x : ℝ) : ℝ :=
  (4*x^4)*(4*x^2+3*(1+8*(112*x^3)^2*Real.exp 3)*(4*x^2+1120*x^3))

private def leading (x : ℝ) : ℝ := (2:ℝ)^30*x^9

private def pitch (x : ℝ) : ℝ :=
  3*(6*(2+1792*x^5)^2+16*(12*leading x)^2*(120*x^3))

private def poly (x : ℝ) : ℝ := 1+pitch x*table x

private def gram (x : ℝ) : ℝ :=
  (1/16:ℝ)*(12*leading x)^2*(cutoffConstant x*table x+hi*5529600*Real.exp 1)

/- windowPoly is polynomial in x; using cap directly avoids the nested
inverse in the stock definition, while leaving all its terms literal. -/
private def homogenized (B x : ℝ) : ℝ :=
  max (2*poly x) 32 +
    (2*((220/9:ℝ)*(1+cap B x))*Real.exp 3)*(2+poly x/2)*(35+poly x+16*gram x)

private theorem table_ofReal {x : ℝ} (hx : 0≤x) : Data.pricePolynomial x=ENNReal.ofReal (table x) := by
  let a := 4*x^4
  let b := 4*x^2
  let c := 1120*x^3
  let e := 8*(112*x^3)^2*Real.exp 3
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hc : 0≤c := by dsimp [c]; positivity
  have he : 0≤e := by dsimp [e]; positivity
  have he' : 0≤1+e := by positivity
  have hm : 0≤3*(1+e)*(b+c) := by positivity
  change ENNReal.ofReal a*(ENNReal.ofReal b+3*(1+ENNReal.ofReal e)*
    (ENNReal.ofReal b+ENNReal.ofReal c))=ENNReal.ofReal (a*(b+3*(1+e)*(b+c)))
  rw [ENNReal.ofReal_mul ha,ENNReal.ofReal_add hb hm,
    ENNReal.ofReal_mul (show 0≤3*(1+e) by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_add zero_le_one he,
    ENNReal.ofReal_add hb hc,ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

private theorem homogenized_eq (B q : ℝ) (hq : 0<q) : price B q = homogenized B q⁻¹ := by
  have hx : 0≤q⁻¹ := inv_nonneg.mpr hq.le
  have hTable : 0≤table q⁻¹ := by unfold table; positivity
  have hPitch : 0≤pitch q⁻¹ := by unfold pitch leading; positivity
  have hPoly : 0≤poly q⁻¹ := by unfold poly; positivity
  have hPricePoly : pricePoly q = poly q⁻¹ := by
    change (1+ENNReal.ofReal (pitch q⁻¹)*Data.pricePolynomial q⁻¹).toReal = _
    rw [table_ofReal hx,←ENNReal.ofReal_mul hPitch,←ENNReal.ofReal_one,
      ←ENNReal.ofReal_add zero_le_one (mul_nonneg hPitch hTable)]
    exact ENNReal.toReal_ofReal hPoly
  have hGram : gramPoly q=gram q⁻¹ := by
    unfold gramPoly gram priceC leading
    rw [table_ofReal hx,ENNReal.toReal_ofReal hTable]
  unfold price homogenized windowPoly
  rw [hPricePoly,hGram]

private theorem homogenized_poly (B : ℕ) : Poly (homogenized (B:ℝ)) := by
  delta homogenized
  simp only [poly,pitch,leading,table,gram,cutoffConstant,cap,threshold,endPoint,hi,div_eq_mul_inv]
  close_original_time_price_poly

/-- Division by q and the manuscript's square root are the exact stock
factors. The monomial and its dimension-independent constant are bound
from the original formula, not introduced as assumptions. -/
theorem actual (B : ℕ) : V0808GainTimeSharedCoefficient.QEnvelope
    (fun C=>price (B:ℝ) C.q*Real.sqrt C.a) V0106EndToEndReceiver.admissible := by
  obtain ⟨m,D,hD,hP⟩ := homogenized_poly B
  refine ⟨0,m,D,hD,?_⟩
  intro d C _ _
  have hA90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨_,hq,hQ,_,_,_,_⟩ :=
    ComparisonTableBounds.scheduled_row_inputs hA90 C.k16 (s:=C.s) rfl C.cut
  have hq' : 1≤C.q⁻¹ := by
    have h := (inv_le_inv₀ (by norm_num : (0:ℝ)<1) hq).2 (hQ.trans (by norm_num))
    simpa only [ClockScheduledHstarPrice.Data.q, inv_one] using h
  change price (B:ℝ) C.q*Real.sqrt C.a≤D*C.q⁻¹^m*Real.sqrt C.a
  rw [homogenized_eq (B:ℝ) C.q hq]
  exact mul_le_mul_of_nonneg_right (hP _ hq').2 (Real.sqrt_nonneg _)

end
end ColdStartV13.V0808OriginalTimePriceEnvelope
#assert_standard_axioms ColdStartV13.V0808OriginalTimePriceEnvelope.actual
