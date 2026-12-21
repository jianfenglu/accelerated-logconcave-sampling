import ColdStartV13.V0808DirectT4OuterCoefficient
import ColdStartV13.VisitCoefficientZeroOriginAbsorption
import ColdStartV13.VisitLengthEnds
import ColdStartV13.VisitScheduledInverseScore
import ColdStartV13.VisitTerminalOriginalCapDyadic
import ColdStartV13.V0808DirectFourthWidth

/-! Numerical closing of the sampled time factor. The terminal strip's
loss is the old dyadic floor to fourth order, and is absorbed into the
real a-scaled original T. All displayed coefficients depend only on q
and the universal fixed-window exponent, not on the history. -/
namespace ColdStartV13.V0808TimeOriginalPriceScalars
open Set MeasureTheory Real
open scoped ENNReal
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitLengthDensity (hi)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808DirectT4OuterCoefficient (cap coefficient)
open ColdStartV13.VisitSpectralTailDecay (threshold)
open ColdStartV13.VisitPrecisionAverage (endPoint)
noncomputable section
variable {d : ℕ}

def pricePoly (q : ℝ) : ℝ :=
  (1+ENNReal.ofReal (3*(6*(2+1792*(q⁻¹)^5)^2+
    16*(12*priceC q)^2*(120*(q⁻¹)^3)))*pricePolynomial q⁻¹).toReal

def gramPoly (q : ℝ) : ℝ :=
  (1/16 : ℝ)*(12*priceC q)^2*
    (cutoffConstant q⁻¹*(pricePolynomial q⁻¹).toReal+hi*5529600*Real.exp 1)

def windowPoly (B q : ℝ) : ℝ := (220/9 : ℝ)*(1+cap B q⁻¹)

def price (B q : ℝ) : ℝ :=
  max (2*pricePoly q) 32 + (2*windowPoly B q*Real.exp 3)*
    (2+pricePoly q/2)*(35+pricePoly q+16*gramPoly q)

theorem pricePoly_nonneg (q : ℝ) : 0≤pricePoly q := ENNReal.toReal_nonneg

theorem length_le (C : Data d) : (C.L:ℝ)≤C.q⁻¹ := by
  have h := (VisitTerminalOriginalCapDyadic.schedule (A:=C.A) (K:=C.k) (s:=C.s)
    rfl (by have := C.hA; omega) C.cut).2
  change endPoint C.L+4≤C.q⁻¹ at h
  unfold endPoint at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) C.L]

theorem window_le (C : Data d) (B : ℝ) : coefficient B C.L≤windowPoly B C.q := by
  let x := (C.L:ℝ)
  let b := C.q⁻¹
  let V := endPoint x+2
  let W := endPoint b+2
  have hx : 0≤x := by positivity
  have hb : x≤b := length_le C
  have hV : 0≤V := by unfold V endPoint; positivity
  have hVW : V≤W := by unfold V W endPoint; linarith
  have hs : threshold (B+8) x V≤threshold (B+8) b W := by
    unfold threshold
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hVW 2) (by norm_num)) (sq_nonneg _)) hb hx ?_
    positivity
  have h0 : 0≤threshold (B+8) x V := by unfold threshold; positivity
  have hCap : cap B x≤cap B b := by
    change 4*V^2+16*V^4+(threshold (B+8) x V)^2+10≤
      4*W^2+16*W^4+(threshold (B+8) b W)^2+10
    linarith only [pow_le_pow_left₀ hV hVW 2,pow_le_pow_left₀ hV hVW 4,pow_le_pow_left₀ h0 hs 2]
  have hB : 0≤cap B b := by unfold cap; positivity
  have hRoot : Real.sqrt (cap B b)≤1+cap B b := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith only [hB,sq_nonneg (cap B b)]
  unfold coefficient windowPoly
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hCap).trans hRoot) (by norm_num)

theorem xi_floor (C : Data d) : Precision.ε₀ C.A C.k≤Precision.ξ C.A C.k C.κ := by
  obtain ⟨_,hξ,hInv,_,_⟩ := V0808DirectFourthWidth.actual_inputs C
  have hR : 0<(2:ℝ)^C.L := by positivity
  have hε : Precision.ε₀ C.A C.k=((2:ℝ)^C.L)⁻¹ :=
    Precision.ε₀_dyadic (A:=C.A) (s:=C.s) C.k16 rfl
  rw [hε]
  simpa only [inv_inv] using (inv_le_inv₀ hR (inv_pos.mpr hξ)).2 hInv

theorem lost (C : Data d) (I K : ℝ≥0∞) :
    (2:ℝ)^(-4*(C.L:ℝ))*(1+I.toReal+K.toReal)/2≤
      C.a*(I.toReal+Precision.ξ C.A C.k C.κ*K.toReal+(Precision.ε₀ C.A C.k)^2) := by
  let ε := Precision.ε₀ C.A C.k
  let ξ := Precision.ξ C.A C.k C.κ
  have hA : ε≤C.a := by
    rw [show ε=(VisitCoefficientPhysicalDyadic.base C)⁻¹ from Precision.ε₀_dyadic C.k16 rfl]
    exact VisitCoefficientZeroOriginAbsorption.epsilon_le_a C
  have h0 : 0≤ε := (Precision.ε₀_pos (by have := C.k16; omega)).le
  have h1 : ε≤1 := hA.trans C.pars.2.1
  have hDyadic : ε=((2:ℝ)^C.L)⁻¹ :=
    Precision.ε₀_dyadic (A:=C.A) (s:=C.s) C.k16 rfl
  have hf : (2:ℝ)^(-4*(C.L:ℝ))=ε^4 := by
    rw [show -4*(C.L:ℝ) = -((C.L*4:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast,pow_mul,←inv_pow,←hDyadic]
  have hε₂ : ε^2≤ε := by simpa only [pow_two] using mul_le_of_le_one_right h0 h1
  have hε₄ : ε^4≤ε^2 := by
    rw [show ε^4=ε^2*ε^2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg ε) (hε₂.trans h1)
  have hεa : ε^4≤C.a*ε^2 := by
    have h := mul_le_mul_of_nonneg_right (hε₂.trans hA) (sq_nonneg ε)
    simpa only [←pow_add] using h
  have hεa' : ε^4≤C.a := hε₄.trans (hε₂.trans hA)
  have hεξ : ε^4≤C.a*ξ := hε₄.trans
    (by simpa only [pow_two] using mul_le_mul hA (xi_floor C) h0 C.pars.1.le)
  have hI := mul_le_mul_of_nonneg_right hεa' I.toReal_nonneg
  have hK := mul_le_mul_of_nonneg_right hεξ K.toReal_nonneg
  have hξ₀ : 0≤ξ := h0.trans (xi_floor C)
  have hn : 0≤C.a*(I.toReal+ξ*K.toReal+ε^2) :=
    mul_nonneg C.pars.1.le
      (add_nonneg (add_nonneg I.toReal_nonneg (mul_nonneg hξ₀ K.toReal_nonneg)) (sq_nonneg ε))
  rw [hf]
  change ε^4*(1+I.toReal+K.toReal)/2≤C.a*(I.toReal+ξ*K.toReal+ε^2)
  nlinarith only [hεa,hI,hK,hn]

private theorem root_add_one {x : ℝ} (hx : 0≤x) : Real.sqrt x≤1+x := by
  apply Real.sqrt_le_iff.mpr
  constructor <;> nlinarith only [hx,sq_nonneg x]

theorem close (C : Data d) (B F G loss T Star E : ℝ)
    (nT : 0≤T) (nStar : 0≤Star)
    (hF : F≤C.a*(pricePoly C.q/2)*T)
    (hG : G≤(1+pricePoly C.q+16*gramPoly C.q)*T+32*Star)
    (hLoss : loss≤C.a*T)
    (hE : E≤max (2*pricePoly C.q) 32*Real.sqrt C.a*(T+Star) +
      (2*coefficient B C.L*Real.exp 3)*Real.sqrt (F+loss)*Real.sqrt (G+loss)) :
    E≤price B C.q*Real.sqrt C.a*(T+Star) := by
  let P := pricePoly C.q
  let J := gramPoly C.q
  let S := T+Star
  have hP : 0≤P := pricePoly_nonneg _
  have hJ : 0≤J := by unfold J gramPoly hi cutoffConstant; positivity
  have hS : 0≤S := add_nonneg nT nStar
  have ha : C.a≤1 := C.pars.2.1
  have hOne : 0≤1+P/2 := add_nonneg zero_le_one (div_nonneg hP (by norm_num))
  have hF₀ : F+loss≤C.a*(1+P/2)*S := by
    have hmul : C.a*(1+P/2)*T ≤ C.a*(1+P/2)*S :=
      mul_le_mul_of_nonneg_left (show T ≤ S from le_add_of_nonneg_right nStar)
      (mul_nonneg C.pars.1.le hOne)
    nlinarith only [hF,hLoss,hmul]
  have hG₀ : G+loss≤(34+P+16*J)*S := by
    have ht := mul_le_mul_of_nonneg_right ha nT
    have hx := mul_nonneg (show 0≤2+P+16*J by positivity) nStar
    nlinarith only [hG,hLoss,ht,hx,nT]
  have hTwo : 0≤34+P+16*J := by positivity
  have hSqrt :
      Real.sqrt (F+loss)*Real.sqrt (G+loss)≤Real.sqrt C.a*(2+P/2)*(35+P+16*J)*S := by
    calc
      _ ≤ Real.sqrt (C.a*(1+P/2)*S)*Real.sqrt ((34+P+16*J)*S) :=
        mul_le_mul (Real.sqrt_le_sqrt hF₀) (Real.sqrt_le_sqrt hG₀) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt C.a*Real.sqrt (1+P/2)*Real.sqrt (34+P+16*J)*S := by
        rw [Real.sqrt_mul (mul_nonneg C.pars.1.le hOne),Real.sqrt_mul C.pars.1.le,
          Real.sqrt_mul hTwo]
        calc
          _ = Real.sqrt C.a*Real.sqrt (1+P/2)*Real.sqrt (34+P+16*J)*(Real.sqrt S)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hS]
      _ ≤ _ := by
        have h₁ : Real.sqrt (1+P/2)≤2+P/2 := (root_add_one hOne).trans_eq (by ring)
        have h₂ : Real.sqrt (34+P+16*J)≤35+P+16*J := (root_add_one hTwo).trans_eq (by ring)
        gcongr
  have hC : 0≤coefficient B C.L := V0808DirectT4OuterCoefficient.coefficient_nonneg _ _
  have hPay0 := mul_le_mul_of_nonneg_left hSqrt (show 0≤2*coefficient B C.L*Real.exp 3 by positivity)
  have hPay1 := mul_le_mul_of_nonneg_right (window_le C B)
    (show 0≤2*Real.exp 3*Real.sqrt C.a*(2+P/2)*(35+P+16*J)*S by positivity)
  unfold price
  nlinarith only [hE,hPay0,hPay1]

end
end ColdStartV13.V0808TimeOriginalPriceScalars
#assert_standard_axioms ColdStartV13.V0808TimeOriginalPriceScalars.xi_floor
#assert_standard_axioms ColdStartV13.V0808TimeOriginalPriceScalars.lost
#assert_standard_axioms ColdStartV13.V0808TimeOriginalPriceScalars.close
