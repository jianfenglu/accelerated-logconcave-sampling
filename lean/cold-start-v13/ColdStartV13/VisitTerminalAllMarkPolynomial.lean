import ColdStartV13.VisitTerminalAllGaussianOrigins
import ColdStartV13.VisitTerminalRoughLagPolynomial
import ColdStartV13.VisitSkewMarkPolynomial
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ColdStartV13.VisitTerminalAllMarkPolynomial
open Finset Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientPrecisionCeiling (cap)
open ColdStartV13.VisitCoefficientLocalNativePrice (bareC mulC)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitTerminalCrudeBill (localCap initCap deltaCap)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitTerminalNativeTail (Choice phaseCap phaseEnergy Kex)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {d : ℕ}

theorem skew_price (C : Data d) :
    0≤VisitSkewMarkPolynomial.P C.q ∧
    VisitSkewMarkPolynomial.P C.q≤(C.q⁻¹)^268 := by
  let b := C.q⁻¹
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hpow (n : ℕ) : (2:ℝ)^n≤b^n := pow_le_pow_left₀ (by norm_num) hb n
  have h₀ : 0≤VisitSkewMarkPolynomial.skewC := by
    unfold VisitSkewMarkPolynomial.skewC; positivity
  have hC : VisitSkewMarkPolynomial.skewC≤b^28 := by
    refine le_trans ?_ (hpow 28)
    unfold VisitSkewMarkPolynomial.skewC
    linarith [Real.exp_one_lt_three]
  have hM : (300:ℝ)≤b^9 := (by norm_num : (300:ℝ)≤2^9).trans (hpow 9)
  constructor
  · unfold VisitSkewMarkPolynomial.P
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h₀ _)) (pow_nonneg (by linarith) _)
  · change 300*VisitSkewMarkPolynomial.skewC^7*b^63≤b^268
    calc
      _≤b^9*(b^28)^7*b^63 := mul_le_mul_of_nonneg_right
        (mul_le_mul hM (pow_le_pow_left₀ h₀ hC 7) (pow_nonneg h₀ _) (by positivity))
        (by positivity)
      _=b^268 := by rw [←pow_mul,←pow_add,←pow_add]

/-- The two extra local fields and the initial delta have genuine
pointwise q-polynomial price; there is no ambient-rank estimate. -/
theorem individual (C : Data d) :
    let B := ENNReal.ofReal ((C.q⁻¹)^560)
    (∀ f,localCap C f≤B) ∧ initCap C≤B ∧ deltaCap C≤B := by
  intro B
  let b := C.q⁻¹
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hb0 : 0≤b := by linarith
  have hb1 : 1≤b := by linarith
  have ha := C.pars.1.le
  have ha1 := C.pars.2.1
  have cp (n : ℕ) : (2:ℝ)^n≤b^n := pow_le_pow_left₀ (by norm_num) hb n
  have pp {m n : ℕ} (h : m≤n) : b^m≤b^n := pow_le_pow_right₀ hb1 h
  have c2 : (2:ℝ)≤b := hb
  have c3 : (3:ℝ)≤b^2 := (by norm_num : (3:ℝ)≤2^2).trans (cp 2)
  have c4 : (4:ℝ)≤b^2 := (by norm_num : (4:ℝ)≤2^2).trans (cp 2)
  have c5 : (5:ℝ)≤b^3 := (by norm_num : (5:ℝ)≤2^3).trans (cp 3)
  have c16 : (16:ℝ)≤b^4 := (by norm_num : (16:ℝ)≤2^4).trans (cp 4)
  have c120 : (120:ℝ)≤b^7 := (by norm_num : (120:ℝ)≤2^7).trans (cp 7)
  have c1792 : (1792:ℝ)≤b^11 := (by norm_num : (1792:ℝ)≤2^11).trans (cp 11)
  have c10000 : (10000:ℝ)≤b^14 := (by norm_num : (10000:ℝ)≤2^14).trans (cp 14)
  have hm : 10000*b^8≤b^22 := by
    calc
      _≤b^14*b^8 := mul_le_mul_of_nonneg_right c10000 (by positivity)
      _=b^22 := by rw [←pow_add]
  have hp : 1+cap C+3≤b^11 := by
    have h : (120:ℝ)*b^3≤b^10 := by
      calc
        _≤b^7*b^3 := mul_le_mul_of_nonneg_right c120 (by positivity)
        _=b^10 := by rw [←pow_add]
    have h4 : (4:ℝ)≤b^10 := c4.trans (pp (by norm_num))
    change 1+120*b^3+3≤b^11
    calc
      _≤2*b^10 := by linarith
      _≤b*b^10 := mul_le_mul_of_nonneg_right hb (by positivity)
      _=b^11 := (mul_comm _ _).trans (pow_succ b 10).symm
  have hc : VisitCoefficientInitialBareMotion.coeff C≤b^17 := by
    change 2+1792*b^5≤b^17
    have h : (1792:ℝ)*b^5≤b^16 := by
      calc
        _≤b^11*b^5 := mul_le_mul_of_nonneg_right c1792 (by positivity)
        _=b^16 := by rw [←pow_add]
    have h2 : (2:ℝ)≤b^16 := hb.trans (by simpa only [pow_one] using (pp (by decide : 1≤16)))
    calc
      _≤2*b^16 := by linarith
      _≤b*b^16 := mul_le_mul_of_nonneg_right hb (by positivity)
      _=b^17 := (mul_comm _ _).trans (pow_succ b 16).symm
  let X := (10000*b^8)^2*C.a*4
  let V := VisitCoefficientScaledPricing.scale (VisitSkewMarkPolynomial.P C.q) C.a (cap C) 2
  have hX : X≤b^46 := by
    have hSq : (10000*b^8)^2≤b^44 :=
      (pow_le_pow_left₀ (by positivity) hm 2).trans_eq (by rw [←pow_mul])
    calc
      _≤b^44*1*b^2 := mul_le_mul
        (mul_le_mul hSq ha1 ha (by positivity)) c4 (by norm_num) (by positivity)
      _=b^46 := by rw [mul_one,←pow_add]
  have hV : V≤b^551 := by
    obtain ⟨h0,hP⟩ := skew_price C
    have hSq : (VisitSkewMarkPolynomial.P C.q)^2≤b^536 :=
      (pow_le_pow_left₀ h0 hP 2).trans_eq (by rw [←pow_mul])
    have hpc : 0≤1+cap C+3 := by change 0≤1+120*b^3+3;positivity
    calc
      V=16*(VisitSkewMarkPolynomial.P C.q)^2*(1+cap C+3)*C.a := by
        unfold V VisitCoefficientScaledPricing.scale
        ring
      _≤b^4*b^536*b^11*1 := mul_le_mul
        (mul_le_mul (mul_le_mul c16 hSq (by positivity) (by positivity)) hp hpc (by positivity))
        ha1 ha (by positivity)
      _=b^551 := by rw [mul_one,←pow_add,←pow_add]
  have eX : bareC C 1=ENNReal.ofReal X := by
    unfold bareC X b
    congr 1
    ring
  have nX : 0≤X := by dsimp only [X];positivity
  have nV : 0≤V := by
    change 0≤4*(VisitSkewMarkPolynomial.P C.q)^2*(1+120*b^3+3)*(2:ℝ)^2*C.a
    positivity
  have hVel : 3*(X+5*V)≤b^560 := by
    have h5 : 5*V≤b^554 :=
      (mul_le_mul c5 hV nV (by positivity)).trans_eq (by rw [←pow_add])
    calc
      _≤b^2*(b^554+b^554) := mul_le_mul c3 (add_le_add (hX.trans (pp (by decide))) h5)
        (add_nonneg nX (mul_nonneg (by norm_num) nV)) (by positivity)
      _≤b^2*(b*b^554) := mul_le_mul_of_nonneg_left
        (by rw [←two_mul]; exact mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
      _=b^2*(b^1*b^554) := by rw [pow_one]
      _=b^557 := by rw [←pow_add,←pow_add]
      _≤_ := pp (by decide)
  have hD : 3*(VisitCoefficientInitialBareMotion.coeff C)^2*C.a≤b^560 := by
    have he : (VisitCoefficientInitialBareMotion.coeff C)^2≤b^34 :=
      (pow_le_pow_left₀ (by unfold VisitCoefficientInitialBareMotion.coeff; positivity) hc 2).trans_eq
        (by rw [←pow_mul])
    calc
      _≤b^2*b^34*1 := mul_le_mul (mul_le_mul c3 he (sq_nonneg _) (by positivity)) ha1 ha (by positivity)
      _=b^36 := by rw [mul_one,←pow_add]
      _≤_ := pp (by decide)
  obtain ⟨hLag,hInit⟩ := VisitTerminalRoughLagPolynomial.native C
  have h110 : ENNReal.ofReal (b^110)≤B := ENNReal.ofReal_le_ofReal (pp (by decide))
  refine ⟨?_,hInit.trans h110,?_⟩
  · intro f
    cases f with
    | lag => exact hLag.trans h110
    | residual =>
        change bareC C 1≤B
        rw [eX]
        exact ENNReal.ofReal_le_ofReal (hX.trans (pp (by decide)))
    | vel =>
        change mulC C 1 (cap C) .vel≤B
        simp only [mulC,mul_one]
        rw [eX]
        change 3*(ENNReal.ofReal X+5*ENNReal.ofReal V)≤B
        rw [show (5:ℝ≥0∞)=ENNReal.ofReal (5:ℝ) by norm_num,
          ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),
          ←ENNReal.ofReal_add nX (mul_nonneg (by norm_num) nV),
          show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
        exact ENNReal.ofReal_le_ofReal hVel
  · unfold deltaCap
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using hD)

/-- Absorb the exact native phase-cap cardinal into a q power, not a
q-dependent constant with an unspecified exponent. -/
theorem quantitative (C : Data d) (n : ℕ) (hn : (n:ℝ)≤(C.q⁻¹)^2) :
    phaseCap C n≤ENNReal.ofReal ((C.q⁻¹)^565) := by
  let b := C.q⁻¹
  let B := fun (k : ℕ)=>ENNReal.ofReal (b^k)
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hb0 : 0≤b := by linarith
  have hb1 : 1≤b := by linarith
  have bm : Monotone B := fun _ _ h=>ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb1 h)
  have bmul (i j : ℕ) : B i*B j=B (i+j) := by
    unfold B
    rw [←ENNReal.ofReal_mul (pow_nonneg hb0 _),←pow_add]
  have bdouble (j : ℕ) : B j+B j≤B (j+1) := by
    rw [←two_mul]
    have h2 : (2:ℝ≥0∞)≤B 1 := by
      simpa only [B,pow_one,ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal hb)
    exact (mul_le_mul' h2 le_rfl).trans_eq ((bmul 1 j).trans (congrArg B (Nat.add_comm _ _)))
  have bn : (n:ℝ≥0∞)≤B 2 := by
    rw [←ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hn
  obtain ⟨hL,hI,hD⟩ := individual C
  unfold phaseCap
  calc
    _≤(B 560+B 560)+B 2*((B 560+B 560)+B 560) :=
      add_le_add (add_le_add hI hD)
        (mul_le_mul' bn (add_le_add (add_le_add (hL .lag) (hL .vel)) (hL .residual)))
    _≤B 561+B 2*(B 561+B 561) :=
      add_le_add (bdouble 560) (mul_le_mul' le_rfl (add_le_add (bdouble 560) (bm (by decide))))
    _≤B 561+B 2*B 562 := add_le_add le_rfl (mul_le_mul' le_rfl (bdouble 561))
    _=B 561+B 564 := by rw [bmul]
    _≤B 564+B 564 := add_le_add (bm (by decide)) le_rfl
    _≤B 565 := bdouble 564

/-- Native original five-field square budget through p⋆+6. This is a
source-family charge only, not the full radius-weighted chart or Ω join. -/
theorem through_pStar_plus_six {ι : Type*} [Fintype ι] :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (u : C.ClockChoice) (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
      (ν : Measure (V (Fin d))) [IsProbabilityMeasure ν]
      (_hKL : klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
      (ζ : Reduction C.p C.H) (a : ι→Choice C) {s t p : ℝ},
      (Fintype.card ι:ℝ)≤(C.q⁻¹)^2 →
      s∈Icc (0:ℝ) (1/16) → t∈Icc (0:ℝ) (1/2) → 10≤p → p≤endPoint C.L+6 →
      phaseEnergy C t u Λ ζ a s p ≤ ENNReal.ofReal ((C.q⁻¹)^567)*(1+Kex Λ ν) := by
  obtain ⟨Amin,hAmin⟩ := VisitTerminalAllGaussianOrigins.through_pStar_plus_six (ι:=ι)
  refine ⟨Amin,?_⟩
  intro d C hA u Λ _ ν _ hKL ζ a s t p hn hs ht hp htMax
  let b := C.q⁻¹
  let B := fun k : ℕ=>ENNReal.ofReal (b^k)
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hb0 : 0≤b := by linarith
  have hb1 : 1≤b := by linarith
  have mono : Monotone B := fun _ _ h=>ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb1 h)
  have mulB (i j : ℕ) : B i*B j=B (i+j) := by
    unfold B
    rw [←ENNReal.ofReal_mul (pow_nonneg hb0 _),←pow_add]
  have h2 : (2:ℝ≥0∞)≤B 1 := by
    simpa only [B,pow_one,ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal hb)
  have h4 : (4:ℝ≥0∞)≤B 2 := by
    have h : (4:ℝ)≤b^2 := (by norm_num : (4:ℝ)≤2^2).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hb 2)
    simpa only [B,ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal h)
  have h3 : (3:ℝ≥0∞)≤B 2 := (by norm_num : (3:ℝ≥0∞)≤4).trans h4
  have hCard : (Fintype.card ι:ℝ≥0∞)≤B 2 := by
    rw [←ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hn
  have hG : (2:ℝ≥0∞)+3*(Fintype.card ι:ℝ≥0∞)≤B 5 := by
    calc
      _≤B 1+B 2*B 2 := add_le_add h2 (mul_le_mul' h3 hCard)
      _≤B 4+B 4 := by rw [mulB]; exact add_le_add (mono (by decide)) le_rfl
      _≤B 5 := by
        rw [←two_mul]
        exact (mul_le_mul' h2 le_rfl).trans_eq (mulB 1 4)
  have hQ : phaseCap C (Fintype.card ι)≤B 565 := quantitative C _ hn
  let K := Kex Λ ν
  refine (hAmin C hA u Λ ν hKL ζ a hs ht hp htMax).trans ?_
  change 2*(2+3*(Fintype.card ι:ℝ≥0∞))+4*phaseCap C (Fintype.card ι)*K≤B 567*(1+K)
  calc
    _≤B 1*B 5+B 2*B 565*K :=
      add_le_add (mul_le_mul' h2 hG) (mul_le_mul' (mul_le_mul' h4 hQ) le_rfl)
    _=B 6+B 567*K := by rw [mulB,mulB]
    _≤B 567+B 567*K := add_le_add (mono (by decide)) le_rfl
    _=_ := by rw [mul_add,mul_one]

end
end ColdStartV13.VisitTerminalAllMarkPolynomial
#print axioms ColdStartV13.VisitTerminalAllMarkPolynomial.skew_price
#print axioms ColdStartV13.VisitTerminalAllMarkPolynomial.individual
#print axioms ColdStartV13.VisitTerminalAllMarkPolynomial.quantitative
#print axioms ColdStartV13.VisitTerminalAllMarkPolynomial.through_pStar_plus_six
