import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarNormalBills
import ColdStartV13.V0808GainTimeSharedCoefficient
import ColdStartV13.VisitGeneralMixedNormalize

/-! The genuine whole-tree coefficient is a fixed q-polynomial times
√a. In particular the earlier precision-end cutoff does not force a
new factor depending on d, the selected chart, history, or gain. -/
namespace ColdStartV13.V0808GainStarNormalPoly
open ClockScheduledHstarPrice (Data)
open ClockScheduledHstarPrice.Data (pricePolynomial)
open V0808GainStarNormalBills (PF PG PD PM PW pf pg transfer)
open scoped ENNReal
noncomputable section

private abbrev RFun := (d : ℕ)→Data d→ℝ
private abbrev EFun := (d : ℕ)→Data d→ℝ≥0∞

private def RP (f : RFun) : Prop :=
  ∃ (m : ℕ) (B : ℝ),0≤B ∧
    ∀ (d : ℕ) (C : Data d),0≤f d C ∧ f d C≤B*(C.q⁻¹)^m

private def EP (f : EFun) : Prop :=
  ∃ (m : ℕ) (B : ℝ),0≤B ∧
    ∀ (d : ℕ) (C : Data d),f d C≤ENNReal.ofReal (B*(C.q⁻¹)^m)

private theorem qone {d : ℕ} (C : Data d) : 1≤C.q⁻¹ :=
  (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
private theorem qzero {d : ℕ} (C : Data d) : 0≤C.q⁻¹ := zero_le_one.trans (qone C)

private theorem rConst (B : ℝ) (h : 0≤B) : RP (fun _ _=>B) :=
  ⟨0,B,h,fun _ _=>⟨h,by rw [pow_zero,mul_one]⟩⟩

private theorem rQ : RP (fun _ C=>C.q⁻¹) :=
  ⟨1,1,zero_le_one,fun _ C=>⟨qzero C,by rw [one_mul,pow_one]⟩⟩

private theorem rBits : RP (fun _ C=>(C.L:ℝ)) :=
  ⟨3,1,zero_le_one,fun _ C=>⟨Nat.cast_nonneg _,by
    simpa only [one_mul] using V0808GainTailNumerics.bits C⟩⟩

private theorem rAdd {f g : RFun} (hf : RP f) (hg : RP g) :
    RP (fun d C=>f d C+g d C) := by
  obtain ⟨n,A,hA,hf⟩ := hf
  obtain ⟨m,B,hB,hg⟩ := hg
  refine ⟨max n m,A+B,add_nonneg hA hB,fun d C=>⟨add_nonneg (hf d C).1 (hg d C).1,?_⟩⟩
  have h₁ := pow_le_pow_right₀ (qone C) (le_max_left n m)
  have h₂ := pow_le_pow_right₀ (qone C) (le_max_right n m)
  exact (add_le_add ((hf d C).2.trans (mul_le_mul_of_nonneg_left h₁ hA))
    ((hg d C).2.trans (mul_le_mul_of_nonneg_left h₂ hB))).trans_eq (add_mul _ _ _).symm

private theorem rMul {f g : RFun} (hf : RP f) (hg : RP g) :
    RP (fun d C=>f d C*g d C) := by
  obtain ⟨n,A,hA,hf⟩ := hf
  obtain ⟨m,B,hB,hg⟩ := hg
  refine ⟨n+m,A*B,mul_nonneg hA hB,fun d C=>⟨mul_nonneg (hf d C).1 (hg d C).1,?_⟩⟩
  refine (mul_le_mul (hf d C).2 (hg d C).2 (hg d C).1 (mul_nonneg hA (pow_nonneg (qzero C) _))).trans_eq ?_
  rw [pow_add]
  ring

private theorem rPow {f : RFun} (hf : RP f) (n : ℕ) : RP (fun d C=>(f d C)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using rConst 1 zero_le_one
  | succ n ih => simpa only [pow_succ] using rMul ih hf

private theorem rSqrt {f : RFun} (hf : RP f) : RP (fun d C=>Real.sqrt (f d C)) := by
  obtain ⟨n,A,hA,hf⟩ := hf
  refine ⟨n,1+A,add_nonneg zero_le_one hA,fun d C=>⟨Real.sqrt_nonneg _,?_⟩⟩
  have h : Real.sqrt (f d C)≤1+f d C := (Real.sqrt_le_iff).2 ⟨by linarith only [(hf d C).1],
    by nlinarith only [(hf d C).1,sq_nonneg (f d C)]⟩
  refine h.trans ?_
  rw [add_mul,one_mul]
  exact add_le_add (one_le_pow₀ (qone C)) (hf d C).2

private theorem eConst (e : ℝ≥0∞) (he : e≠⊤) : EP (fun _ _=>e) :=
  ⟨0,e.toReal,ENNReal.toReal_nonneg,fun _ _=>by rw [pow_zero,mul_one,ENNReal.ofReal_toReal he]⟩

private theorem eOfReal {f : RFun} (h : RP f) : EP (fun d C=>ENNReal.ofReal (f d C)) := by
  obtain ⟨n,A,hA,h⟩ := h
  exact ⟨n,A,hA,fun d C=>ENNReal.ofReal_le_ofReal (h d C).2⟩

private theorem eAdd {f g : EFun} (hf : EP f) (hg : EP g) :
    EP (fun d C=>f d C+g d C) := by
  obtain ⟨n,A,hA,hf⟩ := hf
  obtain ⟨m,B,hB,hg⟩ := hg
  refine ⟨max n m,A+B,add_nonneg hA hB,fun d C=>?_⟩
  have h₁ := pow_le_pow_right₀ (qone C) (le_max_left n m)
  have h₂ := pow_le_pow_right₀ (qone C) (le_max_right n m)
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg hA (pow_nonneg (qzero C) _))
    (mul_nonneg hB (pow_nonneg (qzero C) _))]
  exact add_le_add ((hf d C).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₁ hA)))
    ((hg d C).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₂ hB)))

private theorem eMul {f g : EFun} (hf : EP f) (hg : EP g) :
    EP (fun d C=>f d C*g d C) := by
  obtain ⟨n,A,hA,hf⟩ := hf
  obtain ⟨m,B,hB,hg⟩ := hg
  refine ⟨n+m,A*B,mul_nonneg hA hB,fun d C=>?_⟩
  calc
    _≤ENNReal.ofReal (A*C.q⁻¹^n)*ENNReal.ofReal (B*C.q⁻¹^m) := mul_le_mul' (hf d C) (hg d C)
    _=ENNReal.ofReal ((A*B)*C.q⁻¹^(n+m)) := by
      rw [←ENNReal.ofReal_mul (mul_nonneg hA (pow_nonneg (qzero C) _)),pow_add]
      congr 1
      ring

private theorem rToReal {f : EFun} (h : EP f) : RP (fun d C=>(f d C).toReal) := by
  obtain ⟨n,A,hA,h⟩ := h
  refine ⟨n,A,hA,fun d C=>⟨ENNReal.toReal_nonneg,?_⟩⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h d C)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hA (pow_nonneg (qzero C) _)))

set_option maxHeartbeats 1800000 in
private theorem pF : EP (fun _ C=>PF C) := by
  unfold PF transfer V0808GainStarAv.tableFactor VisitTerminalAllMarkOmega.charge
    VisitTerminalAllMarkOmega.initialPolynomial VisitTerminalAllMarkOmega.localPolynomial
    pricePolynomial VisitScheduledInverseScore.priceC VisitSkewMarkPolynomial.P
    VisitLengthEnds.cutoffConstant V0808GainTailNumerics.coeff
  repeat first
    | exact rQ
    | exact rBits
    | apply eAdd
    | apply eMul
    | apply eOfReal
    | apply rAdd
    | apply rMul
    | apply rPow
    | apply rConst; positivity
    | apply eConst; norm_num

set_option maxHeartbeats 2000000 in
private theorem pG : EP (fun _ C=>PG C) := by
  unfold PG PD PM PW transfer V0808GainStarAv.tableFactor VisitTerminalAllMarkOmega.charge
    VisitTerminalAllMarkOmega.initialPolynomial VisitTerminalAllMarkOmega.localPolynomial
    pricePolynomial VisitScheduledInverseScore.priceC VisitSkewMarkPolynomial.P
    VisitLengthEnds.cutoffConstant V0808GainTailNumerics.coeff
    V0808GainSquareBills.A V0808GainSquareBills.P
  repeat first
    | exact rQ
    | exact rBits
    | apply eAdd
    | apply eMul
    | apply eOfReal
    | apply rAdd
    | apply rMul
    | apply rPow
    | apply rConst; positivity
    | apply eConst; norm_num

variable {d : ℕ}

def width (K : ℕ) (C : Data d) : ℝ :=
  (10/9:ℝ)*(4*VisitGeneralMixedNormalize.price K C.L (1/8) (1/2))*Real.sqrt (2:ℝ)

def coefficient (K : ℕ) (C : Data d) : ℝ :=
  (width K C*Real.exp 3*Real.sqrt (pf C+1)*Real.sqrt (pg C+1))*Real.sqrt C.a

set_option maxHeartbeats 1600000 in
private theorem pWidth (K : ℕ) : RP (fun _ C=>width K C) := by
  have hK : 0≤(K:ℝ) := Nat.cast_nonneg _
  unfold width VisitGeneralMixedNormalize.price VisitGeneralMixedNormalize.priceCore
    VisitGeneralSelectedBudget.cap VisitSpectralTailDecay.threshold
  dsimp only
  repeat first
    | exact rBits
    | apply rAdd
    | apply rMul
    | apply rPow
    | apply rConst; positivity

theorem envelope (K : ℕ) (ok : ∀ {d : ℕ}, Data d→Prop) :
    V0808GainTimeSharedCoefficient.QEnvelope (fun C=>coefficient K C) ok := by
  have hpF : RP (fun _ C=>pf C+1) := rAdd (rToReal pF) (rConst 1 zero_le_one)
  have hpG : RP (fun _ C=>pg C+1) := rAdd (rToReal pG) (rConst 1 zero_le_one)
  have h := rMul (rMul (rMul (pWidth K) (rConst (Real.exp 3) (Real.exp_pos _).le))
    (rSqrt hpF)) (rSqrt hpG)
  obtain ⟨n,B,hB,h⟩ := h
  exact ⟨0,n,B,hB,fun {d} C _ _=>mul_le_mul_of_nonneg_right (h d C).2 (Real.sqrt_nonneg _)⟩

end
end ColdStartV13.V0808GainStarNormalPoly
#assert_standard_axioms ColdStartV13.V0808GainStarNormalPoly.envelope
