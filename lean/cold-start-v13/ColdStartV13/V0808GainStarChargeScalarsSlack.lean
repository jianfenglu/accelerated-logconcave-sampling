import ColdStartV13.V0808GainStarChargeScalars
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainIntegratedSignedOuter
import ColdStartV13.V0808GainTailNumerics
import ColdStartV13.VisitTerminalOriginalCapDyadic
import ColdStartV13.VisitMixedBracketTail

/-! Numerical composition of the full-tree's original signed upper
energies. The rough conditional momentum estimate is used only on
the two terminal precision windows. In the normalized bracket the
curvature charge is the literal full-row M, not a rough entropy cap. -/
namespace ColdStartV13.V0808GainStarChargeScalars

open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open scoped ENNReal
noncomputable section

variable {d : ℕ}

/-- The admitted finite-window epsilon padding costs at most one slot
of the already retained q⁻¹^660 cap. All original laws are unchanged. -/
theorem terminal_pair_slack (C : Data d) (F G D W : ℝ→ℝ≥0∞) (I K : ℝ≥0∞)
    (hF : ∀ᵐ p ∂terminal C,
      F p≤3*(ENNReal.ofReal (C.q⁻¹^577)*(1+K)))
    (hD : ∀ᵐ p ∂terminal C,D p≤ENNReal.ofReal (C.q⁻¹^577)*(1+K))
    (hG : ∀ᵐ p ∂terminal C,
      G p≤4*(I+D p)+(2*ENNReal.ofReal C.a)*(ENNReal.ofReal (3*p)*K)+W p+1)
    (hW : (∫⁻ p,W p ∂terminal C)≤2*(ENNReal.ofReal (C.q⁻¹^100*C.a)*K)) :
    let B := ENNReal.ofReal (C.q⁻¹^660)*(1+I+K)
    (∫⁻ p,F p ∂terminal C)≤2*B ∧ (∫⁻ p,G p ∂terminal C)≤2*B := by
  intro B
  let q := C.q⁻¹
  let A := ENNReal.ofReal (q^577)
  let S := (1:ℝ≥0∞)+I+K
  let M := ENNReal.ofReal C.a
  let P := ENNReal.ofReal (q^100*C.a)
  have hq₂ : 2≤q := V0808GainTailNumerics.two_le C
  have hq₁ : 1≤q := (by norm_num : (1:ℝ)≤2).trans hq₂
  have hq₀ : 0≤q := zero_le_one.trans hq₁
  have hM : M≤1 := ENNReal.ofReal_le_one.mpr C.pars.2.1
  have hA : 1≤A := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hq₁)
  have hIS : I≤S := (show I≤1+I from self_le_add_left _ _).trans (self_le_add_right _ _)
  have hIA : I≤A*S :=
    hIS.trans (by simpa only [one_mul] using mul_le_mul' hA (le_rfl : S≤S))
  have hKS : K≤S := self_le_add_left _ _
  have hDS : A*(1+K)≤A*S :=
    mul_le_mul' le_rfl (add_le_add (show (1:ℝ≥0∞)≤1+I from self_le_add_right _ _) (le_rfl : K≤K))
  have hP : P≤A := ENNReal.ofReal_le_ofReal
    ((mul_le_of_le_one_right (pow_nonneg hq₀ 100) C.pars.2.1).trans
      (pow_le_pow_right₀ hq₁ (by decide)))
  have hEnd : endPoint C.L+2≤q := by
    have h := (VisitTerminalOriginalCapDyadic.schedule (A:=C.A) (K:=C.k) (s:=C.s)
      rfl (by have := C.hA; omega) C.cut).2
    change endPoint C.L+4≤q at h
    linarith only [h]
  have hp : ∀ᵐ p ∂terminal C,p≤q :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun p hp=>hp.2.trans hEnd)
  have hMp (p : ℝ) (hp : p≤q) :
      (2*M)*(ENNReal.ofReal (3*p)*K)≤6*(A*S) := by
    have hO : ENNReal.ofReal (3*p)≤3*A := by
      have hpow : q≤q^577 := by
        simpa only [pow_one] using pow_le_pow_right₀ hq₁ (by decide : 1≤577)
      have h := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hp.trans hpow)
        (by norm_num : (0:ℝ)≤3))
      simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat,A] using h
    calc
      _ ≤ (2*1)*((3*A)*S) := mul_le_mul' (mul_le_mul' le_rfl hM) (mul_le_mul' hO hKS)
      _ = _ := by rw [mul_one]; ring
  have hOneS : (1:ℝ≥0∞)≤S :=
    (show (1:ℝ≥0∞)≤1+I from self_le_add_right _ _).trans (self_le_add_right _ _)
  have hOne : (1:ℝ≥0∞)≤A*S := by
    simpa only [one_mul] using mul_le_mul' hA hOneS
  have h16 : 16*(A*S)≤B := by
    have hCoef : (16:ℝ)≤q^4 := (by norm_num : (16:ℝ)=2^4).le.trans
      (pow_le_pow_left₀ (by norm_num) hq₂ 4)
    have he : (16:ℝ)*q^577≤q^660 := calc
      _≤q^4*q^577 := mul_le_mul_of_nonneg_right hCoef (pow_nonneg hq₀ _)
      _=q^(4+577) := (pow_add _ _ _).symm
      _≤_ := pow_le_pow_right₀ hq₁ (by decide)
    have he' : 16*A≤ENNReal.ofReal (q^660) := by
      change (16:ℝ≥0∞)*ENNReal.ofReal (q^577)≤_
      calc
        _=ENNReal.ofReal ((16:ℝ)*q^577) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),ENNReal.ofReal_ofNat]
        _≤_ := ENNReal.ofReal_le_ofReal he
    exact (mul_assoc _ _ _).symm.le.trans (mul_le_mul' he' le_rfl)
  constructor
  · have hF' : ∀ᵐ p ∂terminal C,F p≤B := hF.mono (fun p hp=>
      hp.trans ((mul_le_mul' (by norm_num : (3:ℝ≥0∞)≤16) hDS).trans h16))
    calc
      _≤∫⁻ _ : ℝ,B ∂terminal C := lintegral_mono_ae hF'
      _=_ := by rw [lintegral_const,mass,mul_comm]
  · have hG' : ∀ᵐ p ∂terminal C,G p≤15*(A*S)+W p := by
      filter_upwards [hG,hD,hp] with p hg hd hprec
      refine hg.trans ?_
      have hD' : D p≤A*S := hd.trans hDS
      calc
        _≤4*(A*S+A*S)+6*(A*S)+W p+(A*S) :=
          add_le_add
            (add_le_add (add_le_add (mul_le_mul' le_rfl (add_le_add hIA hD')) (hMp p hprec)) le_rfl)
            hOne
        _=_ := by ring
    calc
      _≤∫⁻ p,15*(A*S)+W p ∂terminal C := lintegral_mono_ae hG'
      _=(15*(A*S))*2+(∫⁻ p,W p ∂terminal C) := by
        rw [lintegral_add_left measurable_const,lintegral_const,mass]
      _≤(15*(A*S))*2+2*(A*S) := add_le_add le_rfl
        (hW.trans (mul_le_mul' le_rfl (mul_le_mul' hP hKS)))
      _=2*(16*(A*S)) := by ring
      _≤_ := mul_le_mul' le_rfl h16

end
end ColdStartV13.V0808GainStarChargeScalars
#assert_standard_axioms ColdStartV13.V0808GainStarChargeScalars.terminal_pair_slack
