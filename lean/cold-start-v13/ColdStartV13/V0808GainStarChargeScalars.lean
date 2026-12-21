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

def terminal (C : Data d) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc (endPoint C.L) (endPoint C.L+2))

theorem mass (C : Data d) : terminal C univ=2 := by
  rw [terminal,Measure.restrict_apply_univ,Real.volume_Ioc,
    show endPoint (C.L:ℝ)+2-endPoint (C.L:ℝ)=2 by ring,ENNReal.ofReal_ofNat]

/-- The genuinely integrated B2 endpoint cost is used once. Do not
assign it a pointwise upper bound or reselect the high-side law. -/
theorem terminal_pair (C : Data d) (F G D W : ℝ→ℝ≥0∞) (I K : ℝ≥0∞)
    (hF : ∀ᵐ p ∂terminal C,
      F p≤3*(ENNReal.ofReal (C.q⁻¹^577)*(1+K)))
    (hD : ∀ᵐ p ∂terminal C,D p≤ENNReal.ofReal (C.q⁻¹^577)*(1+K))
    (hG : ∀ᵐ p ∂terminal C,
      G p≤4*(I+D p)+(2*ENNReal.ofReal C.a)*(ENNReal.ofReal (3*p)*K)+W p)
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
  have h15 : 15*(A*S)≤B := by
    have h16 : (16:ℝ)≤q^4 := (by norm_num : (16:ℝ)=2^4).le.trans
      (pow_le_pow_left₀ (by norm_num) hq₂ 4)
    have he : (16:ℝ)*q^577≤q^660 := calc
      _≤q^4*q^577 := mul_le_mul_of_nonneg_right h16 (pow_nonneg hq₀ _)
      _=q^(4+577) := (pow_add _ _ _).symm
      _≤_ := pow_le_pow_right₀ hq₁ (by decide)
    have he' : 16*A≤ENNReal.ofReal (q^660) := by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]
      exact ENNReal.ofReal_le_ofReal he
    calc
      _≤16*(A*S) := mul_le_mul' (by norm_num) le_rfl
      _=(16*A)*S := (mul_assoc _ _ _).symm
      _≤_ := mul_le_mul' he' le_rfl
  constructor
  · have hF' : ∀ᵐ p ∂terminal C,F p≤B := hF.mono (fun p hp=>
      hp.trans ((mul_le_mul' (by norm_num : (3:ℝ≥0∞)≤15) hDS).trans h15))
    calc
      _≤∫⁻ _ : ℝ,B ∂terminal C := lintegral_mono_ae hF'
      _=_ := by rw [lintegral_const,mass,mul_comm]
  · have hG' : ∀ᵐ p ∂terminal C,G p≤14*(A*S)+W p := by
      filter_upwards [hG,hD,hp] with p hg hd hprec
      refine hg.trans ?_
      have hD' : D p≤A*S := hd.trans hDS
      calc
        _≤4*(A*S+A*S)+6*(A*S)+W p :=
          add_le_add (add_le_add (mul_le_mul' le_rfl (add_le_add hIA hD')) (hMp p hprec)) le_rfl
        _=_ := by ring
    calc
      _≤∫⁻ p,14*(A*S)+W p ∂terminal C := lintegral_mono_ae hG'
      _=(14*(A*S))*2+(∫⁻ p,W p ∂terminal C) := by
        rw [lintegral_add_left measurable_const,lintegral_const,mass]
      _≤(14*(A*S))*2+2*(A*S) := add_le_add le_rfl
        (hW.trans (mul_le_mul' le_rfl (mul_le_mul' hP hKS)))
      _=2*(15*(A*S)) := by ring
      _≤_ := mul_le_mul' le_rfl h15

/-- The same terminal charge works under either actual outer measure,
including the survival measure (whose mass is only ≤1). -/
theorem lift_tail {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (hm : μ univ≤1) (B : ℝ≥0∞) (V : Z→ℝ≥0∞) (h : ∀ᵐ z ∂μ,V z≤B) :
    (∫⁻ z,V z ∂μ)≤B :=
  (lintegral_mono_ae h).trans
    ((lintegral_const B).le.trans ((mul_le_mul' (le_rfl : B≤B) hm).trans_eq (mul_one _)))

/-- Suppressing the terminal strip at the manuscript's actual precision
does not require an extra q-power or an a/ξ estimate. -/
theorem terminal_loss (C : Data d) (I K M : ℝ)
    (hI : 0≤I) (hK : 0≤K) (hM : 0≤M) :
    (2*exp (1-100*(C.L:ℝ)))*(C.q⁻¹^660*(1+I+K))≤
      C.a*(M+I+Precision.ξ C.A C.k C.κ*K+(Precision.ε₀ C.A C.k)^2) := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hL : (1:ℝ)≤C.L := by exact_mod_cast C.pars.2.2
  have hS : 0≤1+I+K := by positivity
  have hQ : C.q⁻¹^660 ≤ (2:ℝ)^(19*(C.L:ℝ)) := by
    have he : ((19*C.L:ℕ):ℝ)=19*(C.L:ℝ) := by push_cast; rfl
    rw [←he,Real.rpow_natCast]
    exact V0808GainTailNumerics.qInv_pow_le (s:=C.s) rfl hA C.cut (by decide)
  have hQ' : C.q⁻¹^660 ≤ (2:ℝ)^(20*(C.L:ℝ)) :=
    hQ.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL]))
  have hE : (2:ℝ)^(-4*(C.L:ℝ))=(Precision.ε₀ C.A C.k)^4 := by
    rw [Precision.ε₀_dyadic C.k16 (s:=C.s) rfl]
    change (2:ℝ)^(-4*(C.L:ℝ))=(((2:ℝ)^C.L)⁻¹)^4
    have he : (((2:ℝ)^C.L)⁻¹)=(2:ℝ)^(-(C.L:ℝ)) := by
      rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]
    rw [he,←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)) (-(C.L:ℝ)) 4]
    ring_nf
  have h₀ := VisitMixedBracketTail.shifted_loss hL hS (mul_le_mul_of_nonneg_right hQ' hS)
  rw [hE] at h₀
  exact h₀.trans (V0808GainTailNumerics.scheduled_slack hA C.cut (s:=C.s) rfl C.pars.2.2
    (zero_le_one.trans C.hk) hI hK hM (V0808GainTailNumerics.steps_growth C))

/-- Price the normal upper squares using the original old Fisher, paid
position defect, actual curvature and exact integrated B2. Keeping these
separate prevents the rough terminal estimate leaking into the bracket. -/
theorem regular_upper {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (ρ : Measure ℝ)
    (hμ : μ univ≤1) (hρ : ρ univ≤1)
    (G D R W : Z×ℝ→ℝ≥0∞) (I PD PR PW : ℝ≥0∞)
    (mD : Measurable D) (mR : Measurable R) (mW : Measurable W)
    (hG : ∀ᵐ z ∂μ,∀ᵐ p ∂ρ,G (z,p)≤4*(I+D (z,p))+2*R (z,p)+W (z,p))
    (hD : (∫⁻ z,∫⁻ p,D (z,p) ∂ρ ∂μ)≤PD)
    (hR : (∫⁻ z,∫⁻ p,R (z,p) ∂ρ ∂μ)≤PR)
    (hW : (∫⁻ z,∫⁻ p,W (z,p) ∂ρ ∂μ)≤PW)
    [SFinite ρ] :
    (∫⁻ z,∫⁻ p,G (z,p) ∂ρ ∂μ)≤4*(I+PD)+2*PR+PW := by
  let PD₀ : Z→ℝ≥0∞ := fun z=>∫⁻ p,D (z,p) ∂ρ
  let PR₀ : Z→ℝ≥0∞ := fun z=>∫⁻ p,R (z,p) ∂ρ
  let PW₀ : Z→ℝ≥0∞ := fun z=>∫⁻ p,W (z,p) ∂ρ
  have dM : Measurable PD₀ := mD.lintegral_prod_right'
  have rM : Measurable PR₀ := mR.lintegral_prod_right'
  have wM : Measurable PW₀ := mW.lintegral_prod_right'
  have hPt : ∀ᵐ z ∂μ,(∫⁻ p,G (z,p) ∂ρ)≤4*(I+PD₀ z)+2*PR₀ z+PW₀ z := by
    filter_upwards [hG] with z hz
    have m (f : Z×ℝ→ℝ≥0∞) (mf : Measurable f) : Measurable (fun p=>f (z,p)) :=
      mf.comp (measurable_const.prodMk measurable_id)
    calc
      _≤∫⁻ p,4*(I+D (z,p))+2*R (z,p)+W (z,p) ∂ρ := lintegral_mono_ae hz
      _=4*(I*ρ univ+PD₀ z)+2*PR₀ z+PW₀ z := by
        have m₂ : Measurable (fun p : ℝ=>(2:ℝ≥0∞)*R (z,p)) :=
          measurable_const.mul (m R mR)
        rw [lintegral_add_right (fun p=>4*(I+D (z,p))+2*R (z,p)) (m W mW),
          lintegral_add_right (fun p=>4*(I+D (z,p))) m₂,
          lintegral_const_mul' (4:ℝ≥0∞) (fun p : ℝ=>I+D (z,p)) (by norm_num),
          lintegral_const_mul' (2:ℝ≥0∞) (fun p : ℝ=>R (z,p)) (by norm_num),
          lintegral_add_left measurable_const,lintegral_const]
      _≤_ := add_le_add (add_le_add (mul_le_mul' le_rfl
        (add_le_add ((mul_le_mul' le_rfl hρ).trans_eq (mul_one _)) le_rfl)) le_rfl) le_rfl
  calc
    _≤∫⁻ z,4*(I+PD₀ z)+2*PR₀ z+PW₀ z ∂μ := lintegral_mono_ae hPt
    _=4*(I*μ univ+(∫⁻ z,PD₀ z ∂μ))+2*(∫⁻ z,PR₀ z ∂μ)+(∫⁻ z,PW₀ z ∂μ) := by
      have m₂ : Measurable (fun z : Z=>(2:ℝ≥0∞)*PR₀ z) := measurable_const.mul rM
      rw [lintegral_add_right (fun z=>4*(I+PD₀ z)+2*PR₀ z) wM,
        lintegral_add_right (fun z=>4*(I+PD₀ z)) m₂,
        lintegral_const_mul' (4:ℝ≥0∞) (fun z : Z=>I+PD₀ z) (by norm_num),
        lintegral_const_mul' (2:ℝ≥0∞) PR₀ (by norm_num),
        lintegral_add_left measurable_const,lintegral_const]
    _≤_ := add_le_add (add_le_add (mul_le_mul' le_rfl
      (add_le_add ((mul_le_mul' le_rfl hμ).trans_eq (mul_one _)) hD))
      (mul_le_mul' le_rfl hR)) hW

/-- The outer signed price closes simultaneously with its terminal
compensation. Use PF/PG from the actual normal Ω or Av estimates, not
coefficients evaluated on a different phase. -/
theorem compensated (C : Data d) (B I K M PF PG XF XG YF YG : ℝ)
    (hB : 0≤B) (hI : 0≤I) (hK : 0≤K) (hM : 0≤M) (hPF : 0≤PF) (hPG : 0≤PG) :
    let T := M+I+Precision.ξ C.A C.k C.κ*K+(Precision.ε₀ C.A C.k)^2
    XF≤(C.a*PF)*T → XG≤PG*T →
    YF≤C.q⁻¹^660*(1+I+K) → YG≤C.q⁻¹^660*(1+I+K) →
    V0808GainIntegratedSignedOuter.Price C.L B XF XG YF YG≤
      (B*exp 3*√(PF+1)*√(PG+1))*√C.a*T := by
  intro T hF hG hYF hYG
  have hδ : 0≤2*exp (1-100*(C.L:ℝ)) := by positivity
  have hT : 0≤T := by
    dsimp only [T]
    positivity [show 0≤Precision.ξ C.A C.k C.κ by unfold Precision.ξ; positivity]
  have hLoss := terminal_loss C I K M hI hK hM
  have hLF := (mul_le_mul_of_nonneg_left hYF hδ).trans hLoss
  have hLG := (mul_le_mul_of_nonneg_left hYG hδ).trans hLoss
  have hFam : XF+2*exp (1-100*(C.L:ℝ))*YF≤(C.a*(PF+1))*T :=
    (add_le_add hF hLF).trans_eq (by ring)
  have hGam : XG+2*exp (1-100*(C.L:ℝ))*YG≤(PG+1)*T :=
    (add_le_add hG (hLG.trans (mul_le_of_le_one_left hT C.pars.2.1))).trans_eq (by ring)
  exact V0808GainIntegratedSignedOuter.price_bound C.L B C.a T XF XG YF YG (PF+1) (PG+1)
    hB C.pars.1.le hT (by positivity) (by positivity) hFam hGam

end
end ColdStartV13.V0808GainStarChargeScalars
#assert_standard_axioms ColdStartV13.V0808GainStarChargeScalars.terminal_pair
#assert_standard_axioms ColdStartV13.V0808GainStarChargeScalars.terminal_loss
#assert_standard_axioms ColdStartV13.V0808GainStarChargeScalars.regular_upper
#assert_standard_axioms ColdStartV13.V0808GainStarChargeScalars.compensated
