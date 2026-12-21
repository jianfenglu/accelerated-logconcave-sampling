import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainIntegratedSignedOuter
import ColdStartV13.V0808GainStarChargeScalars
import ColdStartV13.VisitGeneralMixedNormalize
import ColdStartV13.VisitTerminalRoughLagPolynomial

/-! Scalar integration contract for V08.08. This layer knows nothing about a
physical frame, root/star witness, or either final endpoint theorem. -/
namespace ColdStartV13.V0808GainChronologicalMeasureContract
open Set MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open V0808GainIntegratedSignedOuter (WindowData)
open VisitGeneralMixedNormalize (price)
open OuterTableColumns (bracketMeasure)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "T" => ℝ×ℝ

theorem real_integral (μ : Measure ℝ) (f : ℝ→ℝ≥0∞)
    (mf : Measurable f) (hf : ∀ᵐp ∂μ,f p≠⊤) {B : ℝ≥0∞} (hB : B≠⊤)
    (hp : (∫⁻p,f p ∂μ)≤2*B) :
    Integrable (fun p=> (f p).toReal) μ ∧
      (∫p,(f p).toReal ∂μ)≤2*B.toReal := by
  have hReal (p : ℝ) : 0≤(f p).toReal := ENNReal.toReal_nonneg
  have he : (∫⁻p,ENNReal.ofReal (f p).toReal ∂μ)=∫⁻p,f p ∂μ :=
    lintegral_congr_ae (hf.mono (fun p hp=>ENNReal.ofReal_toReal hp))
  have hI : Integrable (fun p=>(f p).toReal) μ :=
    ⟨(ENNReal.measurable_toReal.comp mf).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hReal)).2
        (he.trans_lt (hp.trans_lt (lt_top_iff_ne_top.mpr
          (ENNReal.mul_ne_top (by norm_num) hB))))⟩
  refine ⟨hI,?_⟩
  have hP := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hB) hp
  rw [←he,←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hReal),
    ENNReal.toReal_ofReal (integral_nonneg hReal),ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hP
  exact hP

theorem epsilon_eq (C : Data d) :
    (2:ℝ)^(-4*(C.L:ℝ))=(Precision.ε₀ C.A C.k)^4 := by
  rw [Precision.ε₀_dyadic C.k16 (s:=C.s) rfl]
  change (2:ℝ)^(-4*(C.L:ℝ))=(((2:ℝ)^C.L)⁻¹)^4
  have he : (((2:ℝ)^C.L)⁻¹)=(2:ℝ)^(-(C.L:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]
  rw [he,←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)) (-(C.L:ℝ)) 4]
  ring_nf

set_option maxHeartbeats 1450000 in
/-- Exact two-charge join for either physical length law. The normal
charge assumptions mention only the displayed scalar integrals; they
are independent of the signed integrand and use the original rows. -/
theorem apply_bills (C : Data d) (k : ℕ)
    (μ : Measure ℝ) [SFinite μ] (hμ : μ univ≤1)
    (s : T→ℝ) (mS : Measurable s) (F G : T→ℝ≥0∞) (mF : Measurable F) (mG : Measurable G)
    (M I J PF PG : ℝ) (hM : 0≤M) (hI : 0≤I) (hJ : 0≤J) (hPF : 0≤PF) (hPG : 0≤PG) :
    let T₀ := M+I+Precision.ξ C.A C.k C.κ*J+(Precision.ε₀ C.A C.k)^2
    let B := C.q⁻¹^660*(1+I+J)
    let Cw := (10/9:ℝ)*(4*price k C.L (1/8) (1/2))*√(2:ℝ)
    let ρ := bracketMeasure C.L
    (∫⁻s,∫⁻p,F (s,p) ∂ρ ∂μ)≤ENNReal.ofReal ((C.a*PF)*T₀) →
    (∫⁻s,∫⁻p,G (s,p) ∂ρ ∂μ)≤ENNReal.ofReal (PG*T₀) →
    (∀ᵐ z ∂μ,WindowData C.L Cw s (fun q=>(F q).toReal) (fun q=>(G q).toReal)
      (fun _=>B) (fun _=>B) z) →
    Integrable s (μ.prod ρ) ∧
    (∫q,|s q| ∂μ.prod ρ)≤(Cw*Real.exp 3*√(PF+1)*√(PG+1))*√C.a*T₀ := by
  intro T₀ B Cw ρ hF hG hW
  have hξ : 0≤Precision.ξ C.A C.k C.κ := by unfold Precision.ξ; positivity
  have nT : 0≤T₀ := by unfold T₀; positivity
  have nq : 0≤C.q⁻¹ := (by norm_num : (0:ℝ)≤2).trans (VisitTerminalRoughLagPolynomial.qInv_ge_two C)
  have nB : 0≤B := by unfold B; positivity
  have nCw : 0≤Cw := by
    unfold Cw price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    positivity
  have hXF : (∫⁻s,∫⁻p,ENNReal.ofReal (F (s,p)).toReal ∂ρ ∂μ)≤
      ENNReal.ofReal ((C.a*PF)*T₀) :=
    (lintegral_mono (fun s=>lintegral_mono (fun p=>ENNReal.ofReal_toReal_le))).trans hF
  have hXG : (∫⁻s,∫⁻p,ENNReal.ofReal (G (s,p)).toReal ∂ρ ∂μ)≤
      ENNReal.ofReal (PG*T₀) :=
    (lintegral_mono (fun s=>lintegral_mono (fun p=>ENNReal.ofReal_toReal_le))).trans hG
  have hB : (∫⁻ _ : ℝ,ENNReal.ofReal B ∂μ)≤ENNReal.ofReal B := by
    rw [lintegral_const]
    exact (mul_le_mul' le_rfl hμ).trans_eq (mul_one _)
  obtain ⟨hi,_,_,hp⟩ := V0808GainIntegratedSignedOuter.actual μ C.L C.pars.2.2 nCw
    s (fun q=>(F q).toReal) (fun q=>(G q).toReal) mS (ENNReal.measurable_toReal.comp mF)
    (ENNReal.measurable_toReal.comp mG) (fun _=>ENNReal.toReal_nonneg)
    (fun _=>ENNReal.toReal_nonneg) (fun _=>B) (fun _=>B) measurable_const measurable_const
    (fun _=>nB) (fun _=>nB) (mul_nonneg (mul_nonneg C.pars.1.le hPF) nT) (mul_nonneg hPG nT) nB nB hXF hXG hB hB hW
  exact ⟨hi,hp.trans (V0808GainStarChargeScalars.compensated C Cw I J M PF PG
    ((C.a*PF)*T₀) (PG*T₀) B B nCw hI hJ hM hPF hPG le_rfl le_rfl le_rfl le_rfl)⟩

end
end ColdStartV13.V0808GainChronologicalMeasureContract
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMeasureContract.real_integral
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMeasureContract.epsilon_eq
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMeasureContract.apply_bills
