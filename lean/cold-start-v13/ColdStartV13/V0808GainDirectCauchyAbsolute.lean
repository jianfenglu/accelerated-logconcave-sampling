import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRawCosts
import ColdStartV13.V0808GainDirectNorm
import ColdStartV13.V0808GainDirectCauchy

/-! The same original direct Hessian Cauchy–Schwarz price *before*
any signed average. Keeping this absolute product payment provides
Bochner integrability for the chronological derivative Fubini. -/
namespace ColdStartV13.V0808GainDirectCauchyAbsolute
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.V0808GainRawKernel (Param β e)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.V0808GainRawJoint (Tape)
open ColdStartV13.V0808GainRawCosts (average)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open private energy from ColdStartV13.V0808GainDirectCauchy
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) (νlen : Measure ℝ) [SFinite νlen]
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (B : Tape C→X→L[ℝ]X) (Z V : Tape C→X) (hB : Measurable B)
    (hZ : Measurable Z) (hV : Measurable V) (hNorm : ∀ y,‖B y‖≤Real.sqrt C.a)
    (N T : ℝ≥0∞) (hN : N≠⊤) (hT : T≠⊤)
    (hW : (∫⁻ s,average C Λ ζ (fun y=>ENNReal.ofReal (‖V y‖^2)) s ∂νlen)≤N*T)
    (hK : (∫⁻ s,average C Λ ζ (fun y=>ENNReal.ofReal (‖B y (Z y)‖^2)) s ∂νlen)≤N*T) :
    let F := fun y=>⟪B y (Z y),B y (V y)⟫_ℝ
    (∫⁻ s,average C Λ ζ (fun y=>ENNReal.ofReal |F y|) s ∂νlen)≤
      ENNReal.ofReal (N.toReal*Real.sqrt C.a*T.toReal) := by
  intro F
  obtain ⟨μ,_,hLaw⟩ := V0808GainRawJoint.actual C νlen Λ ζ
  have hEval : Continuous (fun y : (X→L[ℝ]X) × X => y.1 y.2) :=
    continuous_fst.clm_apply continuous_snd
  have hBZ : Measurable (fun y => B y (Z y)) := hEval.measurable.comp (hB.prodMk hZ)
  have hBV : Measurable (fun y => B y (V y)) := hEval.measurable.comp (hB.prodMk hV)
  have hf : Measurable F := (show Continuous (fun y : X × X => ⟪y.1,y.2⟫_ℝ) from
    continuous_inner).measurable.comp (hBZ.prodMk hBV)
  have hVL := hLaw (fun y=>ENNReal.ofReal (‖V y‖^2)) (hV.norm.pow_const 2).ennreal_ofReal
  have hZL := hLaw (fun y=>ENNReal.ofReal (‖B y (Z y)‖^2)) (hBZ.norm.pow_const 2).ennreal_ofReal
  have hWμ : (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂μ)≤N*T := hVL.trans_le hW
  have hKμ : (∫⁻ y,ENNReal.ofReal (‖B y (Z y)‖^2) ∂μ)≤N*T := hZL.trans_le hK
  have hNT := ENNReal.mul_ne_top hN hT
  obtain ⟨hVm,hVE⟩ := energy μ V hV (ne_top_of_le_ne_top hNT hWμ)
  obtain ⟨hKm,hKE⟩ := energy μ (fun y=>B y (Z y)) hBZ (ne_top_of_le_ne_top hNT hKμ)
  have hVW : (∫ y,‖V y‖^2 ∂μ)≤N.toReal*T.toReal := by
    rw [hVE,←ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hNT hWμ
  have hZW : (∫ y,‖B y (Z y)‖^2 ∂μ)≤N.toReal*(T.toReal+0) := by
    rw [hKE,add_zero,←ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hNT hKμ
  obtain ⟨hFi,hBound⟩ := V0808GainDirectNorm.direct μ B Z V C.pars.1.le
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (le_refl (0:ℝ)) (ae_of_all _ hNorm)
    hf.aestronglyMeasurable hVm hKm hVW hZW
  exact (hLaw (fun y=>ENNReal.ofReal |F y|) ((continuous_abs.measurable.comp hf).ennreal_ofReal)).ge.trans
      ((ofReal_integral_eq_lintegral_ofReal hFi.abs (ae_of_all _ (fun _=>abs_nonneg _))).ge.trans
        (ENNReal.ofReal_le_ofReal (by simpa only [add_zero] using hBound)))

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainDirectCauchyAbsolute.actual
end
end ColdStartV13.V0808GainDirectCauchyAbsolute
