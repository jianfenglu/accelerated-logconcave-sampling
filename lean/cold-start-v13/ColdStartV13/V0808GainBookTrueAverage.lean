import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookTrueBank
import ColdStartV13.V0808GainAvTail
import ColdStartV13.V0808OldBracketL1
import ColdStartV13.VisitInitialLengthAvPrimitive

/-! Both budgets for the original true predecessor/initial root bank.
The ENNReal measurable extension in length is removed on the
actual sampled support. The original p⋆+6 cap is strong enough to
pay the complete chronological q⁻¹¹ Hilbert factor before Av transfer. -/
namespace ColdStartV13.V0808GainBookTrueAverage
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_mem clip_eq)
open ColdStartV13.VisitCoefficientOmegaResidual (supportP)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.V0808GainBookTrueBank (S row row_meas)
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem height (C : Data d) : C.H=C.H-1+1 := by
  have := C.k16
  change C.k/2=C.k/2-1+1
  omega

def qPrice (C : Data d) := ENNReal.ofReal (C.q⁻¹^11)

theorem measurable_bank (C : Data d) (u : C.ClockChoice) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) :
    Measurable (fun sp : ℝ×ℝ=>S C (height C) u t Λ ζ (clipLen sp.1) (max 10 sp.2)) := by
  let H := height C
  apply Finset.measurable_sum
  intro j hj
  have h :=
    (row_meas C H u ht Λ ζ j).comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  exact h.lintegral_prod_right' (ν:=Λ.fst)

/-- The exact native true-root/ancestor aggregate has both original
length laws after multiplying by the actual chronological scale majorant. -/
theorem actual :
    ∃ Amin : ℕ,∀ (d : ℕ) (C : Data d),Amin≤C.A →
    ∀ (u : C.ClockChoice) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    let W := fun s p=>qPrice C*S C (height C) u t Λ ζ s (max 10 p)
    let P := qPrice C*VisitTerminalAllMarkOmega.charge C.q
    (∫⁻s,∫⁻p,W (clipLen s) p ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      P*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos ∧
    (∫⁻s,∫⁻p,W s p ∂bracketMeasure C.L ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
        ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos := by
  obtain ⟨AΩ,hΩ⟩ := V0808GainBookTrueBank.omega
  obtain ⟨AT,hT⟩ := V0808GainBookTrueBank.terminal
  refine ⟨max AΩ AT,?_⟩
  intro d C hA u t ht step Λ _ ν _ hKL Ipos ζ W P
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  let F := fun s=>∫⁻p,W (clipLen s) p ∂bracketMeasure C.L
  have hW : Measurable (fun sp : ℝ×ℝ=>W (clipLen sp.1) sp.2) :=
    measurable_const.mul (measurable_bank C u ht Λ ζ)
  have hF : Measurable F := hW.lintegral_prod_right'
  have hRaw := hΩ d C ((le_max_left AΩ AT).trans hA) u ht step Λ ν hKL Ipos ζ
  have hAll : (∫⁻s,F s ∂survivalMeasure d step)≤
      P*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos := by
    have hf : F=fun s=>qPrice C*∫⁻p,
      S C (height C) u t Λ ζ (clipLen s) (max 10 p) ∂bracketMeasure C.L := by
      funext s
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hf]
    change (∫⁻s,qPrice C*(∫⁻p,S C (height C) u t Λ ζ (clipLen s) (max 10 p)
      ∂bracketMeasure C.L) ∂survivalMeasure d step)≤_
    have hPriceTop : qPrice C≠⊤ := ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' (qPrice C) _ hPriceTop]
    exact (mul_le_mul_of_nonneg_left hRaw (zero_le : 0≤qPrice C)).trans_eq (by
      change qPrice C*(VisitTerminalAllMarkOmega.charge C.q*ENNReal.ofReal C.a*
        V0808GainAvTail.bill C step Λ ν Ipos)=_
      dsimp only [P]
      ring)
  have hTail : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),
      F s≤ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν) := by
    apply ae_of_all
    intro s
    refine (lintegral_mono_ae (g:=fun _=>ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν)) ?_).trans_eq (by simp)
    filter_upwards [supportP C] with p hp
    have h := hT d C ((le_max_right AΩ AT).trans hA) u ht Λ ν hKL ζ
      (clip_mem s) hp.1.le (hp.2.trans (by linarith))
    dsimp only [W]
    rw [max_eq_right hp.1.le]
    refine (mul_le_mul_of_nonneg_left h (zero_le : 0≤qPrice C)).trans ?_
    have hq : 2≤C.q⁻¹ := VisitTerminalRoughLagPolynomial.qInv_ge_two C
    unfold qPrice
    rw [←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg (by linarith : 0≤C.q⁻¹) _),←pow_add]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_right₀ (by linarith : 1≤C.q⁻¹) (by decide : 11+567≤660))) zero_le
  refine ⟨hAll,?_⟩
  have hMatch : (∫⁻s,∫⁻p,W s p ∂bracketMeasure C.L ∂law d step)=
      ∫⁻s,F s ∂law d step := by
    apply lintegral_congr_ae
    filter_upwards [VisitInitialLengthAvPrimitive.length_support d step] with s hs
    have hS : s∈Icc (0:ℝ) (1/16) := by simpa only [hi] using hs
    simp only [F,clip_eq hS]
  rw [hMatch]
  exact V0808GainAvTail.actual C step Λ ν Ipos P (ENNReal.ofReal C.a) le_rfl F hF hAll hTail

#assert_standard_axioms ColdStartV13.V0808GainBookTrueAverage.actual
end
end ColdStartV13.V0808GainBookTrueAverage
