import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainGridOptionPrice
import ColdStartV13.V0808GainGridOptionEnergyBorel
import ColdStartV13.V0808GainGridSharpAbsorb
import ColdStartV13.V0808GainAvTail
import ColdStartV13.VisitTerminalAllMarkPolynomial
import ColdStartV13.VisitCoefficientNativeOmegaSum
import ColdStartV13.V0808OldBracketL1
import ColdStartV13.VisitInitialLengthAvPrimitive

/-! Exact coefficient-one signed final row, with the literal
chronological Hilbert q⁻¹¹ multiplier and both actual length laws.
The physical output `times true` is deliberately not in this theorem. -/
namespace ColdStartV13.V0808GainBookSignedAverage
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitGrid (Cube)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq clip_mem)
open ColdStartV13.VisitCoefficientOmegaResidual (supportP avg)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.V0808GainGridWideMark (energy pairTimes)
open ColdStartV13.V0808GainGridRefreshAnchor (zeroTime)
open ColdStartV13.V0808GainGridOptionOmega (poly)
open ColdStartV13.V0808GainGridOptionTerminal (terminalCap)
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem cap_le (C : Data d) : terminalCap C≤ENNReal.ofReal (C.q⁻¹^565) := by
  change VisitTerminalCrudeBill.localCap C .lag ≤ ENNReal.ofReal (C.q⁻¹^565)
  have hc := (VisitTerminalAllMarkPolynomial.individual C).1 .lag
  exact hc.trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_right₀ (le_trans (by norm_num) (VisitTerminalRoughLagPolynomial.qInv_ge_two C))
      (by decide : 560 ≤ 565)))

private theorem rough (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    ENNReal.ofReal (C.q⁻¹^11) * (2*ENNReal.ofReal ((base C)⁻¹^4)+4*terminalCap C*Data.excess Λ ν) ≤
    ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν) := by
  let b := C.q⁻¹
  let B := fun n : ℕ=>ENNReal.ofReal (b^n)
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hb0 : 0≤b := by linarith
  have hb1 : 1≤b := by linarith
  have mulB (n m : ℕ) : B n*B m=B (n+m) := by
    unfold B
    rw [←ENNReal.ofReal_mul (pow_nonneg hb0 _),←pow_add]
  have hbase : 1≤base C := by unfold base; exact one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hbasePos : 0<base C := zero_lt_one.trans_le hbase
  have hbase' : ENNReal.ofReal ((base C)⁻¹^4)≤1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (inv_nonneg.mpr hbasePos.le) ((inv_le_one₀ hbasePos).mpr hbase))
  have h2 : (2:ℝ≥0∞)≤B 1 := by
    simpa only [B,pow_one,ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal hb)
  have h4 : (4:ℝ≥0∞)≤B 2 := by
    simpa only [B,ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_le_ofReal ((by norm_num : (4:ℝ)≤2^2).trans (pow_le_pow_left₀ (by norm_num) hb 2)))
  have h₀ : 2*ENNReal.ofReal ((base C)⁻¹^4)≤B 1 :=
    (mul_le_mul' le_rfl hbase').trans ((mul_one _).trans_le h2)
  have h₁ : 4*terminalCap C≤B (2+565) :=
    (mul_le_mul' h4 (cap_le C)).trans_eq (mulB 2 565)
  have hbnd (j : ℕ) (hj : j≤660) : B j≤B 660 :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb1 hj)
  calc
    _≤B 11*(B 1+B (2+565)*Data.excess Λ ν) :=
      mul_le_mul_right (add_le_add h₀ (mul_le_mul_left h₁ _)) _
    _=B (11+1)+B (11+(2+565))*Data.excess Λ ν := by
      rw [mul_add,←mul_assoc,mulB,mulB]
    _≤B 660+B 660*Data.excess Λ ν := add_le_add (hbnd _ (by decide))
      (mul_le_mul_left (hbnd _ (by decide)) _)
    _=_ := by rw [mul_add,mul_one]

theorem actual :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (_cl : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H)
      (node : Cube C.p) (u : Icc (0:ℝ) 1),
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    ∀ (θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d)),
      (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) (some node)) x z) →
    let A := ENNReal.ofReal (C.q⁻¹^11)
    let P := A*(1+4*ENNReal.ofReal (poly C)*pricePolynomial C.q⁻¹)
    let Q := fun s p=>A*(∫⁻ x,energy C i a Λ ζ (some node) (zeroTime u) θ 1 s x (max 10 p) ∂Λ.fst)
    (∫⁻ s,∫⁻ p,Q (clipLen s) p ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      P*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos ∧
    (∫⁻ s,∫⁻ p,Q s p ∂bracketMeasure C.L ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
        ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos := by
  obtain ⟨Amin,hPrice⟩ := V0808GainGridOptionPrice.actual 4
  refine ⟨Amin,?_⟩
  intro d C hA step t ht cl Λ _ ν _ hKL Ipos ζ i a node u hr θ hθ A P Q
  let W := energy C i a Λ ζ (some node) (zeroTime u) θ 1
  let F := fun s=>∫⁻ p,Q (clipLen s) p ∂bracketMeasure C.L
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hW := V0808GainGridOptionEnergyBorel.actual C Λ i a ζ (some node) (zeroTime u) θ hθ
  have hQ : Measurable (fun sp : ℝ×ℝ=>Q (clipLen sp.1) sp.2) := by
    have h := hW.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    exact measurable_const.mul (h.lintegral_prod_right' (ν:=Λ.fst))
  have hF : Measurable F := hQ.lintegral_prod_right'
  obtain ⟨hO,hT⟩ := hPrice C hA step t ht cl Λ ν hKL Ipos ζ i a (some node) u θ hθ
  have hO₀ := V0808GainGridSharpAbsorb.actual C step Λ ν Ipos (avg C step Λ W) hO
  have hOeq : (∫⁻s,F s ∂survivalMeasure d step)=A*avg C step Λ W := by
    have hP₁ : F=fun s=>A*∫⁻ p,∫⁻ x,W (clipLen s) x (max 10 p) ∂Λ.fst ∂bracketMeasure C.L := by
      funext s
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hP₁]
    have hm := lintegral_const_mul' (μ:=survivalMeasure d step) A
      (fun s=>∫⁻ p,∫⁻ x,W (clipLen s) x (max 10 p) ∂Λ.fst ∂bracketMeasure C.L)
      (show A≠⊤ from ENNReal.ofReal_ne_top)
    rw [hm]
    exact congrArg (fun v : ℝ≥0∞=>A*v) (by
      simpa using VisitCoefficientNativeOmegaSum.sum_avg C step Λ (fun _ : Unit=>W) (fun _=>hW))
  have hΩ : (∫⁻s,F s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos := by
    rw [hOeq]
    exact (mul_le_mul_right hO₀ A).trans_eq (by
      change A*((1+4*ENNReal.ofReal (poly C)*pricePolynomial C.q⁻¹)*
        (ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos))=_
      dsimp only [P]
      ring)
  have hTail : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),
      F s≤ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν) := by
    apply ae_of_all
    intro s
    refine (lintegral_mono_ae (g:=fun _=>ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν)) ?_).trans_eq (by simp)
    filter_upwards [supportP C] with p hp
    dsimp only [Q]
    rw [max_eq_right hp.1.le]
    exact (mul_le_mul_right (hT (clipLen s) (clip_mem s) p hp.1.le (hp.2.trans (by linarith))) A).trans
      (rough C Λ ν)
  refine ⟨hΩ,?_⟩
  have hAv : (∫⁻ s,∫⁻ p,Q s p ∂bracketMeasure C.L ∂law d step)=∫⁻s,F s ∂law d step := by
    apply lintegral_congr_ae
    filter_upwards [VisitInitialLengthAvPrimitive.length_support d step] with s hs
    have hS : s∈Icc (0:ℝ) (1/16) := by simpa only [hi] using hs
    simp only [F,clip_eq hS]
  rw [hAv]
  exact V0808GainAvTail.actual C step Λ ν Ipos P (ENNReal.ofReal C.a) le_rfl F hF hΩ hTail

#assert_standard_axioms ColdStartV13.V0808GainBookSignedAverage.actual
end
end ColdStartV13.V0808GainBookSignedAverage
