import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainAvTail
import ColdStartV13.V0808GainTableRough
import ColdStartV13.VisitCoefficientNativeOmegaTonelli
import ColdStartV13.VisitCoefficientPrecisionCeiling

/-! Preserve the separate powers of a in the two gain squares. The
score cost uses the original t_j² ΩK_j≤M, not the whole-table price.
The Av cutoff and remainder are taken in the exact same function
of the physical sampled length. -/
namespace ColdStartV13.V0808GainSquareBills
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitCoefficientOmegaPrice (table)
open ColdStartV13.V0808GainAvTail (bill)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def τ (C : Data d) (t : ℝ) (j : C.Idx) : ℝ :=
  j.elim t (ClockScheduledTableAddresses.time C.p C.H)

theorem τ_mem (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (j : C.Idx) :
    τ C t j∈Icc (0:ℝ) (1/2) := by
  cases j with
  | none => exact ht
  | some j =>
    cases j with
    | none =>
      change (1/2:ℝ)∈Icc 0 (1/2)
      exact ⟨by norm_num,le_rfl⟩
    | some a =>
      have h := QuadratureError.node_mem_unitInterval ((2^C.p)^2) a.1.val
      change (Quadrature.node ((2^C.p)^2) a.1.val / 2)∈Icc (0:ℝ) (1/2)
      exact ⟨by linarith [h.1],by linarith [h.2]⟩

def P (C : Data d) : ℝ≥0∞ := ENNReal.ofReal (C.q⁻¹^100)*Data.pricePolynomial C.q⁻¹+1
def A (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (cutoffConstant C.L)*P C+V0808GainTailNumerics.coeff C

theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (j : C.Idx) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (W K : ℝ→ℝ≥0∞) (hW : Measurable W) (hK : Measurable K)
    (hPointW : ∀ ℓ∈Icc (0:ℝ) (1/16),W ℓ≤ENNReal.ofReal (C.q⁻¹^100*C.a)*table C ht u Λ ζ ℓ)
    (hPointK : ∀ ℓ∈Icc (0:ℝ) (1/16),K ℓ=ENNReal.ofReal ((τ C t j)^2)*C.Z ht u Λ ζ j ℓ) :
    let T := bill C step Λ ν Ipos
    (∫⁻ ℓ,W ℓ ∂survivalMeasure d step)≤P C*ENNReal.ofReal C.a*T ∧
    (∫⁻ ℓ,K ℓ ∂survivalMeasure d step)≤P C*1*T ∧
    (∫⁻ ℓ,W ℓ ∂law d step)≤A C*ENNReal.ofReal C.a*T ∧
    (∫⁻ ℓ,K ℓ ∂law d step)≤A C*1*T := by
  intro T
  let Q := C.q⁻¹
  let R := Data.excess Λ ν
  let B := ENNReal.ofReal (Q^100*C.a)
  let F := ENNReal.ofReal ((τ C t j)^2)
  let Ω := survivalMeasure d step
  have hq : 2≤Q := V0808GainTailNumerics.two_le C
  have hq₁ : 1≤Q := (by norm_num : (1:ℝ)≤2).trans hq
  have hq₀ : 0≤Q := zero_le_one.trans hq₁
  have hSupp := VisitCoefficientNativeOmegaTonelli.survival_support d step
  have hP₁ : 1≤P C := by unfold P; exact self_le_add_left _ _
  have hP : ENNReal.ofReal (Q^100)*Data.pricePolynomial Q≤P C := by
    unfold P;exact self_le_add_right _ _
  have hΩW : (∫⁻ ℓ,W ℓ ∂Ω)≤P C*ENNReal.ofReal C.a*T := by
    calc
      _ ≤ ∫⁻ ℓ,B*table C ht u Λ ζ ℓ ∂Ω :=
        lintegral_mono_ae (hSupp.mono fun ℓ h=>hPointW ℓ h)
      _=B*(∫⁻ ℓ,table C ht u Λ ζ ℓ ∂Ω) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _≤B*(Data.pricePolynomial Q*T) :=
        mul_le_mul' le_rfl (C.eq_table_price step ht u Λ ν hKL ζ Ipos)
      _=(ENNReal.ofReal (Q^100)*Data.pricePolynomial Q)*ENNReal.ofReal C.a*T := by
        rw [show B=ENNReal.ofReal (Q^100)*ENNReal.ofReal C.a from ENNReal.ofReal_mul (pow_nonneg hq₀ _)]
        ring
      _≤_ := mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
  have hΩK : (∫⁻ ℓ,K ℓ ∂Ω)≤P C*1*T := by
    have hMax : F*(∫⁻ ℓ,C.Z ht u Λ ζ j ℓ ∂Ω)≤C.maximum step Λ :=
      (le_iSup (fun k : C.Idx=>ENNReal.ofReal ((τ C t k)^2)*
        (∫⁻ ℓ,C.Z ht u Λ ζ k ℓ ∂Ω)) j).trans
        ((le_iSup (fun ζ' : Reduction C.p C.H=>C.localMaximum step ht u Λ ζ') ζ).trans
        ((le_iSup (fun v : C.ClockChoice=>⨆ ζ' : Reduction C.p C.H,C.localMaximum step ht v Λ ζ') u).trans
        (le_iSup (fun t' : Icc (0:ℝ) (1/2)=>⨆ v : C.ClockChoice,
          ⨆ ζ' : Reduction C.p C.H,C.localMaximum step t'.property v Λ ζ') ⟨t,ht⟩)))
    have hMT : C.maximum step Λ≤T := by
      unfold T bill
      calc
        C.maximum step Λ ≤ C.maximum step Λ+Ipos := self_le_add_right _ _
        _ ≤ C.maximum step Λ+Ipos+
            ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν := self_le_add_right _ _
        _ ≤ _ := self_le_add_right _ _
    calc
      _ = ∫⁻ ℓ,F*C.Z ht u Λ ζ j ℓ ∂Ω :=
        lintegral_congr_ae (hSupp.mono fun ℓ h=>hPointK ℓ h)
      _ = F*(∫⁻ ℓ,C.Z ht u Λ ζ j ℓ ∂Ω) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ C.maximum step Λ := hMax
      _ ≤ T := hMT
      _ ≤ _ := by rw [mul_one];exact le_mul_of_one_le_left' hP₁
  have hF : F≤1 := by
    have hτ := τ_mem C ht j
    exact ENNReal.ofReal_le_one.mpr (by nlinarith [hτ.1,hτ.2,mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2)])
  have hTailW : ∀ᵐ ℓ ∂volume.restrict (Ioo (0:ℝ) hi),
      W ℓ≤ENNReal.ofReal (Q^660)*(1+R) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ℓ h
    have hb : B≤ENNReal.ofReal (Q^100) :=
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (pow_nonneg hq₀ _) C.pars.2.1)
    calc
      _≤B*table C ht u Λ ζ ℓ := hPointW ℓ ⟨h.1.le,h.2.le⟩
      _≤ENNReal.ofReal (Q^100)*(ENNReal.ofReal (Q^60)*R) :=
        mul_le_mul' hb (V0808GainTableRough.actual C ht u Λ ν hKL ζ ℓ)
      _=ENNReal.ofReal (Q^160)*R := by
        rw [←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hq₀ _),←pow_add]
      _≤_ := mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hq₁ (by decide))) (self_le_add_left _ _)
  have hTailK : ∀ᵐ ℓ ∂volume.restrict (Ioo (0:ℝ) hi),
      K ℓ≤ENNReal.ofReal (Q^660)*(1+R) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ℓ h
    have hb : 5*C.a*VisitCoefficientPrecisionCeiling.cap C≤Q^13 := by
      unfold VisitCoefficientPrecisionCeiling.cap
      change 5*C.a*(120*Q^3)≤_
      have hh : (600:ℝ)≤Q^10 :=
        (by norm_num : (600:ℝ)≤2^10).trans (pow_le_pow_left₀ (by norm_num) hq _)
      calc
        _≤5*1*(120*Q^3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C.pars.2.1 (by norm_num)) (by positivity)
        _≤Q^10*Q^3 := by rw [show 5*1*(120*Q^3)=600*Q^3 by ring]
                         exact mul_le_mul_of_nonneg_right hh (pow_nonneg hq₀ _)
        _=Q^13 := by ring
    calc
      _= F*C.Z ht u Λ ζ j ℓ := hPointK ℓ ⟨h.1.le,h.2.le⟩
      _≤1*(ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*R) :=
        mul_le_mul' hF (V0808GainTableRowFinite.row C ht u Λ ν hKL ζ j ℓ)
      _≤ENNReal.ofReal (Q^13)*R := by rw [one_mul];exact mul_le_mul' (ENNReal.ofReal_le_ofReal hb) le_rfl
      _≤_ := mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hq₁ (by decide))) (self_le_add_left _ _)
  exact ⟨hΩW,hΩK,
    V0808GainAvTail.actual C step Λ ν Ipos (P C) (ENNReal.ofReal C.a) le_rfl W hW hΩW hTailW,
    V0808GainAvTail.actual C step Λ ν Ipos (P C) 1 (ENNReal.ofReal_le_one.mpr C.pars.2.1) K hK hΩK hTailK⟩

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainSquareBills.actual
end
end ColdStartV13.V0808GainSquareBills
