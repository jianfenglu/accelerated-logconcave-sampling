import ColdStartV13.V0808GainGridRootNumericalOrigin
import ColdStartV13.VisitTerminalPhysicalPointwise
import ColdStartV13.VisitTerminalRoughLagPolynomial

/-! The same original root on fixed physical length and precision.  The
zero and ordinary coefficient cases use the same retained law; the length
distribution and physical Book-to-Hilbert identification are separate. -/
namespace ColdStartV13.V0808GainGridRootFixedAv
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitTerminalCrudeBill (initCap deltaCap)
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => V (Fin d)

/-- The numerical original zero coefficient for both root fields, against
exactly the physical input position marginal, with its dyadic anchor. -/
theorem zero_anchor :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (_i : Root C.p) (_a : Prefix C.p C.H) {t p : ℝ},
        t∈Icc (0:ℝ) (1/2) → 10≤p →
      ∀ (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p C.H),
        (∫⁻ x,scoreEnergy C t Λ ζ 0 x p ∂Λ.fst)≤ENNReal.ofReal ((base C)⁻¹^4) ∧
        (∫⁻ x,deltaEnergy C t Λ ζ 0 x p ∂Λ.fst)≤ENNReal.ofReal ((base C)⁻¹^4) := by
  obtain ⟨J,hJ⟩:=V0808GainGridRootNumericalOrigin.Fit.zero_origin
  refine ⟨max 6602 (2*(J+3)+1),?_⟩
  intro d C hA i a t p ht hp Λ _ ζ
  have hN:=V0808GainGridRootNumericalOrigin.native C i a J
    ((le_max_left _ _).trans hA) ((le_max_right _ _).trans hA)
  have h x := hJ C hN i a ht Λ ζ x p hp
  constructor
  · exact (lintegral_mono (g:=fun _=>ENNReal.ofReal ((base C)⁻¹^4))
      (fun x=>(h x).1)).trans_eq (by simp)
  · exact (lintegral_mono (g:=fun _=>ENNReal.ofReal ((base C)⁻¹^4))
      (fun x=>(h x).2)).trans_eq (by simp)

/-- The exact original two row coefficients, retaining the sharp dyadic
zero bill and the fixed-length (4s^2) prefactor. -/
theorem fixed :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
        (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
        (ν : Measure (V (Fin d))) [IsProbabilityMeasure ν],
        klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤ →
      ∀ (ζ : Reduction C.p C.H) {t s p : ℝ},
        t∈Icc (0:ℝ) (1/2) → s∈Icc (0:ℝ) (1/16) → 10≤p → p≤endPoint C.L+6 →
        (∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)≤
          2*ENNReal.ofReal ((base C)⁻¹^4)+ENNReal.ofReal (4*s^2)*initCap C*Data.excess Λ ν ∧
        (∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)≤
          2*ENNReal.ofReal ((base C)⁻¹^4)+ENNReal.ofReal (4*s^2)*deltaCap C*Data.excess Λ ν := by
  obtain ⟨Amin,hAmin⟩:=zero_anchor
  refine ⟨Amin,?_⟩
  intro d C hA i a u Λ _ ν _ hKL ζ t s p ht hs hp hm
  obtain ⟨hS,hD⟩:=hAmin C hA i a ht hp Λ ζ
  exact ⟨(VisitTerminalPhysicalPointwise.actual_initial_score C ht u Λ ν hKL ζ hs hp hm).trans
      (add_le_add (mul_le_mul' le_rfl hS) le_rfl),
    (VisitTerminalPhysicalPointwise.actual_initial_delta C ht u Λ ν hKL ζ hs hp hm).trans
      (add_le_add (mul_le_mul' le_rfl hD) le_rfl)⟩

private theorem dyadic_le_one (C : Data d) : ENNReal.ofReal ((base C)⁻¹^4)≤1 := by
  have hb : 1≤base C := by unfold base; exact one_le_pow₀ (by norm_num)
  have hp : (base C)⁻¹^4≤(1:ℝ) := by
    simpa only [one_pow] using (pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans hb))
      (inv_le_one_of_one_le₀ hb) 4)
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp

private theorem delta_le_score (C : Data d) : deltaCap C ≤ VisitTerminalCrudeBill.initCap C := by
  let z := ENNReal.ofReal ((VisitCoefficientInitialBareMotion.coeff C)^2*C.a)
  unfold deltaCap initCap VisitCoefficientInitialNativePrice.scoreCoeff
  change 3*z≤3*(6*z+_)
  exact mul_le_mul' le_rfl ((le_mul_of_one_le_left (zero_le : 0 ≤ z)
    (by norm_num : (1:ℝ≥0∞)≤6)).trans le_self_add)

/-- Initial lag's exact Gaussian reference needed by the original physical
root-view bank; no law or fit chosen anew. -/
theorem gaussian_anchor (C : Data d) {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (hp : 10≤p) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    (∫⁻ x,scoreEnergy C t Λ ζ 0 x p ∂Λ.fst)=
      ∫⁻ x,∫⁻ z,ENNReal.ofReal
        (∑ k,(VisitCoefficientInitialZeroFibre.gaussianScore C t x z k)^2)
          ∂stdGaussian X ∂Λ.fst := by
  exact lintegral_congr (fun x=>VisitCoefficientInitialZeroFibre.score_eq C ht Λ ζ x hp)

private theorem tail_arithmetic (C : Data d) (K : ℝ≥0∞) :
    2+4*ENNReal.ofReal ((C.q⁻¹)^110)*K≤ENNReal.ofReal ((C.q⁻¹)^660)*(1+K) := by
  let b := C.q⁻¹
  have hb : 2≤b := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  have hb₀ : 0≤b := by linarith
  have hb₁ : 1≤b := by linarith
  have h2 : (2:ℝ)≤b^660 := hb.trans (le_self_pow₀ hb₁ (by decide))
  have h4 : (4:ℝ)≤b^2 := (by norm_num : (4:ℝ)≤2^2).trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hb 2)
  have hBig : (4:ℝ)*b^110≤b^660 := calc
    _ ≤ b^2*b^110 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hb₀ _)
    _ = b^112 := by rw [←pow_add]
    _ ≤ _ := pow_le_pow_right₀ hb₁ (by decide)
  have H2 : (2:ℝ≥0∞)≤ENNReal.ofReal (b^660) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2
  have H4 : 4*ENNReal.ofReal (b^110)≤ENNReal.ofReal (b^660) := by
    simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal hBig
  rw [mul_add,mul_one]
  exact add_le_add H2 (mul_le_mul' H4 (le_refl K))

/-- The actual root's separate coarse sampled-length input: uniform only
over the original bounded precision support, including the shifted +2
terminal tests. Both root fields have the required exact tail exponent. -/
theorem coarse :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
        (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
        (ν : Measure (V (Fin d))) [IsProbabilityMeasure ν],
        klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤ →
      ∀ (ζ : Reduction C.p C.H) {t s p : ℝ},
        t∈Icc (0:ℝ) (1/2) → s∈Icc (0:ℝ) (1/16) → 10≤p → p≤endPoint C.L+6 →
        (∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)≤
          ENNReal.ofReal ((C.q⁻¹)^660)*(1+Data.excess Λ ν) ∧
        (∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)≤
          ENNReal.ofReal ((C.q⁻¹)^660)*(1+Data.excess Λ ν) := by
  obtain ⟨Amin,hAmin⟩:=fixed
  refine ⟨Amin,?_⟩
  intro d C hA i a u Λ _ ν _ hKL ζ t s p ht hs hp hm
  obtain ⟨hS,hD⟩:=hAmin C hA i a u Λ ν hKL ζ ht hs hp hm
  have hq : VisitTerminalCrudeBill.initCap C ≤ ENNReal.ofReal ((C.q⁻¹)^110) :=
    (VisitTerminalRoughLagPolynomial.native C).2
  have h4 : ENNReal.ofReal (4*s^2)≤4 := by
    have hs2 : s^2≤1 := by
      nlinarith only [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
    simpa only [ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (show 4*s^2≤(4:ℝ) by linarith)
  have hpay (v : ℝ≥0∞) (hv : v≤ENNReal.ofReal ((C.q⁻¹)^110)) :
      2*ENNReal.ofReal ((base C)⁻¹^4)+ENNReal.ofReal (4*s^2)*v*Data.excess Λ ν≤
        ENNReal.ofReal ((C.q⁻¹)^660)*(1+Data.excess Λ ν) := by
    refine (add_le_add (mul_le_mul' le_rfl (dyadic_le_one C))
      (mul_le_mul' (mul_le_mul' h4 hv) (le_refl (Data.excess Λ ν)))).trans ?_
    rw [mul_one]
    exact tail_arithmetic C _
  exact ⟨hS.trans (hpay _ hq),hD.trans (hpay _ ((delta_le_score C).trans hq))⟩

end
end ColdStartV13.V0808GainGridRootFixedAv
#print axioms ColdStartV13.V0808GainGridRootFixedAv.zero_anchor
#print axioms ColdStartV13.V0808GainGridRootFixedAv.fixed
#print axioms ColdStartV13.V0808GainGridRootFixedAv.gaussian_anchor
#print axioms ColdStartV13.V0808GainGridRootFixedAv.coarse
