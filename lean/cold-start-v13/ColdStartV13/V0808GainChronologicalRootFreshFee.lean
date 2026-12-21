import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalAnchorRead
import ColdStartV13.V0808GainChronologicalFreshLaw
import ColdStartV13.V0808GainGridRootFixedAv
import ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot

/-! The literal s=0 root-price on any original enclosing chart.
Unlike the local zero-reduction case, the genuine root raw covector
vanishes in its array slot, so the stock pure Gaussian root fee applies.
The original root clock and full observed law are retained. -/
namespace ColdStartV13.V0808GainChronologicalRootFreshFee
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitCoefficientFreshRefresh (refresh refresh_read)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches row)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitCoefficientInitialZeroFibre (gaussianScore)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec rootScalar)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.V0808GainChronologicalFreshLaw (compact_refresh)
open ColdStartV13.V0808GainChronologicalAnchorRead (root_array_zero zero_length_off)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem rootVec_zero (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) (x z : X) :
    ‖rootVec C t θ (x,z) (0:X→L[ℝ]ℝ)‖^2=∑ j : Bool×Fin d,(gaussianScore C t x z j)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  change (rootScalar C t θ (x,z) 0 j)^2=_
  simpa only [rootScalar,zero_apply,add_zero] using
    congrArg (fun u : ℝ=>u^2) (row C ht hθ j x z).symm

set_option linter.unusedVariables false in
theorem fixed_uniform :
    ∃ Amin : ℕ, ∀ {h d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (i : Root C.p) (a : Prefix C.p C.H) {t q : ℝ}
        (ht : t∈Icc (0:ℝ) (1/2)) (hq : 10≤q)
        (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (H : C.H=h+1) (ζ : Reduction C.p C.H) (θ : Space d→Space d≃ᵐSpace d)
        (hθ : Matches C t θ)
        (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E),
      let j := slot (p:=C.p) (h:=h) none
      let F : State d (M C.p h)→ℝ≥0∞ := fun y=>
        let x := E.symm y
        ENNReal.ofReal (‖rootVec C t θ (x.1,readBlock j x.2) (0:Space d→L[ℝ]ℝ)‖^2)
      Measurable F →
        (∫⁻ y,F y ∂observed Λ ζ 0 q H E)≤ENNReal.ofReal ((base C)⁻¹^4) := by
  obtain ⟨Amin,hPay⟩ := V0808GainGridRootFixedAv.zero_anchor
  refine ⟨Amin,?_⟩
  intro h d C hA i a t q ht hq Λ _ H ζ θ hθ E hE j F hF
  let ζ' : Reduction C.p (h+1) := H ▸ ζ
  have hTransport {H₀ : ℕ} (ζ₀ : Reduction C.p H₀) (h₀ : H₀=h+1) :
      observed Λ ζ₀ 0 q h₀ E=observed Λ (h₀ ▸ ζ₀ : Reduction C.p (h+1)) 0 q rfl E := by
    subst H₀
    rfl
  have hLaw : observed Λ ζ 0 q H E=observed Λ ζ' 0 q rfl E := hTransport ζ H
  have hz : ColdStartV13.VisitStackAuxiliaryFixedLengthColumn.column ζ' 0 q j=0 :=
    zero_length_off ζ' q j (not_spare none)
  rw [hLaw,compact_refresh Λ C.p1 ζ' (by norm_num : (0:ℝ)∈Icc 0 (1/16)) hq E hE j j hz hz F hF]
  have hTerm (x : Space d) (y : ArraySpace (M C.p h) d) (w g : Space d) :
      F (E (x,refresh j g (refresh j w y)))=
        ENNReal.ofReal (∑ k : Bool×Fin d,(gaussianScore C t x g k)^2) := by
    simp only [F,Equiv.symm_apply_apply,refresh_read]
    rw [rootVec_zero C ht θ hθ]
  simp_rw [hTerm]
  simp only [lintegral_const,measure_univ,mul_one]
  rw [←V0808GainGridRootFixedAv.gaussian_anchor C ht hq Λ ζ]
  exact (hPay C hA i a ht hq Λ ζ).1

set_option linter.unusedVariables false in
theorem fixed :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (i : Root C.p) (a : Prefix C.p C.H) {t q : ℝ}
        (ht : t∈Icc (0:ℝ) (1/2)) (hq : 10≤q)
        (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (H : C.H=h+1) (ζ : Reduction C.p C.H) (θ : Space d→Space d≃ᵐSpace d)
        (hθ : Matches C t θ)
        (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E),
      let j := slot (p:=C.p) (h:=h) none
      let F : State d (M C.p h)→ℝ≥0∞ := fun y=>
        let x := E.symm y
        ENNReal.ofReal (‖rootVec C t θ (x.1,readBlock j x.2) (0:Space d→L[ℝ]ℝ)‖^2)
      Measurable F →
        (∫⁻ y,F y ∂observed Λ ζ 0 q H E)≤ENNReal.ofReal ((base C)⁻¹^4) := by
  obtain ⟨A,hA⟩ := fixed_uniform
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainChronologicalRootFreshFee
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRootFreshFee.fixed
#print axioms ColdStartV13.V0808GainChronologicalRootFreshFee.fixed

#assert_standard_axioms ColdStartV13.V0808GainChronologicalRootFreshFee.fixed_uniform
