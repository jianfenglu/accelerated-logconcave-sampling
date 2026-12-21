import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainMomentumRectangle
import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn

/-! Literal normalized chronological mark on the same retained side,
with the off-window clamp used in the already proved projection.
The source and column agree definitionally with the Regular log
construction. -/
namespace ColdStartV13.V0808GainChronologicalScoreRegularity
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length length_pos baseLaw)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse frozenImpulse_lipschitz)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw beforeNoiseLaw_probability)
open scoped ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X

theorem actual (C : Data d) (H : C.H=h+1) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {ξ : ℝ} (hξ : 0<ξ) (ζ : Reduction C.p C.H) {s a v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (ha : 10≤a)
    (E : State d (M C.p h)≃State d (M C.p h))
    (hI : ∀i,FiniteJet i (E.symm : State d (M C.p h)→State d (M C.p h)))
    (y : ArraySpace (M C.p h) d) :
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let j := Fin.last (physicalCount C.p h+size C.p h)
    let Z := fun p z=>let q := max 10 p
      observedMark (canonical P ℓ ξ q) q (column ζ₀ s q) E (fibreMap j y z)
    (∀p,ContDiff ℝ 2 (Z p) ∧ C1Poly (Z p)) ∧
    (∃ C₀≥0,∃ k : ℕ,∀p∈Icc a v,∀z : Y,
      ‖Z p z‖≤C₀*(1+‖z‖)^k ∧ ‖fderiv ℝ (Z p) z‖≤C₀*(1+‖z‖)^k) := by
  intro ℓ P ζ₀ j Z
  let : IsProbabilityMeasure (phaseLaw C.frame h ξ history step) :=
    (phaseLaw_hasMoment C.frame h ξ history step).1
  obtain ⟨_,hLip⟩ := frozenImpulse_lipschitz C.frame h (history step).1 (history step).2
  let : IsProbabilityMeasure P := beforeNoiseLaw_probability _ _ ℓ hLip
  let η := physicalCoeffs ζ₀ s
  have hη : ∑i,(η i)^2≤1/128 := by
    change mass (physicalCoeffs ζ₀ s)≤1/128
    rw [physical_mass]
    exact (retained_mass C.p1 ζ₀ s).trans
      (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hℓ : 0<ℓ := length_pos _ _
  -- Match the already-verified rectangle's literal column before
  -- taking norms or differentiating, rather than simplifying under them.
  have hColumn (p : ℝ) : column ζ₀ s p =
      VisitSparePhysical.observedColumn (VisitSubarrayCoordinates.spareCompletion η) j
        (VisitSparePhysical.precisionGain p) := rfl
  have zEq (p : ℝ) (hp : 10≤p) :
      Z p=(fun z : Y=>observedMark (canonical P ℓ ξ p) p
        (VisitSparePhysical.observedColumn (VisitSubarrayCoordinates.spareCompletion η) j
          (VisitSparePhysical.precisionGain p)) E (fibreMap j y z)) := by
    simp only [Z,max_eq_right hp,hColumn]
  constructor
  · intro p
    let q := max 10 p
    have hq : 10≤q := le_max_left _ _
    obtain ⟨B,hB,h⟩ := V0808GainMomentumRectangle.observed (a:=q) (v:=q) P hℓ hξ hq E hI η hη y 2
    obtain ⟨hZ,hZJ⟩ := h q ⟨le_rfl,le_rfl⟩
    have hSame : Z p=Z q := by
      trans (fun z : Y=>observedMark (canonical P ℓ ξ q) q (column ζ₀ s q) E (fibreMap j y z))
      · rfl
      · simp only [Z,max_eq_right hq]
    rw [hSame,zEq q hq]
    refine ⟨hZ,hZ.of_le (by norm_num),?_,?_⟩
    · refine ⟨B,zero_le_one.trans hB,3*((2:ℕ)+1)+1,fun z=>?_⟩
      simpa only [norm_iteratedFDeriv_zero] using hZJ 0 (by norm_num) z
    · refine ⟨B,zero_le_one.trans hB,3*((2:ℕ)+1)+1,fun z=>?_⟩
      simpa only [norm_iteratedFDeriv_one] using hZJ 1 (by norm_num) z
  · obtain ⟨B,hB,h⟩ := V0808GainMomentumRectangle.observed (v:=v) P hℓ hξ ha E hI η hη y 2
    refine ⟨B,zero_le_one.trans hB,3*((2:ℕ)+1)+1,fun p hp z=>?_⟩
    rw [zEq p (ha.trans hp.1)]
    have hZJ := (h p hp).2
    exact ⟨by simpa only [norm_iteratedFDeriv_zero] using hZJ 0 (by norm_num) z,
      by simpa only [norm_iteratedFDeriv_one] using hZJ 1 (by norm_num) z⟩

end
end ColdStartV13.V0808GainChronologicalScoreRegularity
#assert_standard_axioms ColdStartV13.V0808GainChronologicalScoreRegularity.actual
