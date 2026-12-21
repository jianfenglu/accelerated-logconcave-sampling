import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalWeightedRead
import ColdStartV13.V0808GainNativeWindowB2Charge
import ColdStartV13.V0808GainNativeHighCostSplit

/-! Pay the exact tested high second-square augmentation on the
original positive sampled-length direction as well as uniform.
The analytic forced B2 certificate accepts mass at most four, so
there is no need to replace the length direction by the angular one. -/
namespace ColdStartV13.V0808GainChronologicalLengthB2
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledRetainedColumn (Reduction Total bare)
open ClockScheduledHstarPrice (Data)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom)
open VisitActualMatrixAdjoint (std)
open VisitGramGeometry (hsSq)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open V0808GainChronologicalSideFrames (testedVector radial)
open V0808GainNativeWindowB2Charge (fixedArray physicalW eq_cost)
open V0808GainNativeHighCostSplit (fixedMultiplier survival_coefficient)
open V0808GainB2Pointwise (Certificate)
open V0808GainB2IntegratedGeometry (spare compact_spare lengthColumn lengthColumn_mass)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainAvTail (bill)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure)
open VisitLengthDensity (law)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitObservedPhaseWhite (momentumObservedLaw)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

def high (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (ζ : Reduction C.p C.H) (u : ℝ→Fin (Total C.p (h+1))→ℝ)
    (k : ℝ→Joint X→ℝ) (τ s p : ℝ) (y : S C) : ℝ≥0∞ :=
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let j := Fin.last (N C)
  let R := (radial (h:=h) C).toContinuousLinearMap
  let Z := spare C ζ s p • observedMark (k p) p b E y
  ENNReal.ofReal (τ^2*hsSq (std (I:=Fin d))
    (fderiv ℝ (fun x=>fixedMultiplier E R (fixedArray j y) (testedVector C (u s)) x Z) y.1))

theorem both (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀y,(E y).1=y.1) (hB : Certificate C H E)
    (hMove : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (choice : C.ClockChoice)
    (ν : Measure X) [IsProbabilityMeasure ν] (Ip : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (u : ℝ→Fin (Total C.p (h+1))→ℝ)
    (hu : ∀s∈Icc (0:ℝ) (1/16),∑i,(testedVector C (u s) i)^2≤4) :
    let Λ := phaseLaw C.frame depth ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (step+1)).1
    let k := oldLikelihood C depth ξ history step
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let B := fun s : ℝ=>∫⁻p,∫⁻y,high C H E ζ u k τ s (max 10 p) y
      ∂observed Λ ζ s (max 10 p) H E ∂bracketMeasure C.L
    (∫⁻s,B s ∂survivalMeasure d step)≤V0808GainSquareBills.P C*ENNReal.ofReal C.a*bill C step Λ ν Ip ∧
    (∫⁻s,B s ∂law d step)≤V0808GainSquareBills.A C*ENNReal.ofReal C.a*bill C step Λ ν Ip := by
  intro Λ k hKL B
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (step+1)).1
  let v := fun s (_ : ℝ)=>testedVector C (u s)
  have hv (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (_hp : 10≤p) :
      (∑j,(v s p j)^2)≤4 := hu s hs
  have hk (p : ℝ) (hp : 10≤p) := (V0808CanonicalOldLikelihood.actual C.frame depth hξ history step).2 p hp
  let R := (radial (h:=h) C).toContinuousLinearMap
  have hRead (s p : ℝ) (y : S C) :
      high C H E ζ u k τ s p y=
        V0808GainB2IntegratedGeometry.cost std E R (v s p) (column (H ▸ ζ : Reduction C.p (h+1)) s p)
          (k p) τ (spare C ζ s p) p y :=
    eq_cost E hE hI _ hMove R (v s p) _ (k p) τ _ p y
  constructor
  · dsimp only [B]
    simp_rw [hRead]
    exact (V0808GainB2SelectedOmega.survival std C H E hE hI hPos hB step ht hτ choice Λ ν hKL Ip ζ k
      (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1) (fun p hp=>(hk p hp).2.2)
      v hv).trans (survival_coefficient C step Λ ν Ip)
  · dsimp only [B]
    simp_rw [hRead]
    exact V0808GainB2SelectedAv.scheduled std C H E hE hI hPos hB depth hξ history step ht hτ choice
      ν Ip ζ v hv hKL

/-- The literal length test restricts to the stock length column,
without deleting a physical coordinate or forgetting the held index. -/
theorem length_test (C : Data d) (ζ : Reduction C.p (h+1)) :
    testedVector C (bare C.p (h+1) ζ)=lengthColumn (h:=h) ζ := by
  unfold testedVector lengthColumn physicalCoeffs
  congr 1
  funext i
  change bare C.p (h+1) ζ _=1*bare C.p (h+1) ζ _
  rw [one_mul]

theorem length_mass (C : Data d) (ζ : Reduction C.p (h+1)) :
    (∑i,(testedVector C (bare C.p (h+1) ζ) i)^2)≤4 := by
  rw [length_test]
  exact lengthColumn_mass C.p1 ζ

#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthB2.both
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthB2.length_test
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthB2.length_mass
end
end ColdStartV13.V0808GainChronologicalLengthB2
