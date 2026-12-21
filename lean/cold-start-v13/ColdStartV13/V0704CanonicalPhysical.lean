import ColdStartV13.VisitGaussianV0704Step74NativeImpulseRMS
import ColdStartV13.V0704SelectedPhysicalPrice

/-! Fixed-input physical half of Lemma (implementation), against the canonical
comparison-array law. The comparison clock bank is internal to the proof;
neither the statement nor its target transition depends on the choice. -/
namespace ColdStartV13.V0704CanonicalPhysical
open ClockScheduledHstarPrice VisitGaussianSupply VisitArrayConditioning VisitRankOneGaussian
open VisitGaussianV0704Step09Chronology (A)
open VisitGaussianV0704Step12ComparisonLaw (ideal)
open VisitGaussianV0704Step14CoupledImpulse (executable comparison)
open VisitGaussianV0704Step70LiteralLeafPrice (grad)
open V0704PhysicalPrice (tapeRead)
open VisitOuterArithmetic (sampleLength)
open VisitProjectionWeights TVTransfer
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E
local notation "μ" => baseMeasure d

open V0704PhaseArithmetic (phaseRead)

/-- Actual comparison step formed from the conditioned physical array and
an independent standard comparison-mark array. -/
def idealStep (C : Data d) (X P : E) (b ξ g₁ g₂ : ℝ) : Measure (E×E) :=
  let J := lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
  let ν := (stdGaussian (A C)).map (replaceProjection J P)
  phaseRead X b ξ ((ν.prod (stdGaussian (A C))).map (ideal C b X P))

/-- The estimate holds for every fixed phase and every fixed pair generating
the sampled length. In particular the conditional comparison marginal does
not depend on a choice of a comparator or a postfit accuracy certificate. -/
theorem fixed_input :
    ∃ A₀ : ℕ, ∀ {d : ℕ} (C : Data d), A₀≤C.A → (∀ y,C.U 0≤C.U y) →
    ∀ (X P : Space d) (t : ℕ) (g₁ g₂ : ℝ),
      let b := (1/2)*sampleLength (1/16) g₁ g₂
      let ξ := Precision.ξ C.A C.k C.κ
      eventTV (tapeRead (baseMeasure d) (executable C (grad C) X P b t g₁ g₂) X b ξ)
        (idealStep C X P b ξ g₁ g₂)≤(Precision.ε₀ C.A C.k)^2*(1+‖X‖+‖P‖) := by
  obtain ⟨A₀,h⟩ := VisitGaussianOffTreeReturnRMS.bank.{0} 8
  refine ⟨A₀,?_⟩
  intro d C hA hm X P t g₁ g₂ b ξ
  obtain ⟨B,hB,hCost⟩ := h C hA
  obtain ⟨hLaw,hExec,hI,hRMS⟩ :=
    VisitGaussianV0704Step74NativeImpulseRMS.actual C B hB hCost hm X P b t g₁ g₂
  exact V0704SelectedPhysicalPrice.actual C X P g₁ g₂ _ _ _ hLaw hExec hI hRMS

end
end ColdStartV13.V0704CanonicalPhysical
#print axioms ColdStartV13.V0704CanonicalPhysical.fixed_input
