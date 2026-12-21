import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalPositionSum
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitActualNativeMomentumEnergy

/-! Compare the actual original chronological and root-only pairings
by transporting both to the *same* unchanged raw observation.
The material Marked bank need not be measurable in precision: use the
observable score difference as the eventual outer integrand. -/
namespace ColdStartV13.V0808GainChronologicalPairTransfer
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.V0808GainChronologicalRootMark (rootMark)
open ColdStartV13.V0808GainChronologicalPositionSum (localSum)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.V0806NativeMarkedTape (Direct unique)
open scoped RealInnerProductSpace
noncomputable section

variable {d m n p h : ℕ}
local notation "X" => Space d
local notation "S" m:max => State d m

theorem map_original (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction p (h+1)) (s q : ℝ) (E : S (M p h)≃S (M p h)) (hE : Measurable E) :
    observed Λ ζ s q rfl E=(observed Λ ζ s q rfl (id : S (M p h)→S (M p h))).map E := by
  change (wide Λ ζ s q).map (⇑E ∘ take rfl)=((wide Λ ζ s q).map (take rfl)).map E
  rw [Measure.map_map hE (measurable_take rfl)]

/-- Two pushed laws need not be equal. On the shared raw input, the
canonical normalized momentum read and the original root port agree,
hence exactly the local centre marks remain. -/
theorem pointwise {μ : Measure X} (t : ℝ) (f : X×X→X)
    (E R : S m≃S m) (L_E L_R F : S m→ℝ)
    (k : Joint X→ℝ) (q : ℝ) (b : Fin m→ℝ)
    (K : S m→ReadIdx n→X) (K₀ : S m→Bool→X)
    (J : S m→X×X) (Q : S m→(X×X)→L[ℝ]ℝ)
    (hRootE : ∀ y,Direct μ .root (.root t f) (J y) (Q y) (rootMark (K (E y))))
    (hRootR : ∀ y,Direct μ .root (.root t f) (J y) (Q y) (K₀ (R y)))
    (hE : ∀ y z,⟪dx (fderiv ℝ L_E y),z⟫_ℝ-⟪dx (fderiv ℝ F (E.symm y)),z⟫_ℝ=
      ⟪rootMark (K y) false,z⟫_ℝ+⟪localSum (K y),z⟫_ℝ)
    (hR : ∀ y z,⟪dx (fderiv ℝ L_R y),z⟫_ℝ-⟪dx (fderiv ℝ F (R.symm y)),z⟫_ℝ=
      ⟪K₀ y false,z⟫_ℝ) (y : S m) :
    let z := observedMark k q b E (E y)
    let z₀ := observedMark k q b R (R y)
    ⟪dx (fderiv ℝ L_E (E y)),z⟫_ℝ-⟪dx (fderiv ℝ L_R (R y)),z₀⟫_ℝ=
      ⟪localSum (K (E y)),z⟫_ℝ := by
  intro z z₀
  have hZ : z₀=z := by
    unfold z z₀ observedMark
    rw [R.symm_apply_apply,E.symm_apply_apply]
  have h₁ := hE (E y) z
  have h₂ := hR (R y) z
  have hSame := unique (hRootE y) (hRootR y)
  rw [E.symm_apply_apply,hSame] at h₁
  rw [R.symm_apply_apply] at h₂
  rw [hZ]
  linarith only [h₁,h₂]

/-- Literal comparison of Bochner pairings on deterministic-length
original observed laws. The stated measurability and integrability
conditions belong to the actual scores on these two observations. -/
theorem observed_sub (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction p (h+1)) (s q : ℝ)
    (E R : S (M p h)≃S (M p h)) (hE : Measurable E) (hR : Measurable R)
    (f g F : S (M p h)→ℝ) (hF : Measurable F)
    (hf : Integrable f (observed Λ ζ s q rfl E))
    (hg : Integrable g (observed Λ ζ s q rfl R))
    (hPoint : ∀ y,f (E y)-g (R y)=F (E y)) :
    (∫ y,f y ∂observed Λ ζ s q rfl E)-(∫ y,g y ∂observed Λ ζ s q rfl R)=
      ∫ y,F y ∂observed Λ ζ s q rfl E := by
  let Γ := observed Λ ζ s q rfl (id : S (M p h)→S (M p h))
  have hEΓ : observed Λ ζ s q rfl E=Γ.map E := map_original Λ ζ s q E hE
  have hRΓ : observed Λ ζ s q rfl R=Γ.map R := map_original Λ ζ s q R hR
  rw [hEΓ] at hf ⊢
  rw [hRΓ] at hg ⊢
  have hf' : Integrable (f ∘ E) Γ :=
    (integrable_map_measure hf.aestronglyMeasurable hE.aemeasurable).mp hf
  have hg' : Integrable (g ∘ R) Γ :=
    (integrable_map_measure hg.aestronglyMeasurable hR.aemeasurable).mp hg
  have hF' : Integrable (F ∘ E) Γ :=
    (hf'.sub hg').congr (ae_of_all _ (fun y=>by exact hPoint y))
  have hFI : Integrable F (Γ.map E) :=
    (integrable_map_measure hF.aestronglyMeasurable hE.aemeasurable).2 hF'
  rw [integral_map hE.aemeasurable hf.aestronglyMeasurable,
    integral_map hR.aemeasurable hg.aestronglyMeasurable,
    integral_map hE.aemeasurable hFI.aestronglyMeasurable]
  calc
    _ = ∫ y,f (E y)-g (R y) ∂Γ := (integral_sub hf' hg').symm
    _ = _ := integral_congr_ae (ae_of_all _ hPoint)

end
end ColdStartV13.V0808GainChronologicalPairTransfer
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPairTransfer.pointwise
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPairTransfer.observed_sub
#print axioms ColdStartV13.V0808GainChronologicalPairTransfer.observed_sub
