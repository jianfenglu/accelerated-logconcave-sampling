import ColdStartV13.VisitSignedHardIdentity

namespace ColdStartV13.VisitHardAdjointPairInt
open MeasureTheory ProbabilityTheory Real InnerProductSpace Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitClockPayoffFubini
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open ColdStartV13.VisitHardAdjointCommute
open scoped RealInnerProductSpace ENNReal Gradient
noncomputable section
set_option maxSynthPendingDepth 20
set_option synthInstance.maxSize 2048
variable {I K : Type*} [Fintype I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

open ColdStartV13.VisitProjectedHardWindow (lowerDiv)

theorem projected_adjoint_pair_integrable (μ : Measure S) [IsProbabilityMeasure μ]
    (J : X→ℝ) (N : X→Y→L[ℝ]X) (w : ℝ→S→X) (c a v : ℝ) (χ : ℝ→ℝ) (hχ : ∀ p, χ p ≤ 1)
    (f : ℝ→S→Y) (F : S→Y) (hF : Integrable F μ) :
    let ρ := bumpLaw a χ
    let raw := μ.prod Γ
    let read := fun p (q : S×X) => (q.1.1,lowerMomentum c v p q.1.2 q.2)
    let σ := fun p => (inferInstance : MeasurableSpace S).comap (read p)
    let K := fun z : ℝ×(S×X) => ⟪lowerDiv J N w z.1 (read z.1 z.2),F z.2.1⟫_ℝ
    Integrable K (ρ.prod raw) →
    (∀ᵐ p ∂ρ, StronglyMeasurable (lowerDiv J N w p) ∧ StronglyMeasurable (f p) ∧
      raw[fun z : S×X => F z.1 | σ p] =ᵐ[raw] fun z => f p (read p z)) →
    Integrable (fun p => ∫ z, ⟪f p z,lowerDiv J N w p z⟫_ℝ ∂raw.map (read p)) ρ := by
  intro ρ raw read σ K hKI hP
  let _ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  have hRead (p : ℝ) : Measurable (read p) := by
    dsimp only [read,lowerMomentum,ColdStartV13.OUGradientBudget.observedPair]
    fun_prop
  apply hKI.integral_prod_left.congr
  filter_upwards [hP,hKI.prod_right_ae] with p hp hpi
  obtain ⟨hD,hf,hCE⟩ := hp
  have hh := ObservationAdjoint.conditional_pair_map raw (hRead p)
    (fun z => innerSL ℝ (lowerDiv J N w p z))
    ((innerSL ℝ (E:=Y)).continuous.comp_stronglyMeasurable hD) (fun q => F q.1)
    (hF.comp_fst Γ) hpi (f p) hf hCE
  exact hh.trans (integral_congr_ae (ae_of_all _ fun z => (real_inner_comm (lowerDiv J N w p z) (f p z)).symm))
end
end ColdStartV13.VisitHardAdjointPairInt
#print axioms ColdStartV13.VisitHardAdjointPairInt.projected_adjoint_pair_integrable
