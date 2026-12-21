import ColdStartV13.VisitProjectedHardWindow
import ColdStartV13.VisitGeneralHardCommute
import ColdStartV13.VisitHardAdjointPairInt
namespace ColdStartV13.VisitGeneralHardReference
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
theorem projected_reference_adjoint (μ : Measure S) [IsProbabilityMeasure μ]
    (J : X→ℝ) (N : X→Y→L[ℝ]X) (hN : Differentiable ℝ N)
    (w : ℝ→S→X) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ) (hχ : ∀ p, χ p ≤ 1)
    (f : ℝ→S→Y) (F : S→Y) (hF : Integrable F μ)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : ∀ᵐ z : S ∂μ, positionEnvelope ((bumpLaw a χ).prod Γ) (VisitGeneralHField.block w t z.2) z.1) :
    let ρ := bumpLaw a χ
    let raw := μ.prod Γ
    let read := fun p (q : S×X) => (q.1.1,OUGradientBudget.observedPair (t p) (q.1.2,q.2))
    let σ := fun p => (inferInstance : MeasurableSpace S).comap (read p)
    let K := fun z : ℝ×(S×X) => ⟪lowerDiv J N w z.1 (read z.1 z.2),F z.2.1⟫_ℝ
    Integrable K (ρ.prod raw) →
    (∀ᵐ p ∂ρ, StronglyMeasurable (lowerDiv J N w p) ∧ StronglyMeasurable (f p) ∧
      raw[fun z : S×X => F z.1 | σ p] =ᵐ[raw] fun z => f p (read p z)) →
    (∫ p, ∫ z, ⟪f p z,lowerDiv J N w p z⟫_ℝ ∂raw.map (read p) ∂ρ) =
      ∫ z, ⟪F z,localDiv (std (I:=I)) (gradient J) (sourceR N (VisitGeneralSelectedScore.chosen w t a χ z.2)) z.1⟫_ℝ ∂μ := by
  intro ρ raw read σ K hKI hP
  let _ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  have hRead (p : ℝ) : Measurable (read p) := by
    dsimp only [read,ColdStartV13.OUGradientBudget.observedPair]
    fun_prop
  have hLow :
      (∫ p, ∫ z, ⟪f p z,lowerDiv J N w p z⟫_ℝ ∂raw.map (read p) ∂ρ) = ∫ z, K z ∂ρ.prod raw := by
    rw [integral_prod K hKI]
    apply integral_congr_ae
    filter_upwards [hP,hKI.prod_right_ae] with p hp hpi
    obtain ⟨hD,hf,hCE⟩ := hp
    have hh := ObservationAdjoint.conditional_pair_map raw (hRead p)
      (fun z => innerSL ℝ (lowerDiv J N w p z))
      ((innerSL ℝ (E:=Y)).continuous.comp_stronglyMeasurable hD) (fun q => F q.1)
      (hF.comp_fst Γ) hpi (f p) hf hCE
    exact (integral_congr_ae (ae_of_all _ fun z => real_inner_comm (lowerDiv J N w p z) (f p z))).trans hh.symm
  rw [hLow,←(exchange_preserving ρ μ Γ).integral_comp' K]
  have hswap := ((exchange_preserving ρ μ Γ).integrable_comp_emb exchange.measurableEmbedding).2 hKI
  change (∫ q, (K ∘ exchange) q ∂μ.prod (ρ.prod Γ)) = _
  rw [integral_prod _ hswap]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  let δ := fun q : ℝ×X => localDiv (std (I:=I)) (gradient J)
    (sourceR N (fun y => VisitGeneralHField.block w t z.2 y q)) z.1
  obtain ⟨hI,hδ⟩ := VisitGeneralHardCommute.selected_adjoint_eq_average J N hN w t a χ z.1 z.2 hχ hw hz
  rw [hδ]
  calc
    _ = ∫ q, (innerSL ℝ (F z)) (δ q) ∂ρ.prod Γ :=
      integral_congr_ae (ae_of_all _ fun q => real_inner_comm (F z) (δ q))
    _ = _ := (innerSL ℝ (F z)).integral_comp_comm hI
theorem projected_adjoint_pair_integrable (μ : Measure S) [IsProbabilityMeasure μ]
    (J : X→ℝ) (N : X→Y→L[ℝ]X) (w : ℝ→S→X) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ) (hχ : ∀ p, χ p ≤ 1)
    (f : ℝ→S→Y) (F : S→Y) (hF : Integrable F μ) :
    let ρ := bumpLaw a χ
    let raw := μ.prod Γ
    let read := fun p (q : S×X) => (q.1.1,OUGradientBudget.observedPair (t p) (q.1.2,q.2))
    let σ := fun p => (inferInstance : MeasurableSpace S).comap (read p)
    let K := fun z : ℝ×(S×X) => ⟪lowerDiv J N w z.1 (read z.1 z.2),F z.2.1⟫_ℝ
    Integrable K (ρ.prod raw) →
    (∀ᵐ p ∂ρ, StronglyMeasurable (lowerDiv J N w p) ∧ StronglyMeasurable (f p) ∧
      raw[fun z : S×X => F z.1 | σ p] =ᵐ[raw] fun z => f p (read p z)) →
    Integrable (fun p => ∫ z, ⟪f p z,lowerDiv J N w p z⟫_ℝ ∂raw.map (read p)) ρ := by
  intro ρ raw read σ K hKI hP
  let _ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  have hRead (p : ℝ) : Measurable (read p) := by
    dsimp only [read,ColdStartV13.OUGradientBudget.observedPair]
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
end ColdStartV13.VisitGeneralHardReference
#print axioms ColdStartV13.VisitGeneralHardReference.projected_reference_adjoint
