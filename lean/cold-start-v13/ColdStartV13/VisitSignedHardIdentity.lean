import ColdStartV13.VisitHardPolynomialInputs
import ColdStartV13.VisitProjectedHardWindow

namespace ColdStartV13.VisitSignedHardIdentity
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardPolynomialInputs ColdStartV13.VisitHardSignedPosition
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitProjectedHardWindow ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open scoped RealInnerProductSpace ENNReal Gradient
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
variable {I K : Type*} [Fintype I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

set_option maxHeartbeats 800000 in
/-- The exact signed hard identity from Appendix B, including its true
position-adjoint endpoint and lower correction, on a projected raw Gaussian
window. No IBP, signed equality, commuting property, or spectral price is a
hypothesis. Lower integration by parts follows from Gaussian-polynomial data. -/
theorem signed_hard_window (μ : Measure S) [IsProbabilityMeasure μ]
    (J G : X→ℝ) (hJ : C1Poly J) (hG : Differentiable ℝ G) (L : ℝ→S→ℝ)
    (N : X→Y→L[ℝ]X) (hN : C1Poly N) (f : ℝ→S→Y) (F : S→Y) (hF : Integrable F μ)
    (c a v : ℝ) (χ : ℝ→ℝ) (hχ : ∀ p, χ p ≤ 1) :
    let w := fun p => momScore (L p)
    let ρ := bumpLaw a χ
    let raw := μ.prod Γ
    let read := fun p (q : S×X) => (q.1.1,lowerMomentum c v p q.1.2 q.2)
    let σ := fun p => (inferInstance : MeasurableSpace S).comap (read p)
    let low := fun p => raw.map (read p)
    let H := fun p z => ∑ i, ⟪fderiv ℝ (f p) z (slot i),
      fderiv ℝ (fun o => (N z.1).adjoint (w p (z.1,o))) z.2 (std i)⟫_ℝ
    let A := fun p z => ⟪f p z,lowerDiv J N w p z⟫_ℝ
    let B := fun p z => ⟪N z.1 (f p z),momentumBlock (w p) z (posScore (L p) z)⟫_ℝ
    (∀ᵐ p ∂ρ, low p = lowerLaw J G (L p) ∧ ContDiff ℝ 2 (L p) ∧ Poly (fderiv ℝ (L p)) ∧
      ContDiff ℝ 2 (w p) ∧ Poly (fderiv ℝ (w p)) ∧ Poly (fderiv ℝ (fderiv ℝ (w p))) ∧
      C1Poly (f p) ∧ ∃ b>0, ∃ C≥0, ∀ᵐ z ∂(volume : Measure S),
        exp (lowerLog J G (L p) z) ≤ C*exp (-b*‖z‖^2)) →
    (∀ᵐ z : S ∂μ, positionEnvelope (ρ.prod Γ) (retainedBlock w c v z.2) z.1) →
    Integrable (fun z : ℝ×(S×X) => ⟪lowerDiv J N w z.1 (read z.1 z.2),F z.2.1⟫_ℝ) (ρ.prod raw) →
    (∀ᵐ p ∂ρ, StronglyMeasurable (lowerDiv J N w p) ∧
      raw[fun z : S×X => F z.1 | σ p] =ᵐ[raw] fun z => f p (read p z)) →
    Integrable (fun p => ∫ z, A p z ∂low p) ρ → Integrable (fun p => ∫ z, B p z ∂low p) ρ →
    (∫ p, ∫ z, H p z ∂low p ∂ρ) =
      (∫ z, ⟪F z,localDiv (std (I:=I)) (gradient J) (sourceR N (selectedBlock w c a v χ z.2)) z.1⟫_ℝ ∂μ) -
       ∫ p, ∫ z, B p z ∂low p ∂ρ := by
  intro w ρ raw read σ low H A B source he hK hP hA hB
  have hw : ∀ᵐ p ∂ρ, ContDiff ℝ 2 (w p) := source.mono (fun _ hp => hp.2.2.2.1)
  have e : (fun p => ∫ z, H p z ∂low p) =ᵐ[ρ] fun p => (∫ z, A p z ∂low p) - ∫ z, B p z ∂low p := by
    filter_upwards [source] with p hp
    obtain ⟨hq,hl,hd,hw,h1,h2,hf,b,hb,C,hC,hTail⟩ := hp
    rw [hq]
    exact actual_lower_hard_from_gaussian J G (L p) hJ hG hl hd hw h1 h2 N hN (f p) hf hb hC hTail
  have hP' : ∀ᵐ p ∂ρ, StronglyMeasurable (lowerDiv J N w p) ∧ StronglyMeasurable (f p) ∧
      raw[fun z : S×X => F z.1 | σ p] =ᵐ[raw] fun z => f p (read p z) := by
    filter_upwards [hP,source] with p h₁ h₂
    exact ⟨h₁.1,h₂.2.2.2.2.2.2.1.1.continuous.stronglyMeasurable,h₁.2⟩
  have hRef := projected_reference_adjoint μ J N hN.1.differentiable_one w c a v χ hχ f F hF hw he hK hP'
  rw [integral_congr_ae e,integral_sub hA hB]
  exact congrArg (fun t : ℝ => t - ∫ p, ∫ z, B p z ∂low p ∂ρ) hRef
end
end ColdStartV13.VisitSignedHardIdentity
#print axioms ColdStartV13.VisitSignedHardIdentity.signed_hard_window
