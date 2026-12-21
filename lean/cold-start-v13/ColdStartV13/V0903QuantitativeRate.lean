import ColdStartV13.V0903DiagonalSquared
import ColdStartV13.VisitTerminalDoubleLossEnergy
import ColdStartV13.StandardAxiomAudit

/-! Assemble the upper precision derivative, the diagonal *gain* derivative
and physical shear precision derivative before bounding either squared
defect. In particular the factor 1/β in the chain rule is not replaced by
a supremum or a time-independent constant. -/
namespace ColdStartV13.V0903QuantitativeRate
open MeasureTheory Real InnerProductSpace
open VisitTerminalRankLift (gain)
open VisitTerminalDoubleLossEnergy (gain_derivative precision_scale)
open scoped MeasureTheory
noncomputable section
variable {A X : Type*} [m : MeasurableSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem actual (P : Measure A) [IsProbabilityMeasure P] (n : MeasurableSpace A) (hn : n≤m)
    (A₀ Z W : A→X) (hZ : MemLp Z 2 P) (hW : MemLp W 2 P) (mW : StronglyMeasurable[n] W)
    (hT : P[A₀|n]=ᵐ[P] P[Z|n]) (L R K : ℝ→ℝ) {p D₂ : ℝ} (hp : 0<p)
    (hL : DifferentiableAt ℝ L p) (hL' : 2*(1+p)^2*deriv L p=∫z,‖Z z‖^2 ∂P)
    (hR : HasDerivAt R (∫z,inner ℝ (W z) ((2:ℝ) • P[A₀|n] z-(gain p)⁻¹ • W z) ∂P) (gain p))
    (hK : DifferentiableAt ℝ K p) (hK' : 2*(1+p)^2*deriv K p=D₂) :
    let D := L-(R ∘ gain)+K
    DifferentiableAt ℝ D p ∧ 2*(1+p)^2*deriv D p=
      (∫z,‖Z z-(gain p)⁻¹ • W z‖^2 ∂P)+D₂ := by
  intro D
  let : MeasurableSpace A := m
  have hb : 0<gain p := sqrt_pos.2 (div_pos hp (by linarith))
  have hg := hR.comp p (gain_derivative hp)
  have h := (hL.hasDerivAt.sub hg).add hK.hasDerivAt
  have hh := precision_scale hp hR
  have hs := V0903DiagonalSquared.actual P n hn A₀ Z W hZ hW mW hT hb
  refine ⟨h.differentiableAt,?_⟩
  change 2*(1+p)^2*deriv (L-(R ∘ gain)+K) p=_
  rw [show deriv (L-(R ∘ gain)+K) p=deriv L p-deriv (R ∘ gain) p+deriv K p by
    rw [h.deriv,hg.deriv]]
  rw [mul_add,mul_sub,hL',hK',hh,div_eq_inv_mul,hs]
end
end ColdStartV13.V0903QuantitativeRate
#assert_standard_axioms ColdStartV13.V0903QuantitativeRate.actual
