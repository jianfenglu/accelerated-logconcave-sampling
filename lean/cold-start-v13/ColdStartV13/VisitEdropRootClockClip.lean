import ColdStartV13.VisitImpulseNativeRootOuterEndpoint
import ColdStartV13.VisitCoefficientOmegaResidual

namespace ColdStartV13.VisitEdropRootClockClip
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.VisitImpulseNativeRootOuterEndpoint
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitPrecisionAverage
open ColdStartV13.VisitGaussianSupply ColdStartV13.OuterTableColumns
noncomputable section
variable {d h : ℕ}
local notation "Wn" => VisitTerminalAllLabels.size

/-- This is the same initial clock as in the signed Fejér estimate:
only the original precision-clamp presentation differs. -/
def clipped (C : Data d) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep time step : ℕ)
    (v : Realization d×ℝ) : ℝ :=
  let g₁ := readScalar v.1 step 0
  let g₂ := readScalar v.1 step 1
  let nw := Wn C.p h
  let n := (paddedRows C.p (h+1) nw g₁ g₂).length
  let ζ : Fin n→ℝ := fun _=>1
  let μ := rawLaw C.frame h ξ history jstep (h+1) nw time g₁ g₂ (paths C.p h) ζ
    (max 10 (min v.2 (endPoint (C.L:ℝ))))
  let R := lift (d:=d) (basis (0:Fin (n+1)))
  ∫ y,j (ref C) R (chartT C.frame C.p1 R) (1/2) y ∂μ

theorem bracket (C : Data d) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep time step : ℕ)
    (o : Realization d) :
    ∀ᵐ w ∂bracketMeasure (C.L:ℝ),
      clipped (h:=h) C ξ history jstep time step (o,w)=
        endpoint (h:=h) C ξ history jstep time step (o,w) := by
  filter_upwards [VisitCoefficientOmegaResidual.supportP C] with w hw
  unfold clipped endpoint
  dsimp only
  rw [min_eq_left hw.2]

theorem actual (C : Data d) (hH : h+1=C.H) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time step : ℕ) :
    Integrable (clipped (h:=h) C ξ history jstep time step)
      ((baseMeasure d).prod (bracketMeasure (C.L:ℝ))) ∧
    (∫ o,∫ w,clipped (h:=h) C ξ history jstep time step (o,w)
      ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d)=
      ∫ o,∫ w,endpoint (h:=h) C ξ history jstep time step (o,w)
        ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d := by
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hSupp := (Measure.quasiMeasurePreserving_snd (μ:=baseMeasure d) (ν:=π)).ae
    (VisitCoefficientOmegaResidual.supportP C)
  have hEq : clipped (h:=h) C ξ history jstep time step =ᵐ[(baseMeasure d).prod π]
    endpoint (h:=h) C ξ history jstep time step := by
    filter_upwards [hSupp] with v hv
    unfold clipped endpoint
    dsimp only
    rw [min_eq_left hv.2]
  exact ⟨(VisitImpulseNativeRootOuterEndpoint.actual C hH ξ history jstep time step).congr hEq.symm,
    integral_congr_ae (ae_of_all _ (fun o=>integral_congr_ae (bracket C ξ history jstep time step o)))⟩

end
end ColdStartV13.VisitEdropRootClockClip
#print axioms ColdStartV13.VisitEdropRootClockClip.bracket
#print axioms ColdStartV13.VisitEdropRootClockClip.actual
