import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The scalar bookkeeping energy is *exactly* the sum of the actual position
and inverse-radius array log-score squares on the same observed measure.
No normalization or loss between the two coordinate systems is hidden. -/
namespace ColdStartV13.V0806ObservedPhysicalScores
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackFullLagPrice (undo)
open ColdStartV13.VisitStackFullSourceLaw (fitted observedLog rawLog scaledScore)
open ColdStartV13.VisitStackOriginalWeightedScore (difference dx dA squared)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitNativeChronologicalBridge (assignedRadius assignedRadius_pos)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open scoped ContDiff ENNReal
noncomputable section
variable {d n m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "T" => Tape X n

def cost (μ : Measure X) (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T) (f : S→ℝ) (y : S) : ℝ≥0∞ :=
  let p := difference μ P ρ r hr e f y
  let D := scale (d:=d) (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
  ENNReal.ofReal (‖dx p‖^2+‖D.symm (dA p)‖^2)

theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T) (j : Fin (n+1)→T→ℝ)
    (hB : Book μ R P ρ e j) (hρ : 0<ρ) (hI : Measurable (fitted r hr e).symm)
    (f : S→ℝ) (hf : ∀y,0<f y) (hR : ContDiff ℝ 2 (rawLog μ f)) (Γ : Measure S) :
    (∫⁻w,ENNReal.ofReal (‖scaledScore μ R P ρ r hr e f w‖^2) ∂Γ.map (undo r R).symm)=
      ∫⁻y,cost μ R P ρ r hr e f y ∂Γ := by
  let G := undo (d:=d) r R
  let D := scale (d:=d) (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
  let q := difference μ P ρ r hr e f
  have hq : Measurable q := (measurable_fderiv ℝ (observedLog μ P ρ r hr e f)).sub
    ((measurable_fderiv ℝ (rawLog μ f)).comp hI)
  let Q := (compL ℝ X S ℝ).flip (ContinuousLinearMap.inl ℝ X A)
  let B := (compL ℝ A S ℝ).flip (ContinuousLinearMap.inr ℝ X A)
  have hx : Measurable (fun y=>dx (q y)) :=
    (toDual ℝ X).symm.continuous.measurable.comp (Q.continuous.measurable.comp hq)
  have ha : Measurable (fun y=>dA (q y)) :=
    (toDual ℝ A).symm.continuous.measurable.comp (B.continuous.measurable.comp hq)
  have hcost : Measurable (cost μ R P ρ r hr e f) :=
    ((hx.norm.pow_const 2).add ((D.symm.continuous.measurable.comp ha).norm.pow_const 2)).ennreal_ofReal
  have he : (fun w=>ENNReal.ofReal (‖scaledScore μ R P ρ r hr e f w‖^2))=
      fun w=>cost μ R P ρ r hr e f (G w) :=
    funext (fun w=>congrArg ENNReal.ofReal (squared hB hρ r hr f hf hR w))
  rw [he]
  exact (lintegral_map (μ:=Γ) (f:=fun w=>cost μ R P ρ r hr e f (G w))
    (hcost.comp G.continuous.measurable) G.symm.continuous.measurable).trans
    (lintegral_congr (fun y=>congrArg (cost μ R P ρ r hr e f) (G.apply_symm_apply y)))
end
end ColdStartV13.V0806ObservedPhysicalScores
#assert_standard_axioms ColdStartV13.V0806ObservedPhysicalScores.actual
