import ColdStartV13.VisitStackAuxiliaryBPNativeLaw

namespace ColdStartV13.VisitStackAuxiliaryBPReindex
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 700000
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- Reindex the original complete array once, preserving the same
transport C on the nominal terminal dimension and the exact spare. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (jstep H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (p : ℝ)
    {m : ℕ} (e : (paddedRows grid H nw g₁ g₂).length=m)
    (C : State d (m+1)≃State d (m+1)) (hC : Continuous C)
    (hs : ∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
    (ht : ∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w) :
    let h := congrArg (·+1) e
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff grid H nw g₁ g₂) ζ (Fin.cast e.symm i)
    let μ := (reindex h (inputLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ)).map C
    let ν := (reindex h (rawLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ p)).map C
    let O := hi (fun x : State d (m+1)=>x.1)
      (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    (μ.prod (stdGaussian X)).map O = ν.map pack := by
  subst m
  exact VisitStackAuxiliaryBPNativeLaw.actual F depth ξ hist jstep H nw time g₁ g₂ paths ζ p C hC hs ht

theorem costs (μ ν : Measure (State d (rows+1)))
    (η : Fin rows→ℝ) (p : ℝ) :
    let O := hi (fun x : State d (rows+1)=>x.1)
      (fun x i=>peek i.castSucc x) (peek (Fin.last rows)) η p
    (μ.prod (stdGaussian X)).map O=ν.map pack →
    ∀(A : Block d rows→ℝ≥0∞),Measurable A →
      (∫⁻ z,A (O z) ∂μ.prod (stdGaussian X))=(∫⁻ z,A (pack z) ∂ν) := by
  intro O h A hA
  have hp : Measurable (pack (d:=d) (m:=rows)) := (equiv d rows).continuous.measurable
  have hO : Measurable O := (measurable_hi (fun x : State d (rows+1)=>x.1) measurable_fst
    (fun x i=>peek i.castSucc x) (Measurable.of_eval fun i=>(peek i.castSucc).continuous.measurable)
    (peek (Fin.last rows)) (peek (Fin.last rows)).continuous.measurable η).comp
    (measurable_const.prodMk measurable_id)
  rw [←lintegral_map hA hO,h,lintegral_map hA hp]
end
end ColdStartV13.VisitStackAuxiliaryBPReindex
#print axioms ColdStartV13.VisitStackAuxiliaryBPReindex.actual
#print axioms ColdStartV13.VisitStackAuxiliaryBPReindex.costs
