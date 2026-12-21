import ColdStartV13.VisitTerminalNativeUpperPhysical
import ColdStartV13.VisitTerminalUnitTaggedDensity
import ColdStartV13.VisitTerminalActualPrecisionPrice

namespace ColdStartV13.VisitStackAuxiliaryBPNativeLaw
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect
noncomputable section
set_option maxHeartbeats 900000
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The manuscript's literal B_p refresh and the original finite-p tagged
raw law lie on the same chart. The β=1 source in the LHS is the actual
unattenuated tagged history, not an independent probability-law witness. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (jstep H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (p : ℝ) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    ∀ (C : State d (n+1)≃State d (n+1)) (_hC : Continuous C)
      (_hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
      (_ht : ∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w),
    let μ := (inputLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ).map C
    let O := hi (fun x : State d (n+1)=>x.1)
      (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
    (μ.prod (stdGaussian X)).map O =
      ((rawLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ p).map C).map pack := by
  intro n η C hC hs ht μ O
  let Λ := phaseLaw F depth ξ hist (jstep+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (jstep+1)).1
  let κ := baseMeasure d
  let B := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ paths)
  have mB : Measurable B := taggedArray_measurable (d:=d) _
  let ρ := Λ.map (Prod.swap : X×X→X×X)
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let J := lift (d:=d) (spareCompletion η)
  let G := stdGaussian X
  let σ := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
  let τ := √(1-σ^2)
  let old := fun z : (X×X)×Realization d=>(z.1.2,replaceProjection J z.1.1 (B z.2))
  have mO : Measurable old := by
    dsimp only [old]
    exact (measurable_snd.comp measurable_fst).prodMk
      ((show Continuous (fun v : X×ArraySpace (n+1) d=>replaceProjection J v.1 v.2) by
        unfold replaceProjection; fun_prop).measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk (mB.comp measurable_snd)))
  have hOld : (ρ.prod κ).map old = inputLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ := by
    have he := Measure.map_prod_map Λ κ (measurable_swap : Measurable (Prod.swap : X×X→X×X))
      (measurable_id : Measurable (id : Realization d→Realization d))
    rw [Measure.map_id] at he
    change ρ.prod κ=Measure.map (Prod.map Prod.swap id) (Λ.prod κ) at he
    rw [he,Measure.map_map mO (measurable_swap.prodMap measurable_id)]
    rfl
  have hIn : IsProbabilityMeasure (inputLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ) :=
    hOld ▸ ((Measure.isProbabilityMeasure_map_iff mO.aemeasurable).2 inferInstance)
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hC.measurable.aemeasurable).2 hIn
  have h := VisitTerminalActualUpperLaw.actual ρ κ B mB η C hC hs ht σ τ
  change (((((ρ.prod κ).map old).map C).map pack).prod G).map
    (VisitTerminalNativeUpperScores.read σ τ) =
      ((rawLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ p).map C).map pack at h
  rw [hOld] at h
  change ((μ.map pack).prod G).map (VisitTerminalNativeUpperScores.read σ τ)=_ at h
  have hp : Measurable (pack (d:=d) (m:=n)) := (equiv d n).continuous.measurable
  have hr : Measurable (VisitTerminalNativeUpperScores.read (S:=X×(Fin n→X)) (E:=X) σ τ) :=
    (VisitTerminalNativeUpperScores.read σ τ).continuous.measurable
  have hP := Measure.map_prod_map μ G hp (measurable_id : Measurable (id : X→X))
  rw [Measure.map_id] at hP
  rw [hP,Measure.map_map hr (hp.prodMap measurable_id)] at h
  exact h
end
end ColdStartV13.VisitStackAuxiliaryBPNativeLaw
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeLaw.actual
