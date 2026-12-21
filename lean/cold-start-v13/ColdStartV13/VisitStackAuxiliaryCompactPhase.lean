import ColdStartV13.VisitStackAuxiliaryCompactColumn
import ColdStartV13.VisitStackAuxiliaryRawConditioning
import ColdStartV13.VisitStackAuxiliaryRawCast
import ColdStartV13.ScheduledComparisonLaw

namespace ColdStartV13.VisitStackAuxiliaryCompactPhase
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitStackAuxiliaryRawCast ColdStartV13.VisitStackAuxiliaryCompactColumn
open ColdStartV13.VisitStackAuxiliaryTreeRestriction ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientSourceBochner
open scoped ENNReal
noncomputable section
variable {d grid rows h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

theorem measurable_cast {m n : ℕ} (hEq : m=n) :
    Measurable (castArray (d:=d) hEq) := by
  subst n
  exact measurable_id

theorem raw_reindex_map {m n : ℕ} (hEq : m=n) (Γ : Measure (State d m)) :
    reindex hEq Γ=Γ.map (fun y : State d m=>(y.1,castArray hEq y.2)) := by
  subst n
  change Γ=Γ.map id
  rw [Measure.map_id]

/-- Exact same original phase and tagged compact tape at finite
precision, integrated against the full native coefficient source.
The retained momentum direction is the original arbitrary ζ, and the
spare is included before compact restriction. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (step time₀ : ℕ) (hg : 1≤grid)
    (g₁ g₂ : ℝ) (ζ : Reduction grid (h+1)) {p : ℝ} (hp : 10≤p) :
    let n₀ := (paddedRows grid (h+1) (Wn grid h) g₁ g₂).length
    let m₀ := physicalCount grid h+Wn grid h
    let hLen : n₀=m₀ := paddedRows_length grid (h+1) (Wn grid h) g₁ g₂
    let hCast : n₀+1=m₀+1 := congrArg (·+1) hLen
    let ζ' := fun i=>reduceAt ζ (i.cast hLen)
    let Λ := phaseLaw F depth ξ history (step+1)
    let Γ := reindex hCast (rawLaw F depth ξ history step (h+1) (Wn grid h) time₀ g₁ g₂ (paths grid h) ζ' p)
    let len := sampleLength (1/16) g₁ g₂
    let β := precisionGain p
    let e := full β (retained grid (h+1) ζ len)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
    ∀ J : State d (m₀+1)→ℝ≥0∞,Measurable J →
      (∫⁻ z,J z ∂Γ)=∫⁻ x,∫⁻ y,J (x,keep (select (p:=grid) (h:=h)) y)
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst := by
  intro n₀ m₀ hLen hCast ζ' Λ Γ len β e J hJ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
  let φ := fun z : State d (n₀+1)=>(z.1,castArray hCast z.2)
  have hm₀ : Measurable (fun z : State d (n₀+1)=>castArray hCast z.2) :=
    (measurable_cast hCast).comp measurable_snd
  have hφ : Measurable φ := measurable_fst.prodMk hm₀
  let raw := rawLaw F depth ξ history step (h+1) (Wn grid h) time₀ g₁ g₂ (paths grid h) ζ' p
  change (∫⁻ z,J z ∂reindex hCast raw)=_
  rw [raw_reindex_map]
  have hPush : (∫⁻ z,J z ∂raw.map φ)=(∫⁻ z,J (φ z) ∂raw) := lintegral_map hJ hφ
  change (∫⁻ z,J z ∂raw.map φ)=_
  rw [hPush]
  have hPhase := VisitStackAuxiliaryRawConditioning.native F depth ξ history step (h+1)
    (Wn grid h) time₀ hg g₁ g₂ (paths grid h) (paths_inj grid h) ζ'
      (fun i=>(reduceAt_mem ζ (i.cast hLen)).1) (fun i=>(reduceAt_mem ζ (i.cast hLen)).2)
      hp (fun y=>J (φ y)) (hJ.comp hφ)
  rw [hPhase]
  apply lintegral_congr
  intro x
  let μ := Λ.condKernel x
  let η := reduced (paddedCoeff grid (h+1) (Wn grid h) g₁ g₂) ζ'
  let b := observedColumn (spareCompletion η) (Fin.last n₀) β
  let b' := observedColumn
      (spareCompletion (fun j=>η (j.cast hLen.symm))) (Fin.last m₀) β
  let φx := fun y : ArraySpace (m₀+1) d=>J (x,y)
  have hφx : Measurable φx := hJ.comp (measurable_const.prodMk measurable_id)
  have hQ : ((sourceRetainedJoint μ (lift b) β).fst).map (castArray hCast)=
      (sourceRetainedJoint μ (lift b') β).fst := by
    rw [cast_source]
    exact congrArg (fun e => (sourceRetainedJoint μ (lift e) β).fst) (cast_observed hLen η β)
  have hKeep := VisitStackAuxiliaryCompactColumn.actual (d:=d) (h:=h) hg μ ζ g₁ g₂ hp
  change ((sourceRetainedJoint μ (axis β e) β).fst).map (keep (select (p:=grid) (h:=h)))=
    (sourceRetainedJoint μ (lift b') β).fst at hKeep
  change (∫⁻ y,φx (castArray hCast y) ∂(sourceRetainedJoint μ (lift b) β).fst)=
      ∫⁻ y,φx (keep (select (p:=grid) (h:=h)) y) ∂(sourceRetainedJoint μ (axis β e) β).fst
  let L₀ := (sourceRetainedJoint μ (lift b) β).fst
  let L₁ := (sourceRetainedJoint μ (axis β e) β).fst
  have hL : (∫⁻ y,φx y ∂L₀.map (castArray hCast))=(∫⁻ y,φx (castArray hCast y) ∂L₀) :=
    lintegral_map hφx (measurable_cast hCast)
  let K := keep (d:=d) (select (p:=grid) (h:=h))
  have hR : (∫⁻ y,φx y ∂L₁.map K)=(∫⁻ y,φx (K y) ∂L₁) := lintegral_map hφx K.continuous.measurable
  change (∫⁻ y,φx (castArray hCast y) ∂L₀)=(∫⁻ y,φx (K y) ∂L₁)
  rw [←hL,←hR]
  exact congrArg (fun ν=>∫⁻ y,φx y ∂ν) (hQ.trans hKeep.symm)
end
end ColdStartV13.VisitStackAuxiliaryCompactPhase
#print axioms ColdStartV13.VisitStackAuxiliaryCompactPhase.actual
