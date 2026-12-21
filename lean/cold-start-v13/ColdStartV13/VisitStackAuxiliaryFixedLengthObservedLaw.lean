import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
import ColdStartV13.VisitTerminalRoughSourceKernel
import ColdStartV13.VisitNativeAncestralDensity

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitTerminalRoughSourceKernel (source apply_source)
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (Total grid H+1) d
local notation "B" => ArraySpace (M grid h) d

/-- The actual wide physical law at each deterministic length, before the
physical coordinate restriction and original chart. -/
def wide (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction grid H) (s p : ℝ) :
    Measure (X×A) :=
  let β := precisionGain p
  let e := full β (retained grid H ζ s)
  Λ.fst ⊗ₘ source Λ.condKernel β e

def take (hH : H=h+1) (y : X×A) : X×B :=
  (y.1,keep (select (p:=grid) (h:=h)) ((congrArg (fun j=>Total grid j+1) hH) ▸ y.2))

theorem measurable_take (hH : H=h+1) : Measurable (take (grid:=grid) (d:=d) hH) := by
  subst H
  exact measurable_fst.prodMk ((keep (select (p:=grid) (h:=h))).continuous.measurable.comp measurable_snd)

/-- Fixed-s observed law from the same physical old phase and the exact
compact restriction. `E` is the supplied original chart and is applied
to both sides, without comparing with a newly selected chart. -/
def observed (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction grid H) (s p : ℝ)
    (hH : H=h+1) (E : State d (M grid h)→State d (M grid h)) :
    Measure (State d (M grid h)) :=
  (wide Λ ζ s p).map (E ∘ take hH)

theorem wide_integral (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction grid H) (s p : ℝ) (hH : H=h+1) (E : State d (M grid h)→State d (M grid h))
    (hE : Measurable E) (G : State d (M grid h)→ℝ≥0∞) (hG : Measurable G) :
    let β := precisionGain p
    let e := full β (retained grid H ζ s)
    (∫⁻ z,G z ∂observed Λ ζ s p hH E)=
      ∫⁻ x,∫⁻ y,G (E (take hH (x,y))) ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst := by
  intro β e
  have hT : Measurable (E ∘ take hH) := hE.comp (measurable_take hH)
  rw [observed,lintegral_map hG hT]
  let κ : Kernel X A := source Λ.condKernel β e
  let f : X×A→ℝ≥0∞ := fun z=>G (E (take hH z))
  change (∫⁻ z,f z ∂(Λ.fst ⊗ₘ κ))=∫⁻ x,∫⁻ y,f (x,y)
    ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst
  have hQ := Measure.lintegral_compProd (μ:=Λ.fst) (κ:=κ) (f:=f) (hG.comp hT)
  exact hQ.trans (lintegral_congr (fun x=>congrArg (fun m=>∫⁻ y,f (x,y) ∂m)
    (apply_source Λ.condKernel β e x)))

theorem compact_integral (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hg : 1≤grid) (ζ : Reduction grid H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hH : H=h+1) (E : State d (M grid h)→State d (M grid h))
    (hE : Measurable E) (G : State d (M grid h)→ℝ≥0∞) (hG : Measurable G) :
    let β := precisionGain p
    let ζ' : Reduction grid (h+1) := hH ▸ ζ
    let b := column ζ' s p
    (∫⁻ z,G z ∂observed Λ ζ s p hH E)=
      ∫⁻ x,∫⁻ y,G (E (x,y)) ∂(sourceRetainedJoint (Λ.condKernel x) (lift b) β).fst ∂Λ.fst := by
  subst H
  intro β ζ' b
  let e := full β (retained grid (h+1) ζ s)
  let I := select (p:=grid) (h:=h)
  rw [wide_integral Λ ζ s p rfl E hE G hG]
  apply lintegral_congr
  intro x
  let μ := Λ.condKernel x
  let F := fun y : B=>G (E (x,y))
  have hF : Measurable F := hG.comp (hE.comp (measurable_const.prodMk measurable_id))
  have hkeep := (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) hg ζ hs hp).2.2 μ
  change (∫⁻ y,F (keep I y) ∂(sourceRetainedJoint μ (axis β e) β).fst)=
    ∫⁻ y,F y ∂(sourceRetainedJoint μ (lift b) β).fst
  rw [←lintegral_map hF (keep I).continuous.measurable,hkeep]

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw.measurable_take
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw.wide_integral
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw.compact_integral
