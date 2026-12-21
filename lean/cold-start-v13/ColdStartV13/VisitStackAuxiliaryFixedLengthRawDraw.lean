import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitStackAuxiliaryRawSourceCore
import ColdStartV13.VisitActualPhaseMomentumL2

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualPhaseMomentumL2 (actual_observed_cond fibre_eq)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed compact_integral)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d

def fill (Q : X→L[ℝ]A) (z : (X×X)×A) : State d (M grid h) :=
  (z.1.1,replaceProjection Q z.1.2 z.2)

theorem measurable_fill (Q : X→L[ℝ]A) : Measurable (fill Q) := by
  unfold fill replaceProjection
  fun_prop

/-- The exact fixed-length compact raw bank is reconstructed from the
actual previous phase OU read and the independent original normal
complement. No comparison Gaussian replacement of the phase occurs. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := precisionGain p
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    observed Λ ζ s p hH (id : State d (M grid h)→State d (M grid h))=
      ((momentumObservedLaw Λ β (√(1-β^2))).prod (stdGaussian A)).map (fill (lift b)) := by
  intro β b
  let Q := lift (d:=d) b
  have hβ : 0<β := (precisionGain_bounds hp).1
  have hb : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using (precisionGain_bounds hp).2.2)
  have hfill : Measurable (fill Q) := measurable_fill Q
  refine Measure.ext_of_lintegral _ (fun G hG=>?_ )
  rw [lintegral_map hG hfill]
  let F := fun z : (X×X)×A=>G (fill Q z)
  let V := fun w : X×X=>∫⁻ y,F (w,y) ∂stdGaussian A
  have hF : Measurable F := hG.comp hfill
  have hV : Measurable V := hF.lintegral_prod_right'
  have hInt := Measure.lintegral_compProd (μ:=Λ.fst)
    (κ:=VisitActualPhaseMomentumL2.fibre Λ.condKernel β) (f:=V) hV
  calc
    _=∫⁻ x,∫⁻ y,G (x,y) ∂(sourceRetainedJoint (Λ.condKernel x) Q β).fst ∂Λ.fst :=
      compact_integral Λ hg ζ hs hp hH id measurable_id G hG
    _=∫⁻ x,∫⁻ w,V (x,w) ∂VisitActualPhaseMomentumL2.fibre Λ.condKernel β x ∂Λ.fst := by
      apply lintegral_congr
      intro x
      let μ := Λ.condKernel x
      let Gx := fun y : A=>G (x,y)
      let R := fun u : X×A=>replaceProjection Q u.1 u.2
      have hGx : Measurable Gx := hG.comp (measurable_const.prodMk measurable_id)
      have hR : Measurable R := by unfold R replaceProjection; fun_prop
      have hJ : Measurable (Gx ∘ R) := hGx.comp hR
      rw [VisitStackAuxiliaryRawSourceCore.canonical μ Q β,lintegral_map hGx hR,
        fibre_eq Λ.condKernel hβ hb x]
      exact lintegral_prod (Gx ∘ R) hJ.aemeasurable
    _=∫⁻ w,V w ∂momentumObservedLaw Λ β (√(1-β^2)) := by
      rw [actual_observed_cond Λ hβ hb]
      exact hInt.symm
    _=_ := (lintegral_prod F hF.aemeasurable).symm

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw.measurable_fill
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw.actual
