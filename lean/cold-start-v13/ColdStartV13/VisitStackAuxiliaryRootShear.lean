import ColdStartV13.VisitStackFullSourceLaw

namespace ColdStartV13.VisitStackAuxiliaryRootShear
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitStackFullSourceLaw ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackNativeComplementFactor ColdStartV13.VisitStackParallelDet
open ColdStartV13.VisitComplementDensity ColdStartV13.GaussianPosterior
open ColdStartV13.VisitStackConditionalReference ColdStartV13.ComparisonPhysicalDraws
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- Fixed terminal position means exactly X=Y-tB, not a reconditioned
root. The physical zero-th block is left untouched by this pullback. -/
def unshear (j : Fin m) (t : ℝ) : S→L[ℝ]S :=
  (ContinuousLinearMap.fst ℝ X A - t •
    ((readBlock (d:=d) j).comp (ContinuousLinearMap.snd ℝ X A))).prod
      (ContinuousLinearMap.snd ℝ X A)

theorem unshear_apply (j : Fin m) (t : ℝ) (y : S) :
    unshear j t y=(y.1-t • readBlock j y.2,y.2) := rfl

/-- The actual root thermal Book uses the very same outgoing
position reference at Y=X+tB_c and the full ambient Gaussian. -/
theorem reference (ν : Measure X) [IsProbabilityMeasure ν] (j : Fin m)
    (t ρ : ℝ) (b : X×X→X) (y : S) :
    let r : Slots m 0 := .root j
    let hr : r.rows.Nodup := List.nodup_singleton _
    let D := VisitStackParallelDet.split (r.pack (d:=d)) r.fill (pack_fill r hr)
    obsRef ν (.root t b) ρ (r.pack y)*gaussianComplement r (D y).2 =
      heat ν ρ (y.1+t • readBlock j y.2)*stdDensity y.2 := by
  intro r hr D
  have h := actual_ref r hr ν y
  change heat ν 1 y.1*stdDensity y.2 =
    (heat ν 1 y.1*gammaTape (r.pack y))*gaussianComplement r (D y).2 at h
  have hγ : stdDensity y.2=gammaTape (r.pack y)*gaussianComplement r (D y).2 :=
    mul_left_cancel₀ (heat_pos ν (zero_lt_one : (0:ℝ)<1) y.1).ne'
      (h.trans (by ring))
  change heat ν ρ (y.1+t • readBlock j y.2)*gammaTape (r.pack y)*
    gaussianComplement r (D y).2=_
  rw [hγ]
  ring

/-- The literal relative score after the root shear; no reference
covector from the initial X can be used after freezing Y. -/
theorem correct_derivative (j : Fin m) (t : ℝ) (L : S→ℝ) (hL : Differentiable ℝ L)
    (y : S) (v : X) (w : A) :
    fderiv ℝ (L ∘ unshear j t) y (v,w) =
      fderiv ℝ L (unshear j t y) (v,w) -
        t * fderiv ℝ L (unshear j t y) (readBlock j w,0) := by
  have h := ((hL (unshear j t y)).hasFDerivAt.comp y (unshear j t).hasFDerivAt).fderiv
  change fderiv ℝ (L ∘ unshear j t) y=(fderiv ℝ L (unshear j t y)).comp (unshear j t) at h
  rw [h,ContinuousLinearMap.comp_apply,unshear_apply j t (v,w)]
  have hp : (v-t • readBlock j w,w)=(v,w)-t • (readBlock j w,(0:A)) := by simp
  rw [hp,map_sub,map_smul,smul_eq_mul]

end
end ColdStartV13.VisitStackAuxiliaryRootShear
#print axioms ColdStartV13.VisitStackAuxiliaryRootShear.reference
#print axioms ColdStartV13.VisitStackAuxiliaryRootShear.correct_derivative
