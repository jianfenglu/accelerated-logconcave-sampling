import ColdStartV13.VisitStackAuxiliaryBPPackMarks
import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection

namespace ColdStartV13.VisitStackAuxiliaryBPSamePhysicalCE
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalActualUpperLaw ColdStartV13.VisitTerminalCalibratedDirect
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open scoped RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d (n+1)
local notation "B" => Block d n
local notation "γ" => stdGaussian X

/-- All true scalar tests on the same packed old/spare law determine
the whole original CE on the literal hi input. No change of Gaussian
sequence, array, old X/Y, or freshly added independent draw. -/
theorem actual (μ : Measure S) [IsProbabilityMeasure μ] (η : Fin n→ℝ) (p : ℝ)
    (Z : S→X) (W : B→X) (cZ : Continuous Z) (cW : Continuous W) (iZ : Integrable Z μ) :
    let σ := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let τ := Real.sqrt (1-σ^2)
    let T : B×X→L[ℝ]B := VisitTerminalNativeUpperScores.read σ τ
    let O := hi (fun x : S=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
    let π := (μ.map pack).prod γ
    (∀ q : X,π[(fun a : B×X=>inner ℝ (Z (unpack a.1)) q)|MeasurableSpace.comap T inferInstance]
      =ᵐ[π] (fun a : B×X=>inner ℝ (W (T a)) q)) →
    (μ.prod γ)[Z ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] (W ∘ O) := by
  intro σ τ T O π h
  let zo := Z ∘ (unpack (d:=d) (m:=n))
  have czo : Continuous zo := cZ.comp (equiv d n).symm.continuous
  have mp : Measurable (pack (d:=d) (m:=n)) := (equiv d n).continuous.measurable
  let : IsProbabilityMeasure (μ.map (pack (d:=d) (m:=n))) :=
    (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  have he (x : S) : unpack (pack x)=x := (equiv d n).left_inv x
  have iP : Integrable zo (μ.map pack) := by
    apply (integrable_map_measure czo.stronglyMeasurable.aestronglyMeasurable mp.aemeasurable).mpr
    have H : zo ∘ pack=Z := funext fun x=>congrArg Z (he x)
    rwa [H]
  have iQ : Integrable (zo ∘ Prod.fst) π := iP.comp_fst γ
  have Hv := VisitTerminalNativeBasisProjection.vectors (I:=Fin d) π T (zo ∘ Prod.fst) iQ W 1
    (fun i=>by
      filter_upwards [h (std i)] with a ha
      change π[(fun b : B×X=>inner ℝ ((zo ∘ Prod.fst) b) (std i))|
        MeasurableSpace.comap T inferInstance] a=inner ℝ (W (T a)) (std i) at ha
      rw [one_mul]
      exact ha.symm)
  have HP : π[(zo ∘ Prod.fst)|MeasurableSpace.comap T inferInstance]=ᵐ[π] (W ∘ T) :=
    Hv.symm.mono (fun x hx=>by
      change _=W (T x)
      simpa only [one_smul] using hx)
  have H := VisitStackAuxiliaryBPPackMarks.marked μ η p zo W czo.stronglyMeasurable cW.stronglyMeasurable iQ HP
  have hZ : (fun a : S×X=>zo (pack a.1))=Z ∘ Prod.fst := funext fun a=>congrArg Z (he a.1)
  change (μ.prod γ)[(fun a : S×X=>zo (pack a.1))|MeasurableSpace.comap O inferInstance]=ᵐ[
    μ.prod γ] (W ∘ O) at H
  rwa [hZ] at H

end
end ColdStartV13.VisitStackAuxiliaryBPSamePhysicalCE
#print axioms ColdStartV13.VisitStackAuxiliaryBPSamePhysicalCE.actual
