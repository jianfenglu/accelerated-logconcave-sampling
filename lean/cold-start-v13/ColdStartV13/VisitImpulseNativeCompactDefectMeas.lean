import ColdStartV13.VisitImpulseNativeCompactDefectRead

namespace ColdStartV13.VisitImpulseNativeCompactDefectMeas
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactClockReads ColdStartV13.VisitImpulseNativeCompactDefectRead
open ColdStartV13.VisitImpulsePhysicalFibreDefect
noncomputable section

variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "Y" => ArraySpace (Total p (h+1)+1) d

theorem padded (F : Frame p q L X) (t : ℝ) (w : N p h)
    (hF : ∀ u : ℝ,0<u→u≤1→ContDiff ℝ 1 (F.force u)) :
    Measurable (fun z : X×Y => paddedDefect F z.1 t w z.2) := by
  let J := reads p (h+1) d
  let B : X×Y→L[ℝ]Retained p (h+1) d :=
    VisitCoefficientSplitArray.keep.comp (ContinuousLinearMap.snd ℝ X Y)
  let i := w.val.2.1
  let path := rayPath w.val
  have hx : LipschitzWith 1 (Prod.fst : X×Y→X) := LipschitzWith.prod_fst
  obtain ⟨_,hc⟩ := F.physicalCenter_lipschitz hx
    (J.Z.lipschitzWith.comp B.lipschitzWith)
    (fun k=>⟨_,(J.W k).lipschitzWith.comp B.lipschitzWith⟩)
    (fun k=>⟨_,(J.G k).lipschitzWith.comp B.lipschitzWith⟩) i path
  have hC : Continuous (fun z : X×Y=>center F z.1 i path z.2) := hc.continuous
  let hr := radius_bounds F.q_pos F.q_ceil i path
  have hP : Continuous (fun z : X×Y =>
      (readBlock (noise (tag w)).castSucc z.2,readBlock (active (tag w)).castSucc z.2)) :=
    ((readBlock _).continuous.comp continuous_snd).prodMk
      ((readBlock _).continuous.comp continuous_snd)
  exact (defect_measurable F hr.1 hr.2 t hF).comp (hC.measurable.prodMk hP.measurable)

/-- Compact and padded log tests are measurable jointly in the genuinely
retained old position and raw arrays, not just under a chosen fibre. -/
theorem actual (F : Frame p q L X) (g₁ g₂ t : ℝ) (w : N p h)
    (hF : ∀ u : ℝ,0<u→u≤1→ContDiff ℝ 1 (F.force u)) :
    Measurable (rawDefect F g₁ g₂ t w) := by
  let R := VisitSubarrayCoordinates.keep (d:=d) (select (p:=p) (h:=h))
  let J : X×A→X×Y := fun z=>(z.1,R.adjoint z.2)
  have hJ : Measurable J :=
    measurable_fst.prodMk (R.adjoint.continuous.measurable.comp measurable_snd)
  have hRR : R.comp R.adjoint=ContinuousLinearMap.id ℝ A :=
    VisitSubarrayCoordinates.keep_coisometry (select (p:=p) (h:=h))
  have hEq : (fun z : X×Y=>paddedDefect F z.1 t w z.2) ∘ J=rawDefect F g₁ g₂ t w := by
    funext z
    have hR : R (R.adjoint z.2)=z.2 := congrArg (fun H : A→L[ℝ]A=>H z.2) hRR
    exact ((pointwise F g₁ g₂ z.1 t w (R.adjoint z.2)).symm.trans
      (congrArg (fun a : A=>rawDefect F g₁ g₂ t w (z.1,a)) hR))
  rw [←hEq]
  exact (padded F t w hF).comp hJ

end
end ColdStartV13.VisitImpulseNativeCompactDefectMeas
#print axioms ColdStartV13.VisitImpulseNativeCompactDefectMeas.actual
