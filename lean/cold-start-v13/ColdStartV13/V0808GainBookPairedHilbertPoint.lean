import ColdStartV13.V0808GainBookHilbertPoint
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.VisitStackScheduledReference
import ColdStartV13.VisitNativeTranslatedReference
import ColdStartV13.VisitActualAngularMixed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Keep both nonnegative Hilbert components, on the literal Book.
The old array-price theorem discarded the position component only
at its final line. Retaining it does not change the paid marks,
the exact original coefficients, or the law. -/
namespace ColdStartV13.V0808GainBookPairedHilbertPoint
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes (pack)
open ColdStartV13.VisitStackScaledPath (Program center weightsOk)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackActualReferenceProduct (Book gammaTape obsRef origin)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackFullSourceLaw (fitted rawLog observedLog scaledScore)
open ColdStartV13.VisitStackOriginalWeightedScore (difference dx dA squared)
open ColdStartV13.VisitStackFullLagPrice (undo)
open ColdStartV13.VisitStackNativeComplementFactor (actual_ref gaussianComplement)
open ColdStartV13.VisitStackConditionalReference (heat heat_pos)
open ColdStartV13.VisitStackScheduledReference (heat_eq)
open ColdStartV13.VisitNativeChronologicalBridge (packs_position assignedRadius assignedRadius_pos)
open ColdStartV13.VisitStackParallelDet (split)
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitStackRawRefRegularity (inverse_regular)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets input_spatial log_std_fderiv mid)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeArrayBilinear (G array_covector)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitGainNativeSpare (momentum)
open scoped ENNReal BigOperators ContDiff RealInnerProductSpace
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "H" => WithLp 2 S
local notation "T" => Tape X n

open ColdStartV13.V0808GainBookHilbertPoint (reference raw_smooth raw_array)

/-- The original full-Hilbert row price, on the existing Book and
chart. This pointwise bound may be integrated on the exact scheduled
observation without a separate integrability hypothesis. -/
theorem actual {ν : Measure X} [IsProbabilityMeasure ν] {R : Radii n}
    {P : Program X n} {ρ : ℝ} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book ν R P ρ e j) (hρ : 0<ρ) (hP : weightsOk (scaled R P))
    (he : ContDiff ℝ 3 e) (r : Slots m n) (hr : r.rows.Nodup) (D : A→L[ℝ]X)
    (hCenter : ∀ y : S,center P (r.pack y)=y.1+D y.2)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z) (b : Fin m→ℝ) :
    let E := fitted r hr e
    let L := fun y : S=>Real.log (ColdStartV13.VisitChartContinuity.obs E (raw k b) y/
      ColdStartV13.VisitNativeTranslatedReference.ref ν (ρ^2) D y)
    let a := assignedRadius r R
    let K := scale (d:=d) a (fun i=>(assignedRadius_pos r R i).ne')
    let h := fun y=>G L y-lift b (Z k b E y)
    ∃ M : S→ReadIdx n→X, Continuous M ∧
      (∀ y,Marked ν R P e j (r.pack y)
        ((fderiv ℝ (rawLog ν (raw k b)) (E.symm y)).comp r.fill) (M y)) ∧
      ∀ y,ENNReal.ofReal (‖dx (fderiv ℝ L y-fderiv ℝ (rawLog ν (raw k b)) (E.symm y))‖^2+
        ‖K.symm (h y)‖^2) ≤
        ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*∑ i,ENNReal.ofReal (‖M y i‖^2) := by
  intro E L a K h
  let f := raw k b
  have hF := raw_jets k hk hkP b
  have hRaw := raw_smooth ν k hk hkP b
  let A₀ := undo (d:=d) r R
  obtain ⟨M,hM,hMark,hPay⟩ := VisitStackFullLagPrice.actual B hρ hP r hr f hF.2 hRaw
  let N := M ∘ A₀.symm
  have hChart : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm :=
    parallelChart_jets r.pack r.fill (pack_fill r hr) e he (inverse_regular B)
  have hObs (y : S) : 0 < ColdStartV13.VisitChartContinuity.obs E f y := by
    have hn := (VisitChartContinuity.det_inverse (C:=E.symm)
      (hChart.2.differentiable (by norm_num)) (hChart.1.differentiable (by norm_num)) y).1
    exact mul_pos (abs_pos.mpr hn) (hF.2 _)
  have hL : L=observedLog ν P ρ r hr e f := by
    funext y
    have hRef : 0<ColdStartV13.VisitNativeTranslatedReference.ref ν (ρ^2) D y := by
      change 0<ColdStartV13.HeatEquation.density ν (ρ^2) (y.1+D y.2)*stdDensity y.2
      rw [←heat_eq]
      exact mul_pos (heat_pos ν hρ _) (stdDensity_pos _)
    change Real.log (ColdStartV13.VisitChartContinuity.obs E f y/
      ColdStartV13.VisitNativeTranslatedReference.ref ν (ρ^2) D y)=_
    rw [Real.log_div (hObs y).ne' hRef.ne']
    unfold observedLog
    rw [reference ν P ρ r hr D hCenter y]
    rfl
  refine ⟨N,hM.comp A₀.symm.continuous,?_,fun y=>?_⟩
  · intro y
    have hy := hMark (A₀.symm y)
    change Marked ν R P e j (r.pack (A₀ (A₀.symm y)))
      ((fderiv ℝ (rawLog ν f) (E.symm (A₀ (A₀.symm y)))).comp r.fill) (N y) at hy
    rwa [A₀.apply_symm_apply] at hy
  · let w := A₀.symm y
    have hArr : h y=dA (difference ν P ρ r hr e f y) := by
      rw [show h y=G L y-lift b (Z k b E y) from rfl,hL]
      rw [show Z k b E y=momentum k b (E.symm y) from rfl,←raw_array ν k hk hkP b (E.symm y)]
      apply ext_inner_right ℝ
      intro v
      rw [inner_sub_left,array_covector,array_covector]
      unfold dA difference
      rw [toDual_symm_apply,ContinuousLinearMap.comp_apply,_root_.sub_apply]
      rfl
    have hh := squared B hρ r hr f hF.2 hRaw w
    change ‖scaledScore ν R P ρ r hr e f w‖^2 =
      ‖dx (difference ν P ρ r hr e f (A₀ w))‖^2+
      ‖K.symm (dA (difference ν P ρ r hr e f (A₀ w)))‖^2 at hh
    rw [show A₀ w=y from A₀.apply_symm_apply y,←hArr] at hh
    have hp := hPay (Measure.dirac w)
    change (∫⁻ u,ENNReal.ofReal (‖scaledScore ν R P ρ r hr e f u‖^2) ∂Measure.dirac w) ≤
      ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*
       ∑ i,∫⁻ u,ENNReal.ofReal (‖M u i‖^2) ∂Measure.dirac w at hp
    simp only [lintegral_dirac] at hp
    have hDX : dx (difference ν P ρ r hr e f y)=
        dx (fderiv ℝ L y-fderiv ℝ (rawLog ν (raw k b)) (E.symm y)) := by
      unfold difference
      rw [←hL]
    rw [hDX] at hh
    exact (ENNReal.ofReal_le_ofReal hh.symm.le).trans hp

#assert_standard_axioms ColdStartV13.V0808GainBookPairedHilbertPoint.actual
end
end ColdStartV13.V0808GainBookPairedHilbertPoint
