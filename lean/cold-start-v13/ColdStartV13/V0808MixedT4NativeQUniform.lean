import ColdStartV13.V0808MixedT4NativeQ
import ColdStartV13.V0808MixedT4WeightedQUniform

/-! The same literal proof and coefficient, with one dimension-independent witness before the dimension binder. -/
namespace ColdStartV13.V0808MixedT4NativeQUniform
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open scoped MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space lift adjoint_apply_coord)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitArrayConditioning (ArraySpace)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain spareGain scaledSpare)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity pairDensity_contDiff)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPositionClockMarker (selectedBlock momentumBlock)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
open ColdStartV13.VisitMomentumForm (qCoordinates)
open ColdStartV13.VisitPhysicalMomentumLower (physicalClockOperator)
open ColdStartV13.VisitMomentumRegression
  (absoluteGain scaledPrior physicalNoiseVariance physicalMomentumPotential physical_noise_lower)
open ColdStartV13.VisitSpectralTailDecay (threshold)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced_mass)
open ColdStartV13.VisitReducedInitialRow (paddedCoeff_mass)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.HeatEquation (gaussian_density_contDiff_pos)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldSideHaar (face restore restore_meas rootLift)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog K retained spareDensity section_density point_block)
open ColdStartV13.V0808MixedT4SelectedBind (averaged_point)
open ColdStartV13.V0808MixedT4WeightedQ (canonical canonical_bill)
open ColdStartV13.V0808MixedT4NativeQ (selected selected_eq retained_mass_bounds)
noncomputable section

theorem actual :
    ∃ B : ℕ, ∀ {d : ℕ} (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
      (step time : ℕ) (g₁ g₂ : ℝ), let D := canonical C depth hist step time g₁ g₂
      ∀ {t a v : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
        (_ha : 10≤a) (_hav : a≤endPoint C.L) (_hv : v∈Icc (a+2) (a+3))
        (E : D.Ambient≃D.Ambient) (_he : D.Chart t E) (rv : D.Factor E v)
        (χ : ℝ→ℝ) (_hχ : Measurable χ) (_hχB : ∀ p,0≤χ p ∧ χ p≤1),
        let μ := D.fullLaw E v
        let U := D.highFaceMark t rv.fullDensity ∘ face D.spare
        let V := fun y=>‖selected D E t a v χ (split D.spare y)‖^2*‖U y‖^2
        Integrable V μ ∧
          (∫ y,V y ∂μ) ≤ ((threshold ((B:ℝ)+8) C.L v)^2+2)*(∫ y,‖U y‖^2 ∂μ) +
            8*(2:ℝ)^(-4*(C.L:ℝ)) := by
  obtain ⟨B,hQ⟩ := V0808MixedT4WeightedQUniform.canonical_bill
  refine ⟨B,?_⟩
  intro d C depth hist step time g₁ g₂ D t a v ht ha hav hv E he rv χ hχ hχB μ U V
  by_cases hd : 0<d
  swap
  · have hD : d=0 := by omega
    subst d
    have hZero (z : Space 0) : z=0 := by ext i; exact Fin.elim0 i
    have hU : U=0 := funext fun y=>hZero (U y)
    have hV : V=0 := by funext y; simp [V,hU]
    rw [hV,hU]
    exact ⟨integrable_zero _ _ _,by simp; positivity⟩
  let κ := K D rv
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let : MeasurableSpace (Space d→L[ℝ]Space d) := borel (Space d→L[ℝ]Space d)
  let : BorelSpace (Space d→L[ℝ]Space d) := ⟨rfl⟩
  let T := fun q : ((Space d)×D.Erased)×(Space d)=>physicalClockOperator (κ q.1) χ D.retainedMass a (a+1) v q.2
  have hTB := (V0808MixedT4PhysicalBorel.operator κ χ hχ D.retainedMass a (a+1) v).norm
  have hNative := selected_eq D (V0808DirectFourthWidth.actual_inputs C).2.1
    (VisitTerminalAllLabels.paths_inj C.p (C.H-1)) ht ha E he rv χ hχ (fun p=>(hχB p).1)
  have hΓ : μ.map (split D.spare)=retained D E ⊗ₘ observe κ (absoluteGain D.retainedMass v) := rv.fullSplit
  let : IsProbabilityMeasure (retained D E) := rv.retainedProb
  have hFst : (μ.map (split D.spare)).map Prod.fst=retained D E := by
    rw [hΓ]
    exact Measure.fst_compProd _ _
  have hP : selected D E t a v χ =ᵐ[μ.map (split D.spare)] T := by
    have hAt := ae_of_ae_map (μ:=μ.map (split D.spare)) measurable_fst.aemeasurable
      (hFst.symm ▸ hNative)
    exact hAt.mono (fun q hq=>hq q.2)
  have hObs : selected D E t a v χ ∘ split D.spare =ᵐ[μ] T ∘ split D.spare := by
    have mS : Measurable (split (d:=d) D.spare) := by
      unfold split V0808InitialHeldSideAE.eraseArray V0808InitialHeldSideAE.spare
      fun_prop
    exact ae_of_ae_map mS.aemeasurable hP
  have hT := hQ C depth hist step time g₁ g₂ ht ha hav hv hd E he rv χ hχ hχB T hTB (ae_of_all _ fun _ _=>rfl)
  have hEq : (fun y=>‖T (split D.spare y)‖^2*‖U y‖^2)=ᵐ[μ] V := by
    filter_upwards [hObs] with y hy
    change selected D E t a v χ (split D.spare y)=T (split D.spare y) at hy
    unfold V
    rw [hy]
  exact ⟨hT.1.congr hEq,(integral_congr_ae hEq.symm).le.trans hT.2⟩


end
end ColdStartV13.V0808MixedT4NativeQUniform
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeQUniform.actual
