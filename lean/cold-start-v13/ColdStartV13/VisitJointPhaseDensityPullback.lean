import ColdStartV13.VisitJointPhaseDensityEnvelope
import Mathlib.MeasureTheory.Function.Jacobian

/-! Pull the positive density from exact whitened coordinates back
to the original Euclidean position/momentum coordinates, including
the actual linear Jacobian. Derivative ratios ignore no change of law. -/
namespace ColdStartV13.VisitJointPhaseDensityPullback
open MeasureTheory Set WithLp
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitJointPhaseDensityEnvelope
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatEquation
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem map_density_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {T : X → Y} (hT : Measurable T) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ T)).map T = (μ.map T).withDensity f := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    Measure.restrict_map hT hs, lintegral_map hf hT]
  rfl

theorem map_continuous_linear_density (μ : Measure E) [μ.IsAddHaarMeasure] (W : E ≃L[ℝ] E) (p : E → ℝ)
    (hp : Continuous p) (hpos : ∀ y, 0 ≤ p y) :
    let J := |W.toContinuousLinearMap.det|
    (densityLaw μ (fun x => J*p (W x))).map W = densityLaw μ p := by
  intro J
  have hVol := map_withDensity_abs_det_fderiv_eq_addHaar μ
    (s:=univ) (f:=W) (f':= fun _ => W.toContinuousLinearMap)
    MeasurableSet.univ.nullMeasurableSet
    (fun _ _ => W.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    W.injective.injOn
  have hV : ((ENNReal.ofReal J) • μ).map W = μ := by
    have hImage : Set.image (fun x : E => W x) Set.univ = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact W.surjective y
    simpa only [Measure.restrict_univ, hImage, withDensity_const, J] using hVol
  let g : E → ℝ≥0∞ := fun y => ENNReal.ofReal (p y)
  have hg : Measurable g := hp.measurable.ennreal_ofReal
  have hD : densityLaw μ (fun x => J*p (W x)) =
      ((ENNReal.ofReal J) • μ).withDensity (g ∘ W) := by
    ext s hs
    rw [densityLaw, withDensity_apply _ hs, withDensity_apply _ hs,
      Measure.restrict_smul, lintegral_smul_measure]
    change _ = ENNReal.ofReal J * _
    rw [← lintegral_const_mul _ (hg.comp W.continuous.measurable)]
    apply lintegral_congr fun x => ?_
    exact ENNReal.ofReal_mul' (hpos (W x))
  rw [hD, map_density_pullback _ W.continuous.measurable hg, hV]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pullback_density_gradient_ratio (W : E ≃L[ℝ] E) (p : E → ℝ)
    (hp : ContDiff ℝ 1 p) (hpos : ∀ y, 0 ≤ p y) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ y, ‖fderiv ℝ p y‖ ≤ C*(1+‖y‖)*p y) :
    let J := |W.toContinuousLinearMap.det|
    let f := fun x => J*p (W x)
    ∀ x, ‖fderiv ℝ f x‖ ≤ (C*‖W.toContinuousLinearMap‖*(1+‖W.toContinuousLinearMap‖))*
      (1+‖x‖)*f x := by
  intro J f x
  let T := W.toContinuousLinearMap
  have hd := ((hp.differentiable one_ne_zero (W x)).hasFDerivAt.comp x T.hasFDerivAt).const_mul J
  have hf : fderiv ℝ f x = J • ((fderiv ℝ p (W x)).comp T) := hd.fderiv
  have hJ : 0 ≤ J := abs_nonneg _
  have hX : 1 + ‖W x‖ ≤ (1+‖T‖)*(1+‖x‖) := by
    have hh := T.le_opNorm x
    change ‖W x‖ ≤ _ at hh
    nlinarith only [hh, norm_nonneg x, norm_nonneg T]
  rw [hf, norm_smul, Real.norm_of_nonneg hJ]
  calc
    _ ≤ J*(‖fderiv ℝ p (W x)‖*‖T‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hJ
    _ ≤ J*((C*(1+‖W x‖)*p (W x))*‖T‖) := by gcongr; exact hg _
    _ ≤ J*((C*((1+‖T‖)*(1+‖x‖))*p (W x))*‖T‖) := by
      have hh := hpos (W x)
      gcongr
    _ = _ := by dsimp [f]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def phaseWhiteEquiv {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) :
    Joint E ≃L[ℝ] Joint E :=
  let U := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let X : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft
    (Units.mk0 b⁻¹ (inv_ne_zero hb.ne'))
  let P : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft
    (Units.mk0 (Real.sqrt (1+ξ)/Real.sqrt ξ) (by positivity))
  U.trans ((X.prodCongr P).trans U.symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phaseWhiteEquiv_apply {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) (z : E×E) :
    phaseWhiteEquiv hb hξ (WithLp.toLp 2 z) =
      WithLp.toLp 2 (b⁻¹ • z.1, (Real.sqrt (1+ξ) / Real.sqrt ξ) • z.2) := rfl

omit [FiniteDimensional ℝ E] in
theorem continuous_linear_map_cancel (W : E ≃L[ℝ] E) (μ ν : Measure E)
    (h : μ.map W = ν.map W) : μ = ν := by
  have he := congrArg (Measure.map W.symm) h
  rw [Measure.map_map W.symm.continuous.measurable W.continuous.measurable,
    Measure.map_map W.symm.continuous.measurable W.continuous.measurable] at he
  have hId : (W.symm : E → E) ∘ W = id := funext fun _ => W.symm_apply_apply _
  simpa [hId] using he

open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Positive C² density and linear gradient ratio of the true next
phase in the original position/momentum ℓ² coordinates. The exact
Jacobian depends on the actual step length and refresh variance. -/
theorem actual_phase_density_envelope {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) :
    let b := length (history j).1 (history j).2
    let prior := beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b
      (frozenImpulse F depth (history j).1 (history j).2)
    let W := phaseWhiteEquiv (E:=Space d) (length_pos (history j).1 (history j).2) hξ
    let ρ := prior.map (inputWhite b ξ)
    let f := fun x => |W.toContinuousLinearMap.det| * density ρ 1 (W x)
    (phaseLaw F depth ξ history (j+1)).map (WithLp.toLp 2) =
      densityLaw volume f ∧
    ContDiff ℝ 2 f ∧ (∀ y, 0 < f y) ∧
    ∃ C > (0:ℝ), ∀ y, ‖fderiv ℝ f y‖ ≤ C*(1+‖y‖)*f y := by
  intro b prior W ρ f
  obtain ⟨hμ,hDiff,hPos,C,hC,hG⟩ := actual_phase_white_density_envelope F depth hξ history j
  change (phaseLaw F depth ξ history (j+1)).map (outputWhite b ξ) =
    densityLaw volume (density ρ 1) at hμ
  change ContDiff ℝ 2 (density ρ 1) at hDiff
  have hP : ∀ y, 0 < density ρ 1 y := hPos
  have hh : (densityLaw volume f).map W = densityLaw volume (density ρ 1) :=
    map_continuous_linear_density volume W _ hDiff.continuous (fun x => (hP x).le)
  have hEq : ((phaseLaw F depth ξ history (j+1)).map (WithLp.toLp 2)).map W =
      (densityLaw volume f).map W := by
    rw [Measure.map_map W.continuous.measurable (WithLp.measurable_toLp _ _)]
    exact hμ.trans hh.symm
  refine ⟨continuous_linear_map_cancel W _ _ hEq,?_,?_,?_⟩
  · exact contDiff_const.mul (hDiff.comp W.toContinuousLinearMap.contDiff)
  · intro y
    have hdet : W.toContinuousLinearMap.det ≠ 0 := by
      have hh : (↑W.toLinearEquiv.det : ℝ) ≠ 0 := (W.toLinearEquiv.det).ne_zero
      change LinearMap.det W.toLinearEquiv.toLinearMap ≠ 0
      simpa only [LinearEquiv.coe_det] using hh
    exact mul_pos (abs_pos.mpr hdet) (hP _)
  · have hh := pullback_density_gradient_ratio W (density ρ 1) (hDiff.of_le (by norm_num))
      (fun y => (hP y).le) hC.le (fun y => (hG y).1)
    let B := C*‖W.toContinuousLinearMap‖*(1+‖W.toContinuousLinearMap‖)
    refine ⟨B+1,by dsimp [B]; positivity,fun y => (hh y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith)
      (by positivity)) (mul_nonneg (abs_nonneg _) (hP _).le)

end
end ColdStartV13.VisitJointPhaseDensityPullback
#print axioms ColdStartV13.VisitJointPhaseDensityPullback.map_continuous_linear_density
#print axioms ColdStartV13.VisitJointPhaseDensityPullback.pullback_density_gradient_ratio

#print axioms ColdStartV13.VisitJointPhaseDensityPullback.actual_phase_density_envelope
