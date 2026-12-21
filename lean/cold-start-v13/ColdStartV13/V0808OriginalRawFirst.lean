import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitNativeObservedMoment
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitActualUniformGainLikelihood

/-! The exact old selected likelihood gives the native padded raw
Haar density. Its first log-derivative growth and exponential moment
use the original Gaussian-window estimates without importing any
second-ratio theorem. -/
namespace ColdStartV13.V0808OriginalRawFirst
open Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitComplementDensity (stdGaussian_eq_densityLaw stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitActualMixedArrayDensity (actual_mixed_observed_isometry)
open ColdStartV13.VisitActualMovingGainLikelihood (native_likelihood_from_retained)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
noncomputable section
variable {d rows grid : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hkLaw : (momentumObservedLaw (phaseLaw F depth ξ history (jstep+1))
      (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) k) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    μ=densityLaw (vol d (n+1)) (raw k b) ∧ HasMoment μ ∧
      (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X ∧
      ∃ D>0,∀ y,‖fderiv ℝ (Real.log ∘ raw k b) y‖≤D*(1+‖y‖) := by
  intro n η b μ
  let Λ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let m := vol d (n+1)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  let h := fun z : Joint X=>stdDensity z*k z
  have hm : Measurable h := stdDensity_contDiff.continuous.measurable.mul hk.continuous.measurable
  have hH : densityLaw (stdGaussian (Joint X)) k=densityLaw volume h := by
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal
      hk.continuous.measurable.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (stdDensity_pos z).le).symm
  have hn := native_likelihood_from_retained Λ H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
    hp h hm (hkLaw.trans hH)
  let T : State d (n+1)→L[ℝ]Joint X :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod ((lift (d:=d) b).adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  have hG : μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (n+1) d))) (k ∘ T) := by
    refine hn.trans ?_
    congr 1
    funext y
    change (stdDensity (T y)*k (T y))/stdDensity (T y)=k (T y)
    field_simp [(stdDensity_pos (T y)).ne']
  have hA : μ=densityLaw m (raw k b) :=
    hG.trans (fixed_ambient_density (k ∘ T) (hk.comp T.contDiff) (fun y=>hkP _)).1
  obtain ⟨f,hLaw,hf,hfP,hR,_⟩ := VisitActualRawGaussianBounds.actual_native_raw_gaussian_bounds
    F depth hξ history jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  obtain ⟨hr,hrP⟩ := raw_jets k hk hkP b
  have he : f=raw k b := by
    have hEq : densityLaw m f=densityLaw m (raw k b) := hLaw.symm.trans hA
    have h := (withDensity_eq_iff_of_sigmaFinite (μ:=m)
      hf.continuous.measurable.ennreal_ofReal.aemeasurable
      hr.continuous.measurable.ennreal_ofReal.aemeasurable).mp hEq
    exact Measure.eq_of_ae_eq
      (h.mono (fun y hy=>(ENNReal.ofReal_eq_ofReal_iff (hfP y).le (hrP y).le).mp hy))
      hf.continuous hr.continuous
  refine ⟨hA,VisitNativeObservedMoment.actual_raw_moment F depth hξ history jstep
    H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp,
    actual_mixed_observed_isometry H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp,?_⟩
  rw [←he]
  obtain ⟨D,hD,hRat⟩ := hR
  refine ⟨D,hD,fun y=>?_⟩
  change ‖fderiv ℝ (fun x=>Real.log (f x)) y‖≤D*(1+‖y‖)
  rw [((hf.differentiable (by norm_num) y).hasFDerivAt.log (hfP y).ne').fderiv,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hfP y)).le]
  exact (mul_le_mul_of_nonneg_left (hRat y) (inv_pos.mpr (hfP y)).le).trans_eq
    (by field_simp [(hfP y).ne'])

end
end ColdStartV13.V0808OriginalRawFirst

#assert_standard_axioms ColdStartV13.V0808OriginalRawFirst.actual
#print axioms ColdStartV13.V0808OriginalRawFirst.actual
