import ColdStartV13.VisitRawScoreGainVelocity
import ColdStartV13.VisitTestedScorePrice
import ColdStartV13.VisitActualGainTangent
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitActualGainDerivative
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitNativeObservedMoment
namespace ColdStartV13.VisitActualGainAdjoint
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitNativeGainReadJet
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitMovingGainMoment
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitActualArrayEnvelope
open scoped ENNReal


open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitActualGainDerivative
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
noncomputable section
set_option maxHeartbeats 1000000

open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitPricedObservedScore
open ColdStartV13.VisitRawLogPrice ColdStartV13.VisitActualRawSecond ColdStartV13.VisitRawScoreGainVelocity
open ColdStartV13.VisitPricedGainFlux ColdStartV13.VisitGainDivergenceCancellation ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitNativeObservedMoment

theorem actual_gain_adjoint {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ) {p : ℝ} (hp : 10 ≤ p) :
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀ z, 0<k z) ∧
    ∀ (H nw time : ℕ) (_hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
      (paths : Fin nw → List (Edge grid)) (_hpaths : Function.Injective paths)
      (ζ : ℝ→Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (t : ℝ)
      (_hz : ∀ i, 0 ≤ ζ t i ∧ ζ t i ≤ 1) (_hζ : ∀ i, ContDiffAt ℝ 2 (fun s => ζ s i) t)
      (C : State d ((paddedRows grid H nw g₁ g₂).length+1) ≃ State d ((paddedRows grid H nw g₁ g₂).length+1))
      (_hC : PricedThird (⇑C)) (_hcI : Priced (⇑C.symm)) (_hi : ContDiff ℝ 3 C.symm),
      let n := (paddedRows grid H nw g₁ g₂).length
      let b := fun s => col H nw g₁ g₂ (ζ s) p
      let v := fun i => deriv (fun s => b s i) t
      let m := fun s => rawLaw F depth ξ history jstep H nw time g₁ g₂ paths (ζ s) p
      let f := fun s => obs C (raw k (b s))
      let B := push C (full k (b t) v)
      (m t).map C = densityLaw (vol d (n+1)) (f t) ∧
      HasMoment ((m t).map C) ∧ Jet (fderiv ℝ (Real.log ∘ f t)) ∧ Jet B ∧ Jet (div B) ∧
      ∀ (P : Measure (Space d)) [IsProbabilityMeasure P] (r : ℝ) (_hr : 0<r)
        (D : ArraySpace (n+1) d→L[ℝ]Space d) (u θ : State d (n+1)),
        let L := fun x => Real.log (f t x/ref P r D x)
        (∫ x,dir L θ x * (-dir (div B) u x - fderiv ℝ (Real.log ∘ f t) x (fderiv ℝ B x u)) ∂((m t).map C)) =
          ∫ x, fderiv ℝ (dir L θ) x (fderiv ℝ B x u) ∂((m t).map C) := by
  obtain ⟨k,hk,hpk,_,_,hall⟩ := actual_uniform_gain_score_envelope (grid:=grid) F depth hξ history jstep hp
  refine ⟨k,hk,hpk,?_⟩
  intro H nw time hg g₁ g₂ paths hpaths ζ t hz hζ C hC hi hI n b v m f B
  let M := vol d (n+1)
  let : M.IsAddHaarMeasure := by dsimp [M,vol]; infer_instance
  let r₀ := raw k (b t)
  let g := fun z : State d (n+1) => k (readL (b t) z)
  have hbase := paddedCoeff_mass grid H nw hg g₁ g₂
  have hv (i) : HasDerivAt (fun s=>b s i) (v i) t :=
    ((observed_gain_jet _ hbase ζ t hz hζ hp i).differentiableAt (by norm_num)).hasDerivAt
  have ht := VisitActualGainTangent.observed_gain_tangent _ hbase ζ t hz hζ hp
  have hQ := actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ (ζ t) (fun i=>(hz i).1) (fun i=>(hz i).2) hp
  have hraw := hall H nw time hg g₁ g₂ paths hpaths (ζ t) (fun i=>(hz i).1) (fun i=>(hz i).2)
  change m t = densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d))) g at hraw
  have hraw' : m t = densityLaw M r₀ := hraw.trans
    (fixed_ambient_density g (hk.comp (readL (b t)).contDiff) (fun z=>hpk _)).1
  have hj := raw_jets k hk hpk (b t)
  obtain ⟨p₀,h₀,hR₀⟩ := actual_native_raw_second_ratio F depth hξ history jstep H nw time hg g₁ g₂
    paths hpaths (ζ t) (fun i=>(hz i).1) (fun i=>(hz i).2) hp
  have he : p₀=r₀ := density_unique M _ _ hR₀.smooth.continuous hj.1.continuous
    (fun z=>(hR₀.pos z).le) (fun z=>(hj.2 z).le) (h₀.symm.trans hraw')
  have hr : RatioTwo r₀ := he ▸ hR₀
  have hScore := ratio_jet hr
  have hB := raw_vel_jet k hk hpk (b t) v hQ hScore
  obtain ⟨hW,hD⟩ := priced_zero_div C hC hi hI _ hB (full_zero k hk hpk b v t hv ht)
  have hObs := priced_observed_score C hC hi hI r₀ (hr.smooth.differentiable (by norm_num)) hr.pos hScore
  have hx := positive_C2_density_of_chart M C hC.smooth hI r₀ hr.smooth hr.pos
  have hLaw : (m t).map C = densityLaw M (f t) := (congrArg (fun μ=>Measure.map C μ) hraw').trans hx.1
  obtain ⟨K,_,hLip⟩ := hC.price
  have hM : HasMoment ((m t).map C) := map_lipschitz hLip.lip
    (actual_raw_moment F depth hξ history jstep H nw time hg g₁ g₂ paths hpaths (ζ t) (fun i=>(hz i).1) (fun i=>(hz i).2) hp)
  refine ⟨hLaw,hM,hObs,hW,hD,?_⟩
  intro P _ r hpr D u θ L
  rw [hLaw]
  let : IsFiniteMeasure (densityLaw M (f t)) := finite_of_moment (hLaw ▸ hM)
  exact tested_log_ratio M (f t) (ref P r D) B (hx.2.1.of_le (by norm_num)) hx.2.2
    (reference_ratio P hpr D) hObs hW hD (hLaw ▸ hM) (Module.finBasis ℝ _) u θ
end
end ColdStartV13.VisitActualGainAdjoint
#print axioms ColdStartV13.VisitActualGainAdjoint.actual_gain_adjoint
