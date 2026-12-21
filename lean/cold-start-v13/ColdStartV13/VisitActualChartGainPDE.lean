import ColdStartV13.VisitActualGainTangent
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitActualGainDerivative
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitNativeObservedMoment
namespace ColdStartV13.VisitActualChartGainPDE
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

theorem actual_chart_gain_pde {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ) {p : ℝ} (hp : 10 ≤ p) :
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀ z, 0<k z) ∧
    ∀ (H nw time : ℕ) (_hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
      (paths : Fin nw → List (Edge grid)) (_hpaths : Function.Injective paths)
      (ζ : ℝ→Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (t : ℝ)
      (_hz : ∀ i, 0 ≤ ζ t i ∧ ζ t i ≤ 1) (_hζ : ∀ i, ContDiffAt ℝ 2 (fun s => ζ s i) t)
      (C : State d ((paddedRows grid H nw g₁ g₂).length+1) ≃ State d ((paddedRows grid H nw g₁ g₂).length+1))
      (_hC : ContDiff ℝ 3 C) (_hi : ContDiff ℝ 3 C.symm),
      let n := (paddedRows grid H nw g₁ g₂).length
      let b := fun s => col H nw g₁ g₂ (ζ s) p
      let v := fun i => deriv (fun s => b s i) t
      let m := fun s => rawLaw F depth ξ history jstep H nw time g₁ g₂ paths (ζ s) p
      let f := fun s => obs C (raw k (b s))
      let B := push C (full k (b t) v)
      (∀ s, (∀ i, 0 ≤ ζ s i ∧ ζ s i ≤ 1) → (m s).map C = densityLaw (vol d (n+1)) (f s)) ∧
      (∀ s, ContDiff ℝ 2 (f s) ∧ ∀ y,0<f s y) ∧
      (∀ y, HasDerivAt (fun s => Real.log (f s y)) (-div B y - fderiv ℝ (Real.log ∘ f t) y (B y)) t) := by
  obtain ⟨k,hk,hpk,_,_,hall⟩ := actual_uniform_gain_score_envelope (grid:=grid) F depth hξ history jstep hp
  refine ⟨k,hk,hpk,?_⟩
  intro H nw time hg g₁ g₂ paths hpaths ζ t hz hζ C hC hI n b v m f B
  let M := vol d (n+1)
  let : M.IsAddHaarMeasure := by dsimp [M,vol]; infer_instance
  have hx (s : ℝ) := positive_C2_density_of_chart M C hC hI (raw k (b s))
    (raw_jets k hk hpk _).1 (raw_jets k hk hpk _).2
  refine ⟨?_,fun s => (hx s).2,?_⟩
  · intro s hz'
    let h := fun z : State d (n+1) => k (readL (b s) z)
    have hraw := hall H nw time hg g₁ g₂ paths hpaths (ζ s) (fun i => (hz' i).1) (fun i => (hz' i).2)
    change m s = densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d))) h at hraw
    have hj := (fixed_ambient_density h (hk.comp (readL (b s)).contDiff) (fun z => hpk _)).1
    rw [hraw,hj]
    exact (hx s).1
  · have hbase := paddedCoeff_mass grid H nw hg g₁ g₂
    have hv (i) : HasDerivAt (fun s => b s i) (v i) t :=
      ((observed_gain_jet _ hbase ζ t hz hζ hp i).differentiableAt (by norm_num)).hasDerivAt
    have ht : ∑ i,b t i*v i=0 := VisitActualGainTangent.observed_gain_tangent _ hbase ζ t hz hζ hp
    exact observed_gain_strong k hk hpk b v t hv ht C (hC.of_le (by norm_num)) (hI.of_le (by norm_num))
end
end ColdStartV13.VisitActualChartGainPDE
#print axioms ColdStartV13.VisitActualChartGainPDE.actual_chart_gain_pde
