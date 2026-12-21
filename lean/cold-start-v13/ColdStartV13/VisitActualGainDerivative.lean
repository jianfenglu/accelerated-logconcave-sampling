import ColdStartV13.VisitNativeGainReadJet
import ColdStartV13.VisitMovingGainMoment
import ColdStartV13.VisitMovingGainScore
import ColdStartV13.VisitActualUniformGainScoreEnvelope
import ColdStartV13.VisitActualArrayEnvelope
namespace ColdStartV13.VisitActualGainDerivative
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

noncomputable section
set_option maxHeartbeats 1500000

def law {grid d : ℕ} (μ : Measure (Space d×Space d))
    (H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw → List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (p : ℝ) :
    Measure (Space d×ArraySpace ((paddedRows grid H nw g₁ g₂).length+1) d) :=
    let ρ := μ.map (Prod.swap : Space d×Space d → Space d×Space d)
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let G := stdGaussian (Space d)
    let raw := fun z : (Space d×Space d)×(Realization d×Space d) =>
      let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
        (taggedArray tags z.2.1,z.2.2)
      (z.1.2,y)
    let mraw := (ρ.prod ((baseMeasure d).prod G)).map raw
    mraw

def col {grid : ℕ} (H nw : ℕ) (g₁ g₂ : ℝ)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (p : ℝ) :
    Fin ((paddedRows grid H nw g₁ g₂).length+1)→ℝ :=
  observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
    (Fin.last _) (precisionGain p)

/-- The log-likelihood velocity has a pointwise formula and square-integrable
noncompact growth under the actual, not Gaussian-replaced, tagged tape law. -/
theorem actual_log_likelihood_velocity {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ) {p : ℝ} (hp : 10 ≤ p) :
    let μ := phaseLaw F depth ξ history (jstep+1)
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀ z,0 < k z) ∧
    ∀ (H nw time : ℕ) (_hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
      (paths : Fin nw → List (Edge grid)) (_hpaths : Function.Injective paths)
      (ζ : ℝ→Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (t : ℝ)
      (_hz : ∀ i, 0 ≤ ζ t i ∧ ζ t i ≤ 1)
      (_hζ : ∀ i, ContDiffAt ℝ 2 (fun s => ζ s i) t),
      let n := (paddedRows grid H nw g₁ g₂).length
      let b := fun s => col H nw g₁ g₂ (ζ s) p
      let v := fun i => deriv (fun s => b s i) t
      let m := law μ H nw time g₁ g₂ paths (ζ t) p
      let U := fun s (z : Space d×ArraySpace (n+1) d) => Real.log (k (readL (b s) z))
      let V := fun z : Space d×ArraySpace (n+1) d =>
        fderiv ℝ (fun y => Real.log (k y)) (readL (b t) z) (velL v z)
      m = densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d)))
        (fun z => k (readL (b t) z)) ∧
      (∀ z, HasDerivAt (fun s => U s z) (V z) t) ∧
      (∃ K > (0:ℝ), ∀ z, |V z| ≤ K*(1+‖z‖)^2) ∧ MemLp V 2 m := by
  intro μ
  obtain ⟨k,hk,hpK,⟨B,hB,hBound⟩,hOb,hAll⟩ := actual_uniform_gain_score_envelope (grid:=grid) F depth hξ history jstep hp
  refine ⟨k,hk,hpK,?_⟩
  intro H nw time hgrid g₁ g₂ paths hpaths ζ t hz hζ n b v m U V
  let c := paddedCoeff grid H nw g₁ g₂
  have hv : ∀ i, HasDerivAt (fun s => b s i) (v i) t := fun i =>
    ((observed_gain_jet c (paddedCoeff_mass grid H nw hgrid g₁ g₂) ζ t hz hζ hp i).differentiableAt (by norm_num)).hasDerivAt
  have hs : ∀ z, HasDerivAt (fun s => U s z) (V z) t := fun z =>
    likelihood_velocity k (hk.differentiable (by norm_num)) hpK b v t hv z
  have hmq := hAll H nw time hgrid g₁ g₂ paths hpaths (ζ t) (fun i => (hz i).1) (fun i => (hz i).2)
  have heq : m = densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d))) (fun z => k (readL (b t) z)) := hmq
  obtain ⟨K,hK,hgr⟩ := likelihood_velocity_growth k (hk.differentiable (by norm_num)) hpK hB.le hBound b v t hv
  have hg : ∀ z, |V z| ≤ K*(1+‖z‖)^2 := fun z => (hs z).deriv ▸ hgr z
  let J := fun x => Real.log (k x)
  have hJ : ContDiff ℝ 2 J := hk.log (fun x => (hpK x).ne')
  have hD : Continuous (fderiv ℝ J) := hJ.continuous_fderiv (by norm_num)
  have hCont : Continuous V := (hD.comp (readL (b t)).continuous).clm_apply (velL v).continuous
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨hP,hM⟩ := observed_law_hasMoment μ (phaseLaw_hasMoment F depth ξ history (jstep+1)).2 (precisionGain p) (√(1-(precisionGain p)^2))
  let : IsProbabilityMeasure (densityLaw (stdGaussian (Joint (Space d))) k) := hOb ▸ hP
  have hMk : HasMoment (densityLaw (stdGaussian (Joint (Space d))) k) := hOb ▸ hM
  have hQ := actual_mixed_observed_isometry (d:=d) H nw hgrid g₁ g₂ (ζ t) (fun i => (hz i).1) (fun i => (hz i).2) hp
  have hMm : HasMoment m := heq ▸ raw_hasMoment (lift (d:=d) (b t)) hQ k hk.continuous.measurable hMk
  exact ⟨heq,hs,⟨K,hK,hg⟩,polynomial_test_memLp_two hMm V hCont.aestronglyMeasurable hK.le 2 (fun z => hg z)⟩
end
end ColdStartV13.VisitActualGainDerivative
#print axioms ColdStartV13.VisitActualGainDerivative.actual_log_likelihood_velocity