import ColdStartV13.VisitFixedGainContinuity
import ColdStartV13.VisitNativeGainReadJet
import ColdStartV13.VisitActualPositionSourceLaw
import ColdStartV13.VisitObservedPhaseDensityEnvelope
import Mathlib.Analysis.Calculus.ContDiff.WithLp
namespace ColdStartV13.VisitActualGainTangent
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitJointPhaseWhite
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open scoped Topology
open ColdStartV13.VisitNativeGainReadJet ColdStartV13.VisitFixedGainContinuity
noncomputable section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
set_option maxHeartbeats 1000000

/-- The normalized physical column and its derivative are orthogonal
for the literal square-root spare construction. This does not assume
the moving reduction is constant outside the admissible cube. -/
theorem observed_gain_tangent {n : ℕ} (c : Fin n→ℝ) (hm : ∑ i, (c i)^2 ≤ 1/128)
    (ζ : ℝ→Fin n→ℝ) (t : ℝ) (hz : ∀ i, 0 ≤ ζ t i ∧ ζ t i ≤ 1)
    (hζ : ∀ i, ContDiffAt ℝ 2 (fun s => ζ s i) t) {p : ℝ} (hp : 10 ≤ p) :
    let b := fun s => observedColumn (spareCompletion (reduced c (ζ s))) (Fin.last n) (precisionGain p)
    ∑ i, b t i * deriv (fun s => b s i) t = 0 := by
  intro b
  let η := fun s => reduced c (ζ s)
  let e := fun s => spareCompletion (η s)
  let m := fun s => ∑ i,(η s i)^2
  let j := Fin.last n
  let β := precisionGain p
  have hD : ContDiffAt ℝ 2 m t :=
    ContDiffAt.sum (fun i _ => ((hζ i).mul (contDiffAt_const (c:=c i))).pow 2)
  have hM : m t ≤ 1/128 := (reduced_mass c (ζ t) (fun i => (hz i).1) (fun i => (hz i).2)).trans hm
  have hnear : ∀ᶠ s in 𝓝 t, m s < 1/2 := hD.continuousAt.eventually_lt continuousAt_const (by linarith)
  have hβ := precisionGain_bounds hp
  apply unit_tangent b _ t (fun i => ((observed_gain_jet c hm ζ t hz hζ hp i).differentiableAt (by norm_num)).hasDerivAt)
  filter_upwards [hnear] with s hs
  have he : e s j = √(1-m s) := Fin.snoc_last _ _
  have hpos : 0 < 1-m s := by linarith
  have hs2 : (e s j)^2 = 1-m s := by rw [he,Real.sq_sqrt hpos.le]
  exact (column_geometry (e s) j β (spareCompletion_unit _ (by change m s ≤ 1; linarith))
    (he ▸ Real.sqrt_pos.2 hpos) (by change 1-(e s j)^2 ≤ (precisionGain p)^2; linarith [hβ.2.1]) hβ.2.2 hβ.1).2
end
end ColdStartV13.VisitActualGainTangent
#print axioms ColdStartV13.VisitActualGainTangent.observed_gain_tangent