import ColdStartV13.ComparisonPhysicalDraws
import ColdStartV13.ComparisonTableBounds
import ColdStartV13.ComparisonPosteriorForce

/-! # Fully scheduled finite comparison law at frozen step lengths

The data-dependent tables use the actual posterior mean force. An
independent standard Euclidean Gaussian block supplies each necessary
local W. The original rank-one replacement uses the exact physical
direction and the other independent block. -/
namespace ColdStartV13.ScheduledComparisonLaw

open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonPosteriorForce ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitOuterArithmetic
open ColdStartV13.GibbsCurvature ColdStartV13.Precision

noncomputable section

def posteriorFrame {A K s d : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) :
    Frame (s*A) (q A K) (bits A K s) (Space d) := by
  let F := scaledPotential U (a A K)
  exact scheduledFrame hA hK hdy hCut (fun r => ForceMixing.meanForce (gibbs F) F r)
    (fun hr hr1 => v13_meanForce_lipschitz (a:=⟨a A K,(a_pos (by omega)).le⟩)
      hk (a_pos (by omega)) hSC hU hLip x₀ hmode hr hr1)

abbrev NoiseBlock (p H d : ℕ) :=
  ArraySpace (actualCount p H) d × ArraySpace (actualCount p H) d

def baseLaw (p H d : ℕ) : Measure (NoiseBlock p H d) :=
  (stdGaussian (ArraySpace (actualCount p H) d)).prod (stdGaussian (ArraySpace (actualCount p H) d))

instance baseLaw_probability (p H d : ℕ) : IsProbabilityMeasure (baseLaw p H d) := by
  unfold baseLaw
  infer_instance

theorem baseLaw_exponential (p H d : ℕ) : HasMoment (baseLaw p H d) :=
  prod_hasMoment std_hasMoment std_hasMoment

def length (g₁ g₂ : ℝ) : ℝ := (1/2)*sampleLength (1/16) g₁ g₂

theorem length_pos (g₁ g₂ : ℝ) : 0 < length g₁ g₂ := by
  unfold length sampleLength
  positivity

def phaseLaw {p d : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) : Measure (Space d × Space d) :=
  gaussianPhaseIterate (fun _ => baseLaw p (depth+1) d)
    (fun i => length (history i).1 (history i).2) ξ
    (fun i => frozenImpulse F depth (history i).1 (history i).2) j

theorem phaseLaw_hasMoment {p d : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) :
    IsProbabilityMeasure (phaseLaw F depth ξ history j) ∧ HasMoment (phaseLaw F depth ξ history j) :=
  gaussianPhaseIterate_hasMoment _ _ _ _ (fun _ => inferInstance) (fun _ => baseLaw_exponential _ _ _)
    (fun i => frozenImpulse_lipschitz F depth (history i).1 (history i).2) j

theorem phaseLaw_is_heat_observation {p d : ℕ} {q L : ℝ} (F : Frame p q L (Space d))
    (depth : ℕ) (ξ : ℝ) (history : ℕ → ℝ×ℝ) (j : ℕ) :
    ∃ p : Measure (Space d), IsProbabilityMeasure p ∧ HasMoment p ∧
      (phaseLaw F depth ξ history (j+1)).map Prod.fst =
        ColdStartV13.HeatTail.heatLaw p ((length (history j).1 (history j).2)^2) :=
  gaussianPhaseIterate_position _ _ _ _ (fun _ => inferInstance) (fun _ => baseLaw_exponential _ _ _)
    (fun i => frozenImpulse_lipschitz F depth (history i).1 (history i).2) j (length_pos _ _).le

end
end ColdStartV13.ScheduledComparisonLaw
