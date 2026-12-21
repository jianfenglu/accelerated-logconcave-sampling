import ColdStartV13.VisitRefreshedSourceScore
import ColdStartV13.VisitActualSourceMomentumFourth
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Aggregate the two actual post-refresh score components in their
Euclidean product geometry. This is still the incoming phase score,
before any comparison-row displacement A′ or the read Y. -/
namespace ColdStartV13.VisitRefreshedJointFourth
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.VisitRefreshedJointDensity ColdStartV13.VisitRefreshedJointScore
open ColdStartV13.VisitRefreshedSourceScore
open ColdStartV13.VisitActualSourceScoreFourth ColdStartV13.VisitActualSourceMomentumFourth
open ColdStartV13.TwoNoiseScoreLaws ColdStartV13.HeatNoiseScore
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open scoped ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

section PairFourth
variable {E F Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [MeasurableSpace Z]

/-- The squared Euclidean product norm adds before squaring, costing
only a factor two in the fourth moment. -/
theorem pair_fourth_le (x : E) (y : F) :
    ‖WithLp.toLp 2 (x,y)‖^4 ≤ 2*(‖x‖^4+‖y‖^4) := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,WithLp.prod_norm_sq_eq_of_L2]
  change (‖x‖^2+‖y‖^2)^2 ≤ 2*(‖x‖^(2*2)+‖y‖^(2*2))
  rw [pow_mul,pow_mul]
  nlinarith only [sq_nonneg (‖x‖^2-‖y‖^2)]

theorem pair_fourth_integral {μ : Measure Z} {f : Z→E} {g : Z→F}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun z => WithLp.toLp 2 (f z,g z)) 4 μ ∧
      (∫ z, ‖WithLp.toLp 2 (f z,g z)‖^4 ∂μ) ≤
        2*((∫ z, ‖f z‖^4 ∂μ)+(∫ z, ‖g z‖^4 ∂μ)) := by
  let G := fun z => WithLp.toLp 2 (f z,g z)
  have hMem : MemLp G 4 μ := memLp_prodLp_iff.mpr ⟨hf,hg⟩
  have hF : Integrable (fun z => ‖f z‖^4) μ := by
    simpa using hf.integrable_norm_pow (p:=4) (by norm_num)
  have hG : Integrable (fun z => ‖g z‖^4) μ := by
    simpa using hg.integrable_norm_pow (p:=4) (by norm_num)
  have hFG : Integrable (fun z => ‖G z‖^4) μ := by
    simpa using hMem.integrable_norm_pow (p:=4) (by norm_num)
  have hR : Integrable (fun z => 2*(‖f z‖^4+‖g z‖^4)) μ := (hF.add hG).const_mul 2
  refine ⟨hMem,(integral_mono hFG hR (fun z => pair_fourth_le (f z) (g z))).trans_eq ?_⟩
  rw [integral_const_mul,integral_add hF hG]

end PairFourth

section Source
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Both coordinates of the genuine source log-gradient, in the
phase-space Hilbert norm. -/
def refreshedJointGradient (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (b ξ : ℝ) (z : E×E) : WithLp 2 (E×E) :=
  WithLp.toLp 2 (physicalAbsolutePositionScore ρ b ξ z,physicalAbsoluteMomentumScore ρ b ξ z)

omit [BorelSpace E] [Nontrivial E] in
/-- The momentum regression/estimate and the joint density derivative
use literally the same retained-position/latent-momentum preparation. -/
theorem refreshed_momentum_preparations_eq (ρ : Measure (E×E)) (b ξ : ℝ) :
    momentumFibrePreparation ρ b ξ = momentumPreparation ρ b ξ := rfl

/-- Exact tested gradient identity for the now explicit normalized
physical joint density, with no density-representative premise. -/
theorem refreshedJointGradient_is_source_logScore
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) :
    ∀ᵐ z ∂noisyPhase ρ b ξ, ∀ w : E×E,
      fderiv ℝ (fun q => Real.log (jointRefreshedDensity ρ b ξ q)) z w =
        inner ℝ (refreshedJointGradient ρ b ξ z) (WithLp.toLp 2 w) := by
  have h := actual_refreshed_source_score ρ hb hξ
  filter_upwards [h] with z hz w
  rw [WithLp.prod_inner_apply]
  exact hz w.1 w.2

theorem physical_refreshed_joint_gradient_fourth
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : Integrable (Prod.fst : E×E → E) ρ) (hP : Integrable (Prod.snd : E×E → E) ρ)
    {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) :
    MemLp (refreshedJointGradient ρ b ξ) 4 (noisyPhase ρ b ξ) ∧
      (∫ z, ‖refreshedJointGradient ρ b ξ z‖^4 ∂noisyPhase ρ b ξ) ≤
        2*((b⁻¹)^4+((1+ξ)/ξ)^2)*(∫ g, ‖g‖^4 ∂stdGaussian E) := by
  obtain ⟨hXLp,hX4⟩ := physical_absolute_position_fourth ρ hX hb ξ
  obtain ⟨hPLp,hP4⟩ := physical_absolute_momentum_fourth ρ hP b hξ
  obtain ⟨hMem,hJ⟩ := pair_fourth_integral hXLp hPLp
  refine ⟨hMem,hJ.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add hX4 hP4) (by norm_num)).trans_eq (by ring)

end Source

/-- The same bound on the exact fixed-history source phase. Its vector
is identified with the joint normalized log-density derivative. -/
theorem next_comparison_input_joint_gradient_fourth {p d : ℕ} {q L : ℝ}
    [Nontrivial (Space d)] (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (hist : ℕ → ℝ×ℝ) (j : ℕ) :
    let Λ := actualShiftedPhase F n ξ hist j
    let b := length (hist j).1 (hist j).2
    let S := refreshedJointGradient Λ b ξ
    let P := phaseLaw F n ξ hist (j+1)
    (∀ᵐ z ∂P, ∀ w : Space d×Space d,
      fderiv ℝ (fun y => Real.log (jointRefreshedDensity Λ b ξ y)) z w =
        inner ℝ (S z) (WithLp.toLp 2 w)) ∧
    MemLp S 4 P ∧ (∫ z, ‖S z‖^4 ∂P) ≤
      2*((64:ℝ)^4+((1+ξ)/ξ)^2)*(d:ℝ)^2*scalarGaussianFourth := by
  dsimp only
  let Λ := actualShiftedPhase F n ξ hist j
  let b := length (hist j).1 (hist j).2
  let P := phaseLaw F n ξ hist (j+1)
  have hId : P = noisyPhase Λ b ξ := rfl
  have hb : 0 < b := length_pos _ _
  have hScore := refreshedJointGradient_is_source_logScore Λ hb hξ
  rw [← hId] at hScore
  obtain ⟨hXLp,hX4⟩ := next_comparison_input_absolute_position_fourth F n ξ hist j
  obtain ⟨hPLp,hP4⟩ := next_comparison_input_absolute_momentum_fourth F n hξ hist j
  obtain ⟨hMem,hJ⟩ := pair_fourth_integral hXLp hPLp
  refine ⟨hScore,hMem,hJ.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add hX4 hP4) (by norm_num)).trans_eq (by ring)

end
end ColdStartV13.VisitRefreshedJointFourth

open ColdStartV13.VisitRefreshedJointFourth
#print axioms pair_fourth_integral
#print axioms refreshed_momentum_preparations_eq
#print axioms refreshedJointGradient_is_source_logScore
#print axioms physical_refreshed_joint_gradient_fourth
#print axioms next_comparison_input_joint_gradient_fourth
