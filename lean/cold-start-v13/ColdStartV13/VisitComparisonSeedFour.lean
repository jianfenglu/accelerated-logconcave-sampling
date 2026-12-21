import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticActualHistoryAveraging
import ColdStartV13.KineticSeedScoreIdentity
import ColdStartV13.ModerateInitializationBudget

/-! Match the source kinetic Gaussian seed to the already-proved exact
schedule initialization entropy and Fisher estimates. -/
namespace ColdStartV13.VisitComparisonSeedFour
open Set MeasureTheory InformationTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticCanonicalFisherHistory
open ColdStartV13.KineticSeedScoreIdentity
open ColdStartV13.KineticSourceClockFamily ColdStartV13.KineticRandomNormalization
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.HeatPosteriorUpper
open ColdStartV13.ExactLMCMixing ColdStartV13.Precision
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.ModerateInitializationMoments
open ColdStartV13.ModerateInitializationBudget ColdStartV13.Lyapunov
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {p d : ℕ} {q L : ℝ}

/-- The same source energy as in the conditional recurrence satisfies
E₀≤4dL on the exact schedule. This uses only the comparison upper bound
from Proposition (step), not a new initialization assumption. -/
theorem selected_source_kinetic_seed_budget_four
    (F : Frame p q L (Space d)) (n : ℕ)
    {U : Space d→ℝ} (hU : Differentiable ℝ U)
    {A cutoff : ℕ} {κ ε : ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hκ : 1 ≤ κ)
    (hκu : κ ≤ size d ε ^ cutoff)
    (hSC : StrongConvexOn univ κ⁻¹ U) (hLip : LipschitzWith 1 (gradient U))
    (hU0 : U 0 = 0) (hMode : ∀ x, U 0 ≤ U x)
    (C : ClockFamily d) (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    let θ := Precision.ξ A K κ
    let W := scaledPotential U (a A K)
    let V := J W
    (∀ k : Fin 0→ℝ, Hsharp 0 k-sourcePositionEntropy F n θ 0 (gibbs V) k ≤
      2*(sourceMomentumEntropy F n θ 0 (gibbs V) k+
        sourceRegularizer F n θ V (1/32) 0 k)) →
    (∫ k, sourceKineticEnergy F n θ V C (1/32) Hsharp 0 k ∂(pastLaw 0)) ≤
      4*(d:ℝ)*(L:ℝ) := by
  intro s K L θ W V hHi
  have hd : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hκu' : κ ≤ size (Module.finrank ℝ (Space d)) ε ^ cutoff := by rwa [hd]
  have hB := initial_budget_on_exact_schedule hU hAB hκ hκu' hSC hLip hU0 hMode
  simp only [hd] at hB
  obtain ⟨ha,ha₁,hL,hlog⟩ := selected_start_parameters hAB hκ hκu
  let β : NNReal := ⟨a A K,ha.le⟩
  have hβ : 0 < β := by exact_mod_cast ha
  obtain ⟨hWd,hWsc,hWmode,hWL,hlo,hhi⟩ :=
    scaled_initial_assumptions hU hβ hκ hSC hLip hU0 hMode
  have hWint : Integrable (fun x => Real.exp (-W x)) volume :=
    gibbs_integrable_of_mode (div_pos ha (by linarith)) hWsc hWd.continuous 0 hWmode
  have hTarget : heatLaw (gibbs W) 1 = gibbs V := (heat_potential_density hWint).2.2
  let k₀ : Fin 0→ℝ := fun _ => 0
  let ρ := gibbs V
  have hp : pastKernel F n θ 0 k₀ = law (Space d) := by
    let h : ℕ→ℝ×ℝ := fun _ => (0,0)
    have he : k₀ = pastLengths 0 h := Subsingleton.elim _ _
    rw [he,pastKernel_eq_frozenPhase]
    rfl
  have hH : sourcePhaseEntropy F n θ 0 ρ k₀ =
      klDiv (law (Space d)) ((heatLaw (gibbs W) 1).prod (stdGaussian (Space d))) := by
    rw [sourcePhaseEntropy,hp,hTarget]
  have hX : sourcePositionEntropy F n θ 0 ρ k₀ =
      (klDiv (stdGaussian (Space d)) (heatLaw (gibbs W) 1)).toReal := by
    rw [sourcePositionEntropy,hp,law,Measure.fst_prod]
    change (klDiv (stdGaussian (Space d)) (gibbs V)).toReal = _
    rw [← hTarget]
  have hK : sourceMomentumEntropy F n θ 0 ρ k₀ = 0 := by
    rw [sourceMomentumEntropy,hH,hX,hB.1,sub_self]
  have hH0 : sourcePositionEntropy F n θ 0 ρ k₀ ≤ 3*(d:ℝ)*(L:ℝ) := by
    rw [hX,← hB.1]
    exact hB.2.2.1
  have hI0 : canonicalFisher F n θ V 0 k₀ ≤ 20*(d:ℝ) := by
    unfold canonicalFisher
    rw [gibbsFisher_seed_score W hWint]
    exact hB.2.2.2.1
  have hR : sourceRegularizer F n θ V (1/32) 0 k₀ ≤ (d:ℝ) := by
    rw [sourceRegularizer,hK,mul_zero,add_zero]
    linarith only [hI0,show (0:ℝ) ≤ d by positivity]
  have hV0 : sourceKineticEnergy F n θ V C (1/32) Hsharp 0 k₀ = Hsharp 0 k₀ := by
    simp [sourceKineticEnergy,normalizedSourceClock,energy,normalizedCurrent,unitClip,ρ,hK]
  have hHi0 := hHi k₀
  rw [hK,zero_add] at hHi0
  have hSel : A^2≤K := (selected_fit A (size d ε)).1
  have hK : 16≤K := (show 16≤A^2 by nlinarith).trans hSel
  have hs : 4≤s := exponent_ge_four hK (show K=2^s from rfl)
  have hL2 : 2≤L := by
    change 2≤K^2*(s*A)
    have hsa : 2≤s*A := (show 2≤s by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
    exact hsa.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hDL : (2:ℝ)*(d:ℝ)≤(d:ℝ)*(L:ℝ) := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (show (2:ℝ)≤L by exact_mod_cast hL2) (by positivity)
  have hEq : sourceKineticEnergy F n θ V C (1/32) Hsharp 0 =
      fun _ => Hsharp 0 k₀ := by
    funext k
    rw [show k=k₀ from Subsingleton.elim _ _,hV0]
  rw [hEq,integral_const,probReal_univ,one_smul]
  linarith only [hHi0,hH0,hR,hDL]

end
end ColdStartV13.VisitComparisonSeedFour

#print axioms ColdStartV13.VisitComparisonSeedFour.selected_source_kinetic_seed_budget_four

#assert_standard_axioms ColdStartV13.VisitComparisonSeedFour.selected_source_kinetic_seed_budget_four
