import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticFiniteConditionalContraction
import ColdStartV13.KineticActualExtendedDrop
import ColdStartV13.KineticScheduledTerminalEntropy
import ColdStartV13.KineticUnitReference
import ColdStartV13.VisitComparisonPhaseMoment
import ColdStartV13.VisitComparisonSeedFour

/-! Source-level terminal comparison entropy, conditional only on the
source one-step proposition in signed extended-entropy form. -/
namespace ColdStartV13.VisitScheduledKineticMoments
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ComparisonMixedMoment ColdStartV13.ComparisonEntropySchedule
open ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticActualConditionalContraction
open ColdStartV13.KineticFiniteConditionalContraction ColdStartV13.KineticActualExtendedDrop
open ColdStartV13.KineticActualFinitePhase
open ColdStartV13.KineticScheduledTerminalNumbers ColdStartV13.KineticScheduledTerminalEntropy
open ColdStartV13.KineticUnitReference ColdStartV13.Precision ColdStartV13.GibbsCurvature
open ColdStartV13.ExactLMCMixing ColdStartV13.HeatTail
open ColdStartV13.KineticTerminalMarginals ColdStartV13.PhysicalLengthReplay
open ColdStartV13.VisitComparisonSeedFour ColdStartV13.VisitComparisonPhaseMoment
open ColdStartV13.ModerateInitializationBudget ColdStartV13.ModerateInitializationEntropy
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {p d : ℕ} {q L : ℝ} [Nontrivial (Space d)]

theorem scheduled_KL_and_moments_of_extended_edrop
    (F : Frame p q L (Space d)) (n : ℕ)
    {U : Space d→ℝ} (hU : Differentiable ℝ U)
    {A cutoff : ℕ} {κ ε : ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hA : 262144 ≤ A) (hd : 1≤d) (hκ : 1 ≤ κ)
    (hκu : κ ≤ size d ε ^ cutoff) (hε : 0 < ε) (hε₁ : ε ≤ 1/4)
    (hSC : StrongConvexOn univ κ⁻¹ U) (hLip : LipschitzWith 1 (gradient U))
    (hU0 : U 0 = 0) (hMode : ∀ x, U 0 ≤ U x)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ j, Measurable (Hsharp j)) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let η := ε₀ A K
    let θ := ξ A K κ
    let N := steps A K s κ
    let W := scaledPotential U (a A K)
    let V := J W
    let π := gibbs W
    (∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      (sourceMomentumEntropy F n θ i (gibbs V) k+sourceRegularizer F n θ V (1/32) i k)/4 ≤
        Hsharp i k-sourcePositionEntropy F n θ i (gibbs V) k) →
    (∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) →
      Hsharp i k-sourcePositionEntropy F n θ i (gibbs V) k ≤
        2*(sourceMomentumEntropy F n θ i (gibbs V) k+sourceRegularizer F n θ V (1/32) i k)) →
    (∀ hπ : IsProbabilityMeasure π, ∀ j<N, ∀ᵐ k ∂pastLaw j,
      (∫⁻ s, @preNoiseEntropy _ _ _ _ F n θ π hπ j (k,s) ∂lengthScalarLaw)+
        ENNReal.ofReal (-signedSourceDropBudget F n θ η V Hsharp j k) ≤
      (∫⁻ s, sourcePhaseEntropy F n θ (j+1) (gibbs V) (appendScalar j (k,s)) ∂lengthScalarLaw)+
        ENNReal.ofReal (signedSourceDropBudget F n θ η V Hsharp j k)) →
    (∫⁻ k, sourcePhaseEntropy F n θ N (gibbs V) k ∂pastLaw N) ≤ ENNReal.ofReal (2*η) ∧
    ∀ j≤N,
      Integrable (fun w : Phase d => ‖w.1‖^2+‖w.2‖^2) (idealMixedPhase F n θ j) ∧
      (∫ w : Phase d, ‖w.1‖^2+‖w.2‖^2 ∂idealMixedPhase F n θ j)≤
        324*((d:ℝ)*bits A K s/m A K κ) := by
  intro s K η θ N W V π hLo hHi hExt
  obtain ⟨hθ,hθ₁,hη,hSmall,_⟩ := selected_kinetic_terminal_numbers hAB hA hκ hκu hε hε₁
    (V0:=0) le_rfl (by positivity)
  obtain ⟨ha,ha₁,hL,hlog⟩ := selected_start_parameters hAB hκ hκu
  let β : NNReal := ⟨a A K,ha.le⟩
  have hβ : 0 < β := by exact_mod_cast ha
  obtain ⟨hWd,hWsc,hWmode,hWL,hlo,hhi⟩ :=
    scaled_initial_assumptions hU hβ hκ hSC hLip hU0 hMode
  have hα : 0 < a A K/κ := div_pos ha (by linarith)
  have hWint : Integrable (fun x => Real.exp (-W x)) volume :=
    gibbs_integrable_of_mode hα hWsc hWd.continuous 0 hWmode
  let : IsProbabilityMeasure π := gibbs_probability hWint
  obtain ⟨hV,hIV,hVsc,hVL,hP₂,hTarget⟩ :=
    actual_unit_reference hWd.continuous hWint hα hWsc
  have hm : 0 < m A K κ := m_pos (show 1 ≤ K from Nat.one_le_pow s 2 (by decide)) (by linarith)
  have hmEq : (a A K/κ)/(1+a A K/κ) = m A K κ := by
    unfold m
    field_simp [show κ ≠ 0 by linarith,show κ+a A K ≠ 0 by linarith]
  rw [hmEq] at hVsc
  have hHF (j : ℕ) : (∫⁻ k, sourcePhaseEntropy F n θ j (gibbs V) k ∂pastLaw j) ≠ ⊤ := by
    cases j with
    | zero =>
      let k₀ : Fin 0→ℝ := fun _ => 0
      have hEq : sourcePhaseEntropy F n θ 0 (gibbs V) =
          fun _ => sourcePhaseEntropy F n θ 0 (gibbs V) k₀ := by
        funext k
        exact congrArg (sourcePhaseEntropy F n θ 0 (gibbs V)) (Subsingleton.elim _ _)
      rw [hEq,lintegral_const,measure_univ,mul_one]
      exact sourcePhaseEntropy_zero_finite F n θ hWd.continuous ha hκ hlo hhi hTarget k₀
    | succ j =>
      exact actual_output_phase_entropy_integrated_finite F n hθ j hV hVL hIV
  have hAF (j : ℕ) (hj : j<N) := actual_source_edrop_finite F n hθ hθ₁ π hV hVL hIV
      hm hVsc Hsharp hSM hLo hHi j (hHF j) (hExt inferInstance j hj)
  obtain ⟨C,hEM,hCore,hCond⟩ := actual_finite_conditional_current_contraction F n N
    hθ hθ₁ hWd.continuous hWint hV hIV hTarget hα hWsc hm hVsc hVL hP₂ rfl
    ha hκ hlo hhi hη hSmall Hsharp hSM hLo hHi
    (fun j hj => (hAF j hj).1) (fun j hj => (hAF j hj).2)
  let E := sourceKineticEnergy F n θ V C (1/32) Hsharp
  have hE0 := selected_source_kinetic_seed_budget_four F n hU hAB hκ hκu hSC hLip hU0 hMode C Hsharp
    (fun k => hHi 0 k (fun r => Fin.elim0 r))
  have hCore' j (hj : j≤N) : Integrable (E j) (pastLaw j) ∧
      ∀ᵐ k ∂pastLaw j, sourcePhaseEntropy F n θ j (gibbs V) k ≠ ⊤ ∧
        0≤E j k ∧ (sourcePhaseEntropy F n θ j (gibbs V) k).toReal≤8*E j k :=
    ⟨(hCore j hj).1,(hCore j hj).2.mono fun _ hk => ⟨hk.1,hk.2.2.2⟩⟩
  have hE8 : (∫ k, E 0 k ∂pastLaw 0)≤8*(d:ℝ)*bits A K s :=
    hE0.trans (by linarith only [show (0:ℝ)≤(d:ℝ)*bits A K s by positivity])
  exact ⟨actual_scheduled_terminal_KL F n hAB hA hκ hκu hε hε₁ hIV E hEM hE8 hCore' hCond,
    source_finite_energy_moment F n hU hAB hd hκ hκu hSC hLip hU0 hMode E hEM hE0 hCore' hCond⟩

end
end ColdStartV13.VisitScheduledKineticMoments

#print axioms ColdStartV13.VisitScheduledKineticMoments.scheduled_KL_and_moments_of_extended_edrop

#assert_standard_axioms ColdStartV13.VisitScheduledKineticMoments.scheduled_KL_and_moments_of_extended_edrop
