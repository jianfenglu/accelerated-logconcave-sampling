import ColdStartV13.ActualMeanSlope
import ColdStartV13.ModerateComparisonMomentUniform
import ColdStartV13.KineticActualIterationCore
import ColdStartV13.KineticSourceHistorySupport
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticTerminalMarginals
import ColdStartV13.ModerateInitializationBudget

/-! A uniform comparison phase moment from the finite kinetic
energy recurrence on the actual source length tape. -/
namespace ColdStartV13.VisitComparisonPhaseMoment
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.PhysicalLengthReplay ColdStartV13.VisitOuterArithmetic
open ColdStartV13.KineticSourceHistoryParam ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ActualMeanSlope
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticActualIteration
open ColdStartV13.ModerateComparisonMomentUniform ColdStartV13.KineticTerminalMarginals
open ColdStartV13.HeatTail ColdStartV13.GibbsCurvature ColdStartV13.Precision
open ColdStartV13.ModerateInitializationBudget ColdStartV13.ModerateInitializationEntropy
open ColdStartV13.KineticSourceClockSelector ColdStartV13.ComparisonMomentStep
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem source_past_fibre_memLp (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    ∀ᵐ k ∂pastLaw j, MemLp (id : Space d→Space d) 2 (pastKernel F n ξ j k).fst ∧
      MemLp (id : Space d→Space d) 2 (pastKernel F n ξ j k).snd := by
  filter_upwards [past_scalar_supported j] with k hk
  choose w hw using fun i => exists_sampleLength_eq (hk i)
  let hist (i : ℕ) : ℝ×ℝ := if hi : i<j then w ⟨i,hi⟩ else (0,0)
  have hEq : pastLengths j hist=k := by
    funext i
    change sampleLength (1/16) (hist i).1 (hist i).2=k i
    simpa only [hist,dite_eq_left i.isLt,Fin.eta] using hw i
  rw [← hEq,pastKernel_eq_frozenPhase]
  have hM := (phaseLaw_hasMoment F n ξ hist j).2
  obtain ⟨hF,hS⟩ := projection_lipschitz (E:=Space d) (Space d)
  exact ⟨hasMoment_memLp_two _ (map_lipschitz hF hM),hasMoment_memLp_two _ (map_lipschitz hS hM)⟩

variable [Nontrivial (Space d)]

theorem source_finite_energy_moment
    (F : Frame p q L (Space d)) (n : ℕ)
    {U : Space d→ℝ} (hU : Differentiable ℝ U)
    {A cutoff : ℕ} {κ ε : ℝ} (hAB : 16*(cutoff+10)≤A)
    (hd : 1≤d) (hκ : 1≤κ) (hκu : κ≤size d ε^cutoff)
    (hSC : StrongConvexOn univ κ⁻¹ U) (hLip : LipschitzWith 1 (gradient U))
    (hU0 : U 0=0) (hMode : ∀ x, U 0≤U x)
    (energy : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hEmeas : ∀ j, Measurable (energy j)) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let B := bits A K s
    let e := ε₀ A K
    let θ := ξ A K κ
    let N := steps A K s κ
    let W := scaledPotential U (a A K)
    let V := J W
    (∫ k, energy 0 k ∂pastLaw 0)≤4*(d:ℝ)*B →
    (∀ j≤N, Integrable (energy j) (pastLaw j) ∧
      ∀ᵐ k ∂pastLaw j, sourcePhaseEntropy F n θ j (gibbs V) k ≠ ⊤ ∧
        0≤energy j k ∧ (sourcePhaseEntropy F n θ j (gibbs V) k).toReal≤8*energy j k) →
    (∀ j<N,
      lengthPairTape[fun z => energy (j+1) (pastLengths (j+1) z) |
        (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] ≤ᵐ[lengthPairTape]
        fun z => (1-θ/131072)*energy j (pastLengths j z)+2*e^2) →
    ∀ j≤N,
      Integrable (fun w : Phase d => ‖w.1‖^2+‖w.2‖^2) (idealMixedPhase F n θ j) ∧
        (∫ w : Phase d, ‖w.1‖^2+‖w.2‖^2 ∂idealMixedPhase F n θ j)≤
          324*((d:ℝ)*B/m A K κ) := by
  intro s K B e θ N W V hE0 hCore hCond i hi
  let E' : ∀ j : ℕ, (Fin j→ℝ)→ℝ := fun j k => if j≤N then energy j k else 0
  let Q (j : ℕ) := ∫ k, E' j k ∂pastLaw j
  have hM' (j : ℕ) : Measurable (E' j) := by by_cases hj : j≤N <;> simp [E',hj,hEmeas j]
  have hI' (j : ℕ) : Integrable (E' j) (pastLaw j) := by
    by_cases hj : j≤N
    · simpa only [E',ite_eq_left hj] using (hCore j hj).1
    · simp [E',hj]
  have hQ (j : ℕ) : 0≤Q j := by
    by_cases hj : j≤N
    · simpa only [Q,E',ite_eq_left hj] using
        integral_nonneg_of_ae ((hCore j hj).2.mono fun _ h=>h.2.1)
    · simp [Q,E',hj]
  have hθ₁ : θ≤1 := by
    have hm : m A K κ≤1 := by
      have ha' : 0<a A K := a_pos (Nat.one_le_pow s 2 (by decide))
      have hκ' : 0<κ := zero_lt_one.trans_le hκ
      unfold m
      exact (div_le_one (add_pos hκ' ha')).2 (by linarith)
    have h := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_one] at h
    change (1/32:ℝ)*√(m A K κ)≤1
    linarith
  have hRec (j : ℕ) : Q (j+1)≤(1-θ/131072)*Q j+2*e^2 := by
    by_cases hj : j<N
    · have hstep : lengthPairTape[fun z => E' (j+1) (pastLengths (j+1) z) |
        (inferInstance : MeasurableSpace (Fin j→ℝ)).comap (pastLengths j)] ≤ᵐ[lengthPairTape]
          fun z => (1-θ/131072)*E' j (pastLengths j z)+2*e^2 := by
        simpa only [E',ite_eq_left hj.le,ite_eq_left (Nat.succ_le_of_lt hj)] using hCond j hj
      exact integrate_source_conditional_step j hM' hI' hstep
    · have hf : ¬j+1≤N := by omega
      rw [show Q (j+1)=0 by simp [Q,E',hf]]
      exact add_nonneg (mul_nonneg (by linarith) (hQ j)) (by positivity)
  have hQ₀ : Q 0 ≤4*(d:ℝ)*B := by simpa only [Q,E',ite_eq_left (Nat.zero_le N)] using hE0
  have hQb := selected_all_energy hAB (by omega : 20≤A) hd hκ hκu (hQ 0) hQ₀ hRec i
  have hQb' : (∫ k, energy i k ∂pastLaw i)≤5*(d:ℝ)*B := by simpa only [Q,E',ite_eq_left hi] using hQb
  let H := sourcePhaseEntropy F n θ i (gibbs V)
  have hBound : (∫⁻ k, H k ∂pastLaw i)≤ENNReal.ofReal (40*(d:ℝ)*B) := by
    calc
      _ ≤ ∫⁻ k, ENNReal.ofReal (8*energy i k) ∂pastLaw i := by
        apply lintegral_mono_ae
        filter_upwards [(hCore i hi).2] with k hk
        change sourcePhaseEntropy F n θ i (gibbs V) k ≤ _
        rw [← ENNReal.ofReal_toReal hk.1]
        exact ENNReal.ofReal_le_ofReal hk.2.2
      _ = ENNReal.ofReal (8*∫ k, energy i k ∂pastLaw i) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hCore i hi).1.const_mul 8)
          ((hCore i hi).2.mono fun _ hk=>mul_nonneg (by norm_num) hk.2.1),integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith only [hQb'])
  obtain ⟨ha,_,hB,_⟩ := selected_start_parameters hAB hκ hκu
  let β : NNReal := ⟨a A K,ha.le⟩
  have hβ : 0<β := by exact_mod_cast ha
  obtain ⟨hWd,hWSC,hWMode,hWLip,_,_⟩ :=
    scaled_initial_assumptions hU hβ hκ hSC hLip hU0 hMode
  have hWInt : Integrable (fun x => exp (-W x)) volume :=
    gibbs_integrable_of_mode (div_pos ha (by linarith)) hWSC hWd.continuous 0 hWMode
  have hTarget : heatLaw (gibbs W) 1=gibbs V := (heat_potential_density hWInt).2.2
  have hRef : (∫⁻ y, klDiv (pastKernel F n θ i y)
      ((heatLaw (gibbs W) 1).prod (stdGaussian (Space d))) ∂pastLaw i)≤ENNReal.ofReal (40*(d:ℝ)*B) := by
    rw [hTarget]
    exact hBound
  obtain ⟨hI,hB'⟩ := mixed_source_moment_bound (pastLaw i) (pastKernel F n θ i) hWd hβ hκ hWSC hWMode hWLip
    (source_past_fibre_memLp F n θ i) (by positivity : 0≤40*(d:ℝ)*B) hRef
  rw [idealMixedPhase_eq_history_mix]
  refine ⟨hI,hB'.trans ?_⟩
  rw [finrank_euclideanSpace_fin,← mul_div_assoc]
  have hm : 0≤m A K κ := (m_pos (show 1≤K from Nat.one_le_pow s 2 (by decide)) (by linarith)).le
  refine div_le_div_of_nonneg_right ?_ hm
  have hDB : (d:ℝ)≤(d:ℝ)*B := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1:ℝ)≤B by exact_mod_cast hB) (by positivity : 0≤(d:ℝ))
  nlinarith only [hDB]

end
end ColdStartV13.VisitComparisonPhaseMoment

#print axioms ColdStartV13.VisitComparisonPhaseMoment.source_past_fibre_memLp
#print axioms ColdStartV13.VisitComparisonPhaseMoment.source_finite_energy_moment

#assert_standard_axioms ColdStartV13.VisitComparisonPhaseMoment.source_past_fibre_memLp
#assert_standard_axioms ColdStartV13.VisitComparisonPhaseMoment.source_finite_energy_moment
