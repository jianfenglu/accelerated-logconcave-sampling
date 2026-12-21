import ColdStartV13.VisitFinalTVLedger
import ColdStartV13.KineticTerminalAffine
import ColdStartV13.ModerateInitializationBudget

/-! Original-coordinate terminal transfer on the prescribed dyadic
schedule, with source decoder and physical-step estimates separated
from the comparison KL and from the actual driver law identity. -/
namespace ColdStartV13.VisitSelectedFinalTV
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real
open ColdStartV13.VisitFinalTVLedger ColdStartV13.V13OriginalNormalization
open ColdStartV13.KineticTerminalAffine ColdStartV13.ModerateDecoderTransfer
open ColdStartV13.ModerateDecoderMoments ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.ModerateFinalBudget ColdStartV13.ModerateInitializationBudget
open ColdStartV13.GibbsCurvature ColdStartV13.Precision ColdStartV13.TVTransfer
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "Dim" => Module.finrank ℝ E

theorem selected_actual_final_tv {U : E→ℝ} (hU : Differentiable ℝ U)
    (xstar : E) {m₀ : ℝ} (hm₀ : 0<m₀) {L₀ : ℝ≥0}
    (hSC : StrongConvexOn univ m₀ U) (hLip : LipschitzWith L₀ (gradient U))
    (hMode : ∀ x, U xstar≤U x)
    {A cut : ℕ} {ε : ℝ} (hAB : 16*(cut+10)≤A) (hε : 0<ε)
    (hd : 1≤Dim) (hbranch : (L₀:ℝ)/m₀≤size Dim ε^cut)
    (ρ ν : ℕ→Measure (E×E)) [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (I Kt : ℕ→Kernel (E×E) (E×E)) [∀ i, IsMarkovKernel (I i)] [∀ i, IsMarkovKernel (Kt i)]
    (decoder : Kernel (E×E) E) [IsMarkovKernel decoder] (hinit : ρ 0=ν 0) :
    let κ := (L₀:ℝ)/m₀
    let s := depthExponent A (size Dim ε)
    let K := 2^s
    let e := ε₀ A K
    let N := steps A K s κ
    let R := √((Dim:ℝ)*bits A K s/m A K κ)
    let W := scaledPotential (normalized U xstar L₀) (a A K)
    (∀ i<N, ρ (i+1)=I i ∘ₘ ρ i) →
    (∀ i<N, ν (i+1)=Kt i ∘ₘ ν i) →
    (∀ i<N, ∀ᵐ w ∂ν i, eventTV (I i w) (Kt i w)≤e^2*(1+‖w.1‖+‖w.2‖)) →
    (∀ i<N, Integrable (fun w : E×E => ‖w.1‖^2+‖w.2‖^2) (ν i) ∧
      (∫ w, ‖w.1‖^2+‖w.2‖^2 ∂ν i)≤324*R^2) →
    (∀ hP : IsProbabilityMeasure (gibbs W), letI : IsProbabilityMeasure (gibbs W) := hP
      ∀ᵐ w ∂stationary (gibbs W),
      eventTV (decoder w) (idealDecoder (gibbs W) w)≤4*e*(√(Dim:ℝ)+‖w.1‖)) →
    klDiv (ν N) (stationary (gibbs W))≤ENNReal.ofReal (2*e) →
    eventTV ((decoder ∘ₘ ρ N).map (moderateAffine xstar L₀ (a A K))) (gibbs U)≤ε := by
  intro κ s K e N R W hρ hν hp hMom hDec hKL
  have hLower : m₀≤(L₀:ℝ) := original_condition_ge_one hSC hU hLip
  have hL₀ := hm₀.trans_le hLower
  have hκ : 1≤κ := (le_div_iff₀ hm₀).2 (by simpa only [one_mul] using hLower)
  obtain ⟨hCut,hFit,hFour,_,_,_,hSmall⟩ := selected_small_growth (d:=Dim) (ε:=ε) hAB
    (show 0≤κ by linarith) hbranch
  have hK : 16≤K := (show 16≤A^2 by nlinarith).trans hCut
  have hK₁ : 1≤K := by omega
  obtain ⟨ha,ha₁,hL,_⟩ := selected_start_parameters (d:=Dim) (ε:=ε) hAB hκ hbranch
  let aa : ℝ≥0 := ⟨a A K,ha.le⟩
  have ha' : 0<aa := by exact_mod_cast ha
  let V := normalized U xstar L₀
  have hVSC : StrongConvexOn univ κ⁻¹ V := by
    rw [show κ⁻¹=m₀/(L₀:ℝ) from inv_div _ _]
    exact normalized_strong hSC hL₀ xstar
  have hVMode : ∀ x, V 0≤V x := by
    intro x
    change normalized U xstar L₀ 0≤normalized U xstar L₀ x
    rw [normalized_zero]
    exact normalized_nonneg hMode L₀ x
  obtain ⟨hWd,hWSC,hWMode,hWLip,_,_⟩ := scaled_initial_assumptions
    (normalized_diff hU xstar L₀) (b:=aa) ha' hκ hVSC
    (normalized_gradient_lip hU (by exact_mod_cast hL₀) hLip xstar)
    (normalized_zero U xstar L₀) hVMode
  have hIU := gibbs_integrable_of_mode hm₀ hSC hU.continuous xstar hMode
  have hWInt := scaled_normalized_integrable hU.continuous hIU xstar hL₀ ha
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hWInt
  have hM : 0<m A K κ := m_pos hK₁ (by linarith)
  have hM₁ : m A K κ≤1 := by
    unfold m
    exact (div_le_one (by positivity)).2 (by linarith)
  have hD : (0:ℝ)≤Dim := by positivity
  have hD' : (1:ℝ)≤Dim := by exact_mod_cast hd
  have hL' : (1:ℝ)≤bits A K s := by exact_mod_cast hL
  have hRadNonneg : 0≤(Dim:ℝ)*bits A K s/m A K κ := by positivity
  have hRad : (Dim:ℝ)/m A K κ≤R^2 := by
    unfold R
    rw [Real.sq_sqrt hRadNonneg]
    exact div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL' hD) hM.le
  have hRadPos : 0<R := by
    unfold R
    exact Real.sqrt_pos.2 (div_pos (mul_pos (by linarith only [hD']) (by linarith only [hL'])) hM)
  have hDR : √(Dim:ℝ)≤R := by
    have h1 : (Dim:ℝ)≤(Dim:ℝ)/m A K κ :=
      (le_div_iff₀ hM).2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM₁ hD)
    exact (Real.sqrt_le_sqrt (h1.trans hRad)).trans_eq (Real.sqrt_sq hRadPos.le)
  obtain ⟨hObsI,hObsMom⟩ := observation_sharp_second hWd ha' hκ hWSC hWMode hWLip
  have he := ε₀_pos (A:=A) hK₁
  have he₁ : e≤1 := by
    unfold e ε₀
    exact pow_le_one₀ (q_pos hK₁).le (by
      unfold q
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by
        have hn : 1≤n A K := Nat.succ_le_of_lt (by unfold n M₀; positivity)
        exact_mod_cast hn)))
  have hTV := terminal_TV_ledger (gibbs W) ρ ν I Kt decoder N he he₁ hRadPos hSmall hinit
    hρ hν hp hMom hObsI (hObsMom.trans hRad) hDR (hDec inferInstance) hKL
  rw [eventTV_moderate_unscale_eq hU.continuous hIU xstar hL₀ ha]
  exact hTV.trans (chosen_epsilon_compensates (j:=2) hε hK₁ hFour hFit (by omega)
    (by norm_num) (by norm_num))

end
end ColdStartV13.VisitSelectedFinalTV

#print axioms ColdStartV13.VisitSelectedFinalTV.selected_actual_final_tv
