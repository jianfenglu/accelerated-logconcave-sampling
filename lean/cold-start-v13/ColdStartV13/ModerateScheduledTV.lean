import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ModerateDecoderTransfer
import ColdStartV13.ModerateDecoderMoments
import ColdStartV13.ModerateDecoderLocal

/-!
# Terminal TV on the exact dyadic moderate schedule

This wrapper uses the prescribed cutoff and schedule, not arbitrary
integer choices. The named algorithm-specific inputs are comparison
energy and path-coupling certificates, not terminal TV.
-/

namespace ColdStartV13.ModerateScheduledTV

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real
open ColdStartV13.TVTransfer ColdStartV13.GibbsCurvature ColdStartV13.GaussianPosterior
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.ModerateDecoderLocal
open ColdStartV13.ModerateDecoderMoments ColdStartV13.ModerateFinalBudget
open ColdStartV13.ModerateDecoderTransfer ColdStartV13.Precision
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "Dim" => Module.finrank ℝ E

structure FirstLeafCoupling (prior : Measure E) [IsProbabilityMeasure prior]
    (decoder : Kernel (E×E) E) (w : E×E) (τ : ℝ) where
  leaf : Measure E
  leafProbability : IsProbabilityMeasure leaf
  joint : Measure (E×E)
  jointProbability : IsProbabilityMeasure joint
  firstMarginal : joint.fst = leaf
  secondMarginal : joint.snd = posteriorKernel prior 1 w.1
  squaredIntegrable : Integrable (fun z : E×E => ‖z.1-z.2‖^2) joint
  displacement : (∫ z : E×E, ‖z.1-z.2‖^2 ∂joint) ≤ (τ^2*(√(Dim:ℝ)+‖w.1‖))^2
  actualReadout : decoder w = smooth leaf τ

theorem first_leaf_transfer {F : E → ℝ} (hF : Differentiable ℝ F) (hcv : ConvexOn ℝ univ F)
    {a : ℝ≥0} (ha : a ≤ 1) (hG : LipschitzWith a (gradient F))
    (hI : Integrable (fun x => exp (-F x)) (volume : Measure E)) [IsProbabilityMeasure (gibbs F)]
    (decoder : Kernel (E×E) E) (w : E×E) {e : ℝ} (he : 0 < e)
    (h : FirstLeafCoupling (gibbs F) decoder w e) :
    eventTV (decoder w) (idealDecoder (gibbs F) w) ≤ e*(2*√(Dim:ℝ)+‖w.1‖) := by
  let : IsProbabilityMeasure h.leaf := h.leafProbability
  let : IsProbabilityMeasure h.joint := h.jointProbability
  have ht := pointwise_decoder_tv hF hcv hG hI w.1 he h.leaf h.joint h.firstMarginal
    h.squaredIntegrable h.displacement h.secondMarginal
  have hrad : √((1+(a:ℝ))*Dim) ≤ 2*√(Dim:ℝ) := by
    have ha' : (a:ℝ) ≤ 1 := by exact_mod_cast ha
    have hx := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (show 1+(a:ℝ) ≤ 2^2 by linarith)
      (show (0:ℝ) ≤ Dim by positivity))
    rw [Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^2),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at hx
    exact hx
  rw [h.actualReadout,idealDecoder,Kernel.comap_apply]
  exact ht.trans (by
    have h := mul_le_mul_of_nonneg_left hrad (show 0 ≤ e/2 by positivity)
    nlinarith only [h,mul_nonneg he.le (norm_nonneg w.1),mul_nonneg he.le (Real.sqrt_nonneg (Dim:ℝ))])

set_option maxHeartbeats 800000 in
theorem selected_moderate_terminal_tv {F : E → ℝ} (hF : Differentiable ℝ F)
    {A cut j : ℕ} {ε κ B : ℝ} (hA : 16*(cut+10) ≤ A) (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hd : 1 ≤ Dim) (hbranch : κ ≤ size Dim ε^cut) (hB : 0 ≤ B)
    (hC : 6+B/2 ≤ (16:ℝ)^j) (hAj : 2*(j+1) ≤ A)
    (hmode : ∀ x, F 0 ≤ F x)
    (hI : Integrable (fun x => exp (-F x)) (volume : Measure E)) [IsProbabilityMeasure (gibbs F)]
    (ρ ν : ℕ → Measure (E×E)) [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (Astep Kstep : ℕ → Kernel (E×E) (E×E)) [∀ i, IsMarkovKernel (Astep i)] [∀ i, IsMarkovKernel (Kstep i)]
    (decoder : Kernel (E×E) E) [IsMarkovKernel decoder]
    (hinit : ρ 0 = ν 0) :
    let s := depthExponent A (size Dim ε)
    let K := 2^s
    let e := ε₀ A K
    let N := steps A K s κ
    let R := √((Dim:ℝ)*bits A K s / m A K κ)
    let a' : ℝ≥0 := ⟨Precision.a A K, (a_pos Nat.one_le_two_pow).le⟩
    StrongConvexOn univ ((a':ℝ)/κ) F →
    LipschitzWith a' (gradient F) →
    (∀ i < N, ρ (i+1) = Astep i ∘ₘ ρ i) →
    (∀ i < N, ν (i+1) = Kstep i ∘ₘ ν i) →
    (∀ i < N, ∀ᵐ w ∂(ν i), eventTV (Astep i w) (Kstep i w) ≤ e^2*(1+‖w.1‖+‖w.2‖)) →
    (∀ i < N, Integrable (fun w : E×E => ‖w.1‖^2+‖w.2‖^2) (ν i) ∧
      (∫ w : E×E, ‖w.1‖^2+‖w.2‖^2 ∂(ν i)) ≤ B*R^2) →
    (∀ᵐ w ∂stationary (gibbs F), Nonempty (FirstLeafCoupling (gibbs F) decoder w e)) →
    klDiv (ν N) (stationary (gibbs F)) ≤ ENNReal.ofReal (2*e) →
    eventTV (decoder ∘ₘ ρ N) (gibbs F) ≤ ε := by
  intro s K e N R aa hsc hG hρ hν hphysical hphase hleaf hterminal
  obtain ⟨hcut,hfit,hfour,_,_,_,hsmall⟩ := selected_small_growth (d:=Dim) (ε:=ε) hA
    (show 0 ≤ κ by linarith) hbranch
  have hcut' : A^2 ≤ K := hcut
  have hK : 16 ≤ K := (show 16 ≤ A^2 by nlinarith).trans hcut'
  have hK₁ : 1 ≤ K := by omega
  have ha' : 0 < aa := by change 0 < Precision.a A K; exact a_pos hK₁
  have hcv := hsc.convexOn (by intro r; dsimp only [Pi.zero_apply]; positivity)
  have hn' : 1 ≤ n A K := Nat.succ_le_of_lt (by unfold n M₀; positivity)
  have hq' : q A K ≤ 1 := by
    unfold q
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn'))
  have haa : aa ≤ 1 := by
    change Precision.a A K ≤ 1
    unfold Precision.a
    exact pow_le_one₀ (q_pos hK₁).le hq'
  have he : 0 < e := ε₀_pos hK₁
  have he₁ : e ≤ 1 := by
    unfold e ε₀
    exact pow_le_one₀ (q_pos hK₁).le hq'
  have hM : 0 < m A K κ := m_pos hK₁ (by linarith)
  have hapos : 0 < Precision.a A K := a_pos hK₁
  have hM₁ : m A K κ ≤ 1 := by
    unfold m
    exact (div_le_one (by positivity)).2 (by linarith)
  have hd' : (1:ℝ) ≤ Dim := by exact_mod_cast hd
  have hL : (1:ℝ) ≤ bits A K s := by
    have hspos : 0 < s := by have hs := exponent_ge_four hK (show K = 2^s from rfl); omega
    have hb : 0 < bits A K s := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos hspos (by omega))
    exact_mod_cast Nat.succ_le_of_lt hb
  have hR : 0 < R := by unfold R; positivity
  have hRd : (Dim:ℝ)/(m A K κ) ≤ R^2 := by
    rw [show R^2 = (Dim:ℝ)*bits A K s/(m A K κ) from Real.sq_sqrt (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ Dim by positivity)
    rw [mul_one] at hh
    exact div_le_div_of_nonneg_right hh hM.le
  have hRd' : √(Dim:ℝ) ≤ R := by
    have hc : (Dim:ℝ) ≤ (Dim:ℝ)/(m A K κ) :=
      (le_div_iff₀ hM).2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM₁ (show (0:ℝ) ≤ Dim by positivity))
    exact (Real.sqrt_le_sqrt (hc.trans hRd)).trans_eq (Real.sqrt_sq hR.le)
  obtain ⟨hRint,hRmom⟩ := observation_sharp_second hF ha' hκ hsc hmode hG
  have hRmom' : (∫ x, ‖x‖^2 ∂observation (gibbs F)) ≤ R^2 := hRmom.trans hRd
  have hdecoded : ∀ᵐ w ∂stationary (gibbs F), eventTV (decoder w) (idealDecoder (gibbs F) w) ≤
    e*(2*√(Dim:ℝ)+‖w.1‖) := by
    filter_upwards [hleaf] with w hw
    obtain ⟨hw⟩ := hw
    exact first_leaf_transfer hF hcv haa hG hI decoder w he hw
  have ht := impl_transfer (gibbs F) ρ ν Astep Kstep decoder N he he₁ hR hB
    hsmall hinit hρ hν hphysical hphase hRint hRmom' hRd' hdecoded hterminal
  exact ht.trans (chosen_epsilon_compensates hε hK₁ hfour hfit hAj (by positivity) hC)

end
end ColdStartV13.ModerateScheduledTV

#assert_standard_axioms ColdStartV13.ModerateScheduledTV.first_leaf_transfer
#assert_standard_axioms ColdStartV13.ModerateScheduledTV.selected_moderate_terminal_tv
