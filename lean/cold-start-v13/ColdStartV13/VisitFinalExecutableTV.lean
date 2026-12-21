import ColdStartV13.VisitScheduledActualOutput
import ColdStartV13.VisitScheduledLocalCertificate
import ColdStartV13.VisitScheduledKineticMoments

/-! The actual executable moderate sampler in original coordinates,
conditional exactly on the source signed extended edrop bounds and
the same-tape local implementation fit. The latter explicitly records
Borel validity of the deterministic implementations and conditional
comparative fit, and contains no terminal TV or global phase moment. -/
namespace ColdStartV13.VisitFinalExecutableTV
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real WithLp
open ColdStartV13.VisitScheduledActualOutput ColdStartV13.VisitScheduledLocalCertificate
open ColdStartV13.VisitScheduledKineticMoments ColdStartV13.VisitDriverReadout
open ColdStartV13.VisitDriverTape ColdStartV13.VisitDriverDecoderNoise
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitIdealDriverStep
open ColdStartV13.ComparisonTableTree ColdStartV13.KineticActualHistoryAveraging
open ColdStartV13.KineticActualExtendedDrop ColdStartV13.KineticTerminalMarginals
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.ComparisonEntropySchedule
open ColdStartV13.ModerateInitializationBudget ColdStartV13.ModerateDecoderTransfer
open ColdStartV13.ModerateInitializationEntropy
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.KineticTerminalAffine
open ColdStartV13.V13OriginalNormalization ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail ColdStartV13.Precision ColdStartV13.TVTransfer
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory
noncomputable section

variable {d : ℕ} [Nontrivial (Space d)]

theorem executable_moderate_TV_of_local_fit_and_edrop
    {U : Space d→ℝ} (hU : Differentiable ℝ U) (xstar : Space d)
    {m₀ : ℝ} (hm₀ : 0<m₀) {L₀ : ℝ≥0}
    (hSC : StrongConvexOn univ m₀ U) (hLip : LipschitzWith L₀ (gradient U))
    (hMode : ∀ x, U xstar≤U x)
    {A cut : ℕ} {ε : ℝ} (hAB : 16*(cut+10)≤A) (hA : 262144≤A)
    (hε : 0<ε) (hε₁ : ε≤1/4) (hd : 1≤d)
    (hbranch : (L₀:ℝ)/m₀≤size d ε^cut)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ j, Measurable (Hsharp j)) :
    let κ := (L₀:ℝ)/m₀
    let s := depthExponent A (size d ε)
    let K := 2^s
    let p := s*A
    let k := K/2-1
    let e := ε₀ A K
    let N := steps A K s κ
    let θ := ξ A K κ
    let W := scaledPotential (normalized U xstar L₀) (a A K)
    let V := J W
    let prior := gibbs W
    let g := fun x => (normalizedOracleRun xstar.ofLp (√(a A K/L₀))
      (originalGradientCoords U) x).value
    let T := implementedStep (p:=p) (q A K) (bits A K s) θ k g
    ∀ F : Frame p (q A K) (bits A K s) (Space d),
    let ν := idealMixedPhase F k θ
    (∀ i k₀, (∀ j : Fin i, k₀ j∈Ico (1/32:ℝ) (1/16)) →
      (sourceMomentumEntropy F k θ i (gibbs V) k₀+sourceRegularizer F k θ V (1/32) i k₀)/4≤
        Hsharp i k₀-sourcePositionEntropy F k θ i (gibbs V) k₀) →
    (∀ i k₀, (∀ j : Fin i, k₀ j∈Ico (1/32:ℝ) (1/16)) →
      Hsharp i k₀-sourcePositionEntropy F k θ i (gibbs V) k₀≤
        2*(sourceMomentumEntropy F k θ i (gibbs V) k₀+sourceRegularizer F k θ V (1/32) i k₀)) →
    (∀ hprior : IsProbabilityMeasure prior, ∀ j<N, ∀ᵐ k₀ ∂pastLaw j,
      (∫⁻ t, @preNoiseEntropy _ _ _ _ F k θ prior hprior j (k₀,t) ∂lengthScalarLaw)+
        ENNReal.ofReal (-signedSourceDropBudget F k θ e V Hsharp j k₀)≤
      (∫⁻ t, sourcePhaseEntropy F k θ (j+1) (gibbs V) (appendScalar j (k₀,t)) ∂lengthScalarLaw)+
        ENNReal.ofReal (signedSourceDropBudget F k θ e V Hsharp j k₀)) →
    (∀ j, Measurable (T j)) →
    Measurable (fun z : Space d×Realization d => bareLeaf (p:=p) (q A K) (bits A K s) k g z.1 z.2) →
    (∀ j<N, ∀ᵐ w ∂ν j, Nonempty (ActualPhysicalCertificate
      (blockKernel (T j) w) (idealStep F k θ w) w e θ)) →
    (∀ hprior : IsProbabilityMeasure prior, ∀ᵐ w ∂stationary prior, Nonempty
      (ActualDecoderCertificate (p:=p) (q A K) e (bits A K s) K (K/2) k g hprior w.1)) →
    eventTV (actualOutput U xstar L₀ A ε κ) (gibbs U)≤ε := by
  intro κ s K p k e N θ W V prior g T F ν hLo hHi hExt hTM hLeaf hPhys hDec
  have hLower : m₀≤(L₀:ℝ) := original_condition_ge_one hSC hU hLip
  have hL₀ : 0<(L₀:ℝ) := hm₀.trans_le hLower
  have hκ : 1≤κ := (le_div_iff₀ hm₀).2 (by simpa only [one_mul] using hLower)
  let U' := normalized U xstar L₀
  have hU'SC : StrongConvexOn univ κ⁻¹ U' := by
    rw [show κ⁻¹=m₀/(L₀:ℝ) from inv_div _ _]
    exact normalized_strong hSC hL₀ xstar
  have hU'Mode : ∀ x, U' 0≤U' x := by
    intro x
    change normalized U xstar L₀ 0≤normalized U xstar L₀ x
    rw [normalized_zero]
    exact normalized_nonneg hMode L₀ x
  have hU'D := normalized_diff hU xstar L₀
  have hU'Lip := normalized_gradient_lip hU (by exact_mod_cast hL₀) hLip xstar
  have hU'0 := normalized_zero U xstar L₀
  obtain ⟨hEntropy,hMom⟩ := scheduled_KL_and_moments_of_extended_edrop F k hU'D hAB hA hd
    hκ hbranch hε hε₁ hU'SC hU'Lip hU'0 hU'Mode Hsharp hSM hLo hHi hExt
  obtain ⟨ha,ha₁,hL,_⟩ := selected_start_parameters hAB hκ hbranch
  let β : ℝ≥0 := ⟨a A K,ha.le⟩
  have hβ : 0<β := by exact_mod_cast ha
  obtain ⟨hWD,hWSC,hWMode,hWLip,_,_⟩ :=
    scaled_initial_assumptions hU'D hβ hκ hU'SC hU'Lip hU'0 hU'Mode
  have hWInt : Integrable (fun x => exp (-W x)) volume :=
    gibbs_integrable_of_mode (div_pos ha (by linarith)) hWSC hWD.continuous 0 hWMode
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hWInt
  have hTarget : heatLaw (gibbs W) 1=gibbs V := (heat_potential_density hWInt).2.2
  let : IsProbabilityMeasure (gibbs V) :=
    hTarget ▸ ColdStartV13.HeatEndpoint.isProbabilityMeasure_heatLaw (gibbs W) 1
  have hDecodeTarget : stationary prior=(gibbs V).prod (stdGaussian (Space d)) := by
    have hO : observation prior=heatLaw prior 1 := observation_eq_heat prior
    unfold stationary
    rw [hO,hTarget]
  have hKL : klDiv (ν N) (stationary prior)≤ENNReal.ofReal (2*e) := by
    rw [hDecodeTarget]
    exact (ideal_phase_KL_le_retained F k θ N (gibbs V)).trans hEntropy
  obtain ⟨hAK,_,hFour,_,_,_,hSmall⟩ := selected_small_growth hAB (by linarith : 0≤κ) hbranch
  have hK : 16≤K := (show 16≤A^2 by nlinarith).trans hAK
  have hK₁ : 1≤K := by omega
  have hM₀ : K≤M₀ A K := Nat.le_self_pow (by omega) _
  have hnK : K≤n A K := hM₀.trans (Nat.le_self_pow (by decide) _)
  have hq : 0<q A K := q_pos hK₁
  have hq₂ : q A K≤1/2 := by
    unfold q
    have hn2 : (2:ℝ)≤n A K := by exact_mod_cast ((show 2≤K by omega).trans hnK)
    have hp2 : (2:ℝ)≤(n A K:ℝ)^K := hn2.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤n A K by linarith) hK₁)
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) hp2
  have he : 0<e := ε₀_pos hK₁
  have he₁ : e≤1 := pow_le_one₀ hq.le (hq₂.trans (by norm_num))
  have hm : 0<m A K κ := m_pos hK₁ (by linarith)
  have hθ : 0<θ := by change 0<(1/32:ℝ)*√(m A K κ); positivity
  have hBits : (1:ℝ)≤bits A K s := by exact_mod_cast hL
  have hAc : (1:ℝ)≤A := by exact_mod_cast (show 1≤A by omega)
  have hN : θ⁻¹≤(N:ℝ) := by
    apply (inv_le_iff_one_le_mul₀ hθ).2
    exact (one_le_mul_of_one_le_of_one_le hAc hBits).trans
      ((div_le_iff₀ hθ).1 (Nat.le_ceil _))
  let R := √((d:ℝ)*bits A K s/m A K κ)
  have hR2 : R^2=(d:ℝ)*bits A K s/m A K κ := Real.sq_sqrt (by positivity)
  have hR : √(d:ℝ)≤R := by
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ hm).2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (show m A K κ≤1 by unfold m; exact (div_le_one (add_pos (zero_lt_one.trans_le hκ) ha)).2 (by linarith)).trans hBits
  have hTVp (j : ℕ) (hj : j<N) : ∀ᵐ w ∂ν j,
      eventTV (blockKernel (T j) w) (idealStep F k θ w)≤e^2*(1+‖w.1‖+‖w.2‖) := by
    filter_upwards [hPhys j hj] with w ⟨hc⟩
    exact actual_physical_from_certificate w he he₁ hθ hR hN hSmall hc
  have hTVd (hprior : IsProbabilityMeasure prior) : letI := hprior
      ∀ᵐ w ∂stationary prior,
      eventTV (blockKernel (decoderMap (p:=p) (q A K) (bits A K s) e k g) w)
        (idealDecoder prior w)≤4*e*(√(d:ℝ)+‖w.1‖) := by
    let : IsProbabilityMeasure prior := hprior
    filter_upwards [hDec hprior] with w ⟨hc⟩
    exact actual_decoder_from_certificate hWD (div_pos ha (by linarith)) hWSC hWMode
      (by exact_mod_cast ha₁) hWLip hq hq₂ hFour rfl g hLeaf w hd hprior hc
  exact actual_moderate_tv_of_certificates hU xstar hm₀ hSC hLip hMode hAB hε hd hbranch F
    hTM (decoderMap_measurable (q A K) (bits A K s) e k g hLeaf) hTVp
    (fun j hj => ⟨(hMom j hj.le).1,by
      change (∫ w : Space d×Space d, ‖w.1‖^2+‖w.2‖^2 ∂ν j)≤324*R^2
      rw [hR2]
      exact (hMom j hj.le).2⟩) hTVd hKL

end
end ColdStartV13.VisitFinalExecutableTV

#print axioms ColdStartV13.VisitFinalExecutableTV.executable_moderate_TV_of_local_fit_and_edrop
