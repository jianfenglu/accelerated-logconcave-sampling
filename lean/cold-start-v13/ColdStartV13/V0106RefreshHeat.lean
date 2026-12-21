import ColdStartV13.V0106RefreshEnvelope
import ColdStartV13.VisitTerminalRefreshTimeCost

/-! The actual intermediate Fisher and momentum entropy in the
precision-bracket estimate are exactly the two terms paid by the
source heat entropy drop. -/
namespace ColdStartV13.V0106RefreshHeat
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Real
open VisitArrayConditioning V0106RefreshScores ComparisonMomentStep
open SourcePhaseFisher SourcePhaseRetained V0808RetainedFisherRealization
open TwoNoiseScoreProjection V13HeatRule KineticReferenceScore HeatNoiseScore
open HeatTail GibbsCurvature TwoNoiseDissipation HeatConditionalDissipation
open ExponentialSquareMoment VisitPrecisionAverage OuterTableColumns
open ScheduledComparisonLaw KineticSourceHeatRule KineticSourcePhaseClock ComparisonTableTree
open scoped ENNReal ProbabilityTheory RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X

theorem retained_zero (P : Measure S) [IsProbabilityMeasure P] : retainedPrior P 0=P.map Prod.swap := by
  have h := congrArg (fun A : Measure S=>A.map Prod.swap) (original_zero P)
  unfold original at h
  rw [Measure.map_map measurable_swap measurable_swap,show (Prod.swap : S→S) ∘ Prod.swap=id from rfl,Measure.map_id] at h
  exact h

private theorem cond_congr (P Q : Measure S) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (he : P=Q) (x : X) : P.condKernel x=Q.condKernel x := by subst Q;rfl

theorem mid (P : Measure S) [IsProbabilityMeasure P] {b : ℝ} (hb : 0<b) :
    let R := P.map Prod.swap
    let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    noisyPhase P b 0=positionAfter R.fst R.condKernel (b^2) := by
  intro R
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let A := retainedPrior P 0
  have he : A=R := retained_zero P
  have hh := congrArg (fun M:Measure S=>M.map Prod.swap) (noisyPhase_eq_heatJoint_retained P hb.le 0)
  rw [Measure.map_map measurable_swap measurable_swap,show (Prod.swap : S→S) ∘ Prod.swap=id from rfl,Measure.map_id] at hh
  have hE (B C : Measure S) [IsProbabilityMeasure B] [IsProbabilityMeasure C] (e : B=C) :
      positionAfter B.fst B.condKernel (b^2)=positionAfter C.fst C.condKernel (b^2) := by subst C;rfl
  exact hh.trans (hE A R he)

theorem intermediate [Nontrivial X] (P : Measure S) [IsProbabilityMeasure P] {b : ℝ} (hb : 0<b)
    (Q : Measure X) [IsProbabilityMeasure Q] {V : X→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x=>exp (-V x)) volume) (hRef : heatLaw Q (b^2)=gibbs V) :
    (∫z,‖retainedPositionScore P b 0 V z‖^2 ∂noisyPhase P b 0)=intermediatePositionEnergy P (b^2) Q := by
  let Ω := ((P.prod γ).prod γ)
  let J : ((S×X)×X)→S := earlyPhase (b^2) ∘ Prod.fst
  have mE : Measurable (earlyPhase (E:=X) (b^2)) := by unfold earlyPhase;fun_prop
  have mJ : Measurable J := mE.comp measurable_fst
  have hJ : Ω.map J=noisyPhase P b 0 := by
    have eh := early P hb 0
    rw [original_zero] at eh
    rw [show Ω.map J=((P.prod γ).prod γ).map (earlyPhase (b^2) ∘ Prod.fst) from rfl,
      ←Measure.map_map mE measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,eh]
  have hG : Measurable (gradient V) := by
    change Measurable ((toDual ℝ X).symm ∘ fderiv ℝ V)
    exact (toDual ℝ X).symm.continuous.measurable.comp (hV.continuous_fderiv (by norm_num)).measurable
  have mU : Measurable (retainedPositionScore P b 0 V) :=
    ((RetainedHeatNoiseScore.measurable_conditional_logScore (retainedPrior P 0).condKernel
      (sq_pos_of_pos hb)).measurable.comp measurable_swap).add (hG.comp measurable_fst)
  rw [←hJ,integral_map mJ.aemeasurable (mU.norm.pow_const 2).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  change ‖logDensityScore ((retainedPrior P 0).condKernel z.1.1.2) (b^2) (earlyPhase (b^2) z.1).1+
    gradient V (earlyPhase (b^2) z.1).1‖^2=
    ‖logDensityScore ((P.map Prod.swap).condKernel z.1.1.2) (b^2) (earlyPhase (b^2) z.1).1-
      logDensityScore Q (b^2) (earlyPhase (b^2) z.1).1‖^2
  rw [cond_congr _ _ (retained_zero P),heat_gibbs_reference_score Q (sq_pos_of_pos hb) hV.continuous hIV hRef,sub_neg_eq_add]

theorem scheduled {p n : ℕ} {q L ξ H N : ℝ} [Nontrivial X] (F : Frame p q L X)
    (w : ℕ→ℝ×ℝ) (j : ℕ) (hξ : 0<ξ) (hξ₁ : ξ≤1) (hH : 1≤H) (hN : 0≤N)
    {U V : X→ℝ} {m : ℝ} (hU : Continuous U) (hIU : Integrable (fun x=>exp (-U x)) volume)
    (hm : 0≤m) (hSC : StrongConvexOn univ m U)
    (hV : ContDiff ℝ 1 V) (hIV : Integrable (fun x=>exp (-V x)) volume)
    {C : NNReal} (hLip : LipschitzWith C (gradient V)) :
    let b := length (w j).1 (w j).2
    let P := actualShiftedPhase F n ξ w j
    let Δ := phaseLaw F n ξ w (j+1)
    let A := klDiv P ((gibbs U).prod γ)
    let Hnext := klDiv Δ ((gibbs V).prod γ)
    let M := endPoint H
    heatLaw (gibbs U) (b^2)=gibbs V → ξ≤N*b^2 → A≠⊤ →
    |(∫r,V0106RefreshScores.physical P b ξ r V ∂bracketMeasure H)-
      (∫r,V0106RefreshScores.physical P b 0 r V ∂bracketMeasure H)|≤
      ((1+M)*V0106RefreshWeight.coeff M/normalization H)*(N+1)*(A.toReal-Hnext.toReal) := by
  intro b P Δ A Hnext M hr hξb hA
  let Q := gibbs U
  let : IsProbabilityMeasure Q := gibbs_probability hIU
  let p0 := P.map Prod.swap
  let : IsProbabilityMeasure p0 := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let mid0 := positionAfter p0.fst p0.condKernel (b^2)
  let K := klDiv mid0 (mid0.fst.prod γ)
  let I := intermediatePositionEnergy P (b^2) Q
  have hb : 0<b := length_pos _ _
  have hI : 0≤I := integral_nonneg (fun _=>sq_nonneg _)
  have hD := (actual_phase_heat_rule F n hξ.le w j (ell:=0) le_rfl hU hIU hm hSC
    (show (0:ℝ)/2≤b by linarith) hA).2
  change klDiv Δ ((heatLaw Q (b^2)).prod γ)+(ENNReal.ofReal (b^2/2*I)+ENNReal.ofReal (ξ/(1+ξ))*K)≤A at hD
  rw [hr] at hD
  have hk : 0<ξ/(1+ξ) := by positivity
  have hJf : Hnext+(ENNReal.ofReal (b^2/2*I)+ENNReal.ofReal (ξ/(1+ξ))*K)≠⊤ := ne_top_of_le_ne_top hA hD
  obtain ⟨hHf,hDf⟩ := ENNReal.add_ne_top.mp hJf
  obtain ⟨_,hKf⟩ := ENNReal.add_ne_top.mp hDf
  have hK : K≠⊤ := by
    intro e
    apply hKf
    rw [e,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne']
  have hd := ENNReal.toReal_mono hA hD
  rw [ENNReal.toReal_add hHf hDf,ENNReal.toReal_add ENNReal.ofReal_ne_top hKf,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hk.le,ENNReal.toReal_ofReal (by positivity)] at hd
  have hg : b^2/2*I+ξ/(1+ξ)*K.toReal≤A.toReal-Hnext.toReal := by linarith only [hd]
  have hpay := VisitTerminalRefreshTimeCost.heat_charge hξ.le hξ₁ hN hξb hI ENNReal.toReal_nonneg hg
  have e0 : noisyPhase P b 0=mid0 := mid P hb
  have hf : klDiv (noisyPhase P b 0) ((noisyPhase P b 0).fst.prod γ)≠⊤ := by rw [e0];exact hK
  have hP : HasMoment P := SourceScheduledFisher.scheduledPreNoise_hasMoment F n ξ w j
  have h := V0106RefreshEnvelope.charged P hP hb hξ.le hH hV hLip hf
  dsimp only at h
  rw [intermediate P hb Q hV hIV hr,e0] at h
  have ht : log (1+ξ)/2≤ξ/2 := by linarith [log_le_sub_one_of_pos (show 0<1+ξ by positivity)]
  have hnn : 0≤I+K.toReal := add_nonneg hI ENNReal.toReal_nonneg
  have hM : 10≤M := by dsimp [M,endPoint];linarith
  have hc : 0≤V0106RefreshWeight.coeff M := by
    unfold V0106RefreshWeight.coeff
    have := sub_nonneg.mpr hM
    have : 0≤M := by linarith
    positivity
  have hpoly : 0≤(1+M)*V0106RefreshWeight.coeff M/normalization H := by
    exact div_nonneg (mul_nonneg (by linarith only [hM]) hc) (normalization_pos hH).le
  have hh : (log (1+ξ)/2)*(I+K.toReal)≤(N+1)*(A.toReal-Hnext.toReal) := by
    linarith only [mul_le_mul_of_nonneg_right ht hnn,hpay]
  calc
    _ ≤ (log (1+ξ)/2)*((1+M)*(I+K.toReal))*V0106RefreshWeight.coeff M/normalization H := h
    _ = ((1+M)*V0106RefreshWeight.coeff M/normalization H)*((log (1+ξ)/2)*(I+K.toReal)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh hpoly).trans_eq (by ring)
end
end ColdStartV13.V0106RefreshHeat
#assert_standard_axioms ColdStartV13.V0106RefreshHeat.scheduled
