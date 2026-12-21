import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.KineticCanonicalFixedCurrent
import ColdStartV13.KineticClockLengthClosure
import ColdStartV13.KineticSourceHeatGap
import ColdStartV13.KineticRetainedFisherMatch
import ColdStartV13.KineticPhaseEntropyBudget
import ColdStartV13.ComparisonEntropySchedule

/-! Concrete source observables for length-fibre contraction. All clocks
are the jointly selected, history-indexed randomized transport moments. -/
namespace ColdStartV13.KineticActualHistoryAveraging
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.PhysicalLengthReplay ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.KineticSourceHistoryParam ColdStartV13.KineticCanonicalFisherHistory
open ColdStartV13.KineticCanonicalFixedCurrent ColdStartV13.KineticClockLengthClosure
open ColdStartV13.SourcePhaseFisher
open ColdStartV13.KineticSourceHeatRule ColdStartV13.KineticSourceHeatGap ColdStartV13.KineticRetainedFisherMatch
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.KineticSourceClockFamily
open ColdStartV13.KineticSourceClockSelector ColdStartV13.KineticSelectedClockBound
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.KineticVariance
open ColdStartV13.KineticVarianceCurrent ColdStartV13.KineticReferencePair
open ColdStartV13.KineticRandomNormalization ColdStartV13.Lyapunov
open ColdStartV13.KineticVariancePlan ColdStartV13.TransportFromLSI
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.ComparisonMixedMoment
open ColdStartV13.ComparisonEntropySchedule ColdStartV13.KernelEntropyMeasurable
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatLawSemigroup
open ColdStartV13.GibbsCurvature ColdStartV13.ActualMeanSlope ColdStartV13.ScoreAlgebra
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {p d : ℕ} {q L : ℝ}

def normalizedSourceClock (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (V : Space d→ℝ)
    (C : ClockFamily d) (ell : ℝ) (j : ℕ) (h : Fin j→ℝ) : ℝ :=
  normalizedCurrent ξ (sourcePositionEntropy F n ξ j (gibbs V) h)
    (sourceMomentumEntropy F n ξ j (gibbs V) h)
    (avg (ell^2/ξ) (fun u => sourceHistoryClockCurrent F n ξ j (C j) ell (h,u)))

def sourceKineticEnergy (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (V : Space d→ℝ)
    (C : ClockFamily d) (ell : ℝ) (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (j : ℕ) (h : Fin j→ℝ) : ℝ :=
  energy ξ (Hsharp j h) (normalizedSourceClock F n ξ V C ell j h)

theorem realizedEntropyComparisons (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) (π : Measure (Space d)) [IsProbabilityMeasure π] {u : ℝ} (hu : 0 ≤ u) :
    let a := lengthParameters j h
    let b := length (h j).1 (h j).2
    preNoiseEntropy F n ξ π j a =
      klDiv (actualShiftedPhase F n ξ h j) ((heatLaw π (1-b^2)).prod (stdGaussian (Space d))) ∧
    endpointZEntropy F n ξ π j (a,u) =
      klDiv (phaseClockMeasure F n ξ (j+1) h u) (heatLaw (heatLaw π 1) u) := by
  intro a b
  have hb : a.2/2 = b := historyLength_half_eq j h
  constructor
  · unfold preNoiseEntropy
    rw [preNoiseReference_apply,hb]
    exact congrArg (fun β => klDiv β ((heatLaw π (1-b^2)).prod (stdGaussian (Space d))))
      (preNoiseKernel_apply_realized F n ξ j h)
  · unfold endpointZEntropy endpointZReference
    rw [heatParameterKernel_apply,Kernel.const_apply,Kernel.fst_apply]
    have h1 : comparisonEndpointKernel F n ξ j (a,u) = physicalEndpointLaw (actualShiftedPhase F n ξ h j) b u :=
      comparisonEndpointKernel_apply_realized F n ξ j h hu
    rw [h1]
    exact congrArg (fun β => klDiv β (heatLaw (heatLaw π 1) u))
      (actual_endpoint_marginal_clocks F n ξ h j hu).1

/-- One concrete conditional source contraction for a fixed realized
prefix. The same clock family is used on both sides. The reference clause
supplies the genuine short-heat Gibbs potential, and the only entropy
moment invoked here is the integrated actual pre-noise divergence; the
force-gap L¹ statement is supplied a.e. by historyMeanGap_integrable_fresh. -/
theorem actual_length_fibre_contraction [Nontrivial (Space d)]
    (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (π : Measure (Space d)) [IsProbabilityMeasure π]
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hTarget : heatLaw π 1 = gibbs V) {m : ℝ} {M : NNReal} (hm : 0 < m)
    (hSC : StrongConvexOn univ m V) (hVL : LipschitzWith M (fderiv ℝ V))
    (hP₂ : MemLp id 2 (gibbs V)) (hNorm : ξ = (1/32:ℝ)*Real.sqrt m)
    (hRef : ∀ b ∈ Icc (1/64 : ℝ) (1/32), ∃ (U : Space d→ℝ) (m₀ L₀ : ℝ),
      0 < m₀ ∧ m₀ ≤ L₀ ∧ ContDiff ℝ 1 U ∧ StrongConvexOn univ m₀ U ∧
      Integrable (fun x => Real.exp (-U x)) volume ∧
      (∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L₀*‖x-y‖) ∧
      MemLp id 2 (gibbs U) ∧ heatLaw π (1-b^2) = gibbs U)
    {eps η : ℝ} (hε : eps^2 ≤ ξ/524288) (hη : 0 ≤ η) (hη₁ : m*η ≤ eps^4)
    (hη₂ : ξ*(8*η/(1/32:ℝ)^2) ≤ eps^2)
    (C : ClockFamily d) (hC : ∀ l, IsMarkovKernel (C l))
    (hPlan : ∀ (i : ℕ) (h : ℕ→ℝ×ℝ) (v : ℝ), 0 ≤ v →
      (selectedStagePlan F n ξ C i h v).snd = heatLaw (gibbs V) v ∧
      planCost (selectedStagePlan F n ξ C i h v) ≤
        primalHalfW2Sq (phaseClockMeasure F n ξ i h v) (heatLaw (gibbs V) v)+ENNReal.ofReal η)
    (Hsharp : ∀ j : ℕ, (Fin j→ℝ)→ℝ) (hSM : ∀ i, Measurable (Hsharp i))
    (hLo : ∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) → (sourceMomentumEntropy F n ξ i (gibbs V) k+
        sourceRegularizer F n ξ V (1/32) i k)/4 ≤ Hsharp i k-sourcePositionEntropy F n ξ i (gibbs V) k)
    (hHi : ∀ i k, (∀ r : Fin i, k r ∈ Ico (1/32:ℝ) (1/16)) → Hsharp i k-sourcePositionEntropy F n ξ i (gibbs V) k ≤
        2*(sourceMomentumEntropy F n ξ i (gibbs V) k+sourceRegularizer F n ξ V (1/32) i k))
    (j : ℕ) (h : ℕ→ℝ×ℝ) :
    let ν := lengthScalarLaw
    let ell : ℝ := 1/32
    let k := pastLengths j h
    let a := fun s : ℝ => (k,s)
    let k' := fun s : ℝ => appendScalar j (a s)
    let B := fun s : ℝ => historyMeanGap F n ξ j V (a s)
    let As := fun s : ℝ => (preNoiseEntropy F n ξ π j (a s)).toReal
    let G := fun s : ℝ => As s-(sourcePhaseEntropy F n ξ (j+1) (gibbs V) (k' s)).toReal
    let H := (sourcePhaseEntropy F n ξ j (gibbs V) k).toReal
    let R := sourceRegularizer F n ξ V ell j k
    sourcePhaseEntropy F n ξ j (gibbs V) k ≠ ⊤ →
    (∫⁻ s, preNoiseEntropy F n ξ π j (a s) ∂ν) ≠ ⊤ →
    Integrable B ν →
    (∫ s, Hsharp (j+1) (k' s) ∂ν)-Hsharp j k+(R+(∫ s, G s ∂ν))/4+
      ξ*(∫ s, B s ∂ν) ≤ eps^2*(1+H) →
    Integrable (fun s => sourceKineticEnergy F n ξ V C ell Hsharp (j+1) (k' s)) ν ∧
    (Hsharp j k/2 ≤ sourceKineticEnergy F n ξ V C ell Hsharp j k ∧
      sourceKineticEnergy F n ξ V C ell Hsharp j k ≤ 2*Hsharp j k) ∧
    (∫ s, sourceKineticEnergy F n ξ V C ell Hsharp (j+1) (k' s) ∂ν) ≤
      (1-ξ/131072)*sourceKineticEnergy F n ξ V C ell Hsharp j k+2*eps^2 ∧
    (∀ᵐ s ∂ν, 0 ≤ sourceKineticEnergy F n ξ V C ell Hsharp (j+1) (k' s) ∧
      sourceKineticEnergy F n ξ V C ell Hsharp (j+1) (k' s) ≤ 4*As s) := by
  intro ν ell k a k' B As G H R hFin hAF hBI hDrop
  let ρ := gibbs V
  let hx := sourcePositionEntropy F n ξ j ρ k
  let k₀ := sourceMomentumEntropy F n ξ j ρ k
  let I := canonicalFisher F n ξ V j k
  let Hxout := fun s => sourcePositionEntropy F n ξ (j+1) ρ (k' s)
  let Kout := fun s => sourceMomentumEntropy F n ξ (j+1) ρ (k' s)
  let Rout := fun s => sourceRegularizer F n ξ V ell (j+1) (k' s)
  let D := fun z : ℝ×ℝ => As z.1-(endpointZEntropy F n ξ π j (a z.1,z.2)).toReal
  let Q := fun u => sourceHistoryClockCurrent F n ξ j (C j) ell (k,u)
  let Qo := fun z : ℝ×ℝ => sourceHistoryClockCurrent F n ξ (j+1) (C (j+1)) ell (k' z.1,z.2)
  let b := fun s : ℝ => s/2
  let : IsProbabilityMeasure ρ := gibbs_probability hIV
  let : IsMarkovKernel (C j) := hC j
  let : IsMarkovKernel (C (j+1)) := hC (j+1)
  have hell : 0 < ell := by norm_num [ell]
  have hAM : Measurable (fun s => preNoiseEntropy F n ξ π j (a s)) :=
    (preNoiseEntropy_measurable F n ξ π j).comp (measurable_const.prodMk measurable_id)
  have hAL : Integrable As ν := integrable_toReal_of_lintegral_ne_top hAM.aemeasurable hAF
  have hAfinite := ae_lt_top hAM hAF
  have hbS : ∀ᵐ s ∂ν, ell/2 ≤ b s ∧ b s ≤ ell := by
    filter_upwards [fresh_scalar_supported] with s hs
    exact ⟨by dsimp [ell,b]; linarith [hs.1],by dsimp [ell,b]; linarith [hs.2]⟩
  have hkM : Measurable k' := (appendScalar_measurePreserving j).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hQM : Measurable Q := (sourceHistoryClockCurrent_measurable F n ξ j _ ell).comp
    (measurable_const.prodMk measurable_id)
  have hQoM : Measurable Qo := (sourceHistoryClockCurrent_measurable F n ξ (j+1) _ ell).comp
    ((hkM.comp measurable_fst).prodMk measurable_snd)
  have hDM : Measurable D := (hAM.ennreal_toReal.comp measurable_fst).sub
    ((endpointZEntropy_measurable F n ξ π j).ennreal_toReal.comp
      (((measurable_const.prodMk measurable_id).comp measurable_fst).prodMk measurable_snd))
  have hin0 : sourcePhaseEntropy F n ξ j ρ k =
      klDiv (phaseLaw F n ξ h j) (ρ.prod (stdGaussian (Space d))) := by
    unfold sourcePhaseEntropy k
    rw [pastKernel_eq_frozenPhase]
  have hx0 : hx = (klDiv (phaseLaw F n ξ h j).fst ρ).toReal := by
    unfold hx sourcePositionEntropy k
    rw [pastKernel_eq_frozenPhase]
  let : IsProbabilityMeasure (phaseLaw F n ξ h j) := (phaseLaw_hasMoment F n ξ h j).1
  have hFin0 : klDiv (phaseLaw F n ξ h j) (ρ.prod (stdGaussian (Space d))) ≠ ⊤ := hin0 ▸ hFin
  have hk0 : 0 ≤ k₀ := by
    have he := (phase_conditional_entropy_eq (phaseLaw F n ξ h j) ρ (stdGaussian (Space d)) hFin0).2.2
    unfold k₀ sourceMomentumEntropy
    rw [hin0,show sourcePositionEntropy F n ξ j ρ k = hx from rfl,hx0,← he]
    exact ENNReal.toReal_nonneg
  have hQ : ∀ v ≥ 0, ξ*|Q v| ≤ 2*Real.sqrt ((hx+m*η)*k₀) := by
    intro v hv
    change ξ*|sourceHistoryClockCurrent F n ξ j (C j) ell (pastLengths j h,v)| ≤ _
    rw [sourceHistoryClockCurrent_eq_frozen F n ξ j (C j) ell h v]
    have hs := phase_selected_clock_bound (phaseLaw F n ξ h j) hm hell hη hV.continuous hSC
      hIV hFin0 (specializeClock j (C j) k) v (hPlan j h v hv).2
    have hN : ell*Real.sqrt m = ξ := hNorm.symm
    have hk : (klDiv (phaseLaw F n ξ h j) (ρ.prod (stdGaussian (Space d)))).toReal-
        (klDiv (phaseLaw F n ξ h j).fst ρ).toReal = k₀ := by
      unfold k₀ sourceMomentumEntropy
      rw [hin0,← hx0]
    dsimp only at hs
    rw [hN,hk,← hx0] at hs
    exact hs
  have hFibre : ∀ᵐ s ∂ν,
      0 ≤ Kout s ∧ 0 ≤ Rout s ∧ Rout s ≤ As s-(Hxout s+Kout s) ∧ ξ*Kout s ≤ Rout s ∧
      (∀ u ≥ 0, ξ*|Qo (s,u)| ≤ 2*Real.sqrt ((Hxout s+m*η)*Kout s)) ∧
      (∀ u ∈ Icc 0 (ell^2/ξ), 0 ≤ D (s,u) ∧ ξ*D (s,u) ≤ 6*(As s-(Hxout s+Kout s))) ∧
      (∀ u ∈ Icc 0 (ell^2/ξ), Qo (s,u)-refresh ξ*Q (u+(b s)^2) ≤
        -hx/8+(As s-hx)/2+3*D (s,u)/2+B s+(u+(b s)^2)*I+8*η/ell^2) := by
    filter_upwards [fresh_scalar_supported,hAfinite] with s hs ha
    obtain ⟨h',hh',hs'⟩ := exists_realized_fresh_scalar j h hs
    have hk' : pastLengths j h' = k := hh'
    have ha' : lengthParameters j h' = a s := Prod.ext hk' hs'
    have haNext : pastLengths (j+1) h' = k' s := by
      rw [← appendScalar_eq_pastLengths_succ,ha']
    have hb' : length (h' j).1 (h' j).2 = b s := by
      have hh := historyLength_half_eq j h'
      change observedLengths h' j/2 = _ at hh
      rw [hs'] at hh
      exact hh.symm
    have hbB : ell/2 ≤ b s ∧ b s ≤ ell :=
      ⟨by dsimp [ell,b]; linarith [hs.1],by dsimp [ell,b]; linarith [hs.2]⟩
    have hbP : 0 < b s := (div_pos hell (by norm_num : (0:ℝ)<2)).trans_le hbB.1
    have hb_le : b s ≤ (1:ℝ) := hbB.2.trans (by norm_num [ell])
    have hb1 : (b s)^2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hbP.le (by norm_num : (0:ℝ) ≤ 1)).2 hb_le
    have hbRef : b s ∈ Icc (1/64:ℝ) (1/32) := by
      constructor
      · have hb := hbB.1; norm_num [ell] at hb ⊢; exact hb
      · simpa only [ell] using hbB.2
    obtain ⟨U,m₁,L₁,hm₁,hmL₁,hU,hSC₁,hIU,hLip₁,hP₁,hLaw⟩ := hRef (b s) hbRef
    let ρ₀ := heatLaw π (1-(b s)^2)
    let : IsProbabilityMeasure ρ₀ := isProbabilityMeasure_heatLaw π _
    let Δ := phaseLaw F n ξ h' (j+1)
    let Λ := actualShiftedPhase F n ξ h' j
    let : IsProbabilityMeasure Δ := (phaseLaw_hasMoment F n ξ h' (j+1)).1
    have hρ : heatLaw ρ₀ ((b s)^2) = ρ := by
      unfold ρ₀
      rw [heatLaw_add π (sub_nonneg.mpr hb1) (sq_nonneg _)]
      convert hTarget using 2
      ring
    have hkPh : phaseLaw F n ξ h' j = phaseLaw F n ξ h j := by
      apply phaseLaw_congr_observedLengths
      intro i hi
      exact congrFun hk' (⟨i,hi⟩ : Fin j)
    have hAs : preNoiseEntropy F n ξ π j (a s) = klDiv Λ (ρ₀.prod (stdGaussian (Space d))) := by
      rw [← ha', (realizedEntropyComparisons F n ξ j h' π (u:=0) le_rfl).1,hb']
    have hAf : klDiv Λ (((gibbs U)).prod (stdGaussian (Space d))) ≠ ⊤ := by
      change ρ₀ = gibbs U at hLaw
      rw [← hLaw,← hAs]
      exact ne_of_lt ha
    have hQeq : heatLaw (gibbs U) ((b s)^2) = ρ := by rw [← hLaw]; exact hρ
    have hRphys := actual_phase_heat_rule F n hξ.le h' j hell.le hU.continuous hIU
      hm₁.le hSC₁ (hb'.symm ▸ hbB.1) hAf
    rw [hb',hQeq,← hLaw,← hAs] at hRphys
    have hΔFin : klDiv Δ (ρ.prod (stdGaussian (Space d))) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ne_of_lt ha)
      exact (le_add_right (le_refl _)).trans hRphys.2
    have hHmatch : sourcePhaseEntropy F n ξ (j+1) ρ (k' s) = klDiv Δ (ρ.prod (stdGaussian (Space d))) := by
      rw [← haNext,sourcePhaseEntropy,pastKernel_eq_frozenPhase]
    have hXmatch : Hxout s = (klDiv Δ.fst ρ).toReal := by
      change sourcePositionEntropy F n ξ (j+1) ρ (k' s) = _
      rw [← haNext,sourcePositionEntropy,pastKernel_eq_frozenPhase]
    have hKmatch : Kout s = (klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))).toReal := by
      rw [(phase_conditional_entropy_eq Δ ρ (stdGaussian (Space d)) hΔFin).2.2]
      change (sourcePhaseEntropy F n ξ (j+1) ρ (k' s)).toReal-Hxout s = _
      rw [hHmatch,hXmatch]
    have hHsum : (klDiv Δ (ρ.prod (stdGaussian (Space d)))).toReal = Hxout s+Kout s := by
      change (klDiv Δ (ρ.prod (stdGaussian (Space d)))).toReal = Hxout s+
        ((sourcePhaseEntropy F n ξ (j+1) ρ (k' s)).toReal-Hxout s)
      rw [hHmatch]; ring
    have hRt : Rout s ≤ As s-(Hxout s+Kout s) := by
      have hh := source_retained_regularizer_le_gap F n hξ.le h' j hell.le hU.continuous hIU
        hV.continuous hIV hm₁.le hSC₁ (hb'.symm ▸ hbB.1) (hb'.symm ▸ hQeq) hAf
      have hGibbs : ρ₀ = gibbs U := hLaw
      have hAsSch : preNoiseEntropy F n ξ π j (a s) =
        klDiv (SourceScheduledFisher.scheduledPreNoise F n ξ h' j)
          (ρ₀.prod (stdGaussian (Space d))) := hAs
      rw [hb'] at hh
      change ell^2/128*(∫ z : Space d×Space d,
        ‖retainedPositionScore (SourceScheduledFisher.scheduledPreNoise F n ξ h' j)
          (b s) ξ V z‖^2 ∂Δ)+ξ*(klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))).toReal ≤
        (klDiv (SourceScheduledFisher.scheduledPreNoise F n ξ h' j)
          ((gibbs U).prod (stdGaussian (Space d)))).toReal-
          (klDiv Δ (ρ.prod (stdGaussian (Space d)))).toReal at hh
      rw [← hGibbs,← hAsSch,hHsum] at hh
      unfold Rout sourceRegularizer
      rw [← haNext,canonicalFisher_succ_realized F n ξ V j h',haNext]
      change ell^2/128*(∫ z : Space d×Space d,
        ‖retainedPositionScore (SourceScheduledFisher.scheduledPreNoise F n ξ h' j)
          (length (h' j).1 (h' j).2) ξ V z‖^2 ∂Δ)+ξ*Kout s ≤ _
      rw [hKmatch] at hh
      rw [hKmatch,hb']
      exact hh
    have h₀K : 0 ≤ Kout s := hKmatch.symm ▸ ENNReal.toReal_nonneg
    have h₀I : 0 ≤ canonicalFisher F n ξ V (j+1) (k' s) := canonicalFisher_nonneg _ _ _ _ _ _
    refine ⟨h₀K,by unfold Rout sourceRegularizer; positivity,hRt,?_,?_,?_,?_⟩
    · unfold Rout sourceRegularizer
      linarith only [show 0 ≤ ell^2/128*canonicalFisher F n ξ V (j+1) (k' s) by positivity]
    · intro u hu
      rw [show Qo (s,u) = sourceHistoryClockCurrent F n ξ (j+1) (C (j+1)) ell
        (pastLengths (j+1) h',u) from by rw [haNext],
        sourceHistoryClockCurrent_eq_frozen F n ξ (j+1) (C (j+1)) ell h' u]
      have hc := phase_selected_clock_bound Δ hm hell hη hV.continuous hSC hIV hΔFin
        (specializeClock (j+1) (C (j+1)) (pastLengths (j+1) h')) u (hPlan (j+1) h' u hu).2
      dsimp only at hc
      have hN : ell*Real.sqrt m = ξ := hNorm.symm
      rw [hN,← hXmatch] at hc
      have hDk : (klDiv Δ (ρ.prod (stdGaussian (Space d)))).toReal-Hxout s = Kout s := by
        rw [hHsum]; ring
      rw [hDk] at hc
      exact hc
    · intro u hu
      have hH := realizedEntropyComparisons F n ξ j h' π hu.1
      have hDdef : D (s,u) = As s-(klDiv (heatLaw Δ.fst u) (heatLaw ρ u)).toReal := by
        unfold D
        rw [← ha',hH.2,hTarget]
        rfl
      constructor
      · have h₀ := endpointZEntropy_le_preNoise F n ξ π j (a s,u) hbP.le hb1 hu.1
        exact sub_nonneg.mpr (ENNReal.toReal_mono (ne_of_lt ha) h₀)
      · have hUwin : ξ*u ≤ ell^2 := by simpa only [mul_comm ξ u] using (le_div_iff₀ hξ).mp hu.2
        have Hgap := actual_source_heat_gap F n hξ hξ₁ h' j hell.le hm₁ hmL₁ hU hIU hSC₁ hLip₁ hP₁
          hu.1 hUwin (hb'.symm ▸ hbB.1) hAf
        rw [hb',hQeq,← hLaw,← hAs,hHsum,← hDdef] at Hgap
        exact Hgap.2.2.2
    · intro u hu
      have hwin := (variance_bounds hξ hξ₁ hell.le (by unfold ell; norm_num) hbB hu.2).2.2
      have hx' : (klDiv (phaseLaw F n ξ h' j).fst ρ).toReal = hx := by rw [hkPh,hx0]
      have hρ' : heatLaw ρ₀ ((length (h' j).1 (h' j).2)^2) = ρ := by rwa [hb']
      have hAf' : klDiv Λ (ρ₀.prod (stdGaussian (Space d))) ≠ ⊤ := by
        change ρ₀ = gibbs U at hLaw
        rw [hLaw]; exact hAf
      have hp := actual_canonical_fixed_current F n h' j ρ₀ hV hIV hm hSC hVL hP₂
        hell hu.1 hη hξ hξ₁ C hC (fun i v hv => hPlan i h' v hv)
        (hb'.symm ▸ hbB) (hb'.symm ▸ hwin) hρ' hAf'
      have hAE := realizedEntropyComparisons F n ξ j h' π hu.1
      have hDdef : D (s,u) = As s-(klDiv (phaseClockMeasure F n ξ (j+1) h' u)
          (heatLaw ρ u)).toReal := by
        unfold D
        rw [← ha',hAE.2,hTarget]
      have hB' : B s = ∫ x, forceGap V x (gradient V x) (meanSlope F n ξ h' j x) ξ
          ∂(phaseLaw F n ξ h' j).fst := by
        unfold B; rw [← ha',historyMeanGap_realized]
      rw [show Qo (s,u) = sourceHistoryClockCurrent F n ξ (j+1) (C (j+1)) ell
          (pastLengths (j+1) h',u) from by rw [haNext],
        sourceHistoryClockCurrent_eq_frozen F n ξ (j+1) (C (j+1)) ell h' u,
        show Q (u+(b s)^2) = sourceHistoryClockCurrent F n ξ j (C j) ell
          (pastLengths j h',u+(b s)^2) from by rw [hk'],
        sourceHistoryClockCurrent_eq_frozen F n ξ j (C j) ell h' (u+(b s)^2)]
      change _ ≤ -hx/8+(As s-hx)/2+3*D (s,u)/2+B s+(u+(b s)^2)*I+8*η/ell^2
      rw [hDdef,hB']
      rw [hb',hk',← hAs,hx'] at hp
      rw [hk']
      exact hp
  have hXout₀ : ∀ᵐ s ∂ν, 0 ≤ Hxout s :=
    Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hKout₀ := hFibre.mono fun _ hs => hs.1
  have hRout₀ := hFibre.mono fun _ hs => hs.2.1
  have hRG := hFibre.mono fun _ hs => hs.2.2.1
  have hKR := hFibre.mono fun _ hs => hs.2.2.2.1
  have hQo := hFibre.mono fun _ hs => hs.2.2.2.2.1
  have hD := hFibre.mono fun _ hs => hs.2.2.2.2.2.1
  have hP := hFibre.mono fun _ hs => hs.2.2.2.2.2.2
  have hB : ∀ᵐ s ∂ν, 0 ≤ B s := Eventually.of_forall fun s => historyMeanGap_nonnegative F n ξ j hξ.le hV.continuous hm hSC (a s)
  have hsupp (i : ℕ) (g : ℕ→ℝ×ℝ) (r : Fin i) :
      pastLengths i g r ∈ Ico (1/32:ℝ) (1/16) := (supported_realized i g (v:=0) le_rfl).1 r
  have hLow := hLo j k (hsupp j h)
  have hUp := hHi j k (hsupp j h)
  have hSuppOut : ∀ᵐ s ∂ν, ∀ r : Fin (j+1), k' s r ∈ Ico (1/32:ℝ) (1/16) := by
    filter_upwards [fresh_scalar_supported] with s hs
    obtain ⟨g,hg,hgs⟩ := exists_realized_fresh_scalar j h hs
    have he : lengthParameters j g = a s := Prod.ext hg hgs
    rw [← show pastLengths (j+1) g = k' s from by
      rw [← appendScalar_eq_pastLengths_succ,he]]
    exact hsupp (j+1) g
  have hLoOut : ∀ᵐ s ∂ν, (Kout s+Rout s)/4 ≤ Hsharp (j+1) (k' s)-Hxout s :=
    hSuppOut.mono fun s hs => hLo (j+1) (k' s) hs
  have hHiOut : ∀ᵐ s ∂ν, Hsharp (j+1) (k' s)-Hxout s ≤ 2*(Kout s+Rout s) :=
    hSuppOut.mono fun s hs => hHi (j+1) (k' s) hs
  have hDrop' : (∫ s, Hsharp (j+1) (k' s) ∂ν)-Hsharp j k+
       (R+(∫ s, As s-(Hxout s+Kout s) ∂ν))/4+ξ*(∫ s, B s ∂ν) ≤ eps^2*(1+(hx+k₀)) := by
    have hGeq : G = fun s => As s-(Hxout s+Kout s) := by
      funext s
      unfold G Hxout Kout sourceMomentumEntropy
      ring
    have hHeq : H = hx+k₀ := by unfold H hx k₀ sourceMomentumEntropy; ring
    rwa [hGeq,hHeq] at hDrop
  obtain ⟨hQI,hSI,hRange,hClose⟩ := close_length_clock ν hell (by norm_num [ell]) hξ hξ₁ hε
    (mul_nonneg hm.le hη) hη₁ hη₂ ENNReal.toReal_nonneg hk0
    (canonicalFisher_nonneg F n ξ V j k) hQM hQoM hDM (measurable_id.div_const 2)
    ((sourcePositionEntropy_measurable F n ξ _ ρ).comp hkM)
    ((sourceMomentumEntropy_measurable F n ξ _ ρ).comp hkM)
    ((hSM (j+1)).comp hkM) hAL hBI hbS hB hXout₀ hKout₀ hRout₀ hRG hKR
    hLoOut hHiOut hQ hQo hD hP hLow hUp hDrop'
  refine ⟨hSI.add ((hQI.const_mul ξ).div_const 2048),hRange,hClose,?_⟩
  filter_upwards [hXout₀,hKout₀,hRout₀,hRG,hLoOut,hHiOut] with s hxs hks hrs hrg hlo hhi
  have hNormCurrent := normalized_current_bound (q := avg (ell^2/ξ) (fun u => Qo (s,u))) hξ hxs hks
  have hEs : Hxout s+Kout s ≤ 4*Hsharp (j+1) (k' s) := by linarith
  have hSharp : Hsharp (j+1) (k' s) ≤ 2*As s := by linarith
  change 0 ≤ Hsharp (j+1) (k' s)+
      ξ*normalizedCurrent ξ (Hxout s) (Kout s) (avg (ell^2/ξ) (fun u => Qo (s,u)))/2048 ∧
      Hsharp (j+1) (k' s)+
      ξ*normalizedCurrent ξ (Hxout s) (Kout s) (avg (ell^2/ξ) (fun u => Qo (s,u)))/2048 ≤ _
  have hloN := (abs_le.mp hNormCurrent).1
  have hhiN := (abs_le.mp hNormCurrent).2
  constructor <;> linarith


end
end ColdStartV13.KineticActualHistoryAveraging

#print axioms ColdStartV13.KineticActualHistoryAveraging.actual_length_fibre_contraction

#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.realizedEntropyComparisons
#assert_standard_axioms ColdStartV13.KineticActualHistoryAveraging.actual_length_fibre_contraction
#print axioms ColdStartV13.KineticActualHistoryAveraging.realizedEntropyComparisons
