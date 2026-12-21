import ColdStartV13.VisitSharpPhysicalHistory
import ColdStartV13.VisitEdropInitialConditionalMarks
import ColdStartV13.StandardAxiomAudit

/-! Equality of the canonical source pairing with the two actual position
and momentum scores on the physical observation, not just a bound for
the separate energies. -/
namespace ColdStartV13.V0106SuccessorPair
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.RandomLengthDisintegration (pastKernel pastLengths pastKernel_eq_frozenPhase)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length length_pos)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.PhysicalLengthReplay (observedLengths)
open ColdStartV13.ComparisonEndpointKernels (HistoryLength preNoiseKernel preNoiseKernel_apply_realized)
open ColdStartV13.ComparisonPhaseMeasurable (historyLength_half_eq parameterHeatScore)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.V0808RetainedFisherRealization (retained)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open Set InnerProductSpace
open ColdStartV13.VisitSharpObservationKernel (observe observe_apply bracketLaw bracketLaw_apply)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitEdropInitialConditionalMarks (sourceZ)
open scoped ENNReal Gradient ProbabilityTheory RealInnerProductSpace
noncomputable section
variable {d rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => X×X

private theorem cond_congr (P Q : Measure S) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (eq : P=Q) (y : X) : P.condKernel y=Q.condKernel y := by subst Q; rfl

theorem position_eq (F : Frame rows q L X) (n : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (j : ℕ)
    {p : ℝ} (hp : 10≤p) (V : X→ℝ) :
    let h := pastLengths (j+1) hist
    let U := fun z : S=>VisitSharpPosition.mark F n ξ V (j+1) (h,p,z)
    let ν := momentumObservedLaw (pastKernel F n ξ (j+1) h) (precisionGain p) (√(1-(precisionGain p)^2))
    U =ᵐ[ν] V0808RetainedFisherRealization.mark (scheduledPreNoise F n ξ hist j)
      (length (hist j).1 (hist j).2) ξ p V := by
  intro h U ν
  let Q := scheduledPreNoise F n ξ hist j
  let a : HistoryLength j := (pastLengths j hist,observedLengths hist j)
  let b := length (hist j).1 (hist j).2
  let W := VisitSharpPosition.prepared F n ξ j
  have hb : 0<b := length_pos _ _
  have ha : a.2/2=b := historyLength_half_eq j hist
  have ep : W (a,p)=retained Q ξ p := by
    rw [VisitSharpPosition.prepared_apply F n ξ j a hp,preNoiseKernel_apply_realized F n ξ j hist]; rfl
  have hv : ν=momentumObservedLaw (phaseLaw F n ξ hist (j+1)) (precisionGain p) (√(1-(precisionGain p)^2)) := by
    unfold ν
    rw [pastKernel_eq_frozenPhase]
  have hm : ν.map Prod.snd=W.fst (a,p) := by
    rw [hv,Kernel.fst_apply,ep]
    exact V0808RetainedFisherRealization.marginal Q hb ξ (lt_of_lt_of_le (by norm_num) hp)
  have he := Kernel.condKernel_apply_eq_condKernel W (a,p)
  have hh := ae_of_ae_map measurable_snd.aemeasurable (hm.symm ▸ he)
  have eq : U=ᵐ[ν] V0808RetainedFisherRealization.mark Q b ξ p V := by
    filter_upwards [hh] with z hz
    change parameterHeatScore W.condKernel (fun k : (HistoryLength j×ℝ)×X=>(k.1.1.2/2)^2)
      (((a,p),z.2),z.1)+gradient V z.1=
      HeatNoiseScore.logDensityScore ((retained Q ξ p).condKernel z.2) (b^2) z.1+gradient V z.1
    unfold parameterHeatScore
    simp only [ha,ite_eq_left (sq_pos_of_pos hb),hz,cond_congr _ _ ep]
  exact eq

/-- No smoothness or KL assumption is needed to identify the version
of the conditional momentum score on a fixed retained history. -/
theorem momentum_eq (F : Frame rows q L X) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : Fin j → ℝ) {r : ℝ} (hr : 10 ≤ r) :
    let P := pastKernel F n ξ j h
    let : IsProbabilityMeasure P := (RandomLengthDisintegration.pastKernel_markov F n ξ j).isProbabilityMeasure h
    (fun w : S => VisitSharpMomentum.mark F n ξ j (h,r,w)) =ᵐ[observe F n ξ j (h,r)] sourceZ P r := by
  intro P
  let : IsProbabilityMeasure P := (RandomLengthDisintegration.pastKernel_markov F n ξ j).isProbabilityMeasure h
  have hcond : (fun x => (pastKernel F n ξ j).condKernel (h,x)) =ᵐ[P.fst] P.condKernel := by
    simpa only [P,Kernel.fst_apply,Measure.fst] using
      (Kernel.condKernel_apply_eq_condKernel (pastKernel F n ξ j) h)
  have he := ae_of_ae_map measurable_fst.aemeasurable
    ((VisitSharpSeed.observed_position F n ξ j h r).symm ▸ hcond)
  filter_upwards [he] with w hw
  change VisitSharpMomentum.explicit ((pastKernel F n ξ j).condKernel (h,w.1)) r w.2=_
  rw [hw,VisitSharpMomentum.explicit_eq _ hr]; rfl

private theorem sourceZ_congr (P Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (e : P=Q) (r : ℝ) : sourceZ P r=sourceZ Q r := by subst Q; rfl

/-- The actual physical pair after the two refreshes and the analysis
observation. This equality retains both coordinates and the actual
integrating law. Absolute values have not been taken. -/
theorem successor (F : Frame rows q L X) (n : ℕ) (ξ L₀ : ℝ) (hL : 1≤L₀)
    (hist : ℕ→ℝ×ℝ) (j : ℕ) {V : X→ℝ} (hV : ContDiff ℝ 1 V)
    {K : NNReal} (hLip : LipschitzWith K (gradient V)) (μ : Measure X) [IsProbabilityMeasure μ]
    (hFin : InformationTheory.klDiv (phaseLaw F n ξ hist (j+1)) (μ.prod (stdGaussian X)) ≠ ⊤) :
    let Λ := phaseLaw F n ξ hist (j+1)
    letI : IsProbabilityMeasure Λ := (ScheduledComparisonLaw.phaseLaw_hasMoment F n ξ hist (j+1)).1
    let h := pastLengths (j+1) hist
    let Q := scheduledPreNoise F n ξ hist j
    let b := length (hist j).1 (hist j).2
    VisitCanonicalSharpPair.pair (bracketLaw F n ξ L₀) (VisitSharpPosition.mark F n ξ V)
      (VisitSharpMomentum.mark F n ξ) (j+1) h =
      ∫p,∫z, ⟪V0808RetainedFisherRealization.mark Q b ξ p V z, sourceZ Λ p z⟫
          ∂momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2)) ∂bracketMeasure L₀ := by
  intro Λ h Q b
  let : IsProbabilityMeasure Λ := (ScheduledComparisonLaw.phaseLaw_hasMoment F n ξ hist (j+1)).1
  let P := pastKernel F n ξ (j+1) h
  let : IsProbabilityMeasure P := (RandomLengthDisintegration.pastKernel_markov F n ξ (j+1)).isProbabilityMeasure h
  have e : P=Λ := pastKernel_eq_frozenPhase F n ξ (j+1) hist
  have hs : ∀ i, h i ∈ Ico (1/32:ℝ) (1/16) := fun i => KineticSourceClockSelector.sampleLength_mem_Ico (hist i).1 (hist i).2
  let κ := (observe F n ξ (j+1)).comap (fun r : ℝ => (h,r)) (measurable_const.prodMk measurable_id)
  let M := bracketLaw F n ξ L₀ (j+1) h
  let U := fun w : ℝ×S => VisitSharpPosition.mark F n ξ V (j+1) (h,w)
  let Z := fun w : ℝ×S => VisitSharpMomentum.mark F n ξ (j+1) (h,w)
  have hU : MemLp U 2 M := (VisitSharpPhysicalHistory.position_energy F n ξ L₀ hL hV hLip (j+1) h hs).1
  have hZ : MemLp Z 2 M := (VisitSharpMomentum.bracket_energy F n ξ L₀ hL (j+1) h μ
    (show InformationTheory.klDiv P (μ.prod (stdGaussian X)) ≠ ⊤ by rwa [e])).1
  have hi := (VisitAdjointHilbertPair.inner_pair_energy M U Z hU hZ).1
  let : IsProbabilityMeasure (bracketMeasure L₀) := VisitBracketProbability.bracket_probability hL
  have hm : M=bracketMeasure L₀⊗ₘκ := bracketLaw_apply F n ξ L₀ (j+1) h
  rw [hm] at hi
  change (∫w, ⟪U w,Z w⟫ ∂M)=_
  rw [hm,Measure.integral_compProd hi]
  apply integral_congr_ae
  have hsupp : ∀ᵐ r ∂bracketMeasure L₀, r ∈ Ioc (10:ℝ) (VisitPrecisionAverage.endPoint L₀) := by
    unfold bracketMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hsupp] with r hr
  have hobs : κ r=momentumObservedLaw P (precisionGain r) (√(1-(precisionGain r)^2)) :=
    observe_apply F n ξ (j+1) h r
  have hw := momentum_eq F n ξ (j+1) h hr.1.le
  have hu := position_eq F n ξ hist j hr.1.le V
  change (fun w:S=>Z (r,w))=ᵐ[κ r] sourceZ P r at hw
  rw [hobs] at hw ⊢
  rw [←sourceZ_congr P Λ e r,←show momentumObservedLaw P (precisionGain r) (√(1-(precisionGain r)^2))=
      momentumObservedLaw Λ (precisionGain r) (√(1-(precisionGain r)^2)) from congrArg (fun A=>momentumObservedLaw A _ _) e]
  apply integral_congr_ae
  filter_upwards [hu,hw] with w h1 h2
  exact congrArg₂ (inner ℝ) h1 h2

end
end ColdStartV13.V0106SuccessorPair
#assert_standard_axioms ColdStartV13.V0106SuccessorPair.successor
