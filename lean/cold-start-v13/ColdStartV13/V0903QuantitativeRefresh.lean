import ColdStartV13.V0106RefreshHeat
import ColdStartV13.V0106BracketTariff
import ColdStartV13.V0106SuccessorPair
import ColdStartV13.KineticPreNoiseGibbsRef
import ColdStartV13.V0903QuantitativeRefreshLengths
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.ComparisonEntropySchedule
import ColdStartV13.KineticUnitReference
import ColdStartV13.V13PosteriorForce
import ColdStartV13.ClockScheduledHstarPrice

/-! Isolate the manuscript heat charge on the retained scalar-history law
itself. No terminal TV or selected transport-plan hypothesis is needed.
In particular finite pre-noise entropy alone provides both the nonnegative
output regularizer and the normalized heat gap at each supported length. -/
namespace ColdStartV13.V0903QuantitativeRefresh
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.PhysicalLengthReplay ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.V0903QuantitativeRefreshLengths ColdStartV13.KineticSourcePhaseClock
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticUnitReference
open ColdStartV13.KineticSourceHeatRule ColdStartV13.OuterTableColumns
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.ComparisonMomentStep ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ComparisonEntropySchedule ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatLawSemigroup ColdStartV13.GibbsCurvature ColdStartV13.ModerateInitializationEntropy
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open VisitSharpObservationKernel OuterTableColumns V0106RefreshScores Precision
noncomputable section
variable {d : ℕ} [Nontrivial (Space d)]

private abbrev ref (C : Data d) := gibbs (scaledPotential C.U C.a)
omit [Nontrivial (Space d)] in
private theorem prior_probability (C : Data d) : IsProbabilityMeasure (ref C) :=
  gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))

omit [Nontrivial (Space d)] in
private theorem parameter_range (C : Data d) :
    0<Precision.ξ C.A C.k C.κ ∧ Precision.ξ C.A C.k C.κ≤1/2 := by
  have hk : 1≤C.k := (by decide : 1≤16).trans C.k16
  have hκ : 0≤C.κ := zero_le_one.trans C.hk
  have hm : 0<Precision.m C.A C.k C.κ := Precision.m_pos hk hκ
  have hm₁ : Precision.m C.A C.k C.κ≤1 := by
    unfold Precision.m
    exact (div_le_one (add_pos_of_nonneg_of_pos hκ C.pars.1)).mpr (le_add_of_nonneg_left hκ)
  have hs : Real.sqrt (Precision.m C.A C.k C.κ)≤1 := Real.sqrt_le_one.mpr hm₁
  constructor
  · exact mul_pos (by norm_num) (Real.sqrt_pos.2 hm)
  · calc
      Precision.ξ C.A C.k C.κ≤(1/32:ℝ)*1 := mul_le_mul_of_nonneg_left hs (by norm_num)
      _≤1/2 := by norm_num

/-- Bracket of the actual projected pairing before the final OU step,
formed on the original pre-noise joint law at the same retained length. -/
def before (C : Data d) (n : ℕ) (θ : ℝ) (j : ℕ) (a : HistoryLength j) : ℝ :=
  let P := preNoiseKernel C.frame n θ j a
  let : IsProbabilityMeasure P := (preNoiseKernel_markov C.frame n θ j).isProbabilityMeasure a
  let V := J (scaledPotential C.U C.a)
  ∫p,physical P (a.2/2) 0 p V ∂bracketMeasure C.L

def after (C : Data d) (n : ℕ) (θ : ℝ) (j : ℕ) (k : Fin j→ℝ) : ℝ :=
  let V := J (scaledPotential C.U C.a)
  VisitCanonicalSharpPair.pair (bracketLaw C.frame n θ C.L)
    (VisitSharpPosition.mark C.frame n θ V) (VisitSharpMomentum.mark C.frame n θ) j k

omit [Nontrivial (Space d)] in
private theorem phys_congr (P Q : Measure (Space d×Space d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (he : P=Q) (b θ p : ℝ) (V : Space d→ℝ) : physical P b θ p V=physical Q b θ p V := by
  subst Q;rfl

/-- All seven quantities (old law, two endpoints, both relative KLs, length,
and OU clock) are actual. The only loss is a fixed quartic in the paper's L
times the exact heat release, uniformly in the state and step. -/
theorem retained (C : Data d) (n : ℕ) (h : ℕ→ℝ×ℝ) (j : ℕ)
    {s : ℝ} (hs : s∈Ico (1/32:ℝ) (1/16)) :
    let : IsProbabilityMeasure (ref C) := prior_probability C
    let ξ := Precision.ξ C.A C.k C.κ
    let V := J (scaledPotential C.U C.a)
    let a := (pastLengths j h,s)
    let H := sourcePhaseEntropy C.frame n ξ (j+1) (gibbs V) (appendScalar j a)
    let A := preNoiseEntropy C.frame n ξ (ref C) j a
    A≠⊤ →
      |after C n ξ (j+1) (appendScalar j a)-before C n ξ j a|≤
        V0106BracketTariff.cost*(1+(C.L:ℝ))^4*(A.toReal-H.toReal) := by
  intro hπ ξ V a₀ H A hf
  let : IsProbabilityMeasure (ref C) := hπ
  have ha := lt_top_iff_ne_top.mpr hf
  have hξ := parameter_range C
  let F := C.frame
  let W := scaledPotential C.U C.a
  let prior := ref C
  let ρ := gibbs V
  let ell : ℝ := 1/32
  let b := fun s : ℝ=>s/2
  let k := pastLengths j h
  let a := fun t : ℝ=>(k,t)
  let k' := fun t : ℝ=>appendScalar j (a t)
  have hell : 0<ell := by norm_num [ell]
  have hW : Continuous W := C.hU.continuous.comp (continuous_id.const_smul (Real.sqrt C.a))
  have hi : Integrable (fun x => Real.exp (-W x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hsc : StrongConvexOn univ (C.a*C.κ⁻¹) W :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  have hα := mul_pos C.pars.1 (inv_pos.mpr (zero_lt_one.trans_le C.hk))
  obtain ⟨hV,hIV,_,hVL,_,hTarget⟩ := actual_unit_reference hW hi hα hsc
  let : IsProbabilityMeasure ρ := gibbs_probability hIV
  obtain ⟨h',hh',hs'⟩ := exists_realized_fresh_scalar j h hs
  have hk' : pastLengths j h' = k := hh'
  have ha' : (pastLengths j h',observedLengths h' j) = a s := Prod.ext hk' hs'
  have haNext : pastLengths (j+1) h' = k' s := by
    rw [← next_prefix,ha']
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
  obtain ⟨U,m₁,L₁,hm₁,hmL₁,hU,hSC₁,hIU,hLip₁,hP₁,hLaw⟩ := KineticPreNoiseGibbsRef.preshifted_source_reference hW hi hα hsc hbRef
  let ρ₀ := heatLaw prior (1-(b s)^2)
  let : IsProbabilityMeasure ρ₀ := isProbabilityMeasure_heatLaw prior _
  let Δ := phaseLaw F n ξ h' (j+1)
  let Λ := actualShiftedPhase F n ξ h' j
  let : IsProbabilityMeasure Δ := (phaseLaw_hasMoment F n ξ h' (j+1)).1
  have hρ : heatLaw ρ₀ ((b s)^2) = ρ := by
    unfold ρ₀
    rw [heatLaw_add prior (sub_nonneg.mpr hb1) (sq_nonneg _)]
    rw [sub_add_cancel]
    exact hTarget
  have hAs : preNoiseEntropy F n ξ prior j (a s) = klDiv Λ (ρ₀.prod (stdGaussian (Space d))) := by
    have ep : preNoiseKernel F n ξ j (a s)=Λ := by
      rw [←ha']
      exact preNoiseKernel_apply_realized F n ξ j h'
    rw [preNoiseEntropy,preNoiseReference_apply]
    exact congrArg (fun β=>klDiv β (ρ₀.prod (stdGaussian (Space d)))) ep
  have hAf : klDiv Λ (((gibbs U)).prod (stdGaussian (Space d))) ≠ ⊤ := by
    change ρ₀ = gibbs U at hLaw
    rw [← hLaw,← hAs]
    exact ne_of_lt ha
  have hQeq : heatLaw (gibbs U) ((b s)^2) = ρ := by rw [← hLaw]; exact hρ
  have hRphys := actual_phase_heat_rule F n hξ.1.le h' j hell.le hU.continuous hIU
    hm₁.le hSC₁ (hb'.symm ▸ hbB.1) hAf
  have hDpi : klDiv Δ ((heatLaw (gibbs U) ((length (h' j).1 (h' j).2)^2)).prod (stdGaussian (Space d))) ≤
      klDiv Λ ((gibbs U).prod (stdGaussian (Space d))) := (le_add_right (le_refl _)).trans hRphys.2
  rw [hb',hQeq] at hDpi
  have hΔFin : klDiv Δ (ρ.prod (stdGaussian (Space d))) ≠ ⊤ := ne_top_of_le_ne_top hAf hDpi
  have hGibbs : ρ₀ = gibbs U := hLaw
  have hAsU : preNoiseEntropy F n ξ prior j (a s) = klDiv Λ ((gibbs U).prod (stdGaussian (Space d))) := by
    simpa only [hGibbs] using hAs
  have hHmatch : sourcePhaseEntropy F n ξ (j+1) ρ (k' s) = klDiv Δ (ρ.prod (stdGaussian (Space d))) := by
    rw [← haNext,sourcePhaseEntropy,pastKernel_eq_frozenPhase]
  have hVL' : LipschitzWith 1 (gradient V) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [←(toDual ℝ (Space d)).dist_map (gradient V x) (gradient V y),toDual_gradient,toDual_gradient]
    exact hVL.dist_le_mul _ _
  have hL : 1≤(C.L:ℝ) := by exact_mod_cast C.pars.2.2
  have hξ₁ : ξ≤1 := hξ.2.trans (by norm_num)
  have hbN : ξ≤4096*(b s)^2 := V0106BracketTariff.length_charge hξ₁ hbRef.1
  have hCost := V0106RefreshHeat.scheduled (n:=n) F h' j hξ.1 hξ₁ hL
    (show (0:ℝ)≤4096 by norm_num) hU.continuous hIU hm₁.le hSC₁ hV hIV hVL'
    (by rw [hb'];exact hQeq) (by rw [hb'];exact hbN) hAf
  change |(∫r,physical Λ (length (h' j).1 (h' j).2) ξ r V ∂bracketMeasure C.L)-
    (∫r,physical Λ (length (h' j).1 (h' j).2) 0 r V ∂bracketMeasure C.L)|≤
    ((1+VisitPrecisionAverage.endPoint (C.L:ℝ))*V0106RefreshWeight.coeff (VisitPrecisionAverage.endPoint (C.L:ℝ)) /
      VisitPrecisionAverage.normalization (C.L:ℝ))*((4096:ℝ)+1)*
      ((klDiv Λ ((gibbs U).prod (stdGaussian (Space d)))).toReal-
       (klDiv Δ (ρ.prod (stdGaussian (Space d)))).toReal) at hCost
  rw [hb',←hHmatch,←hAsU] at hCost
  have hOut : after C n ξ (j+1) (k' s)=∫p,physical Λ (b s) ξ p V ∂bracketMeasure C.L := by
    rw [←haNext,←hb']
    exact V0106SuccessorPair.successor F n ξ C.L hL h' j hV hVL' ρ hΔFin
  have hIn : before C n ξ j (a s)=∫p,physical Λ (b s) 0 p V ∂bracketMeasure C.L := by
    let P := preNoiseKernel F n ξ j (a s)
    let : IsProbabilityMeasure P := (preNoiseKernel_markov F n ξ j).isProbabilityMeasure _
    have eP : P=Λ := by
      dsimp only [P]
      rw [←ha']
      exact preNoiseKernel_apply_realized F n ξ j h'
    exact integral_congr_ae (ae_of_all _ fun p=>phys_congr P Λ eP (b s) 0 p V)
  change |after C n ξ (j+1) (k' s)-before C n ξ j (a s)|≤_
  rw [hOut,hIn]
  have hg : 0≤A.toReal-H.toReal := by
    apply sub_nonneg.mpr
    change (sourcePhaseEntropy F n ξ (j+1) ρ (k' s)).toReal≤_
    rw [hHmatch]
    rw [←hAsU] at hDpi
    exact ENNReal.toReal_mono hf hDpi
  exact hCost.trans (mul_le_mul_of_nonneg_right (by
    simpa only [show (4096:ℝ)+1=4097 by norm_num] using V0106BracketTariff.actual (C.L:ℝ) hL) hg)

/-- Average the *absolute* loss in the stronger extended integral. There
is no reliance on the convention setting a nonintegrable Bochner integral
to zero: this gives a true finite L1 tariff for the actual discrepancy. -/
theorem averaged (C : Data d) (n : ℕ) (h : ℕ→ℝ×ℝ) (j : ℕ) :
    let : IsProbabilityMeasure (ref C) := prior_probability C
    let ξ := Precision.ξ C.A C.k C.κ
    let V := J (scaledPotential C.U C.a)
    let a := fun s:ℝ=>(pastLengths j h,s)
    let k := fun s=>appendScalar j (a s)
    let H := fun s=>sourcePhaseEntropy C.frame n ξ (j+1) (gibbs V) (k s)
    let A := fun s=>preNoiseEntropy C.frame n ξ (ref C) j (a s)
    let G := (∫s,(A s).toReal ∂lengthScalarLaw)-(∫s,(H s).toReal ∂lengthScalarLaw)
    (∫⁻s,A s ∂lengthScalarLaw)≠⊤ →
    (∫⁻s,ENNReal.ofReal |after C n ξ (j+1) (k s)-before C n ξ j (a s)| ∂lengthScalarLaw)
       ≤ENNReal.ofReal (V0106BracketTariff.cost*(1+(C.L:ℝ))^4*G) := by
  intro hπ ξ V a k H A G ha
  let : IsProbabilityMeasure (ref C) := hπ
  let c := V0106BracketTariff.cost*(1+(C.L:ℝ))^4
  have hAm : Measurable A := (preNoiseEntropy_measurable C.frame n ξ (ref C) j).comp
    (measurable_const.prodMk measurable_id)
  have hAi := integrable_toReal_of_lintegral_ne_top hAm.aemeasurable ha
  have hGood : ∀ᵐ s ∂lengthScalarLaw, |after C n ξ (j+1) (k s)-before C n ξ j (a s)|
      ≤ c*((A s).toReal-(H s).toReal) := by
    filter_upwards [fresh_scalar_supported,ae_lt_top hAm ha] with s hs hfin
    exact retained C n h j hs hfin.ne
  have hc : 0<c := mul_pos V0106BracketTariff.cost_pos (by positivity)
  let W:=scaledPotential C.U C.a
  have hi : Integrable (fun x=>Real.exp (-W x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have eρ : heatLaw (ref C) 1=gibbs V := (heat_potential_density hi).2.2
  let : IsProbabilityMeasure (gibbs V) := eρ ▸ HeatEndpoint.isProbabilityMeasure_heatLaw (ref C) 1
  have mk : Measurable k := (appendScalar_measurePreserving j).measurable.comp
    (measurable_const.prodMk measurable_id)
  have mh : Measurable H := (sourcePhaseEntropy_measurable C.frame n ξ (j+1) (gibbs V)).comp mk
  have hHi : Integrable (fun s=>(H s).toReal) lengthScalarLaw :=
    hAi.mono' mh.ennreal_toReal.aestronglyMeasurable (by
      filter_upwards [hGood] with s hs
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hs) hc))
  have hi : Integrable (fun s=>c*((A s).toReal-(H s).toReal)) lengthScalarLaw :=
    (hAi.sub hHi).const_mul c

  calc
    _ ≤ ∫⁻s,ENNReal.ofReal (c*((A s).toReal-(H s).toReal)) ∂lengthScalarLaw :=
      lintegral_mono_ae (hGood.mono (fun _ e=>ENNReal.ofReal_le_ofReal e))
    _ = ENNReal.ofReal (∫s,c*((A s).toReal-(H s).toReal) ∂lengthScalarLaw) :=
      (ofReal_integral_eq_lintegral_ofReal hi (hGood.mono (fun _ e=>(abs_nonneg _).trans e))).symm
    _ = _ := by rw [integral_const_mul,integral_sub hAi hHi]


end
end ColdStartV13.V0903QuantitativeRefresh
#assert_standard_axioms ColdStartV13.V0903QuantitativeRefresh.retained

#assert_standard_axioms ColdStartV13.V0903QuantitativeRefresh.averaged
