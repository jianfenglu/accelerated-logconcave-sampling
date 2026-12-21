import Mathlib.MeasureTheory.Integral.Prod
import ColdStartV13.VisitInitialEntropyJointRawTimeFactor
import ColdStartV13.VisitMixedBracketTail

namespace ColdStartV13.VisitInitialEntropyTimeTonelli
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {T U Q : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace Q]

/-- Move the physical clock integral past the actual sampled-outcome and
precision bracket integrals, retaining the same parameter dependence of F.
No change of the conditional tape law is made. -/
theorem swap (τ : Measure T) (μ : Measure U) (ν : Measure Q)
    [SFinite τ] [SFinite μ] [SFinite ν]
    (F : (T×U)×Q→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t,∫⁻ u,∫⁻ q,F ((t,u),q) ∂ν ∂μ ∂τ)=
      ∫⁻ u,∫⁻ q,∫⁻ t,F ((t,u),q) ∂τ ∂ν ∂μ := by
  let G := fun a : T×U=>∫⁻ q,F (a,q) ∂ν
  have hG : Measurable G := hF.lintegral_prod_right'
  have hswap : (∫⁻ t,∫⁻ u,G (t,u) ∂μ ∂τ)=∫⁻ u,∫⁻ t,G (t,u) ∂τ ∂μ :=
    lintegral_lintegral_swap hG.aemeasurable
  change (∫⁻ t,∫⁻ u,G (t,u) ∂μ ∂τ)=_
  rw [hswap]
  apply lintegral_congr
  intro u
  let H := fun a : T×Q=>F ((a.1,u),a.2)
  have hH : Measurable H :=
    hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact lintegral_lintegral_swap hH.aemeasurable

#print axioms swap
end
end ColdStartV13.VisitInitialEntropyTimeTonelli


namespace ColdStartV13.VisitInitialEntropyJointAverage
open Set Finset MeasureTheory ProbabilityTheory InformationTheory WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitLengthOmega
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitInitialEntropyLagPrice
open ColdStartV13.VisitInitialEntropyOriginalFibre ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitActualPositionSourceLaw
open ColdStartV13.VisitInitialEntropyRawProductMeas ColdStartV13.VisitTerminalCharts
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientIntegratedTable
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitController ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitFreshInitialLogPrices
open ColdStartV13.VisitInitialEntropyJointRaw ColdStartV13.VisitInitialEntropyRawAvPrice
open ColdStartV13.VisitInitialEntropyRawSampleFactor ColdStartV13.VisitInitialEntropyJointTest
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- A matching chart is needed only pointwise in t: the named literal score
identity removes this witness before averaging. -/
theorem matches_exists (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃θ : X→X≃ᵐX, Matches C t θ := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨θ,hθ,_,_,_,_⟩ := actual_initial_prices hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  exact ⟨θ,hθ⟩

/-- Recover the absolute physical initial correction on every real
original sampled clock, using the same canonical likelihood family
for every t. Joint Borel enters only through the literal kernel, so
there is no measurability premise on the chosen coordinate chart. -/
theorem manuscript : ∃Amin:ℕ,∀{d h:ℕ} (C : Data d) (_hA : Amin≤C.A) (_hH : h+1=C.H)
    (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
    (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep step time : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let T:=C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+
      ENNReal.ofReal (Precision.ε₀ C.A C.k)^2
    ∃k:ℝ→Joint (Space d)→ℝ,
      (∀w≥10,ContDiff ℝ 2 (k w) ∧ (∀y,0<k w y) ∧
        (momentumObservedLaw Λ (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint (Space d))) (k w)) ∧
      (∫⁻ o,∫⁻ w,∫⁻ t in Ioc (0:ℝ) (1/2),
          literalRawLag (h:=h) C t depth ξ history jstep step time k o (max 10 w)
            ∂volume ∂bracketMeasure C.L ∂baseMeasure d)≤
        ENNReal.ofReal (1/2:ℝ)* (ENNReal.ofReal C.a*
          (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*pricePolynomial C.q⁻¹)*T) := by
  obtain ⟨Amin,hAmin⟩ := VisitInitialEntropyRawAvPrice.manuscript
  refine ⟨Amin,?_⟩
  intro d h C hA hH i a u depth ξ hξ history jstep step time ν _ Ipos Λ hKL T
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  classical
  have hExists (w : ℝ) := actual_uniform_gain_likelihood (grid:=C.p) C.frame depth hξ history jstep
    (p:=max 10 w) (le_max_left _ _)
  let k := fun w=>Classical.choose (hExists w)
  have hk (w : ℝ) (hw : 10≤w) : ContDiff ℝ 2 (k w) ∧ (∀ y,0<k w y) ∧
      (momentumObservedLaw Λ (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint (Space d))) (k w) := by
    obtain ⟨h₁,h₂,h₃,_⟩ := Classical.choose_spec (hExists w)
    have h₃' :
        (momentumObservedLaw Λ (precisionGain (max 10 w))
          (√(1-(precisionGain (max 10 w))^2))).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint (Space d))) (k w) := h₃
    rw [max_eq_right hw] at h₃'
    exact ⟨h₁,h₂,h₃'⟩
  refine ⟨k,hk,?_⟩
  let ζ : Reduction C.p C.H := fun _=>⟨1,by simp⟩
  let τ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (1/2))
  let : IsFiniteMeasure τ := by
    constructor
    dsimp [τ]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let A := (ℝ×Realization d)×ℝ
  let G : A→ℝ≥0∞ := fun q=>∫⁻ x,VisitInitialEntropyJointKernel.fibre C (clipClock q.1.1) Λ ζ
    (sample step q.1.2) x (max 10 q.2) ∂Λ.fst
  let Q : A×(Space d)→ℝ×VisitInitialEntropyProductParams.Param d :=
    fun q=>(q.1.1.1,((sample step q.1.1.2,q.2),q.1.2))
  have hz : Measurable (fun q : A×(Space d)=>q.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hs : Measurable (fun q : A×(Space d)=>sample step q.1.1.2) :=
    (sample_measurable step).comp hz
  have hQ : Measurable Q :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((hs.prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have hMeasP := (VisitInitialEntropyJointKernel.measurable_actual C Λ ζ).comp hQ
  have hIntro : Measurable G := by
    let H : A→ℝ≥0∞ := fun q=>∫⁻ x,VisitInitialEntropyJointKernel.fibre C (clipClock q.1.1) Λ ζ
      (clip (1/16) (sample step q.1.2)) x (max 10 q.2) ∂Λ.fst
    have h' : Measurable H := hMeasP.lintegral_prod_right' (ν:=Λ.fst)
    have he : H=G := by
      funext q
      apply lintegral_congr
      intro x
      have hS := VisitGaussianDirection.sampleLength_small
        (readScalar q.1.2 step 0) (readScalar q.1.2 step 1)
      change sample step q.1.2 ∈ Icc (0:ℝ) (1/16) at hS
      change VisitInitialEntropyJointKernel.fibre C (clipClock q.1.1) Λ ζ
        (clip (1/16) (sample step q.1.2)) x (max 10 q.2)=_
      rw [clip_eq hS]
    exact he ▸ h'
  have hRaw (t : ℝ) (ht : t∈Ioc (0:ℝ) (1/2)) (o : Realization d) (w : ℝ) :
      literalRawLag (h:=h) C t depth ξ history jstep step time k o (max 10 w)=G ((t,o),w) := by
    have ht' : t∈Icc (0:ℝ) (1/2) := ⟨ht.1.le,ht.2⟩
    obtain ⟨θ,hθ⟩ := matches_exists C ht'
    have eq := factor C hH ht' θ hθ depth hξ history jstep step time k hk o w
    change _=∫⁻ x,VisitInitialEntropyJointKernel.fibre C (clipClock t) Λ ζ
      (sample step o) x (max 10 w) ∂Λ.fst
    rw [clipClock_eq ht']
    exact eq
  let B := ENNReal.ofReal C.a*
    (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*pricePolynomial C.q⁻¹)*T
  have hBound (t : ℝ) (ht : t∈Ioc (0:ℝ) (1/2)) :
      (∫⁻ o,∫⁻ w,G ((t,o),w) ∂bracketMeasure C.L ∂baseMeasure d)≤B := by
    have ht' : t∈Icc (0:ℝ) (1/2) := ⟨ht.1.le,ht.2⟩
    obtain ⟨θ,hθ⟩ := matches_exists C ht'
    obtain ⟨k',hk',hb⟩ := hAmin (d:=d) (h:=h) C hA hH i a ht' u θ hθ
      depth hξ history jstep step time ν Ipos hKL
    have hEq (o : Realization d) (w : ℝ) : G ((t,o),w)=
      rawLag (h:=h) C t θ depth ξ history jstep step time k' o (max 10 w) := by
      rw [raw_eq C ht' θ hθ depth ξ history jstep step time k' o (max 10 w)]
      have eq := factor C hH ht' θ hθ depth hξ history jstep step time k' hk' o w
      change (∫⁻ x,VisitInitialEntropyJointKernel.fibre C (clipClock t) Λ ζ
        (sample step o) x (max 10 w) ∂Λ.fst)=_
      rw [clipClock_eq ht']
      exact eq.symm
    have hh : (∫⁻ o,∫⁻ w,G ((t,o),w) ∂bracketMeasure C.L ∂baseMeasure d)=
        ∫⁻ o,∫⁻ w,rawLag (h:=h) C t θ depth ξ history jstep step time k' o (max 10 w)
          ∂bracketMeasure C.L ∂baseMeasure d := by
      apply lintegral_congr
      intro o
      exact lintegral_congr (hEq o)
    rw [hh]
    exact hb
  change (∫⁻ o,∫⁻ w,∫⁻ t,literalRawLag (h:=h) C t depth ξ history jstep step time k o (max 10 w)
    ∂τ ∂bracketMeasure C.L ∂baseMeasure d)≤ENNReal.ofReal (1/2:ℝ)*B
  have hSwap := VisitInitialEntropyTimeTonelli.swap τ (baseMeasure d) (bracketMeasure C.L) G hIntro
  have hτ : τ univ = ENNReal.ofReal (1/2:ℝ) := by
    dsimp [τ]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    norm_num
  calc
    _ = ∫⁻ o,∫⁻ w,∫⁻ t,G ((t,o),w) ∂τ ∂bracketMeasure C.L ∂baseMeasure d := by
      apply lintegral_congr
      intro o
      apply lintegral_congr
      intro w
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hRaw t ht o w
    _ = ∫⁻ t,∫⁻ o,∫⁻ w,G ((t,o),w) ∂bracketMeasure C.L ∂baseMeasure d ∂τ := hSwap.symm
    _ ≤ ∫⁻ _t, B ∂τ := lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hBound)
    _ = _ := by rw [lintegral_const,hτ,mul_comm]

#print axioms matches_exists
#print axioms manuscript
end
end ColdStartV13.VisitInitialEntropyJointAverage
