import ColdStartV13.VisitEdropPostNoiseAverage
import ColdStartV13.VisitEdropRootClockClip
import ColdStartV13.VisitEdropLocalEndpointMean

/-! The production post-noise bound, sampled on its original length law,
in exact clipped-root plus signed selected native clock rate form.
This proof does not invoke either the later local lag price or C* price. -/
namespace ColdStartV13.VisitEdropStaticRateCompactor
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.OuterTableColumns
open ColdStartV13.VisitGaussianSupply ColdStartV13.HeatTail
open scoped BigOperators ProbabilityTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "τ" => volume.restrict (Ioc (0:ℝ) 1)

abbrev LocalAddr (C : Data d) := Root C.p × Prefix C.p C.H

def addressEquiv (C : Data d) (hH : h+1=C.H) : N C.p h ≃ LocalAddr C where
  toFun w := (VisitImpulseNativeEntropyClockTerms.root C w,
    VisitImpulseNativeEntropyClockTerms.addr C hH w)
  invFun v :=
    ⟨⟨⟨v.2.1.val,by have := v.2.1.isLt; omega⟩,v.1.val,v.2.2⟩,
      by
        change v.2.1.val < h
        have hv := v.2.1.isLt
        omega, v.1.property⟩
  left_inv w := by rcases w with ⟨⟨⟨k,hk⟩,i,l⟩,hki,hi⟩; rfl
  right_inv v := by rcases v with ⟨⟨i,hi⟩,⟨⟨k,hk⟩,l⟩⟩; rfl

def physical (C : Data d) : Reduction C.p C.H :=
  fun _=>⟨1,by norm_num⟩

def localTotal (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : ℝ :=
  ∑ v : LocalAddr C,∫ z,VisitEdropLocalRateMean.mean C Λ v.1 v.2 (physical C) z
    ∂(Measure.prod τ (parameters C step Λ))

private theorem compact (C : Data d) (hH : h+1=C.H) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time step : ℕ) :
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let ζ := physical C
    (∫ o,∫ w,VisitImpulseNativeRootOuterEndpoint.endpoint (h:=h) C ξ history jstep time step (o,w)+
        ∑ v : N C.p h,VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step
          (VisitImpulseNativeEntropyClockTerms.root C v) (VisitImpulseNativeEntropyClockTerms.addr C hH v) ζ (o,w)
      ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d) =
    (∫ o,∫ w,VisitEdropRootClockClip.clipped (h:=h) C ξ history jstep time step (o,w)
      ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d) + localTotal C step Λ := by
  intro Λ ζ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
  let G := baseMeasure d
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let R := VisitImpulseNativeRootOuterEndpoint.endpoint (h:=h) C ξ history jstep time step
  let L := fun v : LocalAddr C=>VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step v.1 v.2 ζ
  let e := addressEquiv C hH
  let W := fun z=>R z+∑ v : N C.p h,L (e v) z
  have hΛ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).2
  have hR : Integrable R (G.prod π) :=
    VisitImpulseNativeRootOuterEndpoint.actual C hH ξ history jstep time step
  have hL (v : LocalAddr C) : Integrable (L v) (G.prod π) :=
    VisitImpulseNativeLocalOuterEndpoint.actual C Λ hΛ step v.1 v.2 ζ
  have hSum : Integrable (fun z=>∑ v : N C.p h,L (e v) z) (G.prod π) :=
    integrable_finsetSum _ (fun v _=>hL (e v))
  have hW : Integrable W (G.prod π) := hR.add hSum
  change (∫ o,∫ w,W (o,w) ∂π ∂G)=_
  rw [←integral_prod W hW]
  change (∫ z,R z+∑ v : N C.p h,L (e v) z ∂(G.prod π))=_
  rw [integral_add hR hSum,integral_finsetSum _ (fun v _=>hL (e v))]
  have hCast : (∑ v : N C.p h,∫ z,L (e v) z ∂(G.prod π)) = localTotal C step Λ := by
    let f := fun v : LocalAddr C=>∫ z,L v z ∂(G.prod π)
    change (∑ v : N C.p h,f (e v))=_
    rw [e.sum_comp f]
    unfold localTotal
    apply Finset.sum_congr rfl
    intro v _hv
    exact (integral_prod (L v) (hL v)).trans
      (VisitEdropLocalEndpointMean.actual C Λ hΛ step v.1 v.2 ζ)
  rw [hCast,integral_prod R hR]
  exact congrArg (fun x : ℝ=>x+localTotal C step Λ)
    ((VisitEdropRootClockClip.actual C hH ξ history jstep time step).2.symm)

theorem actual (C : Data d) (hH : h+1=C.H) (hh : h≤C.k) {ξ : ℝ} (hξ : 0≤ξ)
    (history : ℕ→ℝ×ℝ) (jstep time step : ℕ) :
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let ν := ref C
    let old := klDiv Λ ((heatLaw ν 1).prod (stdGaussian X))
    old≠⊤ →
    let B := fun s : ℝ=>VisitEdropPostNoiseKernel.afterEntropy C.frame h ξ ν (jstep+1) (RandomLengthDisintegration.pastLengths (jstep+1) history,s)
    Integrable (fun s=>(B s).toReal) (VisitLengthDensity.law d step) ∧
    (∫ s,(B s).toReal ∂VisitLengthDensity.law d step)-old.toReal≤
      (∫ o,∫ w,VisitEdropRootClockClip.clipped (h:=h) C ξ history jstep time step (o,w)
        ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d)+localTotal C step Λ := by
  intro Λ ν old hOld B
  obtain ⟨hBi,hBound⟩ := VisitEdropPostNoiseAverage.actual C hH hh hξ history jstep time step hOld
  exact ⟨hBi,hBound.trans_eq (compact C hH ξ history jstep time step)⟩

end
end ColdStartV13.VisitEdropStaticRateCompactor
#print axioms ColdStartV13.VisitEdropStaticRateCompactor.addressEquiv
#print axioms ColdStartV13.VisitEdropStaticRateCompactor.actual
