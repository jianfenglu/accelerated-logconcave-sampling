import ColdStartV13.V0808GainChronologicalPaidScalarBorel
import ColdStartV13.V0808GainChronologicalColumnBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedWindowRead
import ColdStartV13.V0808GainNativePairedWindow

/-! The two original signed rates in the actual observed compact law
are exactly the two same-side averages entering the general Borel
receiver, with their common original spare normalization. -/
namespace ColdStartV13.V0808GainChronologicalMixedWindowMean
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open ClockScheduledRetainedColumn (Reduction Total)
open ClockScheduledHstarPrice (Data)
open VisitNativeTraceRead (atom peek)
open VisitNativeBracketNormalization (fibreMap)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob)
open V0808GainNativeSplitOrigin.Split (contraction lawSource lawSource_prob)
open V0808GainChronologicalLowerLaw (atSide)
open V0808GainChronologicalMixedWindowRead (payOne payTwo spare)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808GainChronologicalSideFrames (testedVector radial)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs bodyEmb)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitCoefficientPhysicalPath (retained tangent)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open VisitActualAngularMixed (Z)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitNativeArrayBilinear (B)
open VisitActualMatrixAdjoint (std)
open VisitNativeAugmentedTest (intoN)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainNativeTangents (compactPath db)
open V0808InitialSideFrame (gain)
open VisitGeneralGainClock (time)
open VisitGeneralSideFrame (Frame Regular)
open VisitRetainedOUProjection (retainedLower)
open scoped ContDiff ENNReal BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1200000
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => (physicalCount (Data.p C) h+size (Data.p C) h)
open V0808GainChronologicalJointPayBorel (column_meas)

private theorem observed_normalization {n : ℕ} (k : Joint X → ℝ) (p : ℝ)
    (b : Fin n → ℝ) (E : State d n ≃ State d n) :
    observedMark k p b E = fun y => (precisionGain p)⁻¹ • Z k b E y := by
  funext y
  simp only [observedMark,VisitActualPhaseMomentumL2.score,VisitActualNativeMomentumEnergy.rawRead,Z,
    Function.comp_apply,VisitGainNativeSpare.momentum,gradient,map_smul]

private theorem measurable_bill_subst {U₀ V₀ : Type*} [MeasurableSpace V₀]
    (bill : U₀ → V₀ → ℝ) {z₀ z₁ : U₀} (he : z₀ = z₁)
    (hm : Measurable (bill z₀)) : Measurable (bill z₁) :=
  he ▸ hm

private theorem measurable_fibre_bill {U₀ V₀ : Type*} [MeasurableSpace U₀] [MeasurableSpace V₀]
    (scale : ℝ → ℝ) (pay : ℝ × V₀ → ℝ) (p : U₀ → ℝ) (sample : U₀ → V₀)
    (mScale : Measurable scale) (mPay : Measurable pay) (mp : Measurable p)
    (mSample : Measurable sample) :
    Measurable (fun z => (scale (p z))^2 * pay (p z, sample z)) :=
  ((mScale.comp mp).pow_const 2).mul (mPay.comp (mp.prodMk mSample))

set_option maxHeartbeats 2600000 in
/-- Canonical lower payoff representatives are the original mixed
derivatives times the square of their *own* inverse-spare divisor.
All extensions occur below admissible precision. -/
theorem borel (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    {r s : ℝ} (hr : 0<r) (hs : s∈Icc (0:ℝ) (1/16))
    (D : A C→L[ℝ]X) (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (R I : A C→L[ℝ]A C)
    (ζ : Reduction C.p (h+1)) (u : Fin (Total C.p (h+1))→ℝ)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry)
    (hK : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x) :
    let p' := fun p : ℝ=>max 10 p
    let j := Fin.last (N C)
    let b := fun p=>column (height:=h) ζ s (p' p)
    let w := fun p=>direction (h:=h) ζ u s (p' p)
    let α := fun p=>precisionGain (p' p)*b p j
    let f₁ := fun p=>payOne P r D E j (k (p' p)) (b p) (w p) (p' p)
    let f₂ := fun p=>payTwo P r D E R I j (k (p' p)) (b p) (w p) (p' p)
    Measurable f₁.uncurry ∧ Measurable f₂.uncurry ∧ Measurable α ∧
    Measurable (fun z : (A C×ℝ)×Y=>(α z.1.2)^2*f₁ z.1.2 (fibreMap j z.1.1 z.2)) ∧
    Measurable (fun z : (A C×ℝ)×Y=>(α z.1.2)^2*f₂ z.1.2 (fibreMap j z.1.1 z.2)) := by
  intro p' j b w α f₁ f₂
  have hp (p : ℝ) : 10≤p' p := le_max_left _ _
  have mp : Measurable p' := measurable_const.max measurable_id
  let β := fun p=>precisionGain (p' p)
  have mβ : Measurable β := by unfold β precisionGain; fun_prop
  let a := retained C.p (h+1) ζ s
  obtain ⟨mb,mt⟩ := column_meas (h:=h) p' mp (fun _=>a) (fun _=>u)
    (fun _=>measurable_const) (fun _=>measurable_const)
  have hCol (p : ℝ) : compactPath (h:=h) (p' p) (fun _=>a) 0=b p :=
    (V0808GainNativeTangents.physical C.p1 ζ hs (hp p)).2.1
  have mb' (i : Fin (M C.p h)) : Measurable (fun p => b p i) :=
    measurable_bill_subst (_root_.id : (ℝ → ℝ) → ℝ → ℝ)
      (funext (fun p => congrFun (hCol p) i)) (mb i)
  obtain ⟨m₁,m₂⟩ := V0808GainChronologicalPaidScalarBorel.actual P hr D E hE hI R I j
    k mk hK p' mp hp β mβ b w mb' mt
  have mf₁ : Measurable f₁.uncurry := by
    let z₀ : ℝ → S C → X := fun t y => (β t)⁻¹ • Z (k (p' t)) (b t) E y
    let z₁ : ℝ → S C → X := fun t => observedMark (k (p' t)) (p' t) (b t) E
    let bill : (ℝ → S C → X) → (ℝ × S C) → ℝ := fun z q =>
      ∑ i : Fin d, B (z q.1) (firstMark P r D E (k (p' q.1)) (b q.1) (w q.1) (p' q.1))
        q.2 (std i, 0) ((α q.1)⁻¹ • atom j (std i))
    have he : z₀ = z₁ :=
      funext (fun t => (observed_normalization (k (p' t)) (p' t) (b t) E).symm)
    have hm₀ : Measurable (bill z₀) := m₁
    have hb₁ : f₁.uncurry = bill z₁ := by
      funext q
      rfl
    rw [hb₁]
    exact measurable_bill_subst bill (z₀ := z₀) (z₁ := z₁) he hm₀
  have mf₂ : Measurable f₂.uncurry := m₂
  have mα : Measurable α := mβ.mul (mb' j)
  have fMap : Measurable (fun z : (A C×ℝ)×Y=>fibreMap j z.1.1 z.2) :=
    (rejoin_measurable j).comp ((measurable_fst.fst).prodMk measurable_snd)
  have mθ : Measurable (fun z : (A C×ℝ)×Y=>z.1.2) := measurable_fst.snd
  exact ⟨mf₁,mf₂,mα,measurable_fibre_bill α f₁.uncurry _ _ mα mf₁ mθ fMap,
    measurable_fibre_bill α f₂.uncurry _ _ mα mf₂ mθ fMap⟩

/-- Apply exact disintegration separately to each signed contraction;
neither a fibrewise integrability premise nor an absolute value
changes the signed mean. The input read is the pointwise identity
proved by MixedWindowRead.atSide on the same canonical frames. -/
theorem integrated (C : Data d) (Λ : Measure Y) [IsProbabilityMeasure Λ]
    (H : C.H=h+1) (ζ : Reduction C.p C.H) {s p v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hpv : p<v)
    (E : S C≃S C) (hE : Continuous E) (hI : Continuous E.symm)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (F₁ : A C→Frame (Fin d) (Fin d)) (F₂ : A C→Frame (Fin d) (Fin (M C.p h)×Fin d))
    (Q₁ Q₂ : S C→ℝ) (m₁ : Measurable Q₁) (m₂ : Measurable Q₂) :
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let η := physicalCoeffs ζ₀ s
    let c := ∑i,(η i)^2
    let M₀ := lawSource id η E (Λ.map Prod.swap) (stdGaussian (A C))
    let M₁ := retainedSwap M₀.fst
    let m := contraction η ∘ E.symm
    let α := precisionGain p*column (height:=h) ζ₀ s p (Fin.last (N C))
    let Γ := observed Λ ζ s p H E
    letI : IsProbabilityMeasure (Λ.map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hE (Λ.map Prod.swap) _
    letI : IsProbabilityMeasure M₁ := retainedSwap_prob M₀.fst
    Integrable Q₁ Γ → Integrable Q₂ Γ →
    (∀ᵐ a ∂M₁.fst,
      let ν := M₁.condKernel a ⊗ₘ atSide M₀.condKernel c m a v
      let j := Fin.last (N C)
      (F₁ a).μ=ν ∧ (F₂ a).μ=ν ∧ (F₁ a).gain=gain c ∧ (F₂ a).gain=gain c ∧
      (∀z,Q₁ (fibreMap j a z)=(α⁻¹)^2*(F₁ a).pay v p z) ∧
      (∀z,Q₂ (fibreMap j a z)=(α⁻¹)^2*(F₂ a).pay v p z)) →
    (∫y,Q₁ y+Q₂ y ∂Γ)=(α⁻¹)^2*((∫a,(F₁ a).E v p ∂M₁.fst)+∫a,(F₂ a).E v p ∂M₁.fst) := by
  intro ζ₀ η c M₀ M₁ m α Γ i₁ i₂ hRead
  let : IsProbabilityMeasure (Λ.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hE (Λ.map Prod.swap) _
  let : IsProbabilityMeasure M₁ := retainedSwap_prob M₀.fst
  rw [integral_add i₁ i₂]
  rw [V0808GainChronologicalObservedFubini.actual Λ C.p1 ζ H hs hp hpv E hE hI hSp hShift Q₁ m₁ i₁,
    V0808GainChronologicalObservedFubini.actual Λ C.p1 ζ H hs hp hpv E hE hI hSp hShift Q₂ m₂ i₂, mul_add]
  congr 1
  · rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hRead] with a ha
    obtain ⟨h₁,_,hg,_,hQ,_⟩ := ha
    rw [←h₁,←hg,Frame.E,←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hQ)
  · rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hRead] with a ha
    obtain ⟨_,h₂,_,hg,_,hQ⟩ := ha
    rw [←h₂,←hg,Frame.E,←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hQ)

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedWindowMean.borel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedWindowMean.integrated
end
end ColdStartV13.V0808GainChronologicalMixedWindowMean
