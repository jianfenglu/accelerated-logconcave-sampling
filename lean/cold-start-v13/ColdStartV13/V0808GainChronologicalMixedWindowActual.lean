import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedWindowMean
import ColdStartV13.V0808GainChronologicalHighKernel

/-! Fixed-length paired window provider for the original chronological
derivative, with the shared receiver and exact 10/9 spare. All price
inputs are high quadratic/fourth source fields, not the intended
signed window bound. -/
namespace ColdStartV13.V0808GainChronologicalMixedWindowActual
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open ClockScheduledRetainedColumn (Reduction Total)
open ClockScheduledHstarPrice (Data)
open VisitNativeTraceRead (atom peek)
open VisitNativeBracketNormalization (fibreMap)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainNativeSplitOrigin.Split (contraction lawSource lawSource_prob)
open V0808GainChronologicalLowerLaw (atSide)
open V0808GainChronologicalMixedWindowRead (payOne payTwo spare)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808GainChronologicalSideFrames (testedVector radial)
open V0808GainChronologicalHighKernel (high sectionLaw frameLaw)
open V0808GainChronologicalRegularLog (logAt)
open V0808GainNativePairedWindow (Inputs markEnergy scoreEnergy paired)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitCoefficientPhysicalPath (mass retained_mass)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open VisitNativeAugmentedTest (intoN)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainSameSideRegular (frame)
open V0808PaidGainHessian (prior)
open V0808InitialSideFrame (gain)
open VisitGeneralGainClock (time)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralMixedNormalize (price)
open VisitMatrixEntropyEndpoints (dimension)
open VisitPositionMixedScore (momScore)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitPhysicalSourceKernels (sourceSparePrior)
open scoped ContDiff ENNReal BigOperators Gradient
noncomputable section
set_option maxHeartbeats 4200000
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => (physicalCount (Data.p C) h+size (Data.p C) h)

structure HighBill {B : Type*} [MeasurableSpace B] {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K]
    (P : Measure B) (Khi : Kernel B (GaussianSobolev.V I×GaussianSobolev.V I))
    (F : B→Frame I K) (v C L : ℝ) : Prop where
  mark : Integrable (fun q=>‖(F q.1).ψ q.2‖^2) (P ⊗ₘ Khi)
  pos : Integrable (fun q=>‖(F q.1).pos v q.2‖^2) (P ⊗ₘ Khi)
  weighted : Integrable (fun q=>‖(F q.1).weighted v q.2‖^2) (P ⊗ₘ Khi)
  fourthInt : Integrable (fun q=>‖(F q.1).pos v q.2-gradient (F q.1).J q.2.1‖^4) (P ⊗ₘ Khi)
  fourth : (∫q,‖(F q.1).pos v q.2-gradient (F q.1).J q.2.1‖^4 ∂P ⊗ₘ Khi)≤(2:ℝ)^(L*C)

private theorem measurable_slice {U : Type*} [MeasurableSpace U] (f : ℝ → U → ℝ)
    (mf : Measurable f.uncurry) (p : ℝ) : Measurable (f p) :=
  Measurable.comp (g := f.uncurry) (f := Prod.mk p) mf measurable_prodMk_left

theorem actual (C : Data d) (Λ : Measure Y) [IsProbabilityMeasure Λ]
    (H : C.H=h+1) (ζ : Reduction C.p C.H) (u : Fin (Total C.p (h+1))→ℝ)
    {s r a v K L : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hr : 0<r)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hK : 0≤K)
    (hL : 1≤L) (hd : 0<dimension (Fin d)) (hdl : Real.log (dimension (Fin d))≤L)
    (hV : v≤100*L+13)
    (D : A C→L[ℝ]X) (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀x,D (atom (Fin.last (N C)) x).2=0)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry)
    (hk : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x)
    (J : A C→X→ℝ) (hJ : ∀x,ContDiff ℝ 2 (J x))
    (f : S C→ℝ) [IsMarkovKernel (canonicalSpare (Fin.last (N C)) f)] :
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let η := physicalCoeffs ζ₀ s
    let c := ∑i,(η i)^2
    let ρ := Λ.map Prod.swap
    letI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let M₀ := lawSource id η E ρ (stdGaussian (A C))
    letI : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hE.continuous ρ _
    let N₀ := retainedSwap M₀.fst
    letI : IsProbabilityMeasure N₀ := retainedSwap_prob M₀.fst
    let μ := N₀.fst
    let j := Fin.last (N C)
    let Q := canonicalSpare j f
    let m := contraction η ∘ E.symm
    let Hi := high M₀.fst Q c v
    let R := (radial (h:=h) C).toContinuousLinearMap
    let I := (radial (h:=h) C).symm.toContinuousLinearMap
    let b := column (height:=h) ζ₀ s
    let w := direction (h:=h) ζ₀ u s
    let p' := fun p : ℝ=>max 10 p
    let α := fun p=>precisionGain (p' p)*b (p' p) j
    let O₁ := fun p=>payOne (prior C) r D E j (k (p' p)) (b (p' p)) (w (p' p)) (p' p)
    let O₂ := fun p=>payTwo (prior C) r D E R I j (k (p' p)) (b (p' p)) (w (p' p)) (p' p)
    let U₁ := fun y p z=>firstMark (prior C) r D E (k (p' p)) (b (p' p)) (w (p' p)) (p' p) (fibreMap j y z)
    let U₂ := fun y p z=>secondMark (prior C) r D E I (k (p' p)) (b (p' p)) (fibreMap j y z)
    let F₁ := fun y=>frame c v j y f (N₀.condKernel y) (J y) (hJ y) (fun _=>ContinuousLinearMap.id ℝ X) (U₁ y v) (U₁ y)
    let F₂ := fun y=>frame c v j y f (N₀.condKernel y) (J y) (hJ y) (intoN (fixedMultiplier E R y (testedVector C u))) (U₂ y v) (U₂ y)
    let Γ := fun p=>observed Λ ζ s p H E
    let Φ := fun p=>∫y,O₁ p y+O₂ p y ∂Γ p
    (∀ᵐ y ∂M₀.fst,Q y=sourceSparePrior M₀.condKernel (fun _=>c) m y) →
    (∀ᵐ y ∂μ, Regular (F₁ y) a v (1/8) (1/2) ∧ Regular (F₂ y) a v (1/8) (1/2) ∧
      ∀p∈Icc a (a+1),
      let Lp := logAt c f j y (J y) p
      ContDiff ℝ 2 Lp ∧ ∀z,momScore Lp z=α p • observedMark (k p) p (b p) E (fibreMap j y z)) →
    (∀p∈Icc a (a+1),Integrable (O₁ p) (Γ p) ∧ Integrable (O₂ p) (Γ p)) →
    HighBill μ Hi F₁ v K L → HighBill μ Hi F₂ v K L →
    let «A» := markEnergy μ Hi F₁+markEnergy μ Hi F₂
    let B := scoreEnergy μ Hi F₁ v+scoreEnergy μ Hi F₂ v
    IntegrableOn Φ (Icc a (a+1)) ∧
      (∫p in Icc a (a+1),|Φ p|)≤
        ((10/9:ℝ)*(4*price K L (1/8) (1/2))*√(2:ℝ))*√«A»*√(B+(2:ℝ)^(-4*L)) := by
  intro ζ₀ η c ρ M₀ N₀ μ j Q m Hi R I b w p' α O₁ O₂ U₁ U₂ F₁ F₂ Γ Φ hPrior hReg hIntegrable i₁ i₂ «A» B
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hE.continuous ρ _
  let : IsProbabilityMeasure N₀ := retainedSwap_prob M₀.fst
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hc : c<1 := by
    have hc₁ : c≤1/128 := by
      change mass (physicalCoeffs ζ₀ s)≤1/128
      rw [physical_mass]
      apply (retained_mass C.p1 _ s).trans
      nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
    linarith
  have hm : Measurable m := (contraction η).continuous.measurable.comp hI.continuous.measurable
  have hPh := V0808GainChronologicalRegularTransport.high M₀.fst M₀.condKernel Q c v hc hv₀ m hm hPrior
  obtain ⟨m₁,m₂,mα,mp₁,mp₂⟩ := V0808GainChronologicalMixedWindowMean.borel C (prior C) hr hs D E hE hI R I ζ₀ u k mk hk
  let pay₁ := fun z : (A C×ℝ)×Y=>(α z.1.2)^2*O₁ z.1.2 (fibreMap j z.1.1 z.2)
  let pay₂ := fun z : (A C×ℝ)×Y=>(α z.1.2)^2*O₂ z.1.2 (fibreMap j z.1.1 z.2)
  have hi (p : ℝ) (hp : p∈Icc a (a+1)) : 10≤p := ha.trans hp.1
  have hRead : ∀ᵐ y ∂μ,∀p∈Icc a (a+1),∀z,
      O₁ p (fibreMap j y z)=(α p)⁻¹^2*(F₁ y).pay v p z ∧
      O₂ p (fibreMap j y z)=(α p)⁻¹^2*(F₂ y).pay v p z := by
    filter_upwards [hReg] with y hy p hp z
    obtain ⟨hP,hM⟩ := hy.2.2 p hp
    simpa only [O₁,O₂,α,p',max_eq_right (hi p hp)] using
      (V0808GainChronologicalMixedWindowRead.atSide (v:=v) C ζ₀ u hs hr (hi p hp) D E hE hI hX hD
        hSp hShift k hk y (N₀.condKernel y) f (J y) (hJ y) hP
        (by simpa only [α,p',max_eq_right (hi p hp)] using hM) z)
  have hScale (p : ℝ) (hp : p∈Icc a (a+1)) : 0<α p ∧ (α p)⁻¹^2≤(10/9:ℝ) := by
    simpa only [α,p',max_eq_right (hi p hp)] using spare C ζ₀ hs (hi p hp)
  have w₁ : ∀ᵐ y ∂μ,∀p∈Icc a (a+1),∀z,pay₁ ((y,p),z)=(F₁ y).pay v p z := by
    filter_upwards [hRead] with y hy p hp z
    change (α p)^2*O₁ p (fibreMap j y z)=_
    rw [(hy p hp z).1,←mul_assoc,←mul_pow,mul_inv_cancel₀ (hScale p hp).1.ne',one_pow,one_mul]
  have w₂ : ∀ᵐ y ∂μ,∀p∈Icc a (a+1),∀z,pay₂ ((y,p),z)=(F₂ y).pay v p z := by
    filter_upwards [hRead] with y hy p hp z
    change (α p)^2*O₂ p (fibreMap j y z)=_
    rw [(hy p hp z).2,←mul_assoc,←mul_pow,mul_inv_cancel₀ (hScale p hp).1.ne',one_pow,one_mul]
  have hTime : Measurable (fun q : A C×ℝ=>time (gain c) v q.2) := by
    unfold time gain VisitMomentumRegression.absoluteGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hHi₁ (y : A C) : Hi y=(F₁ y).μ := frameLaw _ j f c v y _ _ _ _ _
  have hHi₂ (y : A C) : Hi y=(F₂ y).μ := frameLaw _ j f c v y _ _ _ _ _
  have p₁ : Inputs μ Hi F₁ pay₁ a v K L :=
    ⟨hHi₁,hReg.mono (fun _ h=>h.1),hTime,mp₁,w₁,i₁.mark,i₁.pos,i₁.weighted,i₁.fourthInt,i₁.fourth⟩
  have p₂ : Inputs μ Hi F₂ pay₂ a v K L :=
    ⟨hHi₂,hReg.mono (fun _ h=>h.2.1),hTime,mp₂,w₂,i₂.mark,i₂.pos,i₂.weighted,i₂.fourthInt,i₂.fourth⟩
  have mO₁ (p : ℝ) : Measurable (O₁ p) := measurable_slice O₁ m₁ p
  have mO₂ (p : ℝ) : Measurable (O₂ p) := measurable_slice O₂ m₂ p
  have hAvg : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Icc a (a+1))),
      Φ p=(α p)⁻¹^2*((∫y,(F₁ y).E v p ∂μ)+1*(∫y,(F₂ y).E v p ∂μ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with p hp
    rw [one_mul]
    have iP := hIntegrable p hp
    have hpv : p<v := by linarith only [hp.2,hv.1]
    have hαp : α p = precisionGain p * b p j := by
      change precisionGain (max 10 p) * b (max 10 p) j = _
      rw [max_eq_right (hi p hp)]
    have hSide : ∀ᵐ y ∂μ,
        let ν := N₀.condKernel y ⊗ₘ atSide M₀.condKernel c m y v
        (F₁ y).μ = ν ∧ (F₂ y).μ = ν ∧
          (F₁ y).gain = gain c ∧ (F₂ y).gain = gain c ∧
          (∀z, O₁ p (fibreMap j y z)=(precisionGain p * b p j)⁻¹^2*(F₁ y).pay v p z) ∧
          (∀z, O₂ p (fibreMap j y z)=(precisionGain p * b p j)⁻¹^2*(F₂ y).pay v p z) := by
      filter_upwards [hPh,hRead] with y hy hR
      have he : Hi y=N₀.condKernel y ⊗ₘ atSide M₀.condKernel c m y v := by
        let Qy := Q.comap (fun x : X => (x,y)) (measurable_id.prodMk measurable_const)
        let O := V0808GainSameLawObservation.observeKernel Qy (gain c v)
        let : IsMarkovKernel O := V0808GainSameLawObservation.observeKernel_markov Qy _
        let : IsMarkovKernel (atSide M₀.condKernel c m y v) :=
          V0808GainChronologicalLowerLaw.markov _ _ _ hm _ _
        have hh : (atSide M₀.condKernel c m y v : X → Measure X) =ᵐ[N₀.condKernel y] O :=
          hy
        calc
          Hi y = N₀.condKernel y ⊗ₘ O := sectionLaw M₀.fst Q c v y
          _ = _ := Measure.compProd_congr hh.symm
      exact ⟨(hHi₁ y).symm.trans he,(hHi₂ y).symm.trans he,rfl,rfl,
        fun z=>by simpa only [hαp] using (hR p hp z).1,
        fun z=>by simpa only [hαp] using (hR p hp z).2⟩
    have hP := V0808GainChronologicalMixedWindowMean.integrated C Λ H ζ hs (hi p hp) hpv E
      hE.continuous hI.continuous hSp hShift F₁ F₂ (O₁ p) (O₂ p) (mO₁ p) (mO₂ p) iP.1 iP.2
    rw [hαp]
    exact hP hSide
  have Hpair := paired μ Hi F₁ F₂ ha hv hK hL hd hdl hV pay₁ pay₂ p₁ p₂ Φ
    (fun p=>(α p)⁻¹^2) (mα.inv.pow_const 2) (bMax:=(10/9:ℝ)) (c:=1)
    (by norm_num) zero_le_one (fun p hp=>⟨sq_nonneg _,(hScale p hp).2⟩) hAvg
  simpa only [max_self,mul_one] using Hpair

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedWindowActual.actual
end
end ColdStartV13.V0808GainChronologicalMixedWindowActual
