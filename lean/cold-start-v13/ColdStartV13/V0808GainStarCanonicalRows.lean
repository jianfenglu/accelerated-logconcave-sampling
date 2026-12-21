import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarHeldGeometry
import ColdStartV13.V0808GainPairedSignedWindow

/-! Both physical frames on the original composition product, with a
single full-measure set of sides for the whole precision window. -/
namespace ColdStartV13.V0808GainStarCanonicalRows
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitNativeAugmentedTest (intoN)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainUniformPhysicalTangent (test)
open V0808UniformGainColumn (scaledReduction)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808PaidGainHessian (prior)
open VisitFiniteGaussianProjection (TameRatio)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainConditionalHaar.RowMass (rowMass)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open V0808GainPhysicalSplitMap (split split_cont erase erase_cont)
open V0808GainUpperSideThinLog (sidePotential)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainStarRegularFrames (affine)
open V0808GainStarAffineAnalytic (clampedScore)
open V0808GainStarHeldWitness (mat₁ mat₂ off₁ off₂ ψ₀ ψ₁ ψ₂)
open V0808InitialSideFrame (gain)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralGainClock (time)
open VisitRetainedOUProjection (retainedLower)
open VisitMomentumRegression (absoluteGain)
open VisitSparePhysical (precisionGain)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open V0808GainSameSideRegular (frame)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open V0808GainNativeSplitOrigin (unitRaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (readBlock frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal BigOperators ProbabilityTheory MeasureTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "K" C:max => (Fin (M (Data.p C) h)×Fin d)
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)

private theorem erasedSupport {n : ℕ} (l : Fin n) (f : State d n→ℝ)
    (ν : Measure (State d n))
    (hν : ν=(retainedBase l).withDensity (V0808GainSameLawFibre.mass volume (spareDensity l f))) :
    ∀ᵐ a ∂(retainedSwap ν).fst,readBlock l a=0 := by
  have hR : Measurable (readBlock (d:=d) l : ArraySpace n d→X) := by
    change Measurable (fun a : ArraySpace n d=>peek l (0,a))
    exact (peek l).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hSide : MeasurableSet {a : ArraySpace n d | readBlock l a=0} :=
    measurableSet_eq_fun hR measurable_const
  have hm : MeasurableSet {z : State d n | readBlock l z.2=0} := measurable_snd hSide
  have hB : ∀ᵐ z : State d n ∂retainedBase l,readBlock l z.2=0 := by
    unfold retainedBase
    apply (ae_map_iff (erase_cont l).measurable.aemeasurable hm).2
    apply ae_of_all
    intro y
    change peek l (erase l y)=0
    rw [erase,map_sub,peek_atom,ite_eq_left rfl,sub_self]
  have hA : ∀ᵐ z : State d n ∂ν,readBlock l z.2=0 := by
    rw [hν]
    exact (withDensity_absolutelyContinuous _ _).ae_le hB
  have hswap : (retainedSwap ν).fst=ν.map Prod.snd := by
    unfold retainedSwap Measure.fst
    rw [Measure.map_map measurable_fst MeasurableEquiv.prodComm.measurable]
    rfl
  rw [hswap]
  exact (ae_map_iff measurable_snd.aemeasurable hSide).2 hA

def rowPair (C : Data d) (E : S C≃S C) (c₀ : Fin (M C.p h)→ℝ)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (s a v : ℝ)
    (k : ℝ→Joint X→ℝ) (f₁ : S C→ℝ) [IsMarkovKernel (canonicalSpare (j C) f₁)]
    (ν : Measure (S C)) [IsProbabilityMeasure ν] (w : A C) :
    Frame (Fin d) (Fin d) × Frame (Fin d) (K C) :=
  let m := ∑i,(physicalCoeffs (scaledReduction ζ θ) s i)^2
  let r := Real.sqrt (3/4:ℝ)
  let D := (lift (d:=d) c₀).adjoint
  let J := sidePotential (prior C) (r^2) D w
  let Jc := (V0808GainSideAnalytic.reference C (Real.sqrt_pos.mpr (by norm_num : 0<(3/4:ℝ)))
    (Real.sqrt_le_one.mpr (by norm_num : (3/4:ℝ)≤1)) D w).1
  let R := (scale (d:=d) (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')).toContinuousLinearMap
  let N₂ := intoN (fixedMultiplier E R w (test ζ s))
  let K₀ := (canonicalSpare (j C) f₁).comap (fun x : X=>(x,w)) (measurable_id.prodMk measurable_const)
  let U := fun p=>Function.uncurry (relativeJointLog K₀
    (positionOffset (j C) w f₁ (sideTotal (j C) w f₁) J) (absoluteGain m p))
  let Z := clampedScore m a v U
  let zH := fun y=>ψ₀ C E ζ θ (k v) s v (w,y)
  letI := retainedSwap_prob ν
  let νa := (retainedSwap ν).condKernel w
  (frame m v (j C) w f₁ νa J (Jc.of_le (by norm_num)) (fun _=>ContinuousLinearMap.id ℝ X)
    (affine (mat₁ C E ζ θ s w) (off₁ C E c₀ ζ s w) zH)
    (fun p=>affine (mat₁ C E ζ θ s w) (off₁ C E c₀ ζ s w) (Z p)),
   frame m v (j C) w f₁ νa J (Jc.of_le (by norm_num)) N₂
    (affine (mat₂ C E ζ θ s w) (off₂ C E c₀ w) zH)
    (fun p=>affine (mat₂ C E ζ θ s w) (off₂ C E c₀ w) (Z p)))

theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c₀ : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c₀)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    {a v : ℝ} (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (f₁ : S C→ℝ) (hf₁ : TameRatio f₁ 1) [IsMarkovKernel (canonicalSpare (j C) f₁)]
    (ν : Measure (S C)) [IsProbabilityMeasure ν]
    (hν : ν=(retainedBase (j C)).withDensity (V0808GainSameLawFibre.mass volume (spareDensity (j C) f₁))) :
    let ζθ := scaledReduction ζ θ
    let η := physicalCoeffs ζθ s
    let m := ∑i,(η i)^2
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let Γ := fun p=>observed Λ (H.symm ▸ ζθ : Reduction C.p C.H) s p H E
    let RS := retainedSwap ν
    letI := retainedSwap_prob ν
    let Q := sideSpareKernel (canonicalSpare (j C) f₁)
    letI := sideSpareKernel_markov (canonicalSpare (j C) f₁)
    let low := fun p=>RS.condKernel ⊗ₖ observeKernel Q (absoluteGain m p)
    let rows := rowPair C E c₀ ζ θ s a v k f₁ ν
    (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ →
    (∀p,10≤p→
      let b := column ζθ s p
      let f := obs E (raw (k p) b)
      Γ p=densityLaw (vol d (M C.p h)) f ∧ TameRatio f 1 ∧
      (densityLaw (vol d (M C.p h)) f).map (split (j C))=
        ν ⊗ₘ observeKernel (canonicalSpare (j C) f₁) (absoluteGain m p)) →
    (∀p≥10,(Γ p).map (side ∘ split (j C))=RS.fst ⊗ₘ low p) ∧
    (∀w,(low v) w=(rows w).1.μ ∧ (low v) w=(rows w).2.μ) ∧
    (∀ᵐ w ∂RS.fst,readBlock (j C) w=0 ∧ Regular (rows w).1 a v (1/8) (1/2) ∧
      Regular (rows w).2 a v (1/8) (1/2) ∧
      ∀p∈Icc a (a+1), let D₁ := (rows w).1; let D₂ := (rows w).2
        low p w=retainedLower D₁.μ (time D₁.gain v p) ∧
        low p w=retainedLower D₂.μ (time D₂.gain v p) ∧
        D₁.φ p=(fun y=>ψ₁ C E c₀ ζ θ (k p) s p (w,y)) ∧
        D₂.φ p=(fun y=>ψ₂ C E c₀ ζ θ (k p) s p (w,y))) := by
  intro ζθ η m ξ Λ ℓ P k Γ RS Q low rows hUnit hFinite
  let : IsProbabilityMeasure RS := retainedSwap_prob ν
  let : IsMarkovKernel Q := sideSpareKernel_markov (canonicalSpare (j C) f₁)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hChart : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀y,peek (j C) (E y)=peek (j C) y) ∧
      (∀y z,E (y+atom (j C) z)=E y+atom (j C) z) := by
    obtain ⟨E₀,rfl,_,hF,hI,_⟩ := hStar
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := VisitTerminalFullArrayPack.actual E₀ hF hI
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨hE,hI,hRead,hShift⟩ := hChart
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hMap (p : ℝ) (hp : 10≤p) : (Γ p).map (side ∘ split (j C))=RS.fst ⊗ₘ low p := by
    obtain ⟨hΓ,_,hN⟩ := hFinite p hp
    rw [←Measure.map_map side_measurable (split_cont _).measurable,hΓ,hN]
    exact V0808GainConditionalHaar.SideObservation.side ν (canonicalSpare (j C) f₁) (absoluteGain m p)
  let κ := fun w : A C=>(canonicalSpare (j C) f₁).comap
    (fun x : X=>(x,w)) (measurable_id.prodMk measurable_const)
  let : ∀ p : ℝ, IsMarkovKernel (observeKernel Q (absoluteGain m p)) :=
    fun p=>observeKernel_markov Q (absoluteGain m p)
  have hSection (p : ℝ) (w : A C) : low p w=RS.condKernel w ⊗ₘ observeKernel (κ w) (absoluteGain m p) := by
    change (RS.condKernel ⊗ₖ observeKernel Q (absoluteGain m p)) w=_
    rw [V0808GainConditionalHaar.KernelSection.compProd_section,V0808GainUpperSideThinVersion.observe_section]
    rfl
  have hV (w : A C) : low v w=(rows w).1.μ ∧ low v w=(rows w).2.μ := by
    rw [hSection]
    unfold rows rowPair Frame.μ frame
    dsimp only
    rw [gain,max_eq_right hv₀]
    exact ⟨rfl,rfl⟩
  refine ⟨hMap,hV,?_⟩
  have hf := hf₁
  obtain ⟨hc,F,B,b,_,_,hF,hB,hb,_,_,hu,hl,_⟩ := hf
  have hPos (y : S C) : 0<f₁ y := (mul_pos hB (Real.exp_pos _)).trans_le (hl y)
  have hA := V0808GainConditionalHaar.PositionKernel.actual ν (j C) f₁ hc.continuous hPos hF hb hu hν
  obtain ⟨hC₁,hC₂,hM₁,hM₂,hCZ,hMZ⟩ := V0808GainStarHeldWitness.high C H E c₀ hStar hξ hist step ζ θ hs hv₀
  let F₁ := ψ₁ C E c₀ ζ θ (k v) s v
  let F₂ := ψ₂ C E c₀ ζ θ (k v) s v
  let Z := ψ₀ C E ζ θ (k v) s v
  have hLaw := hMap v hv₀
  have hM₁' : MemLp F₁ 2 (RS.fst ⊗ₘ low v) := hLaw ▸ hM₁
  have hM₂' : MemLp F₂ 2 (RS.fst ⊗ₘ low v) := hLaw ▸ hM₂
  have hMZ' : MemLp Z 2 (RS.fst ⊗ₘ low v) := hLaw ▸ hMZ
  have hInt₁ := (memLp_two_iff_integrable_sq_norm hC₁.aestronglyMeasurable).1 hM₁'
  have hInt₂ := (memLp_two_iff_integrable_sq_norm hC₂.aestronglyMeasurable).1 hM₂'
  have hIntZ := (memLp_two_iff_integrable_sq_norm hCZ.aestronglyMeasurable).1 hMZ'
  have hW₁ := (Measure.integrable_compProd_iff hInt₁.aestronglyMeasurable).1 hInt₁
  have hW₂ := (Measure.integrable_compProd_iff hInt₂.aestronglyMeasurable).1 hInt₂
  have hWZ := (Measure.integrable_compProd_iff hIntZ.aestronglyMeasurable).1 hIntZ
  filter_upwards [erasedSupport (j C) f₁ ν hν,hA,hW₁.1,hW₂.1,hWZ.1] with w hw hMarg hi₁ hi₂ hiZ
  have hK₀ := hSection v w
  have hEmbed : Continuous (fun y : X × X=>(w,y)) :=
    continuous_const.prodMk continuous_id
  have hB₁ := hC₁.comp hEmbed
  have hB₂ := hC₂.comp hEmbed
  have hBZ := hCZ.comp hEmbed
  have hLp₁ := (memLp_two_iff_integrable_sq_norm hB₁.aestronglyMeasurable).2 (hK₀ ▸ hi₁)
  have hLp₂ := (memLp_two_iff_integrable_sq_norm hB₂.aestronglyMeasurable).2 (hK₀ ▸ hi₂)
  have hLpZ := (memLp_two_iff_integrable_sq_norm hBZ.aestronglyMeasurable).2 (hK₀ ▸ hiZ)
  have hNative (p : ℝ) (hp : 10≤p) :
      let f := obs E (raw (k p) (column ζθ s p))
      ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p) ∧
        TameRatio f 1 ∧ (densityLaw (vol d (M C.p h)) f).map (split (j C))=
          ν ⊗ₘ observeKernel (canonicalSpare (j C) f₁) (absoluteGain m p) := by
    obtain ⟨_,hN₁,hN₂⟩ := hFinite p hp
    obtain ⟨hS,hPos,hL⟩ := (V0808CanonicalOldLikelihood.actual C.frame h hξ hist step).2 p hp
    exact ⟨hS,hPos,hL,hN₁,hN₂⟩
  obtain ⟨hG₁,hG₂,hN,hNP,hC⟩ := V0808GainStarHeldGeometry.actual C H E c₀ hStar ζ θ hs w
  obtain ⟨hR₁,hR₂,_,_,_,hExact⟩ := V0808GainStarPhysicalFrames.actual C H E c₀ hStar
    hE hI hRead hShift hist step ζ θ hs ha hv k f₁ hf₁ ν hν w hw (RS.condKernel w) hMarg
    hUnit hNative hG₁ hG₂ hN hNP hC hBZ hLpZ hLp₁ hLp₂
  refine ⟨hw,hR₁,hR₂,?_⟩
  intro p hp D₁ D₂
  have hp₀ : 10≤p := ha.trans hp.1
  have e₁ := V0808GainPairedSignedWindow.canonical_lower D₁ hR₁ hp
  have e₂ := V0808GainPairedSignedWindow.canonical_lower D₂ hR₂ hp
  have eq₁ : D₁.ν ⊗ₘ observeKernel D₁.κ (D₁.gain p)=low p w := by
    rw [hSection]
    change RS.condKernel w ⊗ₘ observeKernel (κ w) (gain m p)=_
    rw [gain,max_eq_right hp₀]
  have eq₂ : D₂.ν ⊗ₘ observeKernel D₂.κ (D₂.gain p)=low p w := by
    rw [hSection]
    change RS.condKernel w ⊗ₘ observeKernel (κ w) (gain m p)=_
    rw [gain,max_eq_right hp₀]
  exact ⟨(e₁.trans eq₁).symm,(e₂.trans eq₂).symm,(hExact p hp).1,(hExact p hp).2⟩

end
end ColdStartV13.V0808GainStarCanonicalRows
#assert_standard_axioms ColdStartV13.V0808GainStarCanonicalRows.actual
#print axioms ColdStartV13.V0808GainStarCanonicalRows.actual
