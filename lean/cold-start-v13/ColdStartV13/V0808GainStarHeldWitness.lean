import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarHeightCast
import ColdStartV13.V0808GainStarUpperPair
import ColdStartV13.V0808GainPairedSignedTrace
import ColdStartV13.V0808GainPairedSignedMoment
import ColdStartV13.V0808StarCompactGainInputs
import ColdStartV13.V0808GainFixedPhysicalColumns
import ColdStartV13.VisitFullArrayThirdChart

/-! Held affine marks for the original full-tree signed frames. The
geometric coefficients are formed once from the actual compact
column with its spare erased, and are independent of precision.
Both high marks are Borel and L² on the same canonical composition
product used by the upper score bound. -/
namespace ColdStartV13.V0808GainStarHeldWitness
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitNativeArrayAffineScore (offset)
open VisitNativeArrayBilinear (G)
open VisitActualAngularMixed (Z correction)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitCoefficientPhysicalPath (tangent)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (uniform test)
open V0808GainNativeTangents (compactPath db)
open V0808GainNormalizedAngularMarks (physical hMatrix wMatrix)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarPreshearPayoff (starCoeff)
open V0808PaidGainHessian (prior)
open V0808GainPhysicalSplitMap (split split_cont filled_cont)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainNativeSplitOrigin (unitRaw)
open VisitNativeBracketNormalization (fibreMap)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitDensityRatioCalculus (RatioTwo)
open VisitFiniteGaussianProjection (TameRatio)
open VisitComplementDensity (stdDensity)
open ExponentialSquareMoment (HasMoment map_lipschitz)
open VisitJetPolyPrice (Jet)
open RelativeDeBruijn (densityLaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open VisitMomentumRegression (absoluteGain)
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "r" => (1-(1/2:ℝ)^2)

private def diag (C : Data d) : A C≃L[ℝ]A C :=
  scale (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')

def heldCol (C : Data d) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    (s : ℝ) : Fin (M C.p h)→ℝ :=
  Fin.snoc (physicalCoeffs (scaledReduction ζ θ) s) 0

def mat₁ (C : Data d) (E : S C≃S C) (ζ : Reduction C.p (h+1))
    (θ : Icc (0:ℝ) 1) (s : ℝ) (a : A C) (x : X) : X→L[ℝ]X :=
  (lift (heldCol C ζ θ s)).adjoint.comp (wMatrix E (test ζ s) (x,a))+
    (lift (test ζ s)).adjoint.comp (hMatrix E (heldCol C ζ θ s) (x,a))

def mat₂ (C : Data d) (E : S C≃S C) (ζ : Reduction C.p (h+1))
    (θ : Icc (0:ℝ) 1) (s : ℝ) (a : A C) (x : X) : X→L[ℝ]A C :=
  ((diag C).symm.toContinuousLinearMap).comp (hMatrix E (heldCol C ζ θ s) (x,a))

def off₁ (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (ζ : Reduction C.p (h+1)) (s : ℝ) (a : A C) (x : X) : X :=
  (lift (test ζ s)).adjoint (offset (prior C) r (lift c).adjoint E (x,a))

def off₂ (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (a : A C) (x : X) : A C :=
  (diag C).symm (offset (prior C) r (lift c).adjoint E (x,a))

def ψ₀ (C : Data d) (E : S C≃S C)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (k : Joint X→ℝ)
    (s p : ℝ) (w : A C×Y) : X :=
  observedMark k p (column (scaledReduction ζ θ) s p) E (fibreMap (j C) w.1 w.2)

def ψ₁ (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (k : Joint X→ℝ)
    (s p : ℝ) (w : A C×Y) : X :=
  let b := column (scaledReduction ζ θ) s p
  off₁ C E c ζ s w.1 w.2.1+mat₁ C E ζ θ s w.1 w.2.1
    (observedMark k p b E (fibreMap (j C) w.1 w.2))

def ψ₂ (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (k : Joint X→ℝ)
    (s p : ℝ) (w : A C×Y) : A C :=
  let b := column (scaledReduction ζ θ) s p
  off₂ C E c w.1 w.2.1+mat₂ C E ζ θ s w.1 w.2.1
    (observedMark k p b E (fibreMap (j C) w.1 w.2))

private theorem cast_uniform (C : Data d) (H : C.H=h+1)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) :
    (H ▸ uniform (H.symm ▸ ζ : Reduction C.p C.H) θ : Reduction C.p (h+1))=scaledReduction ζ θ := by
  rw [V0808GainStarHeightCast.uniform_eq H ζ θ]
  exact V0808GainStarHeightCast.round H (scaledReduction ζ θ)

/-- Coefficients are exact in both windows, not reselected from the
upper law at each lower precision. In particular the tested second
operator is the very same multiplier as in the paid B2 square. -/
theorem held (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hX : ∀y : S C,(E y).1=y.1)
    (hS : ∀y,peek (j C) (E y)=peek (j C) y)
    (hShift : ∀y u,E (y+atom (j C) u)=E y+atom (j C) u)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀y,0<k y)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (w : A C×Y) :
    let β := precisionGain p
    let b := compactPath (h:=h) p (uniformRetained ζ s) θ
    let t := db p (tangent β (uniformRetained ζ s θ) (uniformDirection ζ s))
    let L := fun y=>Real.log (obs E (raw k b) y/ref (prior C) r (lift c).adjoint y)
    let y := fibreMap (j C) w.1 w.2
    let Q := G L y-lift b (Z k b E y)
    let W := correction k b t E y
    let R := diag (h:=h) C
    ψ₁ C E c ζ θ k s p w=β • ((lift b).adjoint W+(lift t).adjoint Q) ∧
    ψ₂ C E c ζ θ k s p w=R.symm Q ∧
      R W=fixedMultiplier E R.toContinuousLinearMap w.1 (test ζ s) w.2.1
        (observedMark k p b E y) := by
  intro β b t L y Q W R
  let D := (lift (d:=d) c).adjoint
  have hc : c=starCoeff C.p h := hStar.choose_spec.2.1
  have hD (u : X) : D (atom (j C) u).2=0 := by
    change (lift c).adjoint (atom (j C) u).2=0
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,ite_eq_right (not_spare none),smul_zero]
  have hβ : β≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have hb : b=column (scaledReduction ζ θ) s p :=
    (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp θ).2.1
  have hη : physical (j C) β b=heldCol C ζ θ s := by
    rw [hb]
    exact V0808GainFixedPhysicalColumns.compact (scaledReduction ζ θ) s hp
  have ht : physical (j C) β t=test ζ s := by
    have ht₀ := V0808GainFixedPhysicalColumns.actual (uniformRetained ζ s θ) (uniformDirection ζ s) hp
    change physical (j C) β t=Fin.snoc
      (fun i=>uniformDirection ζ s (VisitStackAuxiliaryTreeRestriction.body (p:=C.p) (h:=h) i)) 0 at ht₀
    rw [ht₀]
    unfold test
    congr 1
  obtain ⟨h₁,h₂,hW⟩ := V0808GainPairedSignedTrace.fields (prior C) (by norm_num : 0<r) D
    R.toContinuousLinearMap R.symm.toContinuousLinearMap E hE hI hX (j C) hD hS hShift k hk hK b t p hβ w.1 w.2
  rw [hη,ht] at h₁
  rw [hη] at h₂
  rw [ht] at hW
  refine ⟨?_,?_,hW⟩
  · unfold ψ₁
    dsimp only
    rw [←hb,add_comm]
    exact h₁.symm
  · unfold ψ₂
    rw [←hb,add_comm]
    exact h₂.symm

private theorem geom (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c) :
    PricedThird E ∧ Priced E.symm ∧ ContDiff ℝ 3 E.symm ∧
      (∀y : S C,(E y).1=y.1) ∧ (∀y,peek (j C) (E y)=peek (j C) y) ∧
      (∀y u,E (y+atom (j C) u)=E y+atom (j C) u) := by
  have hE : PricedThird E ∧ Priced E.symm := by
    obtain ⟨E₀,rfl,_,_,_,hRows⟩ := hStar
    exact V0808GainEndpointPricedNative.actual C E₀
      (fun a b z=>⟨(hRows a b z).1,(hRows a b z).2.1,(hRows a b z).2.2.2⟩)
  obtain ⟨E₀,rfl,_,hF,hI,hRows⟩ := hStar
  obtain ⟨_,hI',hPack,hS,hShift⟩ := VisitTerminalFullArrayPack.actual E₀ hF hI
  refine ⟨hE.1,hE.2,hI',?_,hS,hShift⟩
  intro y
  let t := VisitTerminalFullArrayPack.pack C.p h d y
  let z := VisitTerminalRealizeInput.draw 0 0 t
  have hz : VisitTerminalAllNodeTape.source 0 0 z=t := VisitTerminalRealizeInput.realized 0 0 t
  have he := (hRows 0 0 z).1
  rw [hz] at he
  exact (congrArg (fun v : VisitTerminalAllNodeTape.B C.p h d=>v.1.1) (hPack y)).trans he

private theorem jet_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Data d) (Γ : Measure (S C)) [IsFiniteMeasure Γ] {u : S C→V}
    (hΓ : HasMoment Γ) (hu : Jet u) : MemLp u 2 Γ := by
  obtain ⟨B,_hB,n,hn⟩ := hu.val
  exact PolynomialMoment.memLp_two_of_growth hΓ hu.smooth.continuous.aestronglyMeasurable n (C:=B)
    (ae_of_all _ fun x=>by simpa only [Real.norm_of_nonneg (norm_nonneg (u x))] using hn x)

/-- Genuine global upper L² for both marks on the literal push of the old
observation. No guessed finite integrability of an arbitrary upper
conditioner is introduced. -/
theorem high (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ p
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let Γ := observed Λ ζθ s p H E
    let HΓ := Γ.map (side ∘ split (j C))
    Continuous (ψ₁ C E c ζ θ k s p) ∧ Continuous (ψ₂ C E c ζ θ k s p) ∧
    MemLp (ψ₁ C E c ζ θ k s p) 2 HΓ ∧ MemLp (ψ₂ C E c ζ θ k s p) 2 HΓ ∧
    Continuous (ψ₀ C E ζ θ k s p) ∧ MemLp (ψ₀ C E ζ θ k s p) 2 HΓ := by
  intro Λ ℓ P k ζθ Γ HΓ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  obtain ⟨hE,hIP,hI,hX,hS,hShift⟩ := geom C H E c hStar
  obtain ⟨f,hEq,hf,hLaw,hk,hK,_hJ,_A₀,_b₀,_hA,_hb,_hTop⟩ :=
    V0808StarCompactGainInputs.phase C.frame h hξ history step hp
  let β := precisionGain p
  let b := compactPath (h:=h) p (uniformRetained ζ s) θ
  let t := db p (tangent β (uniformRetained ζ s θ) (uniformDirection ζ s))
  let L := fun y=>Real.log (obs E (raw k b) y/ref (prior C) r (lift c).adjoint y)
  let Q := fun y=>G L y-lift b (Z k b E y)
  let W := correction k b t E
  let R := (diag (h:=h) C).toContinuousLinearMap
  let Ri := (diag (h:=h) C).symm.toContinuousLinearMap
  let U := fun y=>β • ((lift b).adjoint (W y)+(lift t).adjoint (Q y))
  let V := Ri ∘ Q
  have hβ : β≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have hcol : b=column (scaledReduction ζ θ) s p :=
    (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp θ).2.1
  have hζ : (H ▸ ζθ : Reduction C.p (h+1))=scaledReduction ζ θ := by
    exact V0808GainStarHeightCast.round H (scaledReduction ζ θ)
  have hIso : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X := by
    rw [hcol]
    exact VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) C.p1 _ hs hp
  have hkEq : k=(fun x=>f x/stdDensity x) := hEq
  have hRaw : RatioTwo (raw k b) := by
    rw [hkEq]
    exact V0808StarCompactGainInputs.raw_ratio f hf b hIso
  obtain ⟨_hL,hz,_hQ,_hW,hU,_hRW,hV⟩ :=
    V0808GainPairedSignedMoment.jets (prior C) (by norm_num : 0<r)
      (lift c).adjoint E hE hIP hI k hk hK b t hIso hRaw p hβ R Ri
  have hRawMom := V0808StarCompactGainInputs.raw_moment Λ
    (phaseLaw_hasMoment C.frame h ξ history (step+1)).2 k hk hK b hIso β hLaw
  let μ := vol d (M C.p h)
  let : μ.IsAddHaarMeasure := by unfold μ vol; infer_instance
  have hMap : (densityLaw μ (raw k b)).map E=densityLaw μ (obs E (raw k b)) :=
    (VisitFullArrayChart.positive_C2_density_of_chart μ E hE.smooth hI (raw k b)
      hRaw.smooth hRaw.pos).1
  obtain ⟨hObs,_hS,_hT⟩ := V0808GainNativeHaarOrigin.finite C.frame h hξ history step C.p1 ζθ H
    hs hp E hE.smooth hI hE.price hIP
  have hLaw' : Γ=(densityLaw μ (raw k b)).map E := by
    change Γ=densityLaw μ (obs E (raw k (column (H ▸ ζθ : Reduction C.p (h+1)) s p))) at hObs
    rw [hζ,←hcol] at hObs
    exact hObs.trans hMap.symm
  have hΓ : HasMoment Γ := by
    obtain ⟨_,_,he⟩ := hE.price
    rw [hLaw']
    exact map_lipschitz he.lip hRawMom
  let : IsFiniteMeasure Γ := VisitNativeObservedMoment.finite_of_moment hΓ
  have hu : MemLp U 2 Γ := jet_mem C Γ hΓ hU
  have hv : MemLp V 2 Γ := jet_mem C Γ hΓ hV
  let re := rejoin (d:=d) (j C)
  have hm : Measurable re := rejoin_measurable (j C)
  have hr : Continuous re :=
    (filled_cont (j C)).comp ((continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd)
  have hRep : HΓ.map re=Γ := by
    change (Γ.map (side ∘ split (j C))).map re=Γ
    rw [Measure.map_map hm (side_measurable.comp (split_cont _).measurable),
      show re ∘ (side ∘ split (j C))=(_root_.id : S C→S C) from
        funext (rejoin_side_split _),Measure.map_id]
  have hψ₁ : ψ₁ C E c ζ θ k s p=U ∘ re := by
    funext w
    exact (held C H E c hStar hE.smooth hI hX hS hShift ζ θ k hk hK hs hp w).1
  have hψ₂ : ψ₂ C E c ζ θ k s p=V ∘ re := by
    funext w
    exact (held C H E c hStar hE.smooth hI hX hS hShift ζ θ k hk hK hs hp w).2.1
  let base := observedMark k p b E
  have hBase : MemLp base 2 Γ := jet_mem C Γ hΓ hz
  have hψ₀ : ψ₀ C E ζ θ k s p=base ∘ re := by
    unfold ψ₀ base
    (rw [hcol]; rfl)
  rw [hψ₁,hψ₂,hψ₀]
  refine ⟨hU.smooth.continuous.comp hr,hV.smooth.continuous.comp hr,?_,?_,hz.smooth.continuous.comp hr,?_⟩
  · rw [←hRep] at hu
    exact (memLp_map_measure_iff hU.smooth.continuous.aestronglyMeasurable hm.aemeasurable).1 hu
  · rw [←hRep] at hv
    exact (memLp_map_measure_iff hV.smooth.continuous.aestronglyMeasurable hm.aemeasurable).1 hv
  · rw [←hRep] at hBase
    exact (memLp_map_measure_iff hz.smooth.continuous.aestronglyMeasurable hm.aemeasurable).1 hBase

/-- Both held marks are integrable on the exact canonical upper family
and on almost every retained-side section, with no independent choice of
prior, row mass, high kernel, or integrability premise. The conditional
law is the same one used to build `StarRegularFrames.fixed`. -/
theorem onCanonical (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let η := physicalCoeffs (scaledReduction ζ θ) s
    let j₀ := j C
    ∃ (f₁ : S C→ℝ) (ν : Measure (S C)),
      (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ ∧ TameRatio f₁ 1 ∧
      ∃ (hν : IsProbabilityMeasure ν) (hQ : IsMarkovKernel (canonicalSpare j₀ f₁)),
      letI := hν
      letI := hQ
      let R := retainedSwap ν
      letI := retainedSwap_prob ν
      let Q := sideSpareKernel (canonicalSpare j₀ f₁)
      letI := sideSpareKernel_markov (canonicalSpare j₀ f₁)
      ∀p≥10,
        let β := absoluteGain (∑i,(η i)^2) p
        let Γ := observed Λ ζθ s p H E
        let K := R.condKernel ⊗ₖ observeKernel Q β
        let hi := R.fst ⊗ₘ K
        let F₁ := ψ₁ C E c ζ θ (k p) s p
        let F₂ := ψ₂ C E c ζ θ (k p) s p
        let base := ψ₀ C E ζ θ (k p) s p
        Γ.map (side ∘ split j₀)=hi ∧ Continuous F₁ ∧ Continuous F₂ ∧
        MemLp F₁ 2 hi ∧ MemLp F₂ 2 hi ∧ Continuous base ∧ MemLp base 2 hi ∧
        ∀ᵐ a ∂R.fst,
          let νa := R.condKernel a
          let κ := (canonicalSpare j₀ f₁).comap (fun x : X=>(x,a))
            (measurable_id.prodMk measurable_const)
          let high := νa ⊗ₘ observeKernel κ β
          MemLp (fun z=>F₁ (a,z)) 2 high ∧ MemLp (fun z=>F₂ (a,z)) 2 high ∧
          MemLp (fun z=>base (a,z)) 2 high := by
  intro Λ ℓ P k ζθ η j₀
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let ζ₀ : Reduction C.p C.H := H.symm ▸ ζ
  have hUni : (H ▸ uniform ζ₀ θ : Reduction C.p (h+1))=scaledReduction ζ θ :=
    cast_uniform C H ζ θ
  have hhUni : uniform ζ₀ θ=ζθ := by
    exact V0808GainStarHeightCast.uniform_eq H ζ θ
  obtain ⟨f₁,ν,hUnit,hT,hν,hQ,hBoth⟩ :=
    V0808GainStarUpperPair.actual C H E c hStar hξ history step ζ₀ θ hs
  have hUnit' : (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ := by
    simpa only [hUni] using hUnit
  let : IsProbabilityMeasure ν := hν
  let : IsMarkovKernel (canonicalSpare j₀ f₁) := hQ
  refine ⟨f₁,ν,hUnit',hT,hν,hQ,?_⟩
  intro R Q p hp β Γ K hi F₁ F₂ base
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel Q := sideSpareKernel_markov (canonicalSpare j₀ f₁)
  let : IsMarkovKernel (observeKernel Q β) := observeKernel_markov Q β
  let : IsMarkovKernel K := by unfold K; infer_instance
  obtain ⟨hComp,_hCost⟩ := hBoth p hp
  have hLaw : Γ.map (side ∘ split j₀)=hi := by
    change (observed Λ (uniform ζ₀ θ) s p H E).map (side ∘ split j₀)=
      R.fst ⊗ₘ (R.condKernel ⊗ₖ observeKernel Q (absoluteGain
        (∑i,(physicalCoeffs (H ▸ uniform ζ₀ θ : Reduction C.p (h+1)) s i)^2) p)) at hComp
    rw [hUni,hhUni] at hComp
    exact hComp
  obtain ⟨hC₁,hC₂,hM₁,hM₂,hCB,hMB⟩ := high C H E c hStar hξ history step ζ θ hs hp
  change Continuous F₁ at hC₁
  change Continuous F₂ at hC₂
  change MemLp F₁ 2 (Γ.map (side ∘ split j₀)) at hM₁
  change MemLp F₂ 2 (Γ.map (side ∘ split j₀)) at hM₂
  change Continuous base at hCB
  change MemLp base 2 (Γ.map (side ∘ split j₀)) at hMB
  rw [hLaw] at hM₁ hM₂ hMB
  have hI₁ := (memLp_two_iff_integrable_sq_norm hC₁.aestronglyMeasurable).1 hM₁
  have hI₂ := (memLp_two_iff_integrable_sq_norm hC₂.aestronglyMeasurable).1 hM₂
  have hA₁ := (Measure.integrable_compProd_iff hI₁.aestronglyMeasurable).1 hI₁
  have hA₂ := (Measure.integrable_compProd_iff hI₂.aestronglyMeasurable).1 hI₂
  have hIB := (memLp_two_iff_integrable_sq_norm hCB.aestronglyMeasurable).1 hMB
  have hAB := (Measure.integrable_compProd_iff hIB.aestronglyMeasurable).1 hIB
  refine ⟨hLaw,hC₁,hC₂,hM₁,hM₂,hCB,hMB,?_⟩
  filter_upwards [hA₁.1,hA₂.1,hAB.1] with a hF₁ hF₂ hBase
  intro νa κ high₀
  have hK : K a=high₀ := by
    change (R.condKernel ⊗ₖ observeKernel Q β) a=_
    (rw [V0808GainConditionalHaar.KernelSection.compProd_section,
      V0808GainUpperSideThinVersion.observe_section]; rfl)
  have hm₁ : AEStronglyMeasurable (fun z=>F₁ (a,z)) high₀ :=
    (hC₁.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable (fun z=>F₂ (a,z)) high₀ :=
    (hC₂.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hmB : AEStronglyMeasurable (fun z=>base (a,z)) high₀ :=
    (hCB.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  exact ⟨(memLp_two_iff_integrable_sq_norm hm₁).2 (hK ▸ hF₁),
    (memLp_two_iff_integrable_sq_norm hm₂).2 (hK ▸ hF₂),
    (memLp_two_iff_integrable_sq_norm hmB).2 (hK ▸ hBase)⟩

end
end ColdStartV13.V0808GainStarHeldWitness
#assert_standard_axioms ColdStartV13.V0808GainStarHeldWitness.held
#assert_standard_axioms ColdStartV13.V0808GainStarHeldWitness.high
#assert_standard_axioms ColdStartV13.V0808GainStarHeldWitness.onCanonical
#print axioms ColdStartV13.V0808GainStarHeldWitness.onCanonical
