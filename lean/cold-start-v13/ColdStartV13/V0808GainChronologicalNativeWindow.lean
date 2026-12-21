import ColdStartV13.V0808GainChronologicalFieldBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806FixedFourth
import ColdStartV13.V0808GainChronologicalHighBillRead
import ColdStartV13.V0808GainChronologicalHighScoreRead
import ColdStartV13.V0808GainChronologicalPayIntegrable
import ColdStartV13.V0808GainChronologicalUpperBills
import ColdStartV13.V0808GainChronologicalB2Finite
import ColdStartV13.V0808GainChronologicalErrorPrice

/-! Price the actual chronological signed mixed window using the one
same-side high law. The clock is charged to the high score, not the
two projected marks. The upper bracket contains the true static table
and one held B2, with the unchanged ten-ninths spare factor. -/
namespace ColdStartV13.V0808GainChronologicalNativeWindow
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek Slots pack_fill)
open VisitNativeTraceReinsertion (chart)
open VisitTriangularTrace (Tape)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitTerminalAllNodeFiniteJets (FiniteJet)
open VisitFiniteGaussianProjection (TameRatio)
open VisitNativeTranslatedReference (ref ratio_jets)
open VisitStackOriginalWeightedScore (dx)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitNativeBracketNormalization (fibreMap)
open VisitPositionMixedScore (momScore)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralMixedNormalize (price)
open VisitMatrixEntropyEndpoints (dimension)
open VisitNativeAugmentedTest (intoN)
open VisitGramGeometry (hsSq)
open VisitActualMatrixAdjoint (std)
open VisitPostChartFourthTransport (fourth)
open VisitSparePhysical (precisionGain)
open VisitPrecisionAverage (endPoint)
open ComparisonPhysicalDraws (readBlock)
open V0808GainNativeSplitOrigin.Split (contraction lawSource lawSource_prob)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable)
open V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open V0808GainUpperSideThinLog (sidePotential conditionalLog)
open V0808GainSameSideRegular (frame)
open V0808GainChronologicalHighKernel (high rejoined)
open V0808GainChronologicalRegularLog (logAt PointJets)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808GainChronologicalMixedWindowRead (payOne payTwo)
open V0808GainNativeWindowB2Charge (fixedArray)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainNativePairedWindow (markEnergy scoreEnergy)
open V0808GainChronologicalMixedWindowActual (HighBill)
open V0808GainB2Pointwise (Certificate)
open V0808GainB2IntegratedGeometry (compact_spare spare)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808PaidGainHessian (prior root root_geometry)
open V0808OldPositionFisher (potential)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open scoped ContDiff ENNReal BigOperators Gradient
noncomputable section
set_option maxHeartbeats 11000000

private theorem measurable_unit_slice {U₀ V₀ : Type*} [MeasurableSpace U₀]
    [MeasurableSpace V₀] (f : U₀ → V₀)
    (hf : Measurable (fun z : Unit × U₀ => f z.2)) : Measurable f :=
  Measurable.comp (g := fun z : Unit × U₀ => f z.2) (f := @Prod.mk Unit U₀ ())
    hf (measurable_prodMk_left (x := ()))

private theorem fibre_rejoin {d n : ℕ} (j : Fin n)
    (q : ArraySpace n d×(Space d×Space d)) : fibreMap j q.1 q.2=rejoin j q := by
  cases q
  rfl

private theorem scaled_square_bound (τ ε : ℝ) (X R B I Δ : ℝ≥0∞)
    (hτ : τ^2≤1) (hε : 0≤ε) (hX : X≠⊤) (hR : R≠⊤) (hB : B≠⊤)
    (hI : I≠⊤) (hΔ : Δ≠⊤) (hPos : X≤2*(I+Δ)) :
    τ^2*((2*X+2*R+B).toReal+ε)≤
      (4*(I+Δ)+2*(ENNReal.ofReal (τ^2)*R)+ENNReal.ofReal (τ^2)*B+ENNReal.ofReal ε).toReal := by
  let J := I+Δ
  let c := ENNReal.ofReal (τ^2)
  let G := 4*J+2*(c*R)+c*B+ENNReal.ofReal ε
  change τ^2*((2*X+2*R+B).toReal+ε)≤G.toReal
  have hJ : J≠⊤ := ENNReal.add_ne_top.mpr ⟨hI,hΔ⟩
  have hc : c≠⊤ := ENNReal.ofReal_ne_top
  have h2 : (2:ℝ≥0∞)≠⊤ := by norm_num
  have h4 : (4:ℝ≥0∞)≠⊤ := by norm_num
  have h2X : 2*X≠⊤ := ENNReal.mul_ne_top h2 hX
  have h2R : 2*R≠⊤ := ENNReal.mul_ne_top h2 hR
  have h4J : 4*J≠⊤ := ENNReal.mul_ne_top h4 hJ
  have h2cR : 2*(c*R)≠⊤ := ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top hc hR)
  have hcB : c*B≠⊤ := ENNReal.mul_ne_top hc hB
  have hXRB : 2*X+2*R+B≠⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h2X,h2R⟩,hB⟩
  have hG : G≠⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨h4J,h2cR⟩,hcB⟩,ENNReal.ofReal_ne_top⟩
  have hC : c≤1 := ENNReal.ofReal_le_one.mpr hτ
  have hCX : c*(2*X)≤4*J := calc
    _ ≤ 1*(2*X) := mul_le_mul' hC le_rfl
    _ = 2*X := one_mul _
    _ ≤ 2*(2*J) := mul_le_mul' le_rfl hPos
    _ = 4*J := by ring
  have hCε : c*ENNReal.ofReal ε≤ENNReal.ofReal ε :=
    (mul_le_mul' hC le_rfl).trans_eq (one_mul _)
  have hScale : c*(2*X+2*R+B+ENNReal.ofReal ε)≤G := calc
    _ = c*(2*X)+2*(c*R)+c*B+c*ENNReal.ofReal ε := by
      simp only [mul_add]
      rw [←mul_assoc c 2 R,mul_comm c 2,mul_assoc 2 c R]
    _ ≤ _ := add_le_add (add_le_add (add_le_add hCX le_rfl) le_rfl) hCε
  have hh := ENNReal.toReal_mono hG hScale
  simpa only [c,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg τ),
    ENNReal.toReal_add hXRB ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε] using hh

theorem actual :
    ∃ K : ℕ,∀ {d h : ℕ},∀ (C : Data d) (H : C.H=h+1) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (ζ : Reduction C.p C.H) (u : Fin (Total C.p (h+1))→ℝ)
    {s r a v τ t : ℝ} (hs : s∈Icc 0 (1/16)) (hr : 0<r) (hr₁ : r≤1)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hτ₀ : 0≤τ) (hτ : τ^2≤1)
    (ht : t∈Icc 0 (1/2)) (cl : C.ClockChoice) (hd : 0<dimension (Fin d))
    (hdL : Real.log (dimension (Fin d))≤(C.L:ℝ)) (hV : v≤100*(C.L:ℝ)+13)
    (D : (ArraySpace (M C.p h) d)→L[ℝ](Space d)) (hD : ∀x,D (atom (Fin.last ((physicalCount C.p h+size C.p h))) x).2=0)
    {m : ℕ} (book : Slots (M C.p h) m) (hbook : book.rows.Nodup) (hoff : Fin.last ((physicalCount C.p h+size C.p h))∉book.rows)
    (e : Tape (Space d) m≃Tape (Space d) m) (he : ContDiff ℝ 3 e) (hei : ContDiff ℝ 3 e.symm),
    let E := chart book hbook e
    (∀y,(E y).1=y.1) → PricedThird E → Priced E.symm →
    (∀j,FiniteJet j (E:(State d (M C.p h))→(State d (M C.p h))) ∧ FiniteJet j (E.symm:(State d (M C.p h))→(State d (M C.p h)))) →
    V0808GainChronologicalMultiplierCap.Contract C E →
    V0806FixedFourth.ChartPrice C E → Certificate C H E → (∑i,(testedVector C u i)^2≤4) →
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let k := oldLikelihood C h ξ history step
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let b := column ζ₀ s v
    let w := direction ζ₀ u s v
    let Γ := observed Λ ζ s v H E
    let F₁ := firstMark (prior C) (r^2) D E (k v) b w v
    let F₂ := secondMark (prior C) (r^2) D E (radial C).symm.toContinuousLinearMap (k v) b
    let F := ∫⁻y,ENNReal.ofReal (‖F₁ y‖^2+‖F₂ y‖^2) ∂Γ
    let Δ := V0808GainChronologicalDefectPaid.profile C H Λ ζ E D (r^2) k s v
    let R := ENNReal.ofReal (τ^2)*V0808GainChronologicalSelectedStatic.profile C H Λ ζ E D r hr k s v
    let W := ∫⁻y,V0808GainChronologicalLengthB2.high C H E ζ (fun _=>u) k τ s v y ∂Γ
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (potential C) (step+1) (pastLengths (step+1) history))
    let ε := (2:ℝ)^(-4*(C.L:ℝ))
    let G := 4*(I+Δ)+2*R+W+ENNReal.ofReal ε
    let Φ := fun p=>
      let q := max 10 p
      let b := column ζ₀ s q
      let w := direction ζ₀ u s q
      let O₁ := payOne (prior C) (r^2) D E (Fin.last ((physicalCount C.p h+size C.p h))) (k q) b w q
      let O₂ := payTwo (prior C) (r^2) D E (radial C).toContinuousLinearMap
        (radial C).symm.toContinuousLinearMap (Fin.last ((physicalCount C.p h+size C.p h))) (k q) b w q
      ∫y,O₁ y+O₂ y ∂observed Λ ζ s q H E
    F≠⊤ → Δ≠⊤ →
    IntegrableOn (fun p=>τ*Φ p) (Icc a (a+1)) ∧
      (∫p in Icc a (a+1),|τ*Φ p|)≤
        ((10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ))*√F.toReal*√G.toReal := by
  obtain ⟨K,h4⟩ := V0806FixedFourth.of_price
  refine ⟨K,?_⟩
  intro d h C H history step ν _ ζ u s r a₀ v τ t hs hr hr₁ ha hv hτ₀ hτ ht cl hd hdL hV
    D hD m book hbook hoff e he hei E hX hP hIP hJet hContract hChart hCert hMass
    ξ Λ hKL k ζ₀ b w Γ f₁ f₂ F Δ R W I ε G Φ hF hΔ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let j := Fin.last ((physicalCount C.p h+size C.p h))
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hv₀ : 10≤v := by linarith [hv.1]
  have hL₀ : (1:ℝ)≤C.L := by exact_mod_cast C.pars.2.2
  have hE : ContDiff ℝ 3 E := hP.smooth
  have hI : ContDiff ℝ 3 E.symm := (hJet 0).2.1.of_le (by simp)
  obtain ⟨hSp,hShift⟩ := V0808GainNativeSpareShift.chart_spare book hbook e j hoff
  obtain ⟨mk,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ history step
  obtain ⟨hkS,hkP,hLaw⟩ := hk v hv₀
  let g := obs E (raw (k v) b)
  obtain ⟨_,hgP,hg₀,hTame,_,_⟩ := V0806FixedLengthRegularity.actual C H history (step+1) ζ hs hv₀
    E hJet (k v) hkS hkP hLaw
  have hg : ContDiff ℝ 2 g := hg₀.of_le (by simp)
  obtain ⟨hGC,C₀,_,b₀,_,_,hC₀,_,hb₀,_,_,hTop,_,_⟩ := hTame
  have hFourth := (h4 C H E hChart history (step+1) ζ hs hv₀ (k v) hkS hkP hLaw).2
  have hPow : ((C.L*K:ℕ):ℝ) = (C.L:ℝ)*(K:ℝ) := by exact_mod_cast (show C.L*K=C.L*K from rfl)
  have hFourth' : fourth Γ g≤ENNReal.ofReal ((2:ℝ)^((C.L:ℝ)*(K:ℝ))) := by
    rw [←hPow,Real.rpow_natCast]
    exact hFourth
  let L := fun y=>Real.log (g y/ref (prior C) (r^2) D y)
  have hLC : ContDiff ℝ 2 L := (ratio_jets (prior C) (sq_pos_of_pos hr) D g hg hgP).1
  let U := fun y : (State d (M C.p h))=>‖dx (fderiv ℝ L y)‖^2
  let V := fun y : (State d (M C.p h))=>‖root C r hr (y.1+D y.2) (spare C ζ s v • observedMark (k v) v b E y)‖^2
  let Z := fun y=>spare C ζ s v • observedMark (k v) v b E y
  let W₀ := fun y=>hsSq (std (I:=Fin d))
    (fderiv ℝ (fun x=>fixedMultiplier E (radial C).toContinuousLinearMap
      (fixedArray j y) (testedVector C u) x (Z y)) y.1)
  let fM₁ := fun y=>‖f₁ y‖^2
  let fM₂ := fun y=>‖f₂ y‖^2
  let X₀ := ∫⁻y,ENNReal.ofReal (U y) ∂Γ
  let R₀ := ∫⁻y,ENNReal.ofReal (V y) ∂Γ
  let B₂ := ∫⁻y,ENNReal.ofReal (W₀ y) ∂Γ
  obtain ⟨_,mU,mV,mB₂⟩ := V0808GainChronologicalHighScoreBorel.actual C H Λ ζ
    (fun _ : Unit=>s) (fun _=>v) measurable_const measurable_const
    (fun _=>u) (fun _=>measurable_const) hr hr₁ D E hE hI k mk hk
  let evalU : (State d (M C.p h))→Unit×(State d (M C.p h)) := fun y=>((),y)
  have meval : Measurable evalU := measurable_const.prodMk measurable_id
  have hSpare : precisionGain v*b j=spare C ζ s v := compact_spare C.p1 ζ H hs hv₀
  have hSpare' : precisionGain v*column (H ▸ ζ : Reduction C.p (h+1)) s v
      (Fin.last (physicalCount C.p h+size C.p h))=spare C ζ s v := hSpare
  have mU₀ : Measurable U := by
    apply measurable_unit_slice
    simpa only [U,L,g,b,ζ₀,VisitTerminalCharts.clip_eq hs,max_eq_right hv₀] using mU
  have mV₀ : Measurable V := by
    apply measurable_unit_slice
    simpa only [V,b,ζ₀,VisitTerminalCharts.clip_eq hs,max_eq_right hv₀,hSpare'] using mV
  have mW₀ : Measurable W₀ := by
    apply measurable_unit_slice
    simpa only [W₀,Z,b,ζ₀,j,VisitTerminalCharts.clip_eq hs,max_eq_right hv₀,hSpare'] using mB₂
  obtain ⟨mf₁,mf₂,_,_,_⟩ := V0808GainChronologicalFieldBorel.measured (prior C) (sq_pos_of_pos hr)
    D E hE hI (radial C).toContinuousLinearMap (radial C).symm.toContinuousLinearMap j k mk
    (fun p hp=>⟨(hk p hp).1,(hk p hp).2.1⟩)
    (fun _ : Unit=>v) measurable_const (fun _=>hv₀) (fun _=>precisionGain v) measurable_const
    (fun _=>b) (fun _=>w) (fun _=>measurable_const) (fun _=>measurable_const)
  have mM₁ : Measurable fM₁ := (mf₁.comp meval).norm.pow_const 2
  have mM₂ : Measurable fM₂ := (mf₂.comp meval).norm.pow_const 2
  have hM₁ : (∫⁻ y,ENNReal.ofReal (fM₁ y) ∂Γ)≠⊤ :=
    ne_top_of_le_ne_top hF (lintegral_mono (fun _=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))))
  have hM₂ : (∫⁻ y,ENNReal.ofReal (fM₂ y) ∂Γ)≠⊤ :=
    ne_top_of_le_ne_top hF (lintegral_mono (fun _=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))))
  have hPos : X₀≤2*(I+Δ) := V0808GainChronologicalUpperPosition.fixed C H history step hξ ζ hs hv₀ D E
    hE.continuous hI.continuous
  have hX₀ : X₀≠⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hΔ⟩)) hPos
  have hR₀ : R₀≠⊤ := by
    have h := V0808GainChronologicalSelectedStatic.terminal C H Λ ν hKL ζ E hE.continuous hI.continuous
      D hr hr₁ k hk hs hv₀ (τ:=1) (by norm_num)
    have h' : R₀≤ENNReal.ofReal C.a*(ENNReal.ofReal (3*v)*Data.excess Λ ν) := by
      change V0808GainChronologicalSelectedStatic.profile C H Λ ζ E D r hr k s v≤_
      simpa only [one_pow,ENNReal.ofReal_one,one_mul] using h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) h'
  have hB₂' (x : ℝ) : (∫⁻y,V0808GainChronologicalLengthB2.high C H E ζ (fun _=>u) k x s v y ∂Γ)=
      ENNReal.ofReal (x^2)*B₂ := by
    change (∫⁻ y,ENNReal.ofReal (x^2*W₀ y) ∂Γ)=_
    simp_rw [ENNReal.ofReal_mul (sq_nonneg x)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hB₂ : B₂≠⊤ := by
    have hf := V0808GainChronologicalB2Finite.actual C H E hE hI hX hCert hShift ht
      (τ:=1) (by norm_num) cl Λ ν hKL ζ (fun _=>u) k hk hs hv₀ hMass
    rw [hB₂',one_pow,ENNReal.ofReal_one,one_mul] at hf
    exact hf
  let η := physicalCoeffs ζ₀ s
  let c := ∑i,(η i)^2
  let ρ := Λ.map Prod.swap
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let M₀ := lawSource id η E ρ (stdGaussian ((ArraySpace (M C.p h) d)))
  let : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hE.continuous ρ _
  let N₀ := retainedSwap M₀.fst
  let : IsProbabilityMeasure N₀ := retainedSwap_prob M₀.fst
  let μ := N₀.fst
  obtain ⟨f,hQ,hPrior,hReg⟩ := V0808GainChronologicalSideFrames.withLowerReads C H history step ζ u
    hs hr hr₁ ha hv D hD book hbook hoff e he hei hX hP.price hIP hJet hContract hMass
  let : IsMarkovKernel (canonicalSpare j f) := hQ
  let Hi := high M₀.fst (canonicalSpare j f) c v
  let T := μ ⊗ₘ Hi
  let J := fun a=>sidePotential (prior C) (r^2) D a
  let hJ := fun a=>(V0808GainSideAnalytic.reference C hr hr₁ D a).1.of_le (by norm_num : (2:ℕ∞ω)≤4)
  let mark1 := fun a p z=>let q := max 10 p
    firstMark (prior C) (r^2) D E (k q) (column ζ₀ s q) (direction ζ₀ u s q) q (fibreMap j a z)
  let mark2 := fun a p z=>let q := max 10 p
    secondMark (prior C) (r^2) D E (radial C).symm.toContinuousLinearMap (k q) (column ζ₀ s q) (fibreMap j a z)
  let F₁ := fun a=>frame c v j a f (N₀.condKernel a) (J a) (hJ a) (fun _=>ContinuousLinearMap.id ℝ (Space d)) (mark1 a v) (mark1 a)
  let F₂ := fun a=>frame c v j a f (N₀.condKernel a) (J a) (hJ a)
    (intoN (fixedMultiplier E (radial C).toContinuousLinearMap a (testedVector C u))) (mark2 a v) (mark2 a)
  have hΓ : T.map (rejoin j)=Γ :=
    rejoined Λ C.p1 ζ H hs hv₀ E hE.continuous hI.continuous hSp hShift (canonicalSpare j f) hPrior
  have hS : ∀ᵐ a ∂μ,Regular (F₁ a) a₀ v (1/8) (1/2) ∧ Regular (F₂ a) a₀ v (1/8) (1/2) ∧
      readBlock j a=0 ∧ ∀p≥10,let U := logAt c f j a (J a) p
          PointJets (J a) U ∧ (∀q,momScore U q=(precisionGain p*column ζ₀ s p j) •
            observedMark (k p) p (column ζ₀ s p) E (fibreMap j a q)) ∧
          U=conditionalLog (prior C) (r^2) D j a (obs E (raw (k p) (column ζ₀ s p)))
            (sideTotal j a (obs E (raw (k p) (column ζ₀ s p)))) := by
    exact hReg.mono (fun a hh=>hh.2.2)
  have hUpper (x : (ArraySpace (M C.p h) d)) (p : ℝ) (hp : 10≤p) :
      Function.uncurry ((F₁ x).upper p)=logAt c f j x (J x) p := by
    have hgain : (F₁ x).gain p=VisitMomentumRegression.absoluteGain c p := by
      change VisitMomentumRegression.absoluteGain c (max 10 p)=_
      rw [max_eq_right hp]
    change Function.uncurry (VisitRetainedLikelihoodBridge.relativeJointLog
      (F₁ x).κ (F₁ x).A ((F₁ x).gain p))=_
    calc
      _=Function.uncurry (VisitRetainedLikelihoodBridge.relativeJointLog
        (F₁ x).κ (F₁ x).A (VisitMomentumRegression.absoluteGain c p)) :=
        congrArg (fun a=>Function.uncurry
          (VisitRetainedLikelihoodBridge.relativeJointLog (F₁ x).κ (F₁ x).A a)) hgain
      _=_ := rfl
  have hUpper₂ (x : (ArraySpace (M C.p h) d)) (p : ℝ) :
      Function.uncurry ((F₂ x).upper p)=Function.uncurry ((F₁ x).upper p) := rfl
  have hS' : ∀ᵐ q : (ArraySpace (M C.p h) d)×(Space d×Space d) ∂T,
      Differentiable ℝ (Function.uncurry ((F₁ q.1).upper v)) ∧ 0<sideTotal j q.1 g ∧
      (∀z,Function.uncurry ((F₁ q.1).upper v) z=
         Real.log ((g (fibreMap j q.1 z)/sideTotal j q.1 g)/(Real.exp (-(J q.1) z.1)*VisitComplementDensity.stdDensity z.2))) ∧
      (F₁ q.1).pos v q.2=dx (fderiv ℝ L (rejoin j q)) ∧
      (F₂ q.1).pos v q.2=dx (fderiv ℝ L (rejoin j q)) ∧
      ‖(F₁ q.1).weighted v q.2‖^2=V (rejoin j q) ∧
      ‖(F₂ q.1).weighted v q.2‖^2=V (rejoin j q)+W₀ (rejoin j q) := by
    let read := fun x : ArraySpace (M C.p h) d=>
      readBlock j x=0 ∧ ∀p≥10,let U := logAt c f j x (J x) p
        PointJets (J x) U ∧ (∀z,momScore U z=(precisionGain p*column ζ₀ s p j) •
          observedMark (k p) p (column ζ₀ s p) E (fibreMap j x z)) ∧
        U=conditionalLog (prior C) (r^2) D j x (obs E (raw (k p) (column ζ₀ s p)))
          (sideTotal j x (obs E (raw (k p) (column ζ₀ s p))))
    have hmap : ∀ᵐ x ∂T.fst,read x := by
      rw [show T.fst=μ from Measure.fst_compProd μ Hi]
      exact hS.mono (fun _ hh=>hh.2.2)
    have hLift : ∀ᵐ q : (ArraySpace (M C.p h) d)×(Space d×Space d) ∂T,read q.1 :=
      ae_of_ae_map (f:=Prod.fst) (p:=read) measurable_fst.aemeasurable hmap
    filter_upwards [hLift] with q hq
    obtain ⟨hA,hMom,hLog⟩ := hq.2 v hv₀
    have iU : Differentiable ℝ (Function.uncurry ((F₁ q.1).upper v)) :=
      (hUpper q.1 v hv₀).symm ▸ hA.1.differentiable (by norm_num)
    have hL' : Function.uncurry ((F₁ q.1).upper v)=conditionalLog (prior C) (r^2) D j q.1 g (sideTotal j q.1 g) :=
      (hUpper q.1 v hv₀).trans hLog
    have hM' := sideTotal_pos j q.1 g hGC.continuous hgP hC₀ hb₀ hTop
    refine ⟨iU,hM',fun z=>congrFun hL' z,?_⟩
    have hMom' : ∀z,momScore (Function.uncurry ((F₁ q.1).upper v)) z=
        (precisionGain v*b j) • observedMark (k v) v b E (fibreMap j q.1 z) := by
      rw [hUpper q.1 v hv₀]
      exact hMom
    have hComponents := V0808GainChronologicalHighScoreRead.components (h:=h) C ζ₀ u s v hr hr₁ D E hE hI hD
      (k v) g hgP q.1 hq.1 hM' (F₁ q.1) (F₂ q.1) (hLC.differentiable (by norm_num))
      iU hL' rfl rfl rfl rfl rfl rfl rfl hMom' q.2
    have hsp : precisionGain v*column ζ₀ s v (Fin.last (physicalCount C.p h+size C.p h))=
        spare C ζ s v := hSpare
    simpa only [V,W₀,Z,L,b,j,hsp,fibre_rejoin] using hComponents
  have eM₁ : (fun q : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(F₁ q.1).ψ q.2‖^2)=ᵐ[T] fM₁ ∘ rejoin j :=
    ae_of_all _ (fun q=>by
      change ‖mark1 q.1 v q.2‖^2=fM₁ (rejoin j q)
      simp only [mark1,fM₁,f₁,b,w,max_eq_right hv₀,fibre_rejoin])
  have eM₂ : (fun q : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(F₂ q.1).ψ q.2‖^2)=ᵐ[T] fM₂ ∘ rejoin j :=
    ae_of_all _ (fun q=>by
      change ‖mark2 q.1 v q.2‖^2=fM₂ (rejoin j q)
      simp only [mark2,fM₂,f₂,b,max_eq_right hv₀,fibre_rejoin])
  have eU₁ : (fun q : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(F₁ q.1).pos v q.2‖^2)=ᵐ[T] U ∘ rejoin j :=
    hS'.mono (fun _ hh=>congrArg (fun x : (Space d)=>‖x‖^2) hh.2.2.2.1)
  have eU₂ : (fun q : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(F₂ q.1).pos v q.2‖^2)=ᵐ[T] U ∘ rejoin j :=
    hS'.mono (fun _ hh=>congrArg (fun x : (Space d)=>‖x‖^2) hh.2.2.2.2.1)
  have eV₁ : (fun q : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(F₁ q.1).weighted v q.2‖^2)=ᵐ[T] V ∘ rejoin j :=
    hS'.mono (fun _ hh=>hh.2.2.2.2.2.1)
  have eV₂ : (fun q : (ArraySpace (M C.p h) d)×(Space d×Space d)=>‖(F₂ q.1).weighted v q.2‖^2)=ᵐ[T] (fun y=>V y+W₀ y) ∘ rejoin j :=
    hS'.mono (fun _ hh=>hh.2.2.2.2.2.2)
  have hWB : (∫⁻y,ENNReal.ofReal (V y+W₀ y) ∂Γ)=R₀+B₂ := by
    calc
      _=∫⁻y,ENNReal.ofReal (V y)+ENNReal.ofReal (W₀ y) ∂Γ := by
        apply lintegral_congr
        intro y
        have hV₀ : 0≤V y := sq_nonneg _
        have hW₀ : 0≤W₀ y := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
        exact ENNReal.ofReal_add hV₀ hW₀
      _=_ := lintegral_add_right _ mW₀.ennreal_ofReal
  obtain ⟨i₁,hA₁,hB₁⟩ := V0808GainChronologicalHighBillRead.actual μ Hi F₁ v K C.L j Γ hΓ g hg hgP
    hFourth' (hS'.mono (fun _ hh=>⟨hh.1,hh.2.1,hh.2.2.1⟩)) fM₁ U V mM₁ mU₀ mV₀
    (fun _=>sq_nonneg _) (fun _=>sq_nonneg _) (fun _=>sq_nonneg _) hM₁ hX₀ hR₀ eM₁ eU₁ eV₁
  obtain ⟨i₂,hA₂,hB₂energy⟩ := V0808GainChronologicalHighBillRead.actual μ Hi F₂ v K C.L j Γ hΓ g hg hgP
    hFourth' (hS'.mono (fun q hh=>by rw [hUpper₂];exact ⟨hh.1,hh.2.1,hh.2.2.1⟩))
    fM₂ U (fun y=>V y+W₀ y) mM₂ mU₀ (mV₀.add mW₀)
    (fun _=>sq_nonneg _) (fun _=>sq_nonneg _) (fun _=>add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg (fun _ _=>sq_nonneg _))) hM₂ hX₀
    (hWB.symm ▸ ENNReal.add_ne_top.mpr ⟨hR₀,hB₂⟩) eM₂ eU₂ eV₂
  have hReg' : ∀ᵐ a ∂μ,Regular (F₁ a) a₀ v (1/8) (1/2) ∧ Regular (F₂ a) a₀ v (1/8) (1/2) ∧
      ∀p∈Icc a₀ (a₀+1),
        let Lp := logAt c f j a (J a) p
        ContDiff ℝ 2 Lp ∧ ∀z,momScore Lp z=(VisitSparePhysical.precisionGain (max 10 p)*
            column ζ₀ s (max 10 p) j) • observedMark (k p) p (column ζ₀ s p) E (fibreMap j a z) := by
    filter_upwards [hS] with a hh
    refine ⟨hh.1,hh.2.1,fun p hp=>?_⟩
    have hp₀ := ha.trans hp.1
    obtain ⟨hy,hMom,_⟩ := hh.2.2.2 p hp₀
    exact ⟨hy.1.of_le (by norm_num),by simpa only [max_eq_right hp₀] using hMom⟩
  have hInt (p : ℝ) (_hp : p∈Icc a₀ (a₀+1)) :=
    V0808GainChronologicalPayIntegrable.actual C H history step hξ ζ u hs (le_max_left (10:ℝ) p)
      (sq_pos_of_pos hr) D E hP hIP hI
  have hWindow :=
    V0808GainChronologicalMixedWindowActual.actual
      (d:=d) (h:=h) (s:=s) (r:=r^2) (a:=a₀) (v:=v) (K:=(K:ℝ)) (L:=(C.L:ℝ))
      C Λ H ζ u hs (sq_pos_of_pos hr) ha hv (Nat.cast_nonneg K) hL₀ hd hdL hV
      D E hE hI hX hD hSp hShift k mk (fun p hp=>⟨(hk p hp).1,(hk p hp).2.1⟩) J hJ f
  have hWindowPrior := hWindow hPrior
  have hWindowReg := hWindowPrior hReg'
  have hWindowIntegrable := hWindowReg (fun p hp=>by
    simpa only [max_eq_right (ha.trans hp.1)] using hInt p hp)
  have hWindowFirst := hWindowIntegrable i₁
  have hWindowFinal := hWindowFirst i₂
  have hIntegrable := hWindowFinal.1
  have hPrice := hWindowFinal.2
  have hA' : markEnergy μ Hi F₁+markEnergy μ Hi F₂=F.toReal := by
    rw [hA₁,hA₂,←ENNReal.toReal_add hM₁ hM₂]
    congr 1
    unfold F
    simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [lintegral_add_right _ mM₂.ennreal_ofReal]
  have hB' : scoreEnergy μ Hi F₁ v+scoreEnergy μ Hi F₂ v=(2*X₀+2*R₀+B₂).toReal := by
    rw [hB₁,hB₂energy,hWB,ENNReal.toReal_add hR₀ hB₂,ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hX₀,ENNReal.mul_ne_top (by norm_num) hR₀⟩) hB₂,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hX₀) (ENNReal.mul_ne_top (by norm_num) hR₀)]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
    ring
  let Ψ := fun p : ℝ=>
    let q := max 10 p
    let b := column ζ₀ s q
    let w := direction ζ₀ u s q
    let O₁ := payOne (prior C) (r^2) D E j (k q) b w q
    let O₂ := payTwo (prior C) (r^2) D E (radial C).toContinuousLinearMap
      (radial C).symm.toContinuousLinearMap j (k q) b w q
    ∫ y,O₁ y+O₂ y ∂observed Λ ζ s p H E
  change IntegrableOn Ψ (Icc a₀ (a₀+1)) at hIntegrable
  have hEq : Φ=ᵐ[(volume : Measure ℝ).restrict (Icc a₀ (a₀+1))] Ψ := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with p hp
    simp only [Φ,Ψ,j,max_eq_right (ha.trans hp.1)]
  have hAbs : (fun p=>|Φ p|)=ᵐ[(volume : Measure ℝ).restrict (Icc a₀ (a₀+1))]
      (fun p=>|Ψ p|) := hEq.mono (fun _ hh=>congrArg abs hh)
  have hPriceΦ := (integral_congr_ae hAbs).trans_le hPrice
  rw [hA',hB'] at hPriceΦ
  have hIntegrableΦ : IntegrableOn Φ (Icc a₀ (a₀+1)) := hIntegrable.congr hEq.symm
  refine ⟨hIntegrableΦ.const_mul τ,?_⟩
  have hW : W=ENNReal.ofReal (τ^2)*B₂ := hB₂' τ
  have hR : R=ENNReal.ofReal (τ^2)*R₀ := rfl
  have hε : 0≤ε := by unfold ε; positivity
  have hM' : τ^2*((2*X₀+2*R₀+B₂).toReal+ε)≤G.toReal := by
    change _≤(4*(I+Δ)+2*R+W+ENNReal.ofReal ε).toReal
    rw [hR,hW]
    exact scaled_square_bound τ ε X₀ R₀ B₂ I Δ hτ hε hX₀ hR₀ hB₂
      ENNReal.ofReal_ne_top hΔ hPos
  have hClock := V0808GainChronologicalErrorPrice.clockScaled (_a := 0) hτ₀
    (show 0≤(2*X₀+2*R₀+B₂).toReal+ε by positivity) hPriceΦ
  have hNonneg : 0≤((10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ))*√F.toReal := by
    unfold price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    positivity
  simp_rw [abs_mul,abs_of_nonneg hτ₀]
  rw [integral_const_mul]
  exact hClock.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM') hNonneg)

end
end ColdStartV13.V0808GainChronologicalNativeWindow
#assert_standard_axioms ColdStartV13.V0808GainChronologicalNativeWindow.actual
#assert_standard_axioms ColdStartV13.V0808GainChronologicalNativeWindow.scaled_square_bound
