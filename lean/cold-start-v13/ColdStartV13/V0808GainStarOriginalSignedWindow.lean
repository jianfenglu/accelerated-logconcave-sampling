import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarSignedRead
import ColdStartV13.V0808GainStarPhysicalPay
import ColdStartV13.V0808GainNativePayReceiver

/-! Native signed expectation after the common physical split. Both
payoffs have measurable ambient representatives on the exact lower
law. The expectation is still signed when the side is integrated. -/
namespace ColdStartV13.V0808GainStarOriginalSignedWindow
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitStackAuxiliaryTreeRestriction (select)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitFiniteGaussianProjection (TameRatio)
open VisitComplementDensity (stdDensity)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitNativeArrayBilinear (B G)
open VisitNativeBracketNormalization (fibreMap)
open VisitActualAngularMixed (Z correction)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitActualMatrixAdjoint (std)
open VisitNativeTranslatedReference (ref)
open VisitNativeAugmentedTest (intoN)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitMomentumRegression (absoluteGain physical_noise_lower)
open VisitCoefficientPhysicalPath (tangent full dot mass)
open VisitPositionMixedScore (momScore)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralGainClock (time)
open VisitRetainedOUProjection (retainedLower)
open V0808InitialSideFrame (gain lower_gain)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (test)
open V0808GainNativeTangents (compactPath db)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarHeldWitness (ψ₁ ψ₂)
open V0808GainStarPhysicalPay (diag)
open V0808GainStarCanonicalRows (rowPair)
open V0808StarCompactGainDerivative (signedRate)
open V0808PaidGainHessian (prior)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open V0808GainPhysicalSplitMap (split split_cont)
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
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "r" => (1-(1/2:ℝ)^2)

open V0808GainStarSignedRead (value spare)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainUpperSideThinLog (sidePotential)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open ExponentialSquareMoment (HasMoment map_lipschitz)

set_option maxHeartbeats 1800000 in
/-- At a fixed true sampled length and interpolation angle, both signs
are integrated on the same physically observed distribution. The Borel
payoff witnesses required by the window receiver are constructed below,
as are the original lower expectation identities. -/
theorem read (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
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
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let Γ := fun p=>observed Λ (H.symm ▸ ζθ : Reduction C.p C.H) s p H E
    let RS := retainedSwap ν
    letI := retainedSwap_prob ν
    let Q := sideSpareKernel (canonicalSpare (j C) f₁)
    letI := sideSpareKernel_markov (canonicalSpare (j C) f₁)
    let low := fun p=>RS.condKernel ⊗ₖ observeKernel Q (absoluteGain m p)
    let rows := rowPair C E c ζ θ s a v k f₁ ν
    let P₁ := fun w : (A C×ℝ)×Y=>
      (spare C ζ θ s w.1.2)^2*(value C E c ζ θ s k w.1.2 (fibreMap (j C) w.1.1 w.2)).1
    let P₂ := fun w : (A C×ℝ)×Y=>
      (spare C ζ θ s w.1.2)^2*(value C E c ζ θ s k w.1.2 (fibreMap (j C) w.1.1 w.2)).2
    let T := fun p=>signedRate ζ s p θ E (k p) (prior C) r (lift c).adjoint
    (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ →
    (∀p,10≤p→
      let b := column ζθ s p
      let f := obs E (raw (k p) b)
      Γ p=densityLaw (vol d (M C.p h)) f ∧ TameRatio f 1 ∧
      (densityLaw (vol d (M C.p h)) f).map (split (j C))=
        ν ⊗ₘ observeKernel (canonicalSpare (j C) f₁) (absoluteGain m p)) →
    Measurable P₁ ∧ Measurable P₂ ∧
    (∀w,(low v) w=(rows w).1.μ ∧ (low v) w=(rows w).2.μ) ∧
    (∀ᵐ w ∂RS.fst,Regular (rows w).1 a v (1/8) (1/2) ∧ Regular (rows w).2 a v (1/8) (1/2) ∧
      ∀p∈Icc a (a+1),∀y,P₁ ((w,p),y)=(rows w).1.pay v p y ∧
        P₂ ((w,p),y)=(rows w).2.pay v p y) ∧
    (∀p∈Icc a (a+1),Integrable (T p) (Γ p) ∧
      (∫y,T p y ∂Γ p)=(spare C ζ θ s p)⁻¹^2*
        ((∫w,(rows w).1.E v p ∂RS.fst)+(∫w,(rows w).2.E v p ∂RS.fst))) := by
  intro ζθ η m ξ Λ ℓ P k Γ RS Q low rows P₁ P₂ T hUnit hFinite
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure RS := retainedSwap_prob ν
  let : IsMarkovKernel Q := sideSpareKernel_markov (canonicalSpare (j C) f₁)
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hPriced : PricedThird E ∧ Priced E.symm := by
    obtain ⟨E₀,rfl,_,_,_,hRows⟩ := hStar
    exact V0808GainEndpointPricedNative.actual C E₀
      (fun a b z=>⟨(hRows a b z).1,(hRows a b z).2.1,(hRows a b z).2.2.2⟩)
  have hGeo : ContDiff ℝ 3 E.symm ∧ (∀y : S C,(E y).1=y.1) ∧
      (∀y,peek (j C) (E y)=peek (j C) y) ∧ (∀y z,E (y+atom (j C) z)=E y+atom (j C) z) := by
    obtain ⟨E₀,rfl,_,hF,hI,hRows⟩ := hStar
    obtain ⟨_,hI',hPack,hRead,hShift⟩ := VisitTerminalFullArrayPack.actual E₀ hF hI
    refine ⟨hI',?_,hRead,hShift⟩
    intro y
    let t := VisitTerminalFullArrayPack.pack C.p h d y
    let z := VisitTerminalRealizeInput.draw 0 0 t
    have hz : VisitTerminalAllNodeTape.source 0 0 z=t := VisitTerminalRealizeInput.realized 0 0 t
    have he := (hRows 0 0 z).1
    rw [hz] at he
    exact (congrArg (fun t : VisitTerminalAllNodeTape.B C.p h d=>t.1.1) (hPack y)).trans he
  obtain ⟨hE,hIP⟩ := hPriced
  obtain ⟨hI,hX,hRead,hShift⟩ := hGeo
  obtain ⟨hMap,hHigh,hRows⟩ := V0808GainStarCanonicalRows.actual C H E c hStar hist step ζ θ hs ha hv
    f₁ hf₁ ν hν hUnit hFinite
  have hOld := V0808CanonicalOldLikelihood.actual C.frame h hξ hist step
  obtain ⟨mB,mlam⟩ := V0808GainStarSignedRead.borel C E c hE.smooth hI ζ θ s k hOld.1
    (fun p hp=>⟨(hOld.2 p hp).1,(hOld.2 p hp).2.1⟩)
  let bRead := fun w : (A C×ℝ)×Y=>(w.1.2,fibreMap (j C) w.1.1 w.2)
  have mRead : Measurable bRead := (measurable_snd.comp measurable_fst).prodMk
    ((rejoin_measurable (j C)).comp (measurable_fst.fst.prodMk measurable_snd))
  have mP₁ : Measurable P₁ := ((mlam.comp measurable_fst.snd).pow_const 2).mul ((mB.comp mRead).fst)
  have mP₂ : Measurable P₂ := ((mlam.comp measurable_fst.snd).pow_const 2).mul ((mB.comp mRead).snd)
  have hm : 0≤m := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hm' : m≤1/128 := by
    change VisitCoefficientPhysicalPath.mass (physicalCoeffs ζθ s)≤_
    rw [physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass C.p1 ζθ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  let D := (lift (d:=d) c).adjoint
  have hD : ∀u,D (atom (j C) u).2=0 := by
    intro u
    change (lift c).adjoint (atom (j C) u).2=0
    have hc : c=V0808GainStarPreshearPayoff.starCoeff C.p h := hStar.choose_spec.2.1
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,
      ite_eq_right (not_spare none),smul_zero]
  have hsp {p : ℝ} (hp : 10≤p) : 0<spare C ζ θ s p := by
    unfold spare
    dsimp only
    rw [max_eq_right hp,(V0808GainNativeTangents.auxiliary C.p1 ζ hs hp θ).2.1]
    exact (V0808GainStarSpareBinding.scale C.p1 ζθ hs hp).1
  have hPoint : ∀ᵐ w ∂RS.fst,
      ∀p∈Icc a (a+1),Regular (rows w).1 a v (1/8) (1/2) ∧ Regular (rows w).2 a v (1/8) (1/2) ∧
        low p w=retainedLower (rows w).1.μ (time (rows w).1.gain v p) ∧
        low p w=retainedLower (rows w).2.μ (time (rows w).2.gain v p) ∧
        ∀y : Y, (value C E c ζ θ s k p (fibreMap (j C) w y)).1=
            (spare C ζ θ s p)⁻¹^2*(rows w).1.pay v p y ∧
          (value C E c ζ θ s k p (fibreMap (j C) w y)).2=
            (spare C ζ θ s p)⁻¹^2*(rows w).2.pay v p y ∧
          T p (fibreMap (j C) w y)=(spare C ζ θ s p)⁻¹^2*((rows w).1.pay v p y+(rows w).2.pay v p y) := by
    filter_upwards [hRows] with w ⟨hw,hr₁,hr₂,hpw⟩
    intro p hp
    obtain ⟨hl₁,hl₂,hφ₁,hφ₂⟩ := hpw p hp
    have hp₀ := ha.trans hp.1
    obtain ⟨f,hEq,hf,hLaw,hk,hK,_⟩ := V0808StarCompactGainInputs.phase C.frame h hξ hist step hp₀
    obtain ⟨_,hT,hNative⟩ := hFinite p hp₀
    let κ := (canonicalSpare (j C) f₁).comap (fun x : X=>(x,w)) (measurable_id.prodMk measurable_const)
    let J := sidePotential (prior C) r D w
    let A₀ := positionOffset (j C) w f₁ (sideTotal (j C) w f₁) J
    let U := Function.uncurry (relativeJointLog κ A₀ (absoluteGain m p))
    have hB : (absoluteGain m p)^2<1 := by
      have h := physical_noise_lower hm hm' hp₀
      change 1/(2*p)≤1-(absoluteGain m p)^2 at h
      linarith only [h,(by positivity : 0<1/(2*p))]
    have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
    obtain ⟨_,hMom⟩ := V0808GainExactUpperSide.actual ν (j C) f₁ hf₁ hν E hE.smooth hI
      hRead hShift (k p) hk hK (column ζθ s p) hT hB hβ hNative (prior C) (by norm_num : 0<r) D hD w hw
    have hR : (Real.sqrt (3/4:ℝ))^2=r := by rw [Real.sq_sqrt (by norm_num)];norm_num
    have eq₁ : (rows w).1.lo v p=U := by
      change Function.uncurry (relativeJointLog κ
        (positionOffset (j C) w f₁ (sideTotal (j C) w f₁) (sidePotential (prior C) ((Real.sqrt (3/4:ℝ))^2) D w))
        (Real.exp (-time (gain m) v p)*gain m v))=U
      rw [lower_gain hm hm',max_eq_right hp₀,hR]
    have eq₂ : (rows w).2.lo v p=U := eq₁
    have hb : compactPath (h:=h) p (uniformRetained ζ s) θ=column ζθ s p :=
      (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp₀ θ).2.1
    have hs₁ : ∀y : Y,momScore ((rows w).1.lo v p) y=
        (precisionGain p*compactPath (h:=h) p (uniformRetained ζ s) θ (j C)) •
          observedMark (k p) p (compactPath (h:=h) p (uniformRetained ζ s) θ) E (fibreMap (j C) w y) := by
      intro y
      rw [eq₁,hb]
      exact hMom y
    have hs₂ : ∀y : Y,momScore ((rows w).2.lo v p) y=
        (precisionGain p*compactPath (h:=h) p (uniformRetained ζ s) θ (j C)) •
          observedMark (k p) p (compactPath (h:=h) p (uniformRetained ζ s) θ) E (fibreMap (j C) w y) := by
      intro y
      rw [eq₂,hb]
      exact hMom y
    obtain ⟨point,_⟩ := V0808GainStarPhysicalPay.point C H E c hStar hE hI hIP hX hRead hShift ζ θ
      hs hp₀ hp (k p) f hEq hf hk hK w (rows w).1 (rows w).2 hr₁ hr₂ hs₁ hs₂ (fun _=>rfl) rfl hφ₁ hφ₂
    refine ⟨hr₁,hr₂,hl₁,hl₂,?_⟩
    intro y
    simp only [value,spare,max_eq_right hp₀,T]
    exact point y
  refine ⟨mP₁,mP₂,hHigh,?_,?_⟩
  · filter_upwards [hRows,hPoint] with w ⟨_,h₁,h₂,_⟩ hPoint'
    refine ⟨h₁,h₂,?_⟩
    intro p hp y
    obtain ⟨hA,hB,_⟩ := (hPoint' p hp).2.2.2.2 y
    have hn := (hsp (ha.trans hp.1)).ne'
    refine ⟨?_,?_⟩
    · change (spare C ζ θ s p)^2*(value C E c ζ θ s k p (fibreMap (j C) w y)).1=_
      rw [hA,←mul_assoc,←mul_pow,mul_inv_cancel₀ hn,one_pow,one_mul]
    · change (spare C ζ θ s p)^2*(value C E c ζ θ s k p (fibreMap (j C) w y)).2=_
      rw [hB,←mul_assoc,←mul_pow,mul_inv_cancel₀ hn,one_pow,one_mul]
  · intro p hp
    have hp₀ := ha.trans hp.1
    let b := compactPath (h:=h) p (uniformRetained ζ s) θ
    let t := db p (tangent (precisionGain p) (uniformRetained ζ s θ) (uniformDirection ζ s))
    have hb : b=column ζθ s p := (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp₀ θ).2.1
    have hIso : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X := by
      rw [hb]
      exact VisitStackAuxiliaryFixedLengthIsometry.actual C.p1 _ hs hp₀
    obtain ⟨f,hEq,hf,hLaw,hk,hK,_⟩ := V0808StarCompactGainInputs.phase C.frame h hξ hist step hp₀
    have hRaw : VisitDensityRatioCalculus.RatioTwo (raw (k p) b) := by
      change k p = (fun x => f x / stdDensity x) at hEq
      rw [hEq]
      exact V0808StarCompactGainInputs.raw_ratio f hf b hIso
    let m₀ := vol d (M C.p h)
    have hn := (hsp hp₀).ne'
    have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
    let : m₀.IsAddHaarMeasure := by unfold m₀ vol; infer_instance
    have hPush := (VisitFullArrayChart.positive_C2_density_of_chart m₀ E hE.smooth hI _
      hRaw.smooth hRaw.pos).1
    have hG : Γ p=(densityLaw m₀ (raw (k p) b)).map E := by
      rw [(hFinite p hp₀).1,←hb]
      exact hPush.symm
    have hmΓ : HasMoment (Γ p) := by
      obtain ⟨_,_,hb⟩ := hE.price
      rw [hG]
      exact map_lipschitz hb.lip (V0808StarCompactGainInputs.raw_moment Λ
        (phaseLaw_hasMoment C.frame h ξ hist (step+1)).2 (k p) hk hK b hIso (precisionGain p) hLaw)
    let : IsFiniteMeasure (Γ p) := VisitNativeObservedMoment.finite_of_moment hmΓ
    let lam := precisionGain p * b (j C)
    let R := (diag (h:=h) C).toContinuousLinearMap
    let Ri := (diag (h:=h) C).symm.toContinuousLinearMap
    obtain ⟨_,hz,_,_,hu,hRW,hRi⟩ := V0808GainPairedSignedMoment.jets (prior C) (by norm_num : 0<r)
      D E hE hIP hI (k p) hk hK b t hIso hRaw p hβ R Ri
    let T₁ := fun y=>(value C E c ζ θ s k p y).1
    let T₂ := fun y=>(value C E c ζ θ s k p y).2
    have hI₁ : Integrable T₁ (Γ p) := by
      unfold T₁ value
      dsimp only
      rw [max_eq_right hp₀]
      exact integrable_finsetSum _ (fun i _=>V0808GainPairedSignedMoment.bil_integrable
        (Γ p) hmΓ hz hu (std i,0) (lam⁻¹ • atom (j C) (std i)))
    have hI₂ : Integrable T₂ (Γ p) := by
      unfold T₂ value
      dsimp only
      rw [max_eq_right hp₀]
      exact integrable_finsetSum _ (fun i _=>V0808GainPairedSignedMoment.bil_integrable
        (Γ p) hmΓ hRW hRi (std i,0) (lam⁻¹ • atom (j C) (std i)))
    have hPt := hPoint.mono (fun w h=> (h p hp).2.2)
    have hS₁ := hMap p hp₀
    let : IsMarkovKernel (low p) := by
      let : IsMarkovKernel (observeKernel Q (absoluteGain m p)) := observeKernel_markov Q _
      unfold low
      infer_instance
    have hfst : Measure.QuasiMeasurePreserving Prod.fst (RS.fst ⊗ₘ low p) RS.fst := by
      refine ⟨measurable_fst,?_⟩
      change (RS.fst ⊗ₘ low p).fst ≪ RS.fst
      rw [Measure.fst_compProd]
    have hP := hfst.ae hPt
    have hP' := ae_of_ae_map (μ:=Γ p)
      (side_measurable.comp (split_cont (j C)).measurable).aemeasurable (hS₁.symm ▸ hP)
    have hEq : T p =ᵐ[Γ p] fun y=>T₁ y+T₂ y := by
      filter_upwards [hP'] with y hy
      let w := side (split (j C) y)
      have hY : fibreMap (j C) w.1 w.2=y := rejoin_side_split _ _
      have ex := hy.2.2 w.2
      change T₁ (fibreMap (j C) w.1 w.2)=_ ∧ T₂ (fibreMap (j C) w.1 w.2)=_ ∧
        T p (fibreMap (j C) w.1 w.2)=_ at ex
      rw [hY] at ex
      rw [ex.1,ex.2.1,ex.2.2,mul_add]
    have hTI : Integrable (T p) (Γ p) := (hI₁.add hI₂).congr hEq.symm
    exact ⟨hTI,V0808GainStarSignedRead.transport (j C) (Γ p) RS.fst (low p) hS₁
      (fun w=>(rows w).1) (fun w=>(rows w).2) v p hn T₁ T₂ (T p) hI₁ hI₂ hTI hPt⟩

end
end ColdStartV13.V0808GainStarOriginalSignedWindow
#assert_standard_axioms ColdStartV13.V0808GainStarOriginalSignedWindow.read
#print axioms ColdStartV13.V0808GainStarOriginalSignedWindow.read
