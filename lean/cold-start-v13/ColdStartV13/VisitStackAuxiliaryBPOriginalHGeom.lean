import ColdStartV13.VisitTerminalRoughOriginalPaidFields
import ColdStartV13.VisitStackAuxiliaryBPActualUpperDensity
import ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedBook
import ColdStartV13.VisitStackAuxiliaryBPActualCorrectedGeometry
import ColdStartV13.VisitStackAuxiliaryBPActualGeometryFields
import ColdStartV13.VisitTerminalOriginalTargetReference
import ColdStartV13.VisitTerminalOriginalCompactEta

namespace ColdStartV13.VisitStackAuxiliaryBPOriginalHGeom
open Set Filter Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M paths paths_inj)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitTerminalNativeTail (Choice gaussianLocal gaussianInitialScore)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (position momentum)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack)
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens)
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail (heatLaw)
open scoped ENNReal NNReal ContDiff Gradient ProbabilityTheory
noncomputable section
set_option maxHeartbeats 950000
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
local notation "γ" => stdGaussian X

open ColdStartV13.VisitTerminalAllLayers (full earlier earlier_C)
open ColdStartV13.VisitTerminalAllNodeTape (level)
open ColdStartV13.VisitTerminalFullArrayPack (native)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTriangularTrace (extend)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio (heat_reference)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open scoped BigOperators
local notation "Pair" => X×X

/-- Actual selected-k rough input to the original finite-p
consumer. Every field is on the literal same upper hi and
already selected original chart, root and local fit. -/
theorem actual (D : Data d) (H : D.H=h+1) (u : D.ClockChoice)
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step time : ℕ)
    (g₁ g₂ : ℝ) (ζ : Reduction D.p D.H) {p : ℝ} (hp : p∈Icc 10 (endPoint D.L+4))
    (c : N D.p h→B D.p h d→X) (hc : ∀i,ContDiff ℝ 3 (c i))
    (θ₀ : X→X≃ᵐX) (θ : N D.p h→X→Pair≃ᵐPair)
    (hc₀ : ContDiff ℝ 3 (fun a : Pair=>θ₀ a.1 a.2))
    (hc₀I : ContDiff ℝ 3 (fun a : Pair=>(θ₀ a.1).symm a.2))
    (hcL : ∀i,ContDiff ℝ 3 (fun a : X×Pair=>θ i a.1 a.2))
    (hcLI : ∀i,ContDiff ℝ 3 (fun a : X×Pair=>(θ i a.1).symm a.2))
    (th₀ : VisitCoefficientInitialNativeLag.Matches D (1/2) θ₀)
    (th : ∀w : N D.p h,
      let i:=root D w
      let a:=branch D H w
      let hr:=radius_bounds D.frame.q_pos D.frame.q_ceil i.val (List.ofFn a.2)
      VisitCoefficientLocalNativeLag.Matches D hr.1 hr.2 false (u i a) (θ w))
    (thone : ∀i,
      let hr := radius_bounds D.frame.q_pos D.frame.q_ceil i.val.2.1 (rayPath i.val)
      VisitCoefficientLocalNativeLag.Matches D hr.1 hr.2 false ⟨1,by norm_num⟩ (θ i))
    (f : State d (M D.p h)→ℝ) (hf : ContDiff ℝ 2 f) (hf₀ : ∀z,0<f z) :
    let m := physicalCount D.p h+Wn D.p h
    let S := State d (M D.p h)
    let Rc := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
    let E₀ := (full level c (fun i z=>(θ i z).toEquiv) h).trans (Equiv.prodCongr Rc (Equiv.refl (N D.p h→Pair)))
    let C₀ := native E₀
    let C₁ := native (E₀.trans (shearPack (1/2)))
    let C := fun i (x : S)=>c i (earlier level (level i) (VisitTerminalFullArrayPack.pack D.p h d x))
    let Λ:=phaseLaw D.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame depth ξ hist (step+1)).1
    let P:=gibbs (scaledPotential D.U D.a)
    let J₀:=smoothedPotential P 1
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential P r
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction D.p (h+1):=H ▸ ζ
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η : Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let β:=precisionGain p
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    let i₀ : Fin m:=⟨0,by
      change 0<physicalCount D.p h+Wn D.p h
      have hp0:0<physicalCount D.p h:=Nat.zero_lt_succ _
      omega⟩
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame depth ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C₁
    let O:=hi (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m)) η p
    let τ:=μ.prod γ
    let Llaw:=momentumObservedLaw Λ β (sqrt (1-β^2))
    (∀i x,C i x=centerRay D.frame g₁ g₂ i.val (draw g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x))) →
    (∀i x,‖fderiv ℝ (C i) x‖≤4*((D.k:ℝ)+1)) →
    ContDiff ℝ 3 C₀ → ContDiff ℝ 3 C₀.symm → ContDiff ℝ 3 C₁ → ContDiff ℝ 3 C₁.symm →
    (∀y,‖fderiv ℝ C₀.symm y‖≤(1+9*((M D.p h:ℝ)+1))*(1+(1/2:ℝ))) →
    (∀x,peek (Fin.last m) (C₁ x)=peek (Fin.last m) x) →
    (∀x w,C₁ (x+atom (Fin.last m) w)=C₁ x+atom (Fin.last m) w) →
    IsProbabilityMeasure μ → HasMoment μ → μ=densityLaw (vol d (m+1)) f → fourth μ f≠⊤ →
    gaussianInitialScore D (1/2) Λ≤1 →
    (∀w,gaussianLocal D u Λ ⟨root D w,branch D H w,false⟩ ζ s p .lag≤1) →
    ∀(k:Joint X→ℝ),ContDiff ℝ 2 k→(∀x,0<k x)→
      Llaw.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
      let u₀:=VisitTerminalRoughSelectedFisher.score k J₀ ∘ VisitTerminalRoughBPFisher.decode b C₁
      let vr:=VisitStackAuxiliaryBPActualRootView.rootView D (1/2) C₁ θ₀ (rel J₀ k b)
      let vl:=fun q w=>VisitStackAuxiliaryBPActualRowView.localView D w g₁ g₂ C₁ (θ w) false (rel J₀ k b) q
      ∃δ he:Block d m→X, AEStronglyMeasurable (δ ∘ O) τ ∧ AEStronglyMeasurable (he ∘ O) τ ∧
        τ[(position f J ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[τ] (fun t=>u₀ (O t)+δ (O t)) ∧
        τ[(momentum f (act η-ldir η) ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[τ]
          (fun t=>he (O t)-((1/2:ℝ)*η i₀) • (u₀ (O t)+δ (O t))) ∧
        ∀ᵐ t ∂τ,‖δ (O t)‖^2+‖he (O t)‖^2≤
          (D.q⁻¹)^23*(‖vr (O t)‖^2 + ∑ w,‖vl (O t) w‖^2) := by
  have hh : h=D.H-1 := by omega
  subst h
  intro m S Rc E₀ C₀ C₁ C Λ P J₀ r J s ζh e R η β b i₀ μ O τ Llaw
    hCenter hCenterR hC₀ hI₀ hC₁ hI₁ hInv hS hT hμP hμM hμ h4 gh₀ gh k hk pk lk u₀ vr vl
  let : IsProbabilityMeasure μ := hμP
  have ha : 0<D.a := D.pars.1
  have hZ : Integrable (fun x=>Real.exp (-scaledPotential D.U D.a x)) volume :=
    scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk))
      D.hsc D.hU.continuous D.x₀ D.hmode)
  let : IsProbabilityMeasure P := gibbs_probability hZ
  have hr : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have hr₁ : r≤1 := by dsimp [r]; apply Real.sqrt_le_one.mpr; norm_num
  obtain ⟨hJ₀,_,_,_,_,_,_,_⟩ := VisitTerminalOriginalTargetReference.actual D.hk ha D.hsc D.hU D.hlip D.x₀ D.hmode
    (by norm_num : 0<(1:ℝ)) (le_refl (1:ℝ))
  obtain ⟨hJ,_,_,_,_,lJ,_,_⟩ := VisitTerminalOriginalTargetReference.actual D.hk ha D.hsc D.hU D.hlip D.x₀ D.hmode hr hr₁
  have hη : ∑i,(η i)^2≤1/128 := (VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζh).1
  obtain ⟨hK,iu,mr,ml,br,bl⟩ := VisitTerminalRoughOriginalPaidFields.actual D H u depth hξ hist step time
    g₁ g₂ ζ hp θ₀ th₀ θ th C₁ hC₁.continuous hI₁.continuous hS hT k hk pk lk gh₀ gh
  let g := obs C₁ (raw k b)
  obtain ⟨_,_,hg,hgP,lawG⟩ := VisitStackAuxiliaryBPActualUpperDensity.actual D.frame depth ξ hist step
    (D.H-1+1) (Wn D.p (D.H-1)) time D.p1 g₁ g₂ _ (paths_inj D.p (D.H-1)) R
    (fun j=>(reduceAt_mem ζh (j.cast e)).1) (fun j=>(reduceAt_mem ζh (j.cast e)).2)
    hp.1 k hk pk e C₁ hC₁ hI₁ hS hT lk
  have hRaw := VisitStackAuxiliaryBPActualLocalContinuous.raw J₀ (hJ₀.of_le (by decide)) k hk pk b
  have hCd (i : N D.p (D.H-1)) : Differentiable ℝ (C i) :=
    (((hc i).comp (earlier_C level (level i))).comp (VisitTerminalFullArrayPack.pack D.p (D.H-1) d).contDiff).differentiable (by decide)
  have hMark := VisitStackAuxiliaryBPOriginalMarkedBook.actual D c hc θ₀ θ hc₀ hc₀I hcL hcLI th₀
    k hk pk b J₀ J (hJ₀.of_le (by decide)) (hJ.differentiable (by decide)) thone
    (heat_reference P (by norm_num : 0<(1:ℝ))) (heat_reference P hr)
    hC₀ hI₀ hC₁ hI₁ hg hgP
  have hpw := VisitStackAuxiliaryBPActualCorrectedGeometry.actual D g₁ g₂ E₀ θ₀ θ C hCenter
    hCd hCenterR η hη p hp.1 k hk pk g hg hgP J₀ J
    (hJ₀.differentiable (by decide)) (hJ.differentiable (by decide))
    (hI₀.differentiable (by decide)) hInv (hRaw.differentiable (by decide)) hMark
  exact VisitStackAuxiliaryBPActualGeometryFields.actual D μ hμM f g hf hf₀ h4 hg hgP hμ C₁ hI₁.continuous
    J₀ J (hJ₀.of_le (by decide)) (hJ.of_le (by decide)) lJ η hη i₀ hp.1 k hk pk vr vl _ hK lawG iu mr ml br bl
    (ae_of_all τ (fun z=>hpw (O z)))
end
end ColdStartV13.VisitStackAuxiliaryBPOriginalHGeom
#print axioms ColdStartV13.VisitStackAuxiliaryBPOriginalHGeom.actual
