import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarUpperPair
import ColdStartV13.V0808GainPairedSignedMoment
import ColdStartV13.V0808GainPhysicalMixedSplit
import ColdStartV13.V0808StarCompactGainDerivative
import ColdStartV13.VisitOmegaFTC

/-! Exact transport of the original signed rate to the side law used
by the two upper frames. The sign is preserved before both the local
unweighted precision window and the sampled length/precision average. -/
namespace ColdStartV13.V0808GainStarLowerPair
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitPhysicalDiagonalMark (scale undo_adjoint)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitNativeArrayBilinear (B G)
open VisitActualAngularMixed (Z correction)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitJointPhaseWhite (Joint)
open VisitJointPairAdjoint (bil)
open VisitNativeBracketNormalization (fibreMap fibreMap_derivative fixed_side)
open VisitFiniteSparePair (Xdir Sdir)
open VisitActualMatrixAdjoint (std std_eq)
open scoped Gradient
open GaussianSobolev (basisDir)
open VisitSparePhysical (precisionGain)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw full)
open VisitChartDivergence (push)
open VisitCoefficientPhysicalPath (tangent)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (uniform)
open V0808GainNativeTangents (compactPath db normalization)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808StarCompactGainDerivative (signedRate)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarPreshearPayoff (starCoeff)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainPhysicalSplitMap (split split_cont)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitDensityRatioCalculus (RatioTwo)
open VisitComplementDensity (stdDensity)
open V0808PaidGainHessian (prior)
open V0808CanonicalOldLikelihood (canonical)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open VisitLengthDensity (law)
open OuterTableColumns (bracketMeasure)
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "N" C:max => (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "j" C:max => Fin.last (N C)
local notation "Y" => X×X

private def diag (C : Data d) : A C≃L[ℝ]A C :=
  scale (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')

private theorem adj_inv (C : Data d) :
    (diag (h:=h) C).toContinuousLinearMap.adjoint.comp (diag C).symm.toContinuousLinearMap=ContinuousLinearMap.id ℝ (A C) := by
  let R := diag (h:=h) C
  have hh : R.symm.toContinuousLinearMap.comp R.toContinuousLinearMap=ContinuousLinearMap.id ℝ (A C) := by
    apply ContinuousLinearMap.ext
    intro x
    exact R.symm_apply_apply x
  have hh' := congrArg (fun T : A C→L[ℝ]A C=>T.adjoint) hh
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at hh'
  have hu : R.symm.toContinuousLinearMap.adjoint=R.symm.toContinuousLinearMap :=
    undo_adjoint (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')
  rw [hu] at hh'
  exact hh'

/-- The physical two signed contractions, on a single genuine erased side.
The same phase read supplies both `g₁` and `g₂`; the latter keeps the
physical radius before taking the mixed derivatives. -/
def lowerRead (C : Data d) (ζ : Reduction C.p (h+1))
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ) (k : Joint X→ℝ)
    (s p θ : ℝ) (w : A C×Y) : ℝ :=
  let β := precisionGain p
  let b := compactPath (h:=h) p (uniformRetained ζ s) θ
  let t := db p (tangent β (uniformRetained ζ s θ) (uniformDirection ζ s))
  let α := normalization (h:=h) p (uniformRetained ζ s) θ
  let L := fun y=>Real.log (obs E (raw k b) y/ref (prior C) (1-(1/2:ℝ)^2) (lift c).adjoint y)
  let H := fun y=>G L y-lift b (Z k b E y)
  let W := correction k b t E
  let u := fun y=>β • ((lift b).adjoint (W y)+(lift t).adjoint (H y))
  let R := (diag (h:=h) C).toContinuousLinearMap
  let Ri := (diag (h:=h) C).symm.toContinuousLinearMap
  let re := fibreMap (j C) w.1
  let g₁ := observedMark k p b E ∘ re
  let g₂ := (R ∘ W) ∘ re
  let φ₁ := u ∘ re
  let φ₂ := (Ri ∘ H) ∘ re
  α*(∑i : Fin d,(B g₁ φ₁ w.2 (std i,0) (0,std i)+B g₂ φ₂ w.2 (std i,0) (0,std i)))

/-- No absolute value and no numerical inequality occurs in the signed
native-to-paired readback. -/
theorem point (C : Data d) (ζ : Reduction C.p (h+1))
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hE : PricedThird E) (hI : ContDiff ℝ 3 E.symm) (hIP : Priced E.symm)
    (hX : ∀y : S C,(E y).1=y.1) {s p θ : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hθ : θ∈Icc (0:ℝ) 1)
    (k f : Joint X→ℝ) (hEq : k=fun x=>f x/stdDensity x) (hf : RatioTwo f)
    (hk : ContDiff ℝ 2 k) (hK : ∀x,0<k x)
    (w : A C×Y) :
    signedRate ζ s p θ E k (prior C) (1-(1/2:ℝ)^2) (lift c).adjoint
      (fibreMap (j C) w.1 w.2)=lowerRead C ζ E c k s p θ w := by
  let j₀ := j C
  let β := precisionGain p
  let b := compactPath (h:=h) p (uniformRetained ζ s) θ
  let t := db p (tangent β (uniformRetained ζ s θ) (uniformDirection ζ s))
  let α := normalization (h:=h) p (uniformRetained ζ s) θ
  let L := fun y=>Real.log (obs E (raw k b) y/ref (prior C) (1-(1/2:ℝ)^2) (lift c).adjoint y)
  let H := fun y=>G L y-lift b (Z k b E y)
  let W := correction k b t E
  let u := fun y=>β • ((lift b).adjoint (W y)+(lift t).adjoint (H y))
  let z := observedMark k p b E
  let R := (diag (h:=h) C).toContinuousLinearMap
  let Ri := (diag (h:=h) C).symm.toContinuousLinearMap
  let V := push E (full k b t)
  let y := fibreMap j₀ w.1 w.2
  have hβ : β≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have hNorm : Z k b E=fun y=>β • z y := by
    funext v
    simp only [Z,Function.comp_apply,z,observedMark,VisitActualPhaseMomentumL2.score,
      VisitActualNativeMomentumEnergy.rawRead,VisitGainNativeSpare.momentum,gradient,map_smul,
      smul_smul]
    have hScale : β*(precisionGain p)⁻¹=1 := mul_inv_cancel₀ hβ
    rw [hScale,one_smul]
  have hbt : ∑i,b i*t i=0 := V0808AuxUniformNativeGeometry.perpendicular C.p1 ζ hs hp ⟨θ,hθ⟩
  have hcol : b=VisitStackAuxiliaryFixedLengthColumn.column (scaledReduction ζ ⟨θ,hθ⟩) s p :=
    (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp ⟨θ,hθ⟩).2.1
  have hIso : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X := by
    rw [hcol]
    exact VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) C.p1 _ hs hp
  have hRaw : RatioTwo (raw k b) := by
    rw [hEq]
    exact V0808StarCompactGainInputs.raw_ratio f hf b hIso
  obtain ⟨hL,hz,hH,hW,hu,_,_⟩ := V0808GainPairedSignedMoment.jets (prior C)
    (by norm_num : 0<1-(1/2:ℝ)^2) (lift c).adjoint E hE hIP hI k hk hK b t hIso hRaw p hβ R Ri
  have hzD : Differentiable ℝ z := hz.smooth.differentiable_one
  have hHD : Differentiable ℝ H := hH.smooth.differentiable_one
  have hWD : Differentiable ℝ W := hW.smooth.differentiable_one
  have huD : Differentiable ℝ u := hu.smooth.differentiable_one
  have hrw : Differentiable ℝ (R ∘ W) := R.differentiable.comp hWD
  have hri : Differentiable ℝ (Ri ∘ H) := Ri.differentiable.comp hHD
  have hLocal (i : Fin d) :
      bil L V (std i,0) (α • atom j₀ (std i)) y+
      bil L V (α • atom j₀ (std i)) (std i,0) y =
      α*(B (z ∘ fibreMap j₀ w.1) (u ∘ fibreMap j₀ w.1) w.2 (std i,0) (0,std i)+
        B ((R ∘ W) ∘ fibreMap j₀ w.1) ((Ri ∘ H) ∘ fibreMap j₀ w.1)
          w.2 (std i,0) (0,std i)) := by
    have hh := V0808GainPhysicalMixedSplit.native_point k hk hK b t hbt E
      (hE.smooth.of_le (by norm_num)) (hI.of_le (by norm_num)) hX L hL β z hzD hNorm
      R Ri (adj_inv C) y (std i,0) (α • atom j₀ (std i)) hHD hWD
    change bil L V (std i,0) (α • atom j₀ (std i)) y+
      bil L V (α • atom j₀ (std i)) (std i,0) y=
      B z u y (std i,0) (α • atom j₀ (std i))+
        B (R ∘ W) (Ri ∘ H) y (std i,0) (α • atom j₀ (std i)) at hh
    rw [hh,V0808GainPhysicalMixedSplit.scalar_direction z u,
      V0808GainPhysicalMixedSplit.scalar_direction (R ∘ W) (Ri ∘ H),←mul_add,
      ←fixed_side j₀ w.1 w.2 z u hzD huD,←fixed_side j₀ w.1 w.2 (R ∘ W) (Ri ∘ H) hrw hri]
  unfold lowerRead signedRate
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hj : atom j₀ (basisDir i) = Sdir (N C) i := rfl
  have hi := hLocal i
  simp only [std_eq,hj] at hi
  simp only [std_eq]
  exact hi

private theorem chart (C : Data d) (H : C.H=h+1) (E : S C≃S C)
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

/-- Pull back the actual integral, not its absolute envelope. The measure
on the right is precisely the one identified with the common composition
product in `V0808GainStarUpperPair.actual`. -/
theorem transport (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) {s p θ : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hθ : θ∈Ioo (0:ℝ) 1) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ p
    let Γ := observed Λ (scaledReduction ζ (allowed θ)) s p rfl E
    let sideLaw := Γ.map (side ∘ split (j C))
    let T := signedRate ζ s p θ E k (prior C) (1-(1/2:ℝ)^2) (lift c).adjoint
    let U := lowerRead C ζ E c k s p θ
    Integrable U sideLaw ∧ (∫y,T y ∂Γ)=∫w,U w ∂sideLaw := by
  intro Λ ℓ P k Γ sideLaw T U
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  obtain ⟨hE,hIP,hI,hX,hS,hShift⟩ := chart C H E c hStar
  obtain ⟨f,hEq,hf,_hLaw,hk,hK,_hJ,_A₀,_b₀,_hA,_hb,_hTop⟩ :=
    V0808StarCompactGainInputs.phase C.frame h hξ history step hp
  have hT : Integrable T Γ :=
    (V0808StarCompactGainDerivative.actual C H hξ history step ζ hs hp hθ E c hStar hI hX hS hShift).2
  let re := rejoin (d:=d) (j C)
  have hRe : sideLaw.map re=Γ := by
    change (Γ.map (side ∘ split (j C))).map re=Γ
    rw [Measure.map_map (rejoin_measurable _) (side_measurable.comp (split_cont _).measurable),
      show re ∘ (side ∘ split (j C))=id from funext (rejoin_side_split _),Measure.map_id]
  have hT' : Integrable T (sideLaw.map re) := hRe.symm ▸ hT
  have hPoint : T ∘ re=U := funext
    (point C ζ E c hE hI hIP hX hs hp ⟨hθ.1.le,hθ.2.le⟩ k f hEq hf hk hK)
  have hU : Integrable U sideLaw := hPoint ▸
    (integrable_map_measure hT'.aestronglyMeasurable (rejoin_measurable (j C)).aemeasurable).mp hT'
  refine ⟨hU,?_⟩
  rw [←hPoint]
  exact (congrArg (fun μ : Measure (S C)=>∫y,T y ∂μ) hRe).symm.trans
    (integral_map (rejoin_measurable (j C)).aemeasurable hT'.aestronglyMeasurable)

def originalSigned (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (ξ : ℝ) (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    (θ s p : ℝ) : ℝ :=
  let Λ := phaseLaw C.frame h ξ history (step+1)
  letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let ℓ := length (history step).1 (history step).2
  let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
    (frozenImpulse C.frame h (history step).1 (history step).2)
  let k := canonical P ℓ ξ p
  let Γ := observed Λ (scaledReduction ζ (allowed θ)) s p rfl E
  ∫y,signedRate ζ s p θ E k (prior C) (1-(1/2:ℝ)^2) (lift c).adjoint y ∂Γ

def pairedSigned (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (ξ : ℝ) (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    (θ s p : ℝ) : ℝ :=
  let Λ := phaseLaw C.frame h ξ history (step+1)
  letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let ℓ := length (history step).1 (history step).2
  let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
    (frozenImpulse C.frame h (history step).1 (history step).2)
  let k := canonical P ℓ ξ p
  let Γ := observed Λ (scaledReduction ζ (allowed θ)) s p rfl E
  ∫w,lowerRead C ζ E c k s p θ w ∂Γ.map (side ∘ split (j C))

/-- Original unweighted precision interval and original sampled product
transport. The two coordinates of the compProd are still signed
together; abs is applied only after their common-side averaging. -/
theorem windows (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) 1) :
    let src := originalSigned C E c ξ history step ζ θ
    let dst := pairedSigned C E c ξ history step ζ θ
    let μ := law d step
    let P := bracketMeasure C.L
    (∀s∈Icc (0:ℝ) (1/16),∀a≥10,∀b : ℝ,
      (IntegrableOn (src s) (Icc a b) ↔ IntegrableOn (dst s) (Icc a b)) ∧
      (∫p in Icc a b,|src s p|)=∫p in Icc a b,|dst s p|) ∧
    (let f := fun q : ℝ×ℝ=>src q.1 (max 10 q.2)
     let g := fun q : ℝ×ℝ=>dst q.1 (max 10 q.2)
     f =ᵐ[μ.prod P] g ∧
     (Integrable f (μ.prod P) ↔ Integrable g (μ.prod P)) ∧
     (∫q,|f q| ∂μ.prod P)=∫q,|g q| ∂μ.prod P) := by
  intro src dst μ P
  have he (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : 10≤p) : src s p=dst s p :=
    (transport C H E c hStar hξ history step ζ hs hp hθ).2
  constructor
  · intro s hs a ha b
    have hEq : src s =ᵐ[(volume : Measure ℝ).restrict (Icc a b)] dst s :=
      (ae_restrict_mem measurableSet_Icc).mono (fun p hp=>he s hs p (ha.trans hp.1))
    exact ⟨integrable_congr hEq,integral_congr_ae (hEq.mono (fun _ h=>congrArg abs h))⟩
  · intro f g
    let : SFinite P := by unfold P bracketMeasure; infer_instance
    have hSupport : ∀ᵐ q : ℝ×ℝ ∂μ.prod P,q.1∈Icc (0:ℝ) (1/16) := by
      refine (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2 ?_
      exact (VisitOmegaFTC.law_ae_mem_support d step).mono (fun _ h=>ae_of_all _ (fun _=>h))
    have hEq : f =ᵐ[μ.prod P] g := hSupport.mono (fun q hq=>he q.1 hq _ (le_max_left _ _))
    exact ⟨hEq,integrable_congr hEq,integral_congr_ae (hEq.mono (fun _ h=>congrArg abs h))⟩

end
end ColdStartV13.V0808GainStarLowerPair
#assert_standard_axioms ColdStartV13.V0808GainStarLowerPair.point
#assert_standard_axioms ColdStartV13.V0808GainStarLowerPair.transport
#assert_standard_axioms ColdStartV13.V0808GainStarLowerPair.windows
#print axioms ColdStartV13.V0808GainStarLowerPair.windows
