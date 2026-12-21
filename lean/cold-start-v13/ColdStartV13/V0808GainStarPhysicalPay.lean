import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarCanonicalRows
import ColdStartV13.V0808GainStarLowerPair

/-! Two individual local payoff identities. Each is an honest native
mixed contraction on the old compact chart; hence each transports and
is integrable separately, not only after summing or taking an envelope. -/
namespace ColdStartV13.V0808GainStarPhysicalPay
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFullLabels (M size)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale undo_adjoint)
open VisitStackThirdCalculus (PricedThird)
open VisitStackPriceCalculus (Priced)
open VisitDensityRatioCalculus (RatioTwo)
open VisitComplementDensity (stdDensity)
open VisitNativeBracketNormalization (fibreMap)
open VisitNativeTraceRead (atom peek)
open VisitNativeArrayBilinear (B G)
open VisitActualAngularMixed (Z correction)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitCoefficientPhysicalPath (tangent)
open VisitActualMatrixAdjoint (std)
open VisitPositionMixedScore (momScore)
open VisitGeneralSideFrame (Frame Regular)
open VisitNativeAugmentedTest (intoN)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (test)
open V0808GainNativeTangents (compactPath db normalization)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarHeldWitness (ψ₁ ψ₂)
open V0808StarCompactGainDerivative (signedRate)
open V0808PaidGainHessian (prior)
open scoped ContDiff RealInnerProductSpace BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "K" C:max => (Fin (M (Data.p C) h)×Fin d)
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "r" => (1-(1/2:ℝ)^2)

def diag (C : Data d) : A C≃L[ℝ]A C :=
  scale (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')

private theorem adj_inv (C : Data d) :
    (diag (h:=h) C).toContinuousLinearMap.adjoint.comp (diag C).symm.toContinuousLinearMap=ContinuousLinearMap.id ℝ _ := by
  let R := diag (h:=h) C
  have hh : R.symm.toContinuousLinearMap.comp R.toContinuousLinearMap=ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro x
    exact R.symm_apply_apply x
  have hh' := congrArg (fun T : A C→L[ℝ]A C=>T.adjoint) hh
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at hh'
  have hu : R.symm.toContinuousLinearMap.adjoint=R.symm.toContinuousLinearMap :=
    undo_adjoint (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')
  rw [hu] at hh'
  exact hh'

private theorem projected_diff {J : Type*} [Fintype J] [DecidableEq J]
    (D : Frame (Fin d) J) {a v p : ℝ} (hD : Regular D a v (1/8) (1/2)) (hp : p∈Icc a (a+1)) :
    Differentiable ℝ (fun y : Y=>(D.N y.1).adjoint (momScore (D.lo v p) y)) := by
  let VJ := GaussianSobolev.V J
  let adjL : (VJ→L[ℝ]X)→L[ℝ](X→L[ℝ]VJ) :=
    (ContinuousLinearMap.adjoint : (VJ→L[ℝ]X)≃ₗᵢ[ℝ](X→L[ℝ]VJ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hN : ContDiff ℝ 1 (fun y : Y=>adjL (D.N y.1)) :=
    adjL.contDiff.comp ((hD.matrix.of_le (by norm_num)).comp contDiff_fst)
  exact (hN.clm_apply ((hD.momSmooth p hp).of_le (by norm_num))).differentiable_one

/-- This formula is termwise, before the side integration. The
outer coefficient is exactly the inverse physical spare square. -/
theorem point (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (hE : PricedThird E) (hI : ContDiff ℝ 3 E.symm) (hIP : Priced E.symm)
    (hX : ∀y : S C,(E y).1=y.1)
    (hRead : ∀y,peek (j C) (E y)=peek (j C) y)
    (hShift : ∀y u,E (y+atom (j C) u)=E y+atom (j C) u)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) {s p a v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hw : p∈Icc a (a+1))
    (k f : Joint X→ℝ) (hEq : k=fun y=>f y/stdDensity y) (hf : RatioTwo f)
    (hk : ContDiff ℝ 2 k) (hK : ∀x,0<k x)
    (side : A C) (D₁ : Frame (Fin d) (Fin d)) (D₂ : Frame (Fin d) (K C))
    (hR₁ : Regular D₁ a v (1/8) (1/2)) (hR₂ : Regular D₂ a v (1/8) (1/2)) :
    let β := precisionGain p
    let b := compactPath (h:=h) p (uniformRetained ζ s) θ
    let t := db p (tangent β (uniformRetained ζ s θ) (uniformDirection ζ s))
    let lam := β*b (j C)
    let L := fun y=>Real.log (obs E (raw k b) y/ref (prior C) r (lift c).adjoint y)
    let z := observedMark k p b E
    let H₀ := fun y=>G L y-lift b (Z k b E y)
    let W := correction k b t E
    let u := fun y=>β • ((lift b).adjoint (W y)+(lift t).adjoint (H₀ y))
    let R := (diag (h:=h) C).toContinuousLinearMap
    let Ri := (diag (h:=h) C).symm.toContinuousLinearMap
    let term₁ := fun y=>∑i : Fin d,B z u y (std i,0) (lam⁻¹ • atom (j C) (std i))
    let term₂ := fun y=>∑i : Fin d,B (R ∘ W) (Ri ∘ H₀) y (std i,0) (lam⁻¹ • atom (j C) (std i))
    (∀y : Y,momScore (D₁.lo v p) y=lam • z (fibreMap (j C) side y)) →
    (∀y : Y,momScore (D₂.lo v p) y=lam • z (fibreMap (j C) side y)) →
    (∀x,D₁.N x=ContinuousLinearMap.id ℝ X) →
    (D₂.N=intoN (fixedMultiplier E R side (test ζ s))) →
    D₁.φ p=(fun y=>ψ₁ C E c ζ θ k s p (side,y)) →
    D₂.φ p=(fun y=>ψ₂ C E c ζ θ k s p (side,y)) →
    (∀y : Y,term₁ (fibreMap (j C) side y)=lam⁻¹^2*D₁.pay v p y ∧
      term₂ (fibreMap (j C) side y)=lam⁻¹^2*D₂.pay v p y ∧
      signedRate ζ s p θ E k (prior C) r (lift c).adjoint (fibreMap (j C) side y)=
        lam⁻¹^2*(D₁.pay v p y+D₂.pay v p y)) ∧
    ∀(Γ : Measure (S C)) [IsFiniteMeasure Γ],
      ExponentialSquareMoment.HasMoment Γ → Integrable term₁ Γ ∧ Integrable term₂ Γ := by
  intro β b t lam L z H₀ W u R Ri term₁ term₂ hm₁ hm₂ hn₁ hn₂ hφ₁ hφ₂
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  have hb : b=VisitStackAuxiliaryFixedLengthColumn.column (scaledReduction ζ θ) s p :=
    (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp θ).2.1
  have hβ : β≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have hlam : lam≠0 := by
    change precisionGain p*b (j C)≠0
    rw [hb]
    exact (V0808GainStarSpareBinding.scale C.p1 (scaledReduction ζ θ) hs hp).1.ne'
  have hIso : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X := by
    rw [hb]
    exact VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) C.p1 _ hs hp
  have hRaw : RatioTwo (raw k b) := by
    rw [hEq]
    exact V0808StarCompactGainInputs.raw_ratio f hf b hIso
  obtain ⟨hL,hz,hH,hW,hu,hRW,hRi⟩ := V0808GainPairedSignedMoment.jets
    (prior C) (by norm_num : 0<r) (lift c).adjoint E hE hIP hI k hk hK b t hIso hRaw p hβ R Ri
  have h₁ : u ∘ fibreMap (j C) side=D₁.φ p := by
    rw [hφ₁]
    funext y
    exact (V0808GainStarHeldWitness.held C H E c hStar hE.smooth hI hX hRead hShift
      ζ θ k hk hK hs hp (side,y)).1.symm
  have h₂ : (Ri ∘ H₀) ∘ fibreMap (j C) side=D₂.φ p := by
    rw [hφ₂]
    funext y
    exact (V0808GainStarHeldWitness.held C H E c hStar hE.smooth hI hX hRead hShift
      ζ θ k hk hK hs hp (side,y)).2.1.symm
  have hN (y : Y) : R (W (fibreMap (j C) side y))=
      (D₂.N y.1).adjoint (z (fibreMap (j C) side y)) := by
    rw [hn₂,intoN,adjoint_adjoint]
    exact (V0808GainStarHeldWitness.held C H E c hStar hE.smooth hI hX hRead hShift
      ζ θ k hk hK hs hp (side,y)).2.2
  have hd₁ := projected_diff D₁ hR₁ hw
  have hd₂ := projected_diff D₂ hR₂ hw
  have hz₁ : z ∘ fibreMap (j C) side=fun y=>(1*lam⁻¹) • ((D₁.N y.1).adjoint (momScore (D₁.lo v p) y)) := by
    funext y
    simp [hn₁ y.1,ContinuousLinearMap.adjoint_id,hm₁ y,smul_smul,inv_mul_cancel₀ hlam]
  have hz₂ : (R ∘ W) ∘ fibreMap (j C) side=
      fun y=>(1*lam⁻¹) • ((D₂.N y.1).adjoint (momScore (D₂.lo v p) y)) := by
    funext y
    change R (W (fibreMap (j C) side y))=_
    rw [hN,hm₂,map_smul,smul_smul,one_mul,inv_mul_cancel₀ hlam,one_smul]
  refine ⟨?_,?_⟩
  · intro y
    have hP₁ := V0808GainPairedSignedTrace.scaled_trace z u hz.smooth.differentiable_one
      hu.smooth.differentiable_one D₁ v p lam 1 (j C) side y hz₁ h₁ (hd₁ y)
    have hP₂ := V0808GainPairedSignedTrace.scaled_trace (R ∘ W) (Ri ∘ H₀) hRW.smooth.differentiable_one
      hRi.smooth.differentiable_one D₂ v p lam 1 (j C) side y hz₂ h₂ (hd₂ y)
    have hQ := V0808GainPairedSignedTrace.compact C.p1 ζ hs hp θ.2 k hk hK (prior C) r E
      (hE.smooth.of_le (by norm_num)) (hI.of_le (by norm_num)) hX (lift c).adjoint
      R Ri (adj_inv C) side 1 D₁ D₂ hL hz.smooth.differentiable_one hH.smooth.differentiable_one
      hW.smooth.differentiable_one hm₁ hm₂ hn₁ h₁ h₂ (fun z=>by simpa only [one_smul] using hN z) hd₁ hd₂ y
    exact ⟨by simpa only [one_mul] using hP₁,by simpa only [one_mul] using hP₂,
      by simpa only [one_mul] using hQ⟩
  · intro Γ _ hΓ
    exact ⟨integrable_finsetSum _ (fun i _=>V0808GainPairedSignedMoment.bil_integrable Γ hΓ hz hu
      (std i,0) (lam⁻¹ • atom (j C) (std i))),
      integrable_finsetSum _ (fun i _=>V0808GainPairedSignedMoment.bil_integrable Γ hΓ hRW hRi
        (std i,0) (lam⁻¹ • atom (j C) (std i)))⟩

end
end ColdStartV13.V0808GainStarPhysicalPay
#assert_standard_axioms ColdStartV13.V0808GainStarPhysicalPay.point
#print axioms ColdStartV13.V0808GainStarPhysicalPay.point
