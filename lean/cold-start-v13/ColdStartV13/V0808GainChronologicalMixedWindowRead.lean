import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalSignedRead
import ColdStartV13.V0808GainChronologicalSideFrames
import ColdStartV13.V0808GainChronologicalObservedFubini
import ColdStartV13.V0808GainPairedSignedTrace
import ColdStartV13.V0808GainPairedSignedMoment

/-! Lower-window readback of the literal two chronological B lanes.
Both Borel pay representatives are taken from the original ambient
derivatives before signed disintegration, on the same held side.
The repeated scale is the original compensated spare. -/
namespace ColdStartV13.V0808GainChronologicalMixedWindowRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitCoefficientPhysicalPath (retained mass retained_mass)
open VisitNativeTraceRead (atom peek)
open VisitNativeBracketNormalization (fibreMap fixed_side)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open VisitActualAngularMixed (Z correction correction_literal arrayJac)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitActualPhaseMomentumL2 (score)
open VisitNativeArrayBilinear (B G)
open VisitNativeTranslatedReference (ref reference_density)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (mid raw raw_jets full)
open VisitPositionMixedScore (momScore momScore_smooth momScore_eq_gradient)
open VisitActualMatrixAdjoint (std)
open VisitJointPairAdjoint (bil)
open VisitChartDivergence (push)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralGainClock (time)
open VisitNativeAugmentedTest (intoN)
open V0808GainNativeHighCostSplit (fixedMultiplier fixedMultiplier_smooth)
open V0808GainSameSideRegular (frame)
open V0808GainChronologicalRegularLog (logAt)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark hRead)
open V0808GainChronologicalSideFrames (testedVector radial)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808InitialSideFrame (gain lower_gain)
open ClockScheduledHstarPrice (Data)
open scoped ContDiff RealInnerProductSpace Gradient BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {d n h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

theorem spare (C : Data d) (ζ : Reduction C.p (h+1)) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let b := column (height:=h) ζ s p
    let j := Fin.last (N C)
    let α := precisionGain p*b j
    0<α ∧ α⁻¹^2≤(10/9:ℝ) := by
  intro b j α
  let c := ∑i,(physicalCoeffs (h:=h) ζ s i)^2
  have hc : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc' : c≤1/128 := by
    change mass (physicalCoeffs ζ s)≤1/128
    rw [physical_mass]
    apply (retained_mass C.p1 ζ s).trans
    nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
  have hα : α=Real.sqrt (VisitSparePrecisionSpeed.spareVariance c p) := by
    have he := V0808GainB2IntegratedGeometry.compact_spare (h:=h) C.p1 ζ rfl hs hp
    change α=VisitCoefficientPhysicalPath.full (precisionGain p) (retained C.p (h+1) ζ s) (Fin.last _) at he
    rw [he,VisitCoefficientPhysicalPath.full,Fin.lastCases_last]
    unfold VisitSparePrecisionSpeed.spareVariance
    have hβ : (precisionGain p)^2=p/(1+p) :=
      Real.sq_sqrt (by positivity)
    rw [hβ,←physical_mass]
    rfl
  rw [hα]
  exact ⟨Real.sqrt_pos.mpr (by linarith [(VisitSparePrecisionSpeed.spare_variance_bounds hc hc' hp).1]),
    V0808GainPairedSignedTrace.spare_inverse_square hc hc' hp⟩

private theorem smooth (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A n→L[ℝ]X) (E : S n≃S n) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (b w : Fin n→ℝ) :
    let L := fun q=>Real.log (obs E (raw k b) q/ref P r D q)
    ContDiff ℝ 2 L ∧ ContDiff ℝ 1 (Z k b E) ∧
      ContDiff ℝ 1 (hRead P r D E k b) ∧ ContDiff ℝ 1 (correction k b w E) := by
  intro L
  let toJ := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let Q := fun y : S n=>((E.symm y).1,(lift (d:=d) b).adjoint (E.symm y).2)
  have hQ : ContDiff ℝ 1 Q :=
    (contDiff_fst.comp (hI.of_le (by norm_num))).prodMk
      (((lift b).adjoint.contDiff.comp contDiff_snd).comp (hI.of_le (by norm_num)))
  have hk' : ContDiff ℝ 2 (mid k) := (hk.log (fun y=>(hkP y).ne')).comp toJ.contDiff
  have hZeq : Z k b E=momScore (mid k) ∘ Q := by
    funext y
    symm
    exact momScore_eq_gradient _ _ ((hk'.differentiable (by norm_num)) (Q y))
  have hZ : ContDiff ℝ 1 (Z k b E) := by
    rw [hZeq]
    exact (momScore_smooth _ hk').comp hQ
  let vol₀ := vol d n
  let : vol₀.IsAddHaarMeasure := by unfold vol₀ vol; infer_instance
  obtain ⟨hR,hRp⟩ := raw_jets _ hk hkP b
  have hF := (VisitFullArrayChart.positive_C2_density_of_chart vol₀ E hE hI _ hR hRp).2
  have hRef := (reference_density P hr D).2
  have hL : ContDiff ℝ 2 L :=
    (hF.1.div hRef.1 (fun y=>(hRef.2 y).ne')).log
      (fun y=>(div_pos (hF.2 y) (hRef.2 y)).ne')
  let ex : (S n→L[ℝ]ℝ)→L[ℝ]A n :=
    ((toDual ℝ (A n)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((compL ℝ (A n) (S n) ℝ).flip (inr ℝ X (A n)))
  have hH : ContDiff ℝ 1 (hRead P r D E k b) :=
    (ex.contDiff.comp (hL.fderiv_right (by norm_num))).sub ((lift b).contDiff.comp hZ)
  let F (y : S n) : A n→L[ℝ]A n := arrayJac E (E.symm y)-ContinuousLinearMap.id ℝ (A n)
  let ext := ((compL ℝ (A n) (S n) (A n)) (snd ℝ X (A n))).comp
    ((compL ℝ (A n) (S n) (S n)).flip (inr ℝ X (A n)))
  have hF₀ : ContDiff ℝ 1 F :=
    (ext.contDiff.comp ((hE.fderiv_right (m:=1) (by norm_num)).comp
      (hI.of_le (by norm_num)))).sub contDiff_const
  have hW : correction k b w E=fun y=>F y (lift w (Z k b E y)) :=
    funext (fun y=>correction_literal _ _ _ _ _)
  refine ⟨hL,hZ,hH,?_⟩
  rw [hW]
  exact hF₀.clm_apply ((lift w).contDiff.comp hZ)

def payOne (P : Measure X) (r : ℝ) (D : A n→L[ℝ]X) (E : S n≃S n)
    (j : Fin n) (k : Joint X→ℝ) (b w : Fin n→ℝ) (p : ℝ) (y : S n) : ℝ :=
  let α := precisionGain p*b j
  ∑i : Fin d,B (observedMark k p b E) (firstMark P r D E k b w p)
    y (std i,0) (α⁻¹ • atom j (std i))

def payTwo (P : Measure X) (r : ℝ) (D : A n→L[ℝ]X) (E : S n≃S n)
    (R I : A n→L[ℝ]A n) (j : Fin n) (k : Joint X→ℝ) (b w : Fin n→ℝ)
    (p : ℝ) (y : S n) : ℝ :=
  let α := precisionGain p*b j
  ∑i : Fin d,B (R ∘ correction k b w E) (secondMark P r D E I k b)
    y (std i,0) (α⁻¹ • atom j (std i))

private theorem smooth_mul_score (F : X→X→L[ℝ]A n) (hF : ContDiff ℝ 2 F)
    (U : Y→ℝ) (hU : ContDiff ℝ 2 U) (q : Y) :
    DifferentiableAt ℝ (fun x=>F x.1 (momScore U x)) q :=
  (((hF.differentiable (by norm_num)).comp differentiable_fst).clm_apply
    (momScore_smooth _ hU).differentiable_one) q

set_option maxHeartbeats 1700000 in
/-- Pointwise spatial identity on both canonical frames, separately,
so the Borel representations are valid before taking side averages. -/
theorem atSide (C : Data d) (ζ : Reduction C.p (h+1))
    (u : Fin (Total C.p (h+1))→ℝ) {s r p v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hr : 0<r) (hp : 10≤p)
    (D : A (M C.p h)→L[ℝ]X) (E : S (M C.p h)≃S (M C.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hX : ∀y,(E y).1=y.1)
    (hD : ∀x,D (atom (Fin.last (N C)) x).2=0)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (k : ℝ→Joint X→ℝ) (hK : ∀t,10≤t→ContDiff ℝ 2 (k t) ∧ ∀x,0<k t x)
    (a : A (M C.p h)) (ν : Measure X) [IsProbabilityMeasure ν]
    (f : S (M C.p h)→ℝ) [IsMarkovKernel (canonicalSpare (Fin.last (N C)) f)]
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) :
    let sr := radial (h:=h) C
    let R := sr.toContinuousLinearMap
    let I := sr.symm.toContinuousLinearMap
    let j := Fin.last (N C)
    let c := ∑i,(physicalCoeffs (h:=h) ζ s i)^2
    let b := column (height:=h) ζ s
    let α := precisionGain p*b p j
    let w := direction (h:=h) ζ u s
    let U := logAt c f j a J p
    let z := observedMark (k p) p (b p) E
    let S₁ := fun t q=>let t' := max 10 t
      firstMark (V0808PaidGainHessian.prior C) r D E (k t') (b t') (w t') t' (fibreMap j a q)
    let S₂ := fun t q=>let t' := max 10 t
      secondMark (V0808PaidGainHessian.prior C) r D E I (k t') (b t') (fibreMap j a q)
    let F₁ := frame c v j a f ν J hJ (fun _=>ContinuousLinearMap.id ℝ X) (S₁ v) S₁
    let F₂ := frame c v j a f ν J hJ (intoN (fixedMultiplier E R a (testedVector C u))) (S₂ v) S₂
    ContDiff ℝ 2 U →
    (∀q,momScore U q=α • z (fibreMap j a q)) →
    ∀q,
      payOne (V0808PaidGainHessian.prior C) r D E j (k p) (b p) (w p) p (fibreMap j a q)=(α⁻¹)^2*F₁.pay v p q ∧
      payTwo (V0808PaidGainHessian.prior C) r D E R I j (k p) (b p) (w p) p (fibreMap j a q)=(α⁻¹)^2*F₂.pay v p q := by
  intro sr R I j c b α w U z S₁ S₂ F₁ F₂ hU hMark q
  let P := V0808PaidGainHessian.prior C
  have hα : 0<α := (spare C ζ hs hp).1
  have hc : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc' : c≤1/128 := by
    change mass (physicalCoeffs ζ s)≤1/128
    rw [physical_mass]
    apply (retained_mass C.p1 ζ s).trans
    nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
  have hL₁ : F₁.lo v p=U := by
    change Function.uncurry (VisitRetainedLikelihoodBridge.relativeJointLog _ _
      (Real.exp (-time (gain c) v p)*gain c v))=_
    rw [lower_gain hc hc',max_eq_right hp]
    rfl
  have hL₂ : F₂.lo v p=U := hL₁
  obtain ⟨hk,hkp⟩ := hK p hp
  obtain ⟨_,hZ,hH,hW⟩ := smooth P hr D E hE hI (k p) hk hkp (b p) (w p)
  have hZE : z=fun y=>(precisionGain p)⁻¹ • Z (k p) (b p) E y := by
    funext y
    simp only [z,observedMark,VisitActualPhaseMomentumL2.score,VisitActualNativeMomentumEnergy.rawRead,Z,
      Function.comp_apply,VisitGainNativeSpare.momentum,gradient,map_smul]
  have hZS : Differentiable ℝ z := hZE ▸ (hZ.const_smul _).differentiable_one
  let U₁ := firstMark P r D E (k p) (b p) (w p) p
  let U₂ := secondMark P r D E I (k p) (b p)
  let W := R ∘ correction (k p) (b p) (w p) E
  have h1 : Differentiable ℝ U₁ :=
    (((lift (b p)).adjoint.contDiff.comp hW).add ((lift (w p)).adjoint.contDiff.comp hH)).const_smul _
      |>.differentiable_one
  have h2 : Differentiable ℝ U₂ := (I.contDiff.comp hH).differentiable_one
  have hWS : Differentiable ℝ W := (R.contDiff.comp hW).differentiable_one
  obtain ⟨hg₁,hg₂⟩ := V0808GainChronologicalSignedRead.multipliers P hr D R E hE hI hX hD
    hSp hShift ζ u s (k p) hk hkp hp a U hα.ne' hMark
  rw [←hL₁] at hg₁
  rw [←hL₂] at hg₂
  have hF₁ : U₁ ∘ fibreMap j a=F₁.φ p := by
    change U₁ ∘ fibreMap j a=S₁ p
    funext x
    change firstMark P r D E (k p) (b p) (w p) p (fibreMap j a x)=
      firstMark P r D E (k (max 10 p)) (b (max 10 p)) (w (max 10 p)) (max 10 p) (fibreMap j a x)
    rw [max_eq_right hp]
  have hF₂ : U₂ ∘ fibreMap j a=F₂.φ p := by
    change U₂ ∘ fibreMap j a=S₂ p
    funext x
    change secondMark P r D E I (k p) (b p) (fibreMap j a x)=
      secondMark P r D E I (k (max 10 p)) (b (max 10 p)) (fibreMap j a x)
    rw [max_eq_right hp]
  have hN₁ : F₁.N=(fun _=>ContinuousLinearMap.id ℝ X) := rfl
  let M₂ := fixedMultiplier E R a (testedVector C u)
  have hN₂ : F₂.N=intoN M₂ := rfl
  have hd₁ : DifferentiableAt ℝ (fun x=>(F₁.N x.1).adjoint (momScore (F₁.lo v p) x)) q := by
    rw [hL₁,hN₁]
    simpa only [adjoint_id,id_apply] using (momScore_smooth _ hU).differentiable_one q
  have hd₂ : DifferentiableAt ℝ (fun x=>(F₂.N x.1).adjoint (momScore (F₂.lo v p) x)) q := by
    rw [hL₂,hN₂]
    simpa only [intoN,adjoint_adjoint] using
      smooth_mul_score M₂ (fixedMultiplier_smooth E hE hI R a (testedVector C u)) U hU q
  have hG₁ : z ∘ fibreMap j a=fun x=>α⁻¹ • ((F₁.N x.1).adjoint (momScore (F₁.lo v p) x)) := by
    rw [hN₁]
    exact hg₁
  have hG₂ : W ∘ fibreMap j a=fun x=>α⁻¹ • ((F₂.N x.1).adjoint (momScore (F₂.lo v p) x)) := by
    rw [hN₂]
    exact hg₂
  exact ⟨V0808GainPhysicalMixedSplit.canonical_trace z U₁ hZS h1 F₁ v p α j a q hG₁ hF₁ hd₁,
    V0808GainPhysicalMixedSplit.canonical_trace W U₂ hWS h2 F₂ v p α j a q hG₂ hF₂ hd₂⟩

/-- The pushed native derivative is the sum of precisely those two
ambient traces. No estimate, signed cancellation or measure change
is used in this algebraic readback. -/
theorem raw (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A n→L[ℝ]X) (E : S n≃S n) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (R I : A n→L[ℝ]A n) (hR : R.adjoint.comp I=ContinuousLinearMap.id ℝ _)
    (j : Fin n) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (b w : Fin n→ℝ) (hPerp : ∑i,b i*w i=0) {p : ℝ} (hp : 10≤p) (y : S n) :
    let α := (precisionGain p*b j)⁻¹
    let L := fun q=>Real.log (obs E (VisitAmbientGainPDE.raw k b) q/ref P r D q)
    let W := push E (VisitAmbientGainPDE.full k b w)
    (∑i : Fin d,(bil L W (std i,0) (α • atom j (std i)) y+
                 bil L W (α • atom j (std i)) (std i,0) y))=
      payOne P r D E j k b w p y+payTwo P r D E R I j k b w p y := by
  intro α L W
  let z := observedMark k p b E
  have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  obtain ⟨hL,hZ,hH,hW⟩ := smooth P hr D E hE hI k hk hkP b w
  have hz : z=fun x=>(precisionGain p)⁻¹ • Z k b E x := by
    funext y
    simp only [z,observedMark,VisitActualPhaseMomentumL2.score,VisitActualNativeMomentumEnergy.rawRead,Z,
      Function.comp_apply,VisitGainNativeSpare.momentum,gradient,map_smul]
  have hD : Differentiable ℝ z := hz ▸ (hZ.const_smul _).differentiable_one
  have hNor : Z k b E=fun x=>precisionGain p • z x := by
    rw [hz]
    funext x
    rw [smul_smul,mul_inv_cancel₀ hβ,one_smul]
  have hOne (i : Fin d) := V0808GainPhysicalMixedSplit.native_point k hk hkP b w hPerp E
    (hE.of_le (by norm_num)) (hI.of_le (by norm_num)) hX L hL (precisionGain p) z hD hNor R I hR y
    (std i,0) (α • atom j (std i)) hH.differentiable_one hW.differentiable_one
  unfold payOne payTwo
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact hOne i


open VisitStackThirdCalculus (PricedThird)
open VisitStackPriceCalculus (Priced)
open VisitDensityRatioCalculus (RatioTwo)
open ExponentialSquareMoment (HasMoment)

/-- Exact signed lower lanes are each absolutely integrable, by the
original priced jet on the exact observed distribution. -/
theorem integrable (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A n→L[ℝ]X) (E : S n≃S n) (hE : PricedThird E) (hIP : Priced E.symm)
    (hI : ContDiff ℝ 3 E.symm)
    (R I : A n→L[ℝ]A n) (j : Fin n)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (b w : Fin n→ℝ) (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (hRaw : RatioTwo (VisitAmbientGainPDE.raw k b)) {p : ℝ} (hp : 10≤p)
    (Γ : Measure (S n)) [IsFiniteMeasure Γ] (hΓ : HasMoment Γ) :
    Integrable (payOne P r D E j k b w p) Γ ∧ Integrable (payTwo P r D E R I j k b w p) Γ := by
  have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  obtain ⟨_,hz,_,_,hU,hW,hQ⟩ := V0808GainPairedSignedMoment.jets P hr D E hE hIP hI
    k hk hkP b w hb hRaw p hβ R I
  constructor
  · unfold payOne
    exact integrable_finsetSum _ (fun i _=>V0808GainPairedSignedMoment.bil_integrable Γ hΓ hz hU
      (std i,0) ((precisionGain p*b j)⁻¹ • atom j (std i)))
  · unfold payTwo
    exact integrable_finsetSum _ (fun i _=>V0808GainPairedSignedMoment.bil_integrable Γ hΓ hW hQ
      (std i,0) ((precisionGain p*b j)⁻¹ • atom j (std i)))

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedWindowRead.spare
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedWindowRead.atSide
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedWindowRead.raw
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedWindowRead.integrable
end
end ColdStartV13.V0808GainChronologicalMixedWindowRead
