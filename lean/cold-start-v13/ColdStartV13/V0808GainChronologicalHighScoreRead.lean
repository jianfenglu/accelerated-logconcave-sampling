import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalWeightedRead
import ColdStartV13.V0808GainChronologicalUpperPosition
import ColdStartV13.V0808GainChronologicalLengthB2
import ColdStartV13.V0808GainStaticCurvature

/-! Upper paired score cost equals the actual native position,
static curvature and held B2 squares. This is an exact pointwise
read before global high-law integration. -/
namespace ColdStartV13.V0808GainChronologicalHighScoreRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek peek_atom)
open VisitNativeBracketNormalization (fibreMap)
open VisitNativeTranslatedReference (ref)
open VisitStackOriginalWeightedScore (dx)
open VisitPositionMixedScore (momScore)
open VisitPositionHessianRoot (hessianRoot)
open VisitGramGeometry (hsSq)
open VisitActualMatrixAdjoint (std)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitGeneralSideFrame (Frame)
open VisitNativeAugmentedTest (intoN)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainNativeWindowB2Charge (fixedArray)
open V0808GainChronologicalSideFrames (testedVector radial)
open V0808GainUpperSideThinLog (sidePotential conditionalLog)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainStaticCurvature (potential potential_C2 potential_psd squared)
open V0808PaidGainHessian (prior root)
open ComparisonPhysicalDraws (readBlock)
open scoped ContDiff BigOperators ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {d h n : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

theorem side_erase (j : Fin n) (a : A n) (q : Y) (ha : readBlock j a=0) :
    fixedArray j (fibreMap j a q)=a := by
  let y := fibreMap j a q
  have hy : y=(q.1,a)+atom j q.2 := rfl
  have hp : peek j y=q.2 := by
    rw [hy,map_add,peek_atom,ite_eq_left rfl]
    change readBlock j a+q.2=q.2
    rw [ha,zero_add]
  change y.2-(atom j (peek j y)).2=a
  rw [hp,hy,Prod.snd_add,add_sub_cancel_right]

theorem side_center (j : Fin n) (a : A n) (q : Y)
    (D : A n→L[ℝ]X) (hD : ∀z,D (atom j z).2=0) :
    (fibreMap j a q).1+D (fibreMap j a q).2=q.1+D a := by
  have h₁ : (fibreMap j a q).1=q.1 := by
    change q.1+0=q.1
    exact add_zero _
  have h₂ : (fibreMap j a q).2=a+(atom j q.2).2 := rfl
  rw [h₁,h₂,map_add,hD,add_zero]

theorem components (C : Data d) (ζ : Reduction C.p (h+1))
    (u : Fin (Total C.p (h+1))→ℝ) (s v : ℝ) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (D : A (M C.p h)→L[ℝ]X) (E : S (M C.p h)≃S (M C.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hD : ∀x,D (atom (Fin.last (N C)) x).2=0)
    (k : Joint X→ℝ) (g : S (M C.p h)→ℝ) (hg : ∀y,0<g y)
    (a : A (M C.p h)) (ha : readBlock (Fin.last (N C)) a=0)
    (hM : 0<sideTotal (Fin.last (N C)) a g)
    (F₁ : Frame (Fin d) (Fin d)) (F₂ : Frame (Fin d) (Fin (M C.p h)×Fin d)) :
    let j := Fin.last (N C)
    let J := potential C r D a
    let L := fun y=>Real.log (g y/ref (prior C) (r^2) D y)
    let b := column (height:=h) ζ s v
    let α := precisionGain v*b j
    let Z := observedMark k v b E
    let R := (radial (h:=h) C).toContinuousLinearMap
    let W := fixedMultiplier E R a (testedVector C u)
    let U := Function.uncurry (F₁.upper v)
    Differentiable ℝ L → Differentiable ℝ U →
    U=conditionalLog (prior C) (r^2) D j a g (sideTotal j a g) →
    F₂.κ=F₁.κ → F₂.A=F₁.A → F₂.gain=F₁.gain →
    F₁.J=J → F₂.J=J →
    F₁.N=(fun _=>ContinuousLinearMap.id ℝ X) → F₂.N=intoN W →
    (∀q,momScore U q=α • Z (fibreMap j a q)) →
    ∀q : Y,let y := fibreMap j a q
      let B := root C r hr (y.1+D y.2)
      let C₂ := fderiv ℝ (fun x=>fixedMultiplier E R (fixedArray j y) (testedVector C u) x (α • Z y)) y.1
      F₁.pos v q=dx (fderiv ℝ L y) ∧ F₂.pos v q=dx (fderiv ℝ L y) ∧
      ‖F₁.weighted v q‖^2=‖B (α • Z y)‖^2 ∧
      ‖F₂.weighted v q‖^2=‖B (α • Z y)‖^2+hsSq (std (I:=Fin d)) C₂ := by
  intro j J L b α Z R W U hL hU hLog hκ hA hgain hJ₁ hJ₂ hN₁ hN₂ hMom q y B C₂
  let hJ := potential_C2 C hr D a
  have hPSD := potential_psd C hr hr₁ D a
  have hpos₁ := V0808GainChronologicalUpperPosition.read (prior C) (sq_pos_of_pos hr)
    D j hD a ha g hg hM F₁.κ F₁.A (F₁.gain v) hLog hL q
  have hpos₂ : F₂.pos v q=F₁.pos v q := by
    unfold Frame.pos Frame.upper
    rw [hκ,hA,hgain]
  have hw := V0808GainChronologicalWeightedRead.actual C ζ u s v k E hE hI
    F₁.κ F₁.A J hJ hPSD (F₁.gain v) a q (hU q) (hMom q)
  have hweighted₁ : F₁.weighted v q=
      VisitMomentumCurvatureContraction.weightedScore (F₁.κ q.1)
        (VisitPositionAugmentedHessian.hNRoot J hJ (fun _=>ContinuousLinearMap.id ℝ X) q.1) (F₁.gain v) q.2 := by
    unfold Frame.weighted
    have he : VisitPositionAugmentedHessian.hNRoot F₁.J F₁.J2 F₁.N q.1=
        VisitPositionAugmentedHessian.hNRoot J hJ (fun _=>ContinuousLinearMap.id ℝ X) q.1 := by
      rw [hN₁]
      have hEq (J' : X→ℝ) (hJ' : ContDiff ℝ 2 J') (he : J'=J) :
          VisitPositionAugmentedHessian.hNRoot J' hJ' (fun _=>ContinuousLinearMap.id ℝ X) q.1=
            VisitPositionAugmentedHessian.hNRoot J hJ (fun _=>ContinuousLinearMap.id ℝ X) q.1 := by
        subst J'
        rfl
      exact hEq F₁.J F₁.J2 hJ₁
    rw [he]
  have hweighted₂ : F₂.weighted v q=
      VisitMomentumCurvatureContraction.weightedScore (F₁.κ q.1)
        (VisitPositionAugmentedHessian.hNRoot J hJ (intoN W) q.1) (F₁.gain v) q.2 := by
    unfold Frame.weighted
    have he : VisitPositionAugmentedHessian.hNRoot F₂.J F₂.J2 F₂.N q.1=
        VisitPositionAugmentedHessian.hNRoot J hJ (intoN W) q.1 := by
      rw [hN₂]
      have hEq (J' : X→ℝ) (hJ' : ContDiff ℝ 2 J') (he : J'=J) :
          VisitPositionAugmentedHessian.hNRoot J' hJ' (intoN W) q.1=
            VisitPositionAugmentedHessian.hNRoot J hJ (intoN W) q.1 := by
        subst J'
        rfl
      exact hEq F₂.J F₂.J2 hJ₂
    rw [hκ,hgain,he]
  have hB : ‖hessianRoot J hJ q.1 (α • Z y)‖^2=‖B (α • Z y)‖^2 := by
    have he := squared C hr hr₁ D a q.1 (α • Z y)
    rw [←side_center j a q D hD] at he
    exact he
  have hC : fderiv ℝ (fun x=>W x (α • Z y)) q.1=C₂ := by
    unfold C₂ W
    have hy : q.1=y.1 := by
      change q.1=q.1+0
      exact (add_zero _).symm
    rw [show fixedArray j y=a from side_erase j a q ha,hy]
  have hi : ‖F₁.weighted v q‖^2=‖B (α • Z y)‖^2 := by
    have h := V0808GainChronologicalWeightedRead.unaugmented F₁.κ F₁.A J hJ hPSD q
      (F₁.gain v) (hU q)
    rw [hweighted₁]
    exact h.trans ((congrArg (fun z : X=>‖hessianRoot J hJ q.1 z‖^2) (hMom q)).trans hB)
  have hs : ‖F₁.weighted v q‖^2+‖F₂.weighted v q‖^2=
      2*‖B (α • Z y)‖^2+hsSq (std (I:=Fin d)) C₂ := by
    rw [hweighted₁,hweighted₂]
    exact hw.trans (congrArg₂ (fun x y : ℝ=>2*x+y) hB
      (congrArg (hsSq (std (I:=Fin d))) hC))
  refine ⟨hpos₁,hpos₂.trans hpos₁,hi,?_⟩
  linarith only [hs,hi]

end
end ColdStartV13.V0808GainChronologicalHighScoreRead
#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighScoreRead.side_erase
#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighScoreRead.components
