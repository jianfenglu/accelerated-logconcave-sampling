import ColdStartV13.VisitImpulseCompactObservedRaw

namespace ColdStartV13.VisitImpulseCompactObservedTest
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactLagRead ColdStartV13.VisitImpulseCompactObservedRaw
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseNativeLagBill ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitImpulseCompactPhysicalCoeff
open scoped ENNReal
noncomputable section

variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "Z" => ArraySpace (M p h) d
local notation "Wn" => VisitTerminalAllLabels.size

def nativeRawLaw (μ : Measure X) (x : X) (time : ℕ) (g₁ g₂ w : ℝ) : Measure Z :=
  let β := precisionGain w
  let n := (paddedRows p (h+1) (Wn p h) g₁ g₂).length
  let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
  let e := spareCompletion (paddedCoeff p (h+1) (Wn p h) g₁ g₂)
  let j := Fin.last n
  let a := spareGain e j β
  let raw := fun u : (X×X)×(Realization d×X)=>
    attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) u.1.1
      (taggedArray (actualMixedTags (h+1) time g₁ g₂ (paths p h)) u.2.1,u.2.2)
  (((μ.prod (Measure.dirac x)).prod ((baseMeasure d).prod (stdGaussian X))).map raw).map
    (castArray (congrArg (·+1) eqn))

/-- Measurable tests can be moved from the literal static finite-p
array to the actual padded coefficient law without changing any
Gaussian, momentum read, or physical clock parameter. In particular
the spare-free signed defect is such a test, not the p_A score
which is kept at its genuine finite precision. -/
theorem test (hp : 1≤p) (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (time : ℕ)
    (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) (T : Z→ℝ≥0∞)
    (hT : AEMeasurable T (nativeRawLaw (p:=p) (h:=h) μ x time g₁ g₂ w)) :
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let v := full β (retained p (h+1) (ones (p:=p) (h:=h)) s)
    (∫⁻ b,T b ∂nativeRawLaw (p:=p) (h:=h) μ x time g₁ g₂ w)=
      ∫⁻ y,T (keep (select (p:=p) (h:=h)) y) ∂(sourceRetainedJoint μ (axis β v) β).fst := by
  intro β s v
  let R := keep (d:=d) (select (p:=p) (h:=h))
  have hLaw : ((sourceRetainedJoint μ (axis β v) β).fst).map R=
      nativeRawLaw (p:=p) (h:=h) μ x time g₁ g₂ w :=
    actual_keep (d:=d) (h:=h) hp μ x time g₁ g₂ hw
  rw [←hLaw] at hT ⊢
  exact lintegral_map' hT R.continuous.measurable.aemeasurable

/-- Consume the exact native radius-scaled hhat on the original
conditional static bank. This is a same-law rewrite only, not a
numerical assertion and not a claim of p-invariance for hhat. -/
theorem lag_test (hp : 1≤p) (F : Frame p q L X) (u : Icc (0:ℝ) 1)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (time : ℕ)
    (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) (vtx : N p h) :
    let r := radius q vtx.val.2.1 (rayPath vtx.val)
    let hr := radius_bounds F.q_pos F.q_ceil vtx.val.2.1 (rayPath vtx.val)
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let ζ := ones (p:=p) (h:=h)
    let e := full β (retained p (h+1) ζ s)
    let K := select (p:=p) (h:=h)
    let E := (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap
    let T := fun b : Z=>
      ENNReal.ofReal (‖r⁻¹ • (compactMark F g₁ g₂ u x μ β (e ∘ K) vtx b).comp E‖^2)
    let H := fun y : Y=>
      let α := VisitCoefficientFreshPhysicalCenter.center F x vtx.val.2.1 (rayPath vtx.val) y
      let z := (readBlock (noise (tag vtx)).castSucc y,readBlock (active (tag vtx)).castSucc y)
      let g := hhatCLM (fun v=>phi0 F hr.1 hr.2 u (α,v)) (pA μ β e (tag vtx) y) z
      ENNReal.ofReal (‖r⁻¹ • g.comp E‖^2)
    AEMeasurable T (nativeRawLaw (p:=p) (h:=h) μ x time g₁ g₂ w) →
    (∫⁻ b,T b ∂nativeRawLaw (p:=p) (h:=h) μ x time g₁ g₂ w)=
      ∫⁻ y,H y ∂(sourceRetainedJoint μ (axis β e) β).fst := by
  intro r hr β s ζ e K E T H hT
  rw [test (h:=h) hp μ x time g₁ g₂ hw T hT]
  apply lintegral_congr
  intro y
  exact (mark_radius_sq F g₁ g₂ u x y μ β ζ s vtx).symm

end
end ColdStartV13.VisitImpulseCompactObservedTest
#print axioms ColdStartV13.VisitImpulseCompactObservedTest.test
#print axioms ColdStartV13.VisitImpulseCompactObservedTest.lag_test

