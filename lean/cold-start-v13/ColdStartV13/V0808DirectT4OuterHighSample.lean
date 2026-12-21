import ColdStartV13.V0808DirectT4OuterHighPrice
import ColdStartV13.V0808DirectT4OuterPriceMeas
import ColdStartV13.V0808DirectT4OuterDeltaSample
import ColdStartV13.V0808DirectUnweightNative

/-! Measurable high-energy envelope on exactly the native sampled
time/length/bracket product. The true high score and weighted root cost
are bounded before precision averaging. -/
namespace ColdStartV13.V0808DirectT4OuterHighSample
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt scoreN)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead zeroLocal)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher)
open ColdStartV13.V0808InitialHeldWeightedAv (bracketRead)
open ColdStartV13.V0808InitialHEBWeightedRay (cost)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy)
open ColdStartV13.V0808DirectNativeKernel (Param β e s)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectNativeProject (window)
open ColdStartV13.V0808DirectFibreTonelli (raw)
open ColdStartV13.V0808DirectTapeFields (render render_meas lagSq lag_meas)
open ColdStartV13.V0808DirectPhysicalBorel (clipClock clipClock_eq)
open ColdStartV13.V0808DirectT4ClockFaceBills (Ew)
open ColdStartV13.V0808DirectT4ClockWindowH (eu)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)
local notation "P" => (ℝ×ℝ)×ℝ
local notation "I" => Icc (0:ℝ) (1/2)
local notation "S" => Icc (0:ℝ) (1/16)

/-- Both literal positions of the old native score, measured after the
original compact render with the time clip only outside its support. -/
def lagTape (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (y : Tape C) : ℝ≥0∞ :=
  let a := render C Λ (zeroLocal C.p C.H) y
  lagSq C a+ENNReal.ofReal (‖paid C (clipClock a.1) a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2‖^2)

def weightTape (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (y : Tape C) : ℝ≥0∞ :=
  let a := render C Λ (zeroLocal C.p C.H) y
  cost C (clipClock a.1) (a.2.1.2,a.2.2)

theorem lag_tape_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    Measurable (lagTape C Λ) :=
  (((lag_meas C).norm.pow_const 2).ennreal_ofReal.add
    (((V0808DirectT4OuterPriceMeas.paid_meas C).norm.pow_const 2).ennreal_ofReal)).comp
      (render_meas C Λ (zeroLocal C.p C.H))

set_option maxHeartbeats 550000 in
theorem weight_tape_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    Measurable (weightTape C Λ) := by
  let A := ℝ×((ℝ×X)×(X×X))
  let read : A→ℝ×Q := fun a=>(a.1,(a.2.1.2,a.2.2))
  let w : ℝ×Q→ℝ≥0∞ := fun a=>cost C (clipClock a.1) a.2
  let tape : Tape C→A := render C Λ (zeroLocal C.p C.H)
  have mRead : Measurable read :=
    measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd)
  have mW : Measurable w := V0808DirectT4OuterPriceMeas.cost_meas C
  have mTape : Measurable tape := render_meas C Λ (zeroLocal C.p C.H)
  have mCost : Measurable (w ∘ read) := mW.comp mRead
  change Measurable ((w ∘ read) ∘ tape)
  exact mCost.comp mTape

def lagCost (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : P→ℝ≥0∞ :=
  raw C Λ (zeroLocal C.p C.H) (lagTape C Λ)

def weightCost (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : P→ℝ≥0∞ :=
  raw C Λ (zeroLocal C.p C.H) (weightTape C Λ)

def envelopeENN (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (Fisher : ℝ≥0∞) (q : P) : ℝ≥0∞ :=
  2*Fisher+(2*lagCost C Λ q+weightCost C Λ q)

def envelope (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (Fisher : ℝ≥0∞) (q : P) : ℝ := (envelopeENN C Λ Fisher q).toReal

private theorem rootslot (C : Data d) :
    ((0:Fin (Total C.p C.H)).castSucc : Fin (Total C.p C.H+1))=0 := Fin.ext (by simp)

private theorem lag_point (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {t r p : ℝ} (ht : t∈I) (hr : r∈S) (hp : 10≤p) (x : X)
    (y : ArraySpace (Total C.p C.H+1) d) :
    let μ := Λ.condKernel x
    let b := V0808DirectNativeKernel.β (d:=d) ((r,x),p)
    let E := e C (zeroLocal C.p C.H) ((r,x),p)
    lagTape C Λ ((t,((r,x),p)),y) = ENNReal.ofReal
      (∑ j : Bool×Fin d,(residual μ b E (bareScore C t x j) (scoreN C t x j) y)^2) := by
  intro μ b E
  let r0 := readBlock (0:Fin (Total C.p C.H+1)) y
  let Z := z μ b (normalizedRead b E y)
  let ζ := zeroLocal C.p C.H
  have hr' : s (d:=d) ((r,x),p)=r := clip_eq hr
  have hb : b=VisitCoefficientJointHessianPrice.gain p := by
    unfold b V0808DirectNativeKernel.β V0808DirectNativeKernel.p
    rw [max_eq_right hp]
  have hE : E=VisitCoefficientPhysicalPath.full (VisitCoefficientJointHessianPrice.gain p)
      (VisitCoefficientPhysicalPath.retained C.p C.H ζ r) := by
    unfold E e
    rw [hr',←hb]
  have hTrue := (V0808DirectPhysicalRows.actual C ht μ x ζ r hp y).1
  have hFalse (i : Fin d) := V0808DirectHeldFalseSquare.row C ht μ x ζ r hp y i
  change ENNReal.ofReal (‖V0808DirectPhysicalRows.lag C (clipClock t) x (s ((r,x),p)) r0 Z‖^2)+
    ENNReal.ofReal (‖paid C (clipClock t) (s ((r,x),p)) x r0 Z‖^2)=_
  rw [clipClock_eq ht,hr',←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply congrArg ENNReal.ofReal
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool,
    hb,hE]
  have h1 (i : Fin d) : V0808DirectPhysicalRows.lag C t x r r0 Z i =
      residual μ (VisitCoefficientJointHessianPrice.gain p)
        (VisitCoefficientPhysicalPath.full (VisitCoefficientJointHessianPrice.gain p)
          (VisitCoefficientPhysicalPath.retained C.p C.H ζ r))
        (bareScore C t x (true,i)) (scoreN C t x (true,i)) y := by
    have hh := (hTrue i).symm
    dsimp only [zslot] at hh
    simpa only [r0,Z,hb,hE,rootslot C] using hh
  have h0 (i : Fin d) : paid C t r x r0 Z i =
      residual μ (VisitCoefficientJointHessianPrice.gain p)
        (VisitCoefficientPhysicalPath.full (VisitCoefficientJointHessianPrice.gain p)
          (VisitCoefficientPhysicalPath.retained C.p C.H ζ r))
        (bareScore C t x (false,i)) (scoreN C t x (false,i)) y := by
    have hh := (hFalse i).symm
    dsimp only [zslot] at hh
    simpa only [r0,Z,hb,hE,rootslot C] using hh
  simp only [h1,h0]

theorem lag_fixed (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {t r p : ℝ} (ht : t∈I) (hr : r∈S) (hp : 10≤p) :
    lagCost C Λ ((t,r),p)=∫⁻ x,scoreEnergy C t Λ (zeroLocal C.p C.H) r x p ∂Λ.fst := by
  unfold lagCost raw
  apply lintegral_congr
  intro x
  dsimp only [scoreEnergy,energyAt]
  let q : Param d := ((r,x),p)
  have hb : β q=VisitCoefficientJointHessianPrice.gain p := by
    unfold q β V0808DirectNativeKernel.p
    rw [max_eq_right hp]
  have he : e C (zeroLocal C.p C.H) q=
      VisitCoefficientPhysicalPath.full (β q)
        (VisitCoefficientPhysicalPath.retained C.p C.H (zeroLocal C.p C.H) r) := by
    unfold e
    rw [show s q=r from clip_eq hr]
  rw [←hb,←he]
  exact lintegral_congr (μ:=(sourceRetainedJoint (Λ.condKernel x)
    (axis (β q) (e C (zeroLocal C.p C.H) q)) (β q)).fst)
    (fun y=>lag_point C Λ ht hr hp x y)

theorem weight_fixed (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {t r p : ℝ} (ht : t∈I) (hr : r∈S) (hp : 10≤p) :
    weightCost C Λ ((t,r),p)=pricedRead (grid:=C.p) C.H Λ r p (cost C t) := by
  unfold weightCost raw pricedRead
  apply lintegral_congr
  intro x
  change (let q : Param d := ((r,x),p)
    ∫⁻ y,weightTape C Λ ((t,q),y) ∂(sourceRetainedJoint (Λ.condKernel x)
      (axis (β q) (e C (zeroLocal C.p C.H) q)) (β q)).fst)=_
  have hs' : s (d:=d) ((r,x),p)=r := clip_eq hr
  have hp' : β (d:=d) ((r,x),p)=VisitSparePhysical.precisionGain p := by
    unfold β V0808DirectNativeKernel.p
    rw [max_eq_right hp]
    rfl
  simp only [weightTape,render,clipClock_eq ht,e,hs',hp',V0808DirectNativeKernel.x,rootslot C]

theorem measurable_envelopeENN (C : Data d) (step : ℕ) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (Fisher : ℝ≥0∞) : Measurable (envelopeENN C Λ Fisher) := by
  let ζ := zeroLocal C.p C.H
  obtain ⟨M,hM⟩ := V0808DirectNativeWindow.shared C step Λ ζ
  have hL : Measurable (lagCost C Λ) := (V0808DirectFibreTonelli.actual C step Λ ζ M hM
    (lagTape C Λ) (lag_tape_meas C Λ)).1
  have hW : Measurable (weightCost C Λ) := (V0808DirectFibreTonelli.actual C step Λ ζ M hM
    (weightTape C Λ) (weight_tape_meas C Λ)).1
  exact measurable_const.add ((measurable_const.mul hL).add hW)

end
end ColdStartV13.V0808DirectT4OuterHighSample

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighSample.lag_fixed
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighSample.weight_fixed
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighSample.measurable_envelopeENN
