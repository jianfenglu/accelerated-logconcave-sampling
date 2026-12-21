import ColdStartV13.V0808MixedT4SignedJointDelta
import ColdStartV13.V0808MixedT4SignedGlobalFubini

/-! Borel representatives for the two raw scalar payoffs on the actual
precision/retained/noise tape. The retraction appears only in this
representative, with exact equality on the original carried arrays. -/
namespace ColdStartV13.V0808MixedT4SignedTapeBorel
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace BigOperators
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.GaussianSobolev (basisDir partialD)
open ColdStartV13.VisitPositionClockMarker (momentumBlock momentumSlot lowerMomentum)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808DirectT4ClockLowerCarrierJets (clean clean_carrier clean_eq W)
open ColdStartV13.V0808MixedT4SignedJointDelta (Dclean delta_borel)
open ColdStartV13.V0808MixedT4SignedNativeRows (φ row)
open ColdStartV13.V0808MixedT4SignedNativeIPP (dir slice_fderiv)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
open ColdStartV13.V0808MixedT4RawScalarTape (High)
open ColdStartV13.V0808MixedT4SignedActualRead (tapeRead)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerDerivative lowerReference)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X
local notation "e" => std (I:=Fin d)

abbrev TapeArg (D : Inputs d) := (ℝ×D.Erased)×S

def scalarRow (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ)
    (i j : Fin d) (q : ℝ×D.Erased) : S→ℝ :=
  row D E t q.1 (clean D q.2) i j

def scalarDelta (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ)
    (j : Fin d) (b : D.Erased) : S→ℝ := φ D E t (clean D b) j

private theorem read_pair_borel {P A V : Type*}
    [MeasurableSpace P] [MeasurableSpace A] [MeasurableSpace V]
    (c : A→A) (hc : Measurable c) :
    Measurable (fun q : (P×A)×(V×V)=>(q.2.1,c q.1.2)) ∧
    Measurable (fun q : (P×A)×(V×V)=>(c q.1.2,q.2.1)) := by
  have ha : Measurable (fun q : (P×A)×(V×V)=>q.1.2) :=
    measurable_snd.comp measurable_fst
  have hv : Measurable (fun q : (P×A)×(V×V)=>q.2.1) :=
    measurable_fst.comp measurable_snd
  exact ⟨hv.prodMk (hc.comp ha),(hc.comp ha).prodMk hv⟩

private theorem clean_meas (D : Inputs d) :
    Measurable (clean D : D.Erased→D.Erased) :=
  (clean D).measurable

private theorem op_eval_measurable (u : X) : Measurable (fun L : Op=>L u) :=
  ContinuousLinearMap.measurable_apply (𝕜:=ℝ) (E:=X) (F:=X) u

private theorem jet_eval_measurable (z : X) :
    Measurable (fun L : S→L[ℝ]X=>L ((0:X),z)) :=
  ContinuousLinearMap.measurable_apply (𝕜:=ℝ) (E:=S) (F:=X) ((0:X),z)

private theorem slot_eval (B : S→L[ℝ]X) (z : X) :
    momentumSlot (I:=Fin d) B z=B ((0:X),z) := rfl

private theorem matrix_row_borel {A : Type*} [MeasurableSpace A]
    (u z : X) (n : A→Op) (b : A→(S→L[ℝ]X))
    (hn : Measurable n) (hb : Measurable b) :
    Measurable (fun q=>inner ℝ u ((n q).adjoint (momentumSlot (I:=Fin d) (b q) z))) := by
  have hN : Measurable (fun q : A=>n q u) := (op_eval_measurable u).comp hn
  have hB : Measurable (fun q : A=>b q ((0:X),z)) := (jet_eval_measurable z).comp hb
  have hCore : Measurable (fun q : A=>inner ℝ (n q u) (b q ((0:X),z))) :=
    Continuous.measurable2
      (continuous_inner : Continuous (fun v : X×X=>inner ℝ v.1 v.2)) hN hB
  have hEq : (fun q : A=>inner ℝ u ((n q).adjoint (momentumSlot (I:=Fin d) (b q) z))) =
      (fun q : A=>inner ℝ (n q u) (b q ((0:X),z))) := by
    funext q
    rw [slot_eval]
    exact ContinuousLinearMap.adjoint_inner_right (n q) u (b q ((0:X),z))
  exact hEq.symm ▸ hCore

set_option maxHeartbeats 1000000 in
private theorem row_value_borel (D : Inputs d)
    {E : D.Ambient≃D.Ambient} {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hJet : Measurable (fun q : TapeArg D=>fderiv ℝ (W D E t q.1) q.2))
    (i j : Fin d) : Measurable (Function.uncurry (scalarRow D E t i j)) := by
  let r : TapeArg D→X×D.Erased := fun q=>(q.2.1,clean D q.1.2)
  let N : X×D.Erased→Op := chosen D E
  let n : TapeArg D→Op := N ∘ r
  let b : TapeArg D→(S→L[ℝ]X) := fun q=>fderiv ℝ (W D E t q.1) q.2
  have hr : Measurable r := (read_pair_borel (P:=ℝ) (V:=X) (clean D) (clean_meas D)).1
  have hNc : Continuous N := (native_contract D (t:=t) ht E he).1
  have hNm : Measurable N := hNc.measurable
  have hn : Measurable n := hNm.comp hr
  have hb : Measurable b := hJet
  have hEq : Function.uncurry (scalarRow D E t i j) =
      fun q=>inner ℝ (e j) ((n q).adjoint (momentumSlot (I:=Fin d) (b q) (e i))) := rfl
  rw [hEq]
  exact matrix_row_borel (e j) (e i) n b hn hb

theorem row_borel (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (i j : Fin d) :
    Measurable (Function.uncurry (scalarRow D E t i j)) ∧
    Measurable (fun q : TapeArg D=>fderiv ℝ (scalarRow D E t i j q.1) q.2) := by
  have hJet : Measurable (fun q : TapeArg D=>fderiv ℝ (W D E t q.1) q.2) :=
    (V0808DirectT4ClockLowerCarrierJets.actual D hξ hpaths E ht he hE hEi).2.2.1
  have hM := row_value_borel D ht he hJet i j
  have hd (q : ℝ×D.Erased) : Differentiable ℝ (scalarRow D E t i j q) := by
    change Differentiable ℝ (row D E t q.1 (clean D q.2) i j)
    exact ((V0808MixedT4SignedLocalIntegrable.raw_rows D hξ hpaths ht he (clean D q.2)
      (clean_carrier D q.2)).2 q.1 i j).1.differentiable_one
  exact ⟨hM,V0808BorelSpatialJets.fderiv_joint (scalarRow D E t i j) hM hd⟩

theorem delta_eval_borel (D : Inputs d) {E : D.Ambient≃D.Ambient} {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) (j : Fin d) :
    Measurable (Function.uncurry (scalarDelta D E t j)) ∧
    Measurable (fun q : D.Erased×S=>fderiv ℝ (scalarDelta D E t j q.1) q.2) := by
  have hM : Measurable (Function.uncurry (scalarDelta D E t j)) :=
    (innerSL ℝ (e j)).continuous.measurable.comp (delta_borel D ht he).1
  refine ⟨hM,V0808BorelSpatialJets.fderiv_joint _ hM (fun b=>?_ )⟩
  exact (innerSL ℝ (e j)).differentiable.comp
    (V0808MixedT4SignedDeltaJet.actual D ht E he (clean D b) (clean_carrier D b)).1.differentiable_one

/-- Native projected scalar integrands, jointly Borel including p. -/
def diffCore (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (q : TapeArg D) : ℝ :=
  ∑ j : Fin d,∑ i : Fin d,fderiv ℝ (scalarDelta D E t j q.1.2) q.2 (dir i)*
    scalarRow D E t i j q.1 q.2

def refCore (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (q : TapeArg D) : ℝ :=
  ∑ j : Fin d,∑ i : Fin d,scalarDelta D E t j q.1.2 q.2*
    (partialD i (D.heatField t (clean D q.1.2)) q.2.1*scalarRow D E t i j q.1 q.2-
      fderiv ℝ (scalarRow D E t i j q.1) q.2 (dir i))

private theorem eval_measurable {A U : Type*} [MeasurableSpace A]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace (U→L[ℝ]ℝ)] [BorelSpace (U→L[ℝ]ℝ)]
    {f : A→(U→L[ℝ]ℝ)} (hf : Measurable f) (u : U) :
    Measurable (fun a=>f a u) :=
  (ContinuousLinearMap.apply ℝ ℝ u).continuous.measurable.comp hf

private theorem sum_borel {A I : Type*} [MeasurableSpace A] [Fintype I]
    (F : I→I→A→ℝ) (hF : ∀ j i,Measurable (F j i)) :
    Measurable (fun z=>∑ j,∑ i,F j i z) :=
  Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun i _=>hF j i))

private theorem diff_borel (D : Inputs d) {E : D.Ambient≃D.Ambient} {t : ℝ}
    (hRow : ∀ i j : Fin d,Measurable (Function.uncurry (scalarRow D E t i j)))
    (hDel : ∀ j : Fin d,Measurable
      (fun q : D.Erased×S=>fderiv ℝ (scalarDelta D E t j q.1) q.2)) :
    Measurable (diffCore D E t) := by
  let r : TapeArg D→D.Erased×S := fun q=>(q.1.2,q.2)
  have hr : Measurable r := measurable_fst.snd.prodMk measurable_snd
  have hDel' (i j : Fin d) : Measurable
      (fun q : TapeArg D=>fderiv ℝ (scalarDelta D E t j q.1.2) q.2 (dir i)) :=
    eval_measurable ((hDel j).comp hr) (dir i)
  unfold diffCore
  exact sum_borel _ (fun j i=>(hDel' i j).mul (hRow i j))

private theorem ref_borel (D : Inputs d) {E : D.Ambient≃D.Ambient} {t : ℝ}
    (hRow : ∀ i j : Fin d,Measurable (Function.uncurry (scalarRow D E t i j)))
    (hRowD : ∀ i j : Fin d,Measurable
      (fun q : TapeArg D=>fderiv ℝ (scalarRow D E t i j q.1) q.2))
    (hDel : ∀ j : Fin d,Measurable (Function.uncurry (scalarDelta D E t j)))
    (hHeat : Measurable (fun q : TapeArg D=>fderiv ℝ (D.heatField t (clean D q.1.2)) q.2.1)) :
    Measurable (refCore D E t) := by
  let r : TapeArg D→D.Erased×S := fun q=>(q.1.2,q.2)
  have hr : Measurable r := measurable_fst.snd.prodMk measurable_snd
  have hHeat' (i : Fin d) : Measurable
      (fun q : TapeArg D=>partialD i (D.heatField t (clean D q.1.2)) q.2.1) :=
    eval_measurable hHeat (basisDir i)
  have hRowD' (i j : Fin d) : Measurable
      (fun q : TapeArg D=>fderiv ℝ (scalarRow D E t i j q.1) q.2 (dir i)) :=
    eval_measurable (hRowD i j) (dir i)
  unfold refCore
  exact sum_borel _ (fun j i=>((hDel j).comp hr).mul (((hHeat' i).mul (hRow i j)).sub (hRowD' i j)))

set_option maxHeartbeats 1000000 in
theorem cores (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) :
    Measurable (diffCore D E t) ∧ Measurable (refCore D E t) := by
  let R : TapeArg D→D.Erased×X := fun q=>(clean D q.1.2,q.2.1)
  let J : D.Erased×X→(X→L[ℝ]ℝ) := fun z=>fderiv ℝ (D.heatField t z.1) z.2
  have hR : Measurable R := (read_pair_borel (P:=ℝ) (V:=X) (clean D) (clean_meas D)).2
  have hJ : Measurable J := (V0808DirectT4ClockHeatReference.joint_measurable D (t:=t) ht).2.1
  have hHeat : Measurable (J ∘ R) := hJ.comp hR
  have hRow (i j : Fin d) :
      Measurable (Function.uncurry (scalarRow D E t i j)) ∧
      Measurable (fun q : TapeArg D=>fderiv ℝ (scalarRow D E t i j q.1) q.2) :=
    row_borel D hξ hpaths (E:=E) (t:=t) ht he hE hEi i j
  have hDel (j : Fin d) :
      Measurable (Function.uncurry (scalarDelta D E t j)) ∧
      Measurable (fun q : D.Erased×S=>fderiv ℝ (scalarDelta D E t j q.1) q.2) :=
    delta_eval_borel D (E:=E) (t:=t) ht he j
  have hDiff : Measurable (diffCore D E t) :=
    diff_borel D (E:=E) (t:=t) (fun i j=>(hRow i j).1) (fun j=>(hDel j).2)
  have hRef : Measurable (refCore D E t) :=
    ref_borel D (E:=E) (t:=t) (fun i j=>(hRow i j).1) (fun i j=>(hRow i j).2)
      (fun j=>(hDel j).1) hHeat
  exact ⟨hDiff,hRef⟩

theorem agreement (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (b : D.Erased) (hb : peek D.spare ((0:X),b)=0) (x o : X) :
    diffCore D E t ((p,b),(x,o))=lowerDerivative D E t p ((x,b),o) ∧
    refCore D E t ((p,b),(x,o))=lowerReference D E t p ((x,b),o) := by
  have hc := clean_eq D b hb
  have hd (i j : Fin d) := ((V0808MixedT4SignedLocalIntegrable.raw_rows D hξ hpaths ht he b hb).2 p i j).1.differentiable_one
  constructor
  · simp only [diffCore,scalarDelta,scalarRow,hc,lowerDerivative]
  · simp only [refCore,scalarDelta,scalarRow,hc,lowerReference,WeightedRowBochner.adjoint]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [slice_fderiv (row D E t p b i j) (hd i j) (x,o) i]

/-- Exact joint read of the lower position and noise. -/
def probe (D : Inputs d) (v : ℝ) (q : ℝ×(High D×X)) : TapeArg D :=
  ((q.1,q.2.1.1.2),(q.2.1.1.1,lowerMomentum D.retainedMass v q.1 q.2.1.2 q.2.2))

theorem probe_measurable (D : Inputs d) (v : ℝ) : Measurable (probe D v) := by
  unfold probe lowerMomentum OUGradientBudget.observedPair OUIntegratedMark.clock
    VisitMomentumClock.ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain
    VisitSparePrecisionSpeed.spareVariance
  fun_prop

end
end ColdStartV13.V0808MixedT4SignedTapeBorel
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedTapeBorel.cores
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedTapeBorel.agreement
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedTapeBorel.probe_measurable
