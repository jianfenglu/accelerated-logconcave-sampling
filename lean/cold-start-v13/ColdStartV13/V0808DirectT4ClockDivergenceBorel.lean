import ColdStartV13.V0808DirectT4ClockDivergenceSide

/-! Jointly Borel realization of the exact high reference divergence.
Retraction is used only in the selected block's off-carrier definition. -/
namespace ColdStartV13.V0808DirectT4ClockDivergenceBorel
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped MeasureTheory ContDiff Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitPositionClockMarker (selectedBlock)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808DirectT4ClockSelectedBorel (T)
open ColdStartV13.V0808DirectT4ClockFaceBills (N)
open ColdStartV13.V0808MixedT4NativeQ (w)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (primal)
open private starL from ColdStartV13.VisitActualGramField
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X

def div (D : Inputs d) (E : D.Ambient≃D.Ambient) (t a v : ℝ)
    (χ : ℝ→ℝ) (q : D.Erased×S) : X :=
  localDiv (std (I:=Fin d)) (gradient (D.heatField t q.1))
    (sourceR (N D E q.1) (T D E t a v χ (q.1,q.2.2))) q.2.1

def cost (D : Inputs d) (E : D.Ambient≃D.Ambient) (t a v : ℝ)
    (χ : ℝ→ℝ) {p : ℝ} (rp : D.Factor E p) (q : D.Erased×S) : ℝ :=
  ‖T D E t a v χ (q.1,q.2.2) q.2.1‖^2 * V0808DirectT4ClockWindowH.eu D rp t q

theorem at_carrier (D : Inputs d) (E : D.Ambient≃D.Ambient) (t a v : ℝ)
    (χ : ℝ→ℝ) (b : D.Erased) (hb : peek D.spare ((0:X),b)=0) (z : S) :
    div D E t a v χ (b,z)=localDiv (std (I:=Fin d)) (gradient (D.heatField t b))
      (sourceR (N D E b) (selectedBlock (w D E t b) D.retainedMass a v χ z.2)) z.1 := by
  unfold div
  rw [V0808DirectT4ClockSelectedBorel.at_carrier D E t a v χ b hb z.2]

private theorem source_jets {A : Type*} [MeasurableSpace A]
    (F U : A→X→Op) (mF : Measurable (Function.uncurry F))
    (mU : Measurable (Function.uncurry U))
    (hF : ∀ r, Differentiable ℝ (F r)) (hU : ∀ r, Differentiable ℝ (U r)) :
    let R : A→X→Op := fun r=>sourceR (F r) (U r)
    Measurable (Function.uncurry R) ∧
      Measurable (fun q : A×X=>fderiv ℝ (R q.1) q.2) := by
  intro R
  let J : Op→L[ℝ]Op := starL (E:=X) (F:=X)
  let comp : Op×Op→Op := fun q=>q.1.comp q.2
  have mJ : Measurable J := J.continuous.measurable
  have hComp : Continuous comp := continuous_fst.clm_comp continuous_snd
  have mR : Measurable (Function.uncurry R) :=
    hComp.measurable.comp ((mJ.comp mF).prodMk mU)
  have hR (r : A) : Differentiable ℝ (R r) :=
    (J.differentiable.comp (hF r)).clm_comp (hU r)
  exact ⟨mR,V0808BorelSpatialJets.fderiv_joint (A:=A) (E:=X) (F:=Op) R mR hR⟩

private theorem div_rows {A : Type*} [MeasurableSpace A]
    (J : A→X) (F : A→Op) (G : A→(X→L[ℝ]Op))
    (mJ : Measurable J) (mF : Measurable F) (mG : Measurable G) :
    Measurable (fun q=>∑ i : Fin d,
      (⟪J q,std i⟫_ℝ • F q (std i)-G q (std i) (std i))) := by
  apply Finset.measurable_sum
  intro i _
  let e : X := std (I:=Fin d) i
  let atX : Op→L[ℝ]X := ContinuousLinearMap.apply ℝ X e
  let atOp : (X→L[ℝ]Op)→L[ℝ]Op := ContinuousLinearMap.apply ℝ Op e
  have mInner : Measurable (fun z : X×X=>inner ℝ z.1 z.2) :=
    (continuous_inner : Continuous (fun z : X×X=>inner ℝ z.1 z.2)).measurable
  have hJ : Measurable (fun q=>⟪J q,e⟫_ℝ) := mInner.comp (mJ.prodMk measurable_const)
  have hF : Measurable (fun q=>F q e) := atX.continuous.measurable.comp mF
  have hG : Measurable (fun q=>G q e e) := (atX.comp atOp).continuous.measurable.comp mG
  exact (hJ.smul hF).sub hG

private theorem gradient_measurable {A : Type*} [MeasurableSpace A]
    (J : A→X→ℝ)
    (mJ : Measurable (fun q : A×X=>fderiv ℝ (J q.1) q.2)) :
    Measurable (fun q : A×X=>gradient (J q.1) q.2) := by
  let P : (X→L[ℝ]ℝ)→L[ℝ]X := primal
  have mP : Measurable P := P.continuous.measurable
  exact mP.comp mJ

private theorem div_measurable {A : Type*} [MeasurableSpace A]
    (J : A→X→ℝ)
    (mJ : Measurable (fun q : A×X=>gradient (J q.1) q.2))
    (F U : (A×X)→X→Op) (mF : Measurable (Function.uncurry F))
    (mU : Measurable (Function.uncurry U))
    (hF : ∀ r, Differentiable ℝ (F r)) (hU : ∀ r, Differentiable ℝ (U r)) :
    Measurable (fun q : A×S=>localDiv (std (I:=Fin d)) (gradient (J q.1))
      (sourceR (F (q.1,q.2.2)) (U (q.1,q.2.2))) q.2.1) := by
  let turn : A×S→(A×X)×X := fun q=>((q.1,q.2.2),q.2.1)
  let pos : A×S→A×X := fun q=>(q.1,q.2.1)
  have mTurn : Measurable turn := (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  have mPos : Measurable pos := measurable_fst.prodMk measurable_snd.fst
  let R : (A×X)→X→Op := fun r=>sourceR (F r) (U r)
  have hR : Measurable (Function.uncurry R) ∧
      Measurable (fun q : (A×X)×X=>fderiv ℝ (R q.1) q.2) := source_jets F U mF mU hF hU
  let G : A×S→X := fun q=>gradient (J q.1) q.2.1
  let R₀ : A×S→Op := fun q=>R (turn q).1 (turn q).2
  let R₁ : A×S→(X→L[ℝ]Op) := fun q=>fderiv ℝ (R (turn q).1) (turn q).2
  have mG : Measurable G := mJ.comp mPos
  have mR₀ : Measurable R₀ := hR.1.comp mTurn
  have mR₁ : Measurable R₁ := hR.2.comp mTurn
  unfold localDiv
  exact div_rows G R₀ R₁ mG mR₀ mR₁

private theorem cost_measurable {A : Type*} [MeasurableSpace A]
    (U : (A×X)→X→Op) (mU : Measurable (Function.uncurry U))
    (M : A×S→X) (mM : Measurable M) :
    Measurable (fun q : A×S=>‖U (q.1,q.2.2) q.2.1‖^2*‖M q‖^2) := by
  let turn : A×S→(A×X)×X := fun q=>((q.1,q.2.2),q.2.1)
  have mTurn : Measurable turn := (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  have mClock : Measurable (fun q : A×S=>U (q.1,q.2.2) q.2.1) := mU.comp mTurn
  exact (mClock.norm.pow_const 2).mul (mM.norm.pow_const 2)

set_option maxHeartbeats 900000 in
private theorem native_multiplier (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    let F : (D.Erased×X)→X→Op := fun r=>N D E r.1
    Measurable (Function.uncurry F) ∧ ∀ r, Differentiable ℝ (F r) := by
  intro F
  let read : (D.Erased×X)×X→X×D.Erased := fun q=>(q.2,q.1.1)
  have mRead : Measurable read := measurable_snd.prodMk measurable_fst.fst
  have hChosen : Continuous (chosen D E) := (native_contract D ht E he).1
  refine ⟨?_,?_⟩
  · change Measurable (fun q : (D.Erased×X)×X=>chosen D E (read q))
    exact hChosen.measurable.comp mRead
  · intro r
    have hN : ContDiff ℝ 2 (fun x=>chosen D E (x,r.1)) :=
      (V0808DirectT4ClockRootChosen.fixed_side D ht E he r.1).1
    change Differentiable ℝ (fun x=>chosen D E (x,r.1))
    exact hN.differentiable (by norm_num)

set_option maxHeartbeats 900000 in
private theorem native_div_measurable (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (U : (D.Erased×X)→X→Op) (mU : Measurable (Function.uncurry U))
    (hU : ∀ r, Differentiable ℝ (U r)) :
    Measurable (fun q : D.Erased×S=>localDiv (std (I:=Fin d)) (gradient (D.heatField t q.1))
      (sourceR (N D E q.1) (U (q.1,q.2.2))) q.2.1) := by
  let F : (D.Erased×X)→X→Op := fun r=>N D E r.1
  have hN : Measurable (Function.uncurry F) ∧ ∀ r, Differentiable ℝ (F r) :=
    native_multiplier D ht E he
  have mJ₀ : Measurable (fun q : D.Erased×X=>fderiv ℝ (D.heatField t q.1) q.2) :=
    (V0808DirectT4ClockHeatReference.joint_measurable D ht).2.1
  have mJ : Measurable (fun q : D.Erased×X=>gradient (D.heatField t q.1) q.2) :=
    gradient_measurable (D.heatField t) mJ₀
  exact div_measurable (D.heatField t) mJ F U hN.1 mU hN.2 hU

set_option maxHeartbeats 1900000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a)
    (hv : v∈Icc (a+2) (a+3)) (E : D.Ambient≃D.Ambient)
    (he : D.Chart t E) (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm)
    (rv : D.Factor E v) (χ : ℝ→ℝ) (hn : ∀ p,χ p≤1) :
    Measurable (div D E t a v χ) ∧ Measurable (cost D E t a v χ rv) := by
  let U : (D.Erased×X)→X→Op := T D E t a v χ
  have hT : (Measurable (Function.uncurry U) ∧
      Measurable (fun r : (D.Erased×X)×X=>fderiv ℝ (U r.1) r.2)) ∧
      (∀ r : D.Erased×X, Differentiable ℝ (U r)) :=
    V0808DirectT4ClockSelectedBorel.actual_with_smooth D hξ hpaths E ht ha hv he hE hEi χ hn
  have hDiv : Measurable (div D E t a v χ) := by
    unfold div
    exact native_div_measurable D ht E he U hT.1.1 hT.2
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hUpper : Continuous (D.highFaceMark t rv.fullDensity) :=
    (V0808MixedT4UpperL2.actual D hξ hpaths ht hv₀ E he rv).1
  have hCost : Measurable (cost D E t a v χ rv) := by
    unfold cost V0808DirectT4ClockWindowH.eu
    exact cost_measurable U hT.1.1 (D.highFaceMark t rv.fullDensity) hUpper.measurable
  exact ⟨hDiv,hCost⟩

end
end ColdStartV13.V0808DirectT4ClockDivergenceBorel
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockDivergenceBorel.actual
