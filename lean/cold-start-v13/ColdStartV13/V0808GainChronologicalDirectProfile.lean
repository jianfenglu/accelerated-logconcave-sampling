import ColdStartV13.V0808GainChronologicalFieldBorel
import ColdStartV13.V0808GainChronologicalColumnBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalDirectObserved
import ColdStartV13.V0808GainChronologicalDirectRateRead
import ColdStartV13.V0808GainChronologicalObservedBorel
import ColdStartV13.V0808GainChronologicalHighMarkCharge

/-! The true chronological high marks and W field have a common
joint Borel family. This gives Borel high square payments even when
the actual conditional prior is selected separately at each length. -/
namespace ColdStartV13.V0808GainChronologicalDirectProfile
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitNativeTraceRead (atom peek)
open VisitActualAngularMixed (correction)
open V0808PaidGainHessian (root root_geometry)
open V0808GainChronologicalDirectObserved (native)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitCoefficientPhysicalPath (retained tangent)
open VisitActualAngularMixed (correction)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitTerminalCharts (clip clip_meas clip_mem)
open V0808GainNativeTangents (compactPath db)
open V0808GainStockScoreChronological (Admissible)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808PaidGainHessian (prior)
open scoped ContDiff ENNReal RealInnerProductSpace Gradient
noncomputable section
variable {d h : ℕ} {T : Type*} [MeasurableSpace T]
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h
open V0808GainChronologicalJointPayBorel (column_meas)

private theorem normalized_mark {n : ℕ} (k : Joint X→ℝ) (p : ℝ)
    (b : Fin n→ℝ) (E : State d n≃State d n) (y : State d n) :
    observedMark k p b E y=(precisionGain p)⁻¹ • VisitActualAngularMixed.Z k b E y := by
  simp only [observedMark,VisitActualPhaseMomentumL2.score,VisitActualNativeMomentumEnergy.rawRead,
    VisitActualAngularMixed.Z,Function.comp_apply,VisitGainNativeSpare.momentum,gradient,map_smul]

private theorem paired_fields {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace (V→L[ℝ]V)] [BorelSpace (V→L[ℝ]V)]
    (B : Ω→V→L[ℝ]V) (Z U : Ω→V)
    (mB : Measurable B) (mZ : Measurable Z) (mU : Measurable U) (τ : ℝ) :
    Measurable (fun q=>inner ℝ (B q (τ • Z q)) (B q (U q))) ∧
      Measurable (fun q=>‖B q (Z q)‖^2) := by
  have mE : Measurable (fun z : (V→L[ℝ]V)×V=>z.1 z.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have mI : Measurable (fun z : V×V=>inner ℝ z.1 z.2) := continuous_inner.measurable
  have mτ : Measurable (fun _ : Ω=>τ) := measurable_const
  have mTZ : Measurable (fun q : Ω=>τ • Z q) := mτ.smul mZ
  have hpair := (mE.comp (mB.prodMk mTZ)).prodMk (mE.comp (mB.prodMk mU))
  exact ⟨mI.comp hpair,(mE.comp (mB.prodMk mZ)).norm.pow_const 2⟩

private theorem native_readback (C : Data d) (ζ : Reduction C.p (h+1))
    (u : Fin (Total C.p (h+1))→ℝ) (s : ℝ) {p r : ℝ} (hp : 10≤p) (hr : 0<r)
    (D : A C→L[ℝ]X) (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀z,D (atom (Fin.last (N C)) z).2=0)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (τ : ℝ) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) (y : S C) :
    let b := column (height:=h) ζ s p
    let w := direction (h:=h) ζ u s p
    let B := root C r hr (y.1+D y.2)
    let z := observedMark k p b E y
    native C D E r hr τ (testedVector C u) b k p y =
      inner ℝ (B (τ • z)) (B (D (correction k b w E y))) := by
  intro b w B z
  have hRead : correction k b w E y =
      VisitStackAuxiliaryFixedLengthOmegaWPhysical.displacement E (testedVector C u) (E.symm y) z :=
    V0808GainChronologicalDirectRateRead.displacement_read C ζ u s hp (sq_pos_of_pos hr)
      D E hE hI hX hSp hShift hD k hk hkP y
  exact congrArg (fun t : A C=>inner ℝ (B (τ • z)) (B (D t))) hRead.symm

set_option maxHeartbeats 900000 in
private theorem fields (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (H : C.H=h+1)
    (ζ : Reduction C.p C.H) (s p : T→ℝ) (ms : Measurable s) (mp : Measurable p)
    (u : T→Fin (Total C.p (h+1))→ℝ) (mu : ∀i,Measurable (fun t=>u t i)) {r : ℝ} (hr : 0<r)
    (hr₁ : r≤1) (D : A C→L[ℝ]X) (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀z,D (atom (Fin.last (N C)) z).2=0)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (τ : ℝ) (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (hk : Admissible Λ k) :
    let s' := fun q=>clip (1/16) (s q)
    let p' := fun q=>max 10 (p q)
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let b := fun q=>column (height:=h) ζ₀ (s' q) (p' q)
    let _w := fun q=>direction (h:=h) ζ₀ (u q) (s' q) (p' q)
    let _I := (radial (h:=h) C).symm.toContinuousLinearMap
    let _j := Fin.last (N C)
    let Op := fun q=>native C D E r hr τ (testedVector C (u q)) (b q) (k (p' q)) (p' q)
    let W := fun (q : T) (y : S C)=>‖root C r hr (y.1+D y.2) (observedMark (k (p' q)) (p' q) (b q) E y)‖^2
    Measurable Op.uncurry ∧ Measurable W.uncurry := by
  intro s' p' ζ₀ b w I j Op W
  let a := fun t=>retained C.p (h+1) ζ₀ (s' t)
  have mp' : Measurable p' := measurable_const.max mp
  have ms' : Measurable s' := (clip_meas _).comp ms
  have hp (q : T) : 10≤p' q := le_max_left _ _
  have hs (q : T) : s' q∈Icc (0:ℝ) (1/16) := clip_mem (by norm_num) _
  have ma (i : Fin (Total C.p (h+1))) : Measurable (fun q=>a q i) := ms'.mul_const _
  obtain ⟨mb,mw⟩ := column_meas (h:=h) p' mp' a u ma mu
  have hCol (q : T) : compactPath (h:=h) (p' q) (fun _=>a q) 0=b q :=
    (V0808GainNativeTangents.physical C.p1 ζ₀ (hs q) (hp q)).2.1
  simp_rw [hCol] at mb
  let β := fun q=>precisionGain (p' q)
  have mβ : Measurable β := by unfold β precisionGain; fun_prop
  let R := (radial (h:=h) C).toContinuousLinearMap
  obtain ⟨_,_,mW,mZ,_⟩ := V0808GainChronologicalFieldBorel.measured (prior C) (sq_pos_of_pos hr)
    D E hE hI R I j k mk (fun p hp=>⟨(hk p hp).1,(hk p hp).2.1⟩) p' mp' hp β mβ b w mb mw
  let Z := fun q : T×S C=>observedMark (k (p' q.1)) (p' q.1) (b q.1) E q.2
  let U := fun q : T×S C=>D (correction (k (p' q.1)) (b q.1) (w q.1) E q.2)
  let B := fun y : S C=>root C r hr (y.1+D y.2)
  have mZ' : Measurable Z := by
    have hz : Z=(fun q : T×S C=>(β q.1)⁻¹ •
        VisitActualAngularMixed.Z (k (p' q.1)) (b q.1) E q.2) :=
      funext (fun q=>normalized_mark (k (p' q.1)) (p' q.1) (b q.1) E q.2)
    rw [hz]
    exact mZ
  have mU : Measurable U := D.continuous.measurable.comp mW
  have mB : Measurable (fun q : T×S C=>B q.2) :=
    ((root_geometry C hr hr₁).1.comp (continuous_fst.add (D.continuous.comp continuous_snd))).measurable.comp measurable_snd
  let pair (q : T×S C) : ℝ := inner ℝ (B q.2 (τ • Z q)) (B q.2 (U q))
  have hFields : Measurable pair ∧ Measurable W.uncurry :=
    paired_fields (fun q : T×S C=>B q.2) Z U mB mZ' mU τ
  have hEq (q : T×S C) : Op q.1 q.2=pair q :=
    native_readback C ζ₀ (u q.1) (s' q.1) (hp q.1) hr D E hE hI hX hD hSp hShift
      τ (k (p' q.1)) (hk _ (hp q.1)).1 (hk _ (hp q.1)).2.1 q.2
  have hOp : Op.uncurry=pair := funext hEq
  exact ⟨hOp.symm ▸ hFields.1,hFields.2⟩

theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (H : C.H=h+1)
    (ζ : Reduction C.p C.H) (s p : T→ℝ) (ms : Measurable s) (mp : Measurable p)
    (u : T→Fin (Total C.p (h+1))→ℝ) (mu : ∀i,Measurable (fun t=>u t i)) {r : ℝ} (hr : 0<r)
    (hr₁ : r≤1) (D : A C→L[ℝ]X) (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀z,D (atom (Fin.last (N C)) z).2=0)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (τ : ℝ) (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (hk : Admissible Λ k) :
    let s' := fun q=>clip (1/16) (s q)
    let p' := fun q=>max 10 (p q)
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let b := fun q=>column (height:=h) ζ₀ (s' q) (p' q)
    let _w := fun q=>direction (h:=h) ζ₀ (u q) (s' q) (p' q)
    let _I := (radial (h:=h) C).symm.toContinuousLinearMap
    let _j := Fin.last (N C)
    let Op := fun q=>native C D E r hr τ (testedVector C (u q)) (b q) (k (p' q)) (p' q)
    let Γ := fun q=>observed Λ ζ (s' q) (p' q) H E
    let W := fun (q : T) (y : S C)=>‖root C r hr (y.1+D y.2) (observedMark (k (p' q)) (p' q) (b q) E y)‖^2
    Measurable Op.uncurry ∧ Measurable (fun q=>∫y,Op q y ∂Γ q) ∧
      Measurable W.uncurry ∧ Measurable (fun q=>∫y,W q y ∂Γ q) := by
  intro s' p' ζ₀ b w I j Op Γ W
  have hFields : Measurable Op.uncurry ∧ Measurable W.uncurry :=
    fields C Λ H ζ s p ms mp u mu hr hr₁ D E hE hI hX hD hSp hShift τ k mk hk
  have mOpI : Measurable (fun q : T=>∫y,Op q y ∂Γ q) :=
    (V0808GainChronologicalObservedBorel.actual C H Λ ζ s p ms mp E hE hI k mk hk
      Op.uncurry hFields.1 (fun _=>0) measurable_const).1
  have mWI : Measurable (fun q : T=>∫y,W q y ∂Γ q) :=
    (V0808GainChronologicalObservedBorel.actual C H Λ ζ s p ms mp E hE hI k mk hk
      W.uncurry hFields.2 (fun _=>0) measurable_const).1
  exact ⟨hFields.1,mOpI,hFields.2,mWI⟩

end
end ColdStartV13.V0808GainChronologicalDirectProfile
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDirectProfile.actual
