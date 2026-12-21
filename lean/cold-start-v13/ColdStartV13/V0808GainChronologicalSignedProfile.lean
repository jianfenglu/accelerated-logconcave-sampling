import ColdStartV13.V0808GainChronologicalPaidScalarBorel
import ColdStartV13.V0808GainChronologicalColumnBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedWindowRead
import ColdStartV13.V0808GainChronologicalObservedBorel
import ColdStartV13.V0808GainChronologicalHighMarkCharge

/-! The true chronological high marks and W field have a common
joint Borel family. This gives Borel high square payments even when
the actual conditional prior is selected separately at each length. -/
namespace ColdStartV13.V0808GainChronologicalSignedProfile
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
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
open V0808GainChronologicalSideFrames (radial)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808GainChronologicalMixedWindowRead (payOne payTwo)
open V0808PaidGainHessian (prior)
open scoped ContDiff ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {d h : ℕ} {T : Type*} [MeasurableSpace T]
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h
open V0808GainChronologicalJointPayBorel (column_meas)

theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (H : C.H=h+1)
    (ζ : Reduction C.p C.H) (s p : T→ℝ) (ms : Measurable s) (mp : Measurable p)
    (u : T→Fin (Total C.p (h+1))→ℝ) (mu : ∀i,Measurable (fun t=>u t i)) {r : ℝ} (hr : 0<r)
    (D : A C→L[ℝ]X) (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (hk : Admissible Λ k) :
    let s' := fun q=>clip (1/16) (s q)
    let p' := fun q=>max 10 (p q)
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let b := fun q=>column (height:=h) ζ₀ (s' q) (p' q)
    let w := fun q=>direction (h:=h) ζ₀ (u q) (s' q) (p' q)
    let I := (radial (h:=h) C).symm.toContinuousLinearMap
    let R := (radial (h:=h) C).toContinuousLinearMap
    let j := Fin.last (N C)
    let O₁ := fun q=>payOne (prior C) r D E j (k (p' q)) (b q) (w q) (p' q)
    let O₂ := fun q=>payTwo (prior C) r D E R I j (k (p' q)) (b q) (w q) (p' q)
    let Γ := fun q=>observed Λ ζ (s' q) (p' q) H E
    Measurable O₁.uncurry ∧ Measurable O₂.uncurry ∧
      Measurable (fun q=>∫y,O₁ q y+O₂ q y ∂Γ q) := by
  intro s' p' ζ₀ b w I R j O₁ O₂ Γ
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
  have hM := V0808GainChronologicalPaidScalarBorel.actual (prior C) hr D E hE hI R I j k mk
    (fun p hp=>⟨(hk p hp).1,(hk p hp).2.1⟩) p' mp' hp β mβ b w mb mw
  have m1 : Measurable O₁.uncurry := by
    have he (q : T×S C) :
        (β q.1)⁻¹ • VisitActualAngularMixed.Z (k (p' q.1)) (b q.1) E q.2=
          observedMark (k (p' q.1)) (p' q.1) (b q.1) E q.2 := by
      simp only [β,observedMark,VisitActualPhaseMomentumL2.score,VisitActualNativeMomentumEnergy.rawRead,
        VisitActualAngularMixed.Z,Function.comp_apply,VisitGainNativeSpare.momentum,gradient,map_smul]
    let Zraw (q : T) (y : S C) : X := (β q)⁻¹ • VisitActualAngularMixed.Z (k (p' q)) (b q) E y
    let Znative (q : T) : S C→X := observedMark (k (p' q)) (p' q) (b q) E
    let paid (z : T→S C→X) (q : T×S C) : ℝ :=
      ∑i : Fin d,VisitNativeArrayBilinear.B (z q.1)
        (firstMark (prior C) r D E (k (p' q.1)) (b q.1) (w q.1) (p' q.1)) q.2
        (VisitActualMatrixAdjoint.std i,0)
        ((β q.1*b q.1 j)⁻¹ • VisitNativeTraceRead.atom j (VisitActualMatrixAdjoint.std i))
    have hZ : Zraw=Znative := by
      funext q y
      exact he (q,y)
    have mPaid : Measurable (paid Zraw) := hM.1
    exact (congrArg (fun z : T→S C→X=>Measurable (paid z)) hZ).mp mPaid
  have m2 : Measurable O₂.uncurry := hM.2
  exact ⟨m1,m2,(V0808GainChronologicalObservedBorel.actual C H Λ ζ s p ms mp E hE hI k mk hk
    (O₁.uncurry+O₂.uncurry) (m1.add m2) (fun _=>0) measurable_const).1⟩

#assert_standard_axioms ColdStartV13.V0808GainChronologicalSignedProfile.actual
end
end ColdStartV13.V0808GainChronologicalSignedProfile
