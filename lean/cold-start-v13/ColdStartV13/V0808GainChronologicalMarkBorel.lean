import ColdStartV13.V0808GainChronologicalFieldBorel
import ColdStartV13.V0808GainChronologicalColumnBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalObservedBorel
import ColdStartV13.V0808GainChronologicalHighMarkCharge

/-! The true chronological high marks and W field have a common
joint Borel family. This gives Borel high square payments even when
the actual conditional prior is selected separately at each length. -/
namespace ColdStartV13.V0808GainChronologicalMarkBorel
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
open VisitTerminalCharts (clip clip_meas clip_mem)
open V0808GainNativeTangents (compactPath db)
open V0808GainStockScoreChronological (Admissible)
open V0808GainChronologicalSideFrames (radial)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808PaidGainHessian (prior)
open scoped ContDiff ENNReal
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
    let W := fun q=>correction (k (p' q)) (b q) (w q) E
    let F₁ := fun q=>firstMark (prior C) r D E (k (p' q)) (b q) (w q) (p' q)
    let F₂ := fun q=>secondMark (prior C) r D E I (k (p' q)) (b q)
    let Γ := fun q=>observed Λ ζ (s' q) (p' q) H E
    Measurable (fun q=>∫⁻y,ENNReal.ofReal (‖F₁ q y‖^2+‖F₂ q y‖^2) ∂Γ q) ∧
      Measurable (fun q=>∫⁻y,ENNReal.ofReal (‖W q y‖^2) ∂Γ q) ∧
      Measurable (fun q=>∫⁻y,ENNReal.ofReal (‖F₂ q y‖^2) ∂Γ q) := by
  intro s' p' ζ₀ b w I W F₁ F₂ Γ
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
  obtain ⟨m1,m2,mW,_,_⟩ := V0808GainChronologicalFieldBorel.measured (prior C) hr D E hE hI
    (radial (h:=h) C).toContinuousLinearMap I (Fin.last (N C)) k mk
    (fun p hp=>⟨(hk p hp).1,(hk p hp).2.1⟩) p' mp' hp β mβ b w mb mw
  have mF₁ : Measurable F₁.uncurry := m1
  have mF₂ : Measurable F₂.uncurry := m2
  have mW' : Measurable W.uncurry := mW
  have mG₁ := ((mF₁.norm.pow_const 2).add (mF₂.norm.pow_const 2)).ennreal_ofReal
  have mG₂ := (mW'.norm.pow_const 2).ennreal_ofReal
  have mG₃ := (mF₂.norm.pow_const 2).ennreal_ofReal
  let pick := fun G mG=>(V0808GainChronologicalObservedBorel.actual C H Λ ζ s p ms mp
    E hE hI k mk hk (fun _ : T×S C=>(0:ℝ)) measurable_const G mG).2
  exact ⟨pick _ mG₁,pick _ mG₂,pick _ mG₃⟩

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMarkBorel.actual
end
end ColdStartV13.V0808GainChronologicalMarkBorel
