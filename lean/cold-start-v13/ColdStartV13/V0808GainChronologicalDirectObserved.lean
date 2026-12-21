import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainDirectCauchy
import ColdStartV13.V0808GainRawCosts
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
import ColdStartV13.VisitTranslatedReferenceHessian

/-! Bind the native direct chronological derivative lane to the exact
raw-tape signed average used by the already paid direct Book bounds.
The equality is on the untouched observed law at each fixed p; the
old score is identified on the true conditional position fibre. -/
namespace ColdStartV13.V0808GainChronologicalDirectObserved
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808PaidGainHessian (root)
open ColdStartV13.VisitTranslatedReferenceHessian (center)
open ColdStartV13.V0808GainRawKernel (Param β e)
open ColdStartV13.V0808GainRawJoint (Tape score)
open ColdStartV13.V0808GainRawCosts (state perturb)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitTerminalRoughSourceKernel (source apply_source)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ContDiff RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d

def native (C : Data d) (D : A C→L[ℝ]X) (E : S C≃S C) (ρ : ℝ) (hρ : 0<ρ)
    (τ : ℝ) (δ b : Fin (M C.p h)→ℝ) (k : Joint X→ℝ) (p : ℝ) (y : S C) : ℝ :=
  let B := root C ρ hρ (center D y)
  let z := observedMark k p b E y
  inner ℝ (B (τ • z)) (B (D (displacement E δ (E.symm y) z)))

def raw (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (D : A C→L[ℝ]X) (E : S C≃S C) (ρ : ℝ) (hρ : 0<ρ)
    (τ : ℝ) (w : ℝ→ℝ→Fin (M C.p h)→ℝ) (z : Tape C) : ℝ :=
  let B := root C ρ hρ (center D (E (state C H z)))
  inner ℝ (B (τ • score C Λ ζ z)) (B (D (perturb C H Λ ζ E w z)))

theorem fixed (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (q : ℝ) (D : A C→L[ℝ]X) (E : S C≃S C) (hE : Measurable E)
    {ρ : ℝ} (hρ : 0<ρ) (τ : ℝ) (w : ℝ→ℝ→Fin (M C.p h)→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x) :
    let p := max 10 q
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let F := native C D E ρ hρ τ (w s p) b k p
    let Γ := observed Λ ζ s p H E
    (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    Integrable F Γ →
    (∫y,F y ∂Γ)=
      ∫x,let a : Param d := ((s,x),q)
        ∫y,raw C H Λ ζ D E ρ hρ τ w (a,y)
          ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β a) (e C ζ a)) (β a)).fst ∂Λ.fst := by
  intro p b F Γ hLaw hi
  have hp : 10≤p := le_max_left _ _
  let η := full (precisionGain p) (retained C.p C.H ζ s)
  let K := source Λ.condKernel (precisionGain p) η
  let G := E ∘ take H
  have hG : Measurable G := hE.comp (measurable_take H)
  let V := fun y=>F (G y)
  have iV : Integrable V (Λ.fst ⊗ₘ K) := by
    change Integrable F ((Λ.fst ⊗ₘ K).map G) at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hG.aemeasurable).1 hi
  have eq := integral_map hG.aemeasurable hi.aestronglyMeasurable
  change (∫y,F y ∂Γ)=∫y,V y ∂(Λ.fst ⊗ₘ K) at eq
  rw [eq,Measure.integral_compProd iV]
  have hKeep := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ H hs hp E k hk hkP hLaw
  apply integral_congr_ae
  filter_upwards [hKeep] with x hx
  let a : Param d := ((s,x),q)
  have hβ : β a=precisionGain p := rfl
  have he : e C ζ a=η := by
    change full (β a) (retained C.p C.H ζ (VisitTerminalCharts.clip (1/16) s))=η
    rw [clip_eq hs]
    rfl
  change (∫y,V (x,y) ∂K x)=
    ∫y,raw C H Λ ζ D E ρ hρ τ w (a,y)
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β a) (e C ζ a)) (β a)).fst
  rw [hβ,he,show K x=(sourceRetainedJoint (Λ.condKernel x)
    (axis (precisionGain p) η) (precisionGain p)).fst from apply_source _ _ _ _]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    have hRead : score C Λ ζ (a,y)=observedMark k p b E (E (take H (x,y))) := by
      unfold score
      rw [hβ,he]
      exact (hx y).symm
    have hClip : V0808GainRawKernel.s a=s := clip_eq hs
    have hPrec : max 10 a.2=p := rfl
    have hState : state C H (a,y)=take H (x,y) := rfl
    change native C D E ρ hρ τ (w s p) b k p (E (take H (x,y))) =
      raw C H Λ ζ D E ρ hρ τ w (a,y)
    simp only [native,raw,perturb,hRead,hClip,hPrec,hState,Equiv.symm_apply_apply]

/-- Original precision bracket readback, with clipping exactly as in
the numeric signed raw-tape payment. -/
theorem bracket (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (D : A C→L[ℝ]X) (E : S C≃S C) (hE : Measurable E) {ρ : ℝ} (hρ : 0<ρ)
    (τ : ℝ) (w : ℝ→ℝ→Fin (M C.p h)→ℝ) (k : ℝ→Joint X→ℝ)
    (hk : ∀p≥10,ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    let F := fun p=>native C D E ρ hρ τ (w s p)
      (column (H ▸ ζ : Reduction C.p (h+1)) s p) (k p) p
    (∀p≥10,Integrable (F p) (observed Λ ζ s p H E)) →
    (∫q,∫y,F (max 10 q) y ∂observed Λ ζ s (max 10 q) H E ∂bracketMeasure C.L)=
      V0808GainDirectCauchy.signed C Λ ζ (raw C H Λ ζ D E ρ hρ τ w) s := by
  intro F iF
  unfold V0808GainDirectCauchy.signed
  apply integral_congr_ae
  exact ae_of_all _ fun q=>by
    obtain ⟨hkC,hkP,hLaw⟩ := hk (max 10 q) (le_max_left _ _)
    exact fixed C H Λ ζ hs q D E hE hρ τ w (k (max 10 q)) hkC hkP hLaw
      (iF (max 10 q) (le_max_left _ _))

end
end ColdStartV13.V0808GainChronologicalDirectObserved
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDirectObserved.fixed
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDirectObserved.bracket
