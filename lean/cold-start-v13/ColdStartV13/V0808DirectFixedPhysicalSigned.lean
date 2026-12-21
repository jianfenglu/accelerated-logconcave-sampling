import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectSignedReadTransport
import ColdStartV13.V0808DirectAnyHeightRead
import ColdStartV13.V0808DirectLeadingSignedL1
import ColdStartV13.V0808OldBracketL1

/-! Exact fixed-mark signed transport from the original padded fitted-chart state
to the true compact disintegration. The source likelihood is the unique old
canonical likelihood, never a new smooth-density witness. -/
namespace ColdStartV13.V0808DirectFixedPhysicalSigned
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas)
open ColdStartV13.V0808InitialRawMomentumBudget (continuous_momentum)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal pricedRead)
open ColdStartV13.V0808DirectNativeKernel (Param β e)
open ColdStartV13.V0808DirectNativeWindow (Tape)
open ColdStartV13.V0808DirectLeadingSignedL1 (reads reads_meas)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitTerminalCharts (clip_eq)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

set_option maxHeartbeats 1200000 in
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {p : ℝ} (hp : 10≤p) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let n := (paddedRows C.p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    let k := likelihood C depth ξ hist step p
    let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p
    let s := sampleLength (1/16) g₁ g₂
    let q := fun x : X=>( (s,x),p)
    let Y := ArraySpace (Total C.p C.H+1) d
    let nread := fun z : X×Y=>reads C Λ (zeroLocal C.p C.H) ((0,q z.1),z.2)
    ∃ κ : Kernel X Y,IsMarkovKernel κ ∧
      (∀x,κ x=(sourceRetainedJoint (Λ.condKernel x)
        (axis (β (q x)) (e C (zeroLocal C.p C.H) (q x))) (β (q x))).fst) ∧
      ∀ E : State d (n+1)≃State d (n+1),Continuous E→Continuous E.symm→
        let Γ := μ.map E
        let old := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,
          momentum k (precisionGain p) (rawRead b (E.symm y))))
        Γ.map old=(Λ.fst ⊗ₘ κ).map nread ∧ ∀ g : Q→ℝ,Measurable g→
          (Integrable (g ∘ old) Γ ↔ Integrable (g ∘ nread) (Λ.fst ⊗ₘ κ)) ∧
          (Integrable (g ∘ nread) (Λ.fst ⊗ₘ κ) →
              (∫y,g (old y) ∂Γ)=∫x,∫y,g (nread (x,y)) ∂κ x ∂Λ.fst) := by
  intro Λ n ζ b k μ s q Y nread
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let z0 := zeroLocal C.p C.H
  have hq : Measurable q := (measurable_const.prodMk measurable_id).prodMk measurable_const
  obtain ⟨J,hJ,hJlaw⟩ := V0808DirectNativeKernel.actual C Λ z0
  let : IsMarkovKernel J := hJ
  let κ := J.comap q hq
  let : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  have hκ (x : X) : κ x=(sourceRetainedJoint (Λ.condKernel x)
      (axis (β (q x)) (e C z0 (q x))) (β (q x))).fst := by
    rw [show κ x=J (q x) from Kernel.comap_apply _ _ _]
    exact hJlaw (q x)
  refine ⟨κ,inferInstance,hκ,?_⟩
  intro E hE hi Γ old
  have hK := (V0808CanonicalOldLikelihood.actual C.frame depth hξ hist step).2 p hp
  have ho : Measurable old := (measurable_fst.comp hi.measurable).prodMk
    (((readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.comp
      (measurable_snd.comp hi.measurable)).prodMk
      ((continuous_momentum k hK.1 hK.2.1 (precisionGain p)).measurable.comp
        ((rawRead_meas b).comp hi.measurable)))
  have hn : Measurable nread := (reads_meas C Λ z0).comp
    ((measurable_const.prodMk (hq.comp measurable_fst)).prodMk measurable_snd)
  apply V0808DirectSignedReadTransport.actual Γ Λ.fst κ old nread ho hn
  intro f hf
  have h := V0808DirectAnyHeightRead.actual C.frame depth hξ hist step H nw C.H time C.p1
    g₁ g₂ paths hpaths hp k hK.1 hK.2.1 hK.2.2 E hE hi f hf
  refine h.trans ?_
  have hs : s∈Icc (0:ℝ) (1/16) := VisitGaussianDirection.sampleLength_small g₁ g₂
  unfold pricedRead
  apply lintegral_congr
  intro x
  rw [hκ]
  unfold nread reads q V0808DirectNativeKernel.x β e V0808DirectNativeKernel.p V0808DirectNativeKernel.s
  simp only [clip_eq hs,β,V0808DirectNativeKernel.p,max_eq_right hp,VisitCoefficientJointHessianPrice.gain,
    precisionGain,z0,Λ,s]

end
end ColdStartV13.V0808DirectFixedPhysicalSigned

#assert_standard_axioms ColdStartV13.V0808DirectFixedPhysicalSigned.actual
#print axioms ColdStartV13.V0808DirectFixedPhysicalSigned.actual
