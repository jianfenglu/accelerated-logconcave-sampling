import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectNativeProject
import ColdStartV13.V0808DirectFixedPhysicalSigned
import ColdStartV13.V0808DirectBilinearCts
import ColdStartV13.V0808DirectNativeLeadingExact
import ColdStartV13.V0808OldBracketMeasurable
/-! Native conditional raw positive integral at each fixed (time, length, precision).
The outer integral is equal to the actual full tape cost, not merely bounded by
an absolute integral of a signed conditional mean. This gives the a.e. finite
raw envelope needed to apply signed physical transport. -/
namespace ColdStartV13.V0808DirectFibreTonelli
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectNativeKernel (Param β e)
open ColdStartV13.V0808DirectNativeProject (window)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => (ℝ×ℝ)×ℝ
def raw (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (F : Tape C→ℝ≥0∞) (z : A) : ℝ≥0∞ :=
  ∫⁻x,let q : Param d := ((z.1.2,x),z.2)
      ∫⁻y,F ((z.1.1,q),y) ∂(sourceRetainedJoint (Λ.condKernel x)
        (axis (β q) (e C ζ q)) (β q)).fst ∂Λ.fst

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M)
    (F : Tape C→ℝ≥0∞) (hF : Measurable F) :
    Measurable (raw C Λ ζ F) ∧ (∫⁻z,raw C Λ ζ F z ∂window C step)=∫⁻y,F y ∂M := by
  let P := ℝ×Param d
  let Y := ArraySpace (Total C.p C.H+1) d
  let π := bracketMeasure (C.L:ℝ)
  let : SFinite π := by unfold π bracketMeasure; infer_instance
  let : SFinite (law d step) := by unfold law; infer_instance
  obtain ⟨J,hJ,hJlaw⟩ := V0808DirectNativeKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let K : Kernel P Y := J.comap Prod.snd measurable_snd
  have hK (q : P) : K q=(sourceRetainedJoint (Λ.condKernel q.2.1.2)
      (axis (β q.2) (e C ζ q.2)) (β q.2)).fst := by
    rw [show K q=J q.2 from Kernel.comap_apply _ _ _]
    exact hJlaw q.2
  let B : P→ℝ≥0∞ := fun q=>∫⁻y,F (q,y) ∂K q
  have hB : Measurable B := hF.lintegral_kernel_prod_right'
  let Q : A×X→P := fun z=>(z.1.1.1,((z.1.1.2,z.2),z.1.2))
  have hQ : Measurable Q := measurable_fst.fst.fst.prodMk
    ((measurable_fst.fst.snd.prodMk measurable_snd).prodMk measurable_fst.snd)
  have he : raw C Λ ζ F=fun z=>∫⁻x,B (Q (z,x)) ∂Λ.fst := by
    funext z
    apply lintegral_congr
    intro x
    unfold B
    rw [hK]
  have hm : Measurable (raw C Λ ζ F) := by
    rw [he]
    exact (hB.comp hQ).lintegral_prod_right'
  refine ⟨hm,?_⟩
  rw [hM _ hF]
  unfold window
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro r
  have hSwap : Measurable (fun z : ℝ×X=>B (t,((r,z.2),z.1))) := hB.comp
      (measurable_const.prodMk ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
  simp only [he]
  change (∫⁻p,∫⁻x,B (t,((r,x),p)) ∂Λ.fst ∂π)=_
  rw [lintegral_lintegral_swap hSwap.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  unfold B
  rw [hK]

theorem finite_ae (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M)
    (f : Tape C→ℝ) (hf : Measurable f) (hi : Integrable f M) :
    ∀ᵐz ∂window C step,raw C Λ ζ (fun y=>ENNReal.ofReal |f y|) z≠⊤ := by
  have hF := (continuous_abs.measurable.comp hf).ennreal_ofReal
  obtain ⟨hm,he⟩ := actual C step Λ ζ M hM (fun y=>ENNReal.ofReal |f y|) hF
  have hfin : (∫⁻y,ENNReal.ofReal |f y| ∂M)≠⊤ := by
    rw [←ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ (fun y=>abs_nonneg (f y)))]
    exact ENNReal.ofReal_ne_top
  have hf' : (∫⁻z,raw C Λ ζ (fun y=>ENNReal.ofReal |f y|) z ∂window C step)≠⊤ := by
    rw [he]; exact hfin
  exact (ae_lt_top hm hf').mono (fun _ h=>h.ne)
end
end ColdStartV13.V0808DirectFibreTonelli
#assert_standard_axioms ColdStartV13.V0808DirectFibreTonelli.actual
#assert_standard_axioms ColdStartV13.V0808DirectFibreTonelli.finite_ae
#print axioms ColdStartV13.V0808DirectFibreTonelli.actual
#print axioms ColdStartV13.V0808DirectFibreTonelli.finite_ae

/-! Exact fixed-mark signed transport from the original padded fitted-chart state
to the true compact disintegration. The source likelihood is the unique old
canonical likelihood, never a new smooth-density witness. -/
namespace ColdStartV13.V0808DirectFixedNativeMean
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
open ColdStartV13.VisitTerminalCharts (clip clip_eq)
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
    let ν := fun x : X=>(sourceRetainedJoint (Λ.condKernel x)
      (axis (β (q x)) (e C (zeroLocal C.p C.H) (q x))) (β (q x))).fst
    ∀ E : State d (n+1)≃State d (n+1),Continuous E→Continuous E.symm→
      let Γ := μ.map E
      let old := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,
        momentum k (precisionGain p) (rawRead b (E.symm y))))
      ∀ g : Q→ℝ, Measurable g →
        (∫⁻ x,∫⁻ y,ENNReal.ofReal |g (nread (x,y))| ∂ν x ∂Λ.fst)≠⊤ →
        Integrable (g ∘ old) Γ ∧
          (∫y,g (old y) ∂Γ)=∫x,∫y,g (nread (x,y)) ∂ν x ∂Λ.fst := by
  intro Λ n ζ b k μ s q Y nread ν E hE hi Γ old g hg hFin
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  obtain ⟨κ,hM,hκ,hK⟩ := V0808DirectFixedPhysicalSigned.actual C depth hξ hist step H nw time
    g₁ g₂ paths hpaths hp
  let : IsMarkovKernel κ := hM
  have hκν (x : X) : κ x=ν x := hκ x
  have hq : Measurable q := (measurable_const.prodMk measurable_id).prodMk measurable_const
  let A := fun a : X×Y=>(((0:ℝ),q a.1),a.2)
  have hA : Measurable A := (measurable_const.prodMk (hq.comp measurable_fst)).prodMk measurable_snd
  have hn : Measurable nread := (reads_meas C Λ (zeroLocal C.p C.H)).comp hA
  let G := g ∘ nread
  have hm : Measurable G := hg.comp hn
  let H := fun y : X×Y=>ENNReal.ofReal |G y|
  have hH : Measurable H := (continuous_abs.measurable.comp hm).ennreal_ofReal
  have hsum : (∫⁻y,H y ∂Λ.fst ⊗ₘ κ)=(∫⁻x,∫⁻y,ENNReal.ofReal |g (nread (x,y))| ∂ν x ∂Λ.fst) := by
    rw [Measure.lintegral_compProd hH]
    apply lintegral_congr
    intro x
    exact congrArg (fun m : Measure Y=> ∫⁻y, ENNReal.ofReal |g (nread (x,y))| ∂m) (hκν x)
  have habs : Integrable (fun y=>|G y|) (Λ.fst ⊗ₘ κ) := by
    refine ⟨(continuous_abs.measurable.comp hm).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun y=>abs_nonneg (G y)))).2 ?_⟩
    change (∫⁻y,H y ∂Λ.fst ⊗ₘ κ)<⊤
    rwa [hsum,lt_top_iff_ne_top]
  have hI : Integrable G (Λ.fst ⊗ₘ κ) := (integrable_norm_iff hm.aestronglyMeasurable).1
    (by simpa only [Real.norm_eq_abs] using habs)
  obtain ⟨hiff,hs⟩ := (hK E hE hi).2 g hg
  refine ⟨hiff.mpr hI,(hs hI).trans ?_⟩
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>congrArg (fun m : Measure Y=>∫y,g (nread (x,y)) ∂m) (hκν x))

end
end ColdStartV13.V0808DirectFixedNativeMean
#assert_standard_axioms ColdStartV13.V0808DirectFixedNativeMean.actual
#print axioms ColdStartV13.V0808DirectFixedNativeMean.actual
/-! Reconstruct the physical signed remainder at each legal precision and
actual sampled length, on the original pushed source law at arbitrary height.
The only analytic input in this fixed-fibre lemma is the actual raw fibre
absolute cost, supplied a.e. by the joint-price theorem. -/
namespace ColdStartV13.V0808DirectLeadingPhysicalMean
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
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal)
open ColdStartV13.V0808DirectNativeLeadingExact (signed)
open ColdStartV13.V0808DirectNativeKernel (Param β e)
open ColdStartV13.V0808DirectLeadingSignedL1 (reads)
open ColdStartV13.V0808DirectNativeProject (native)
open ColdStartV13.V0808DirectCurvatureYoung (pair)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitTerminalCharts (clip clip_eq)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

def lead (C : Data d) (t s : ℝ) (r : Q) : ℝ := s*pair C (clip (1/2) t) r r.2.2

theorem lead_meas (C : Data d) (t s : ℝ) : Measurable (lead C t s) := by
  let F : Q→(ℝ×Q)×X := fun r=>((t,r),r.2.2)
  let G : (ℝ×Q)×X→ℝ := fun a=>pair C (clip (1/2) a.1.1) a.1.2 a.2
  have hf : Measurable F := (measurable_const.prodMk measurable_id).prodMk measurable_snd.snd
  have hg : Measurable G := (V0808DirectBilinearCts.crossed C).measurable
  change Measurable (fun r=>s*(G ∘ F) r)
  exact measurable_const.mul (hg.comp hf)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (t : ℝ) {p : ℝ} (hp : 10≤p) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let n := (paddedRows C.p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    let k := likelihood C depth ξ hist step p
    let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p
    let s := sampleLength (1/16) g₁ g₂
    let ζ₀ := zeroLocal C.p C.H
    let F := signed C Λ ζ₀
    V0808DirectFibreTonelli.raw C Λ ζ₀ (fun a=>ENNReal.ofReal |F a|) ((t,s),p)≠⊤ →
    ∀ E : State d (n+1)≃State d (n+1),Continuous E→Continuous E.symm→
      let Γ := μ.map E
      let old := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,
        momentum k (precisionGain p) (rawRead b (E.symm y))))
      Integrable (lead C t s ∘ old) Γ ∧
        (∫y,lead C t s (old y) ∂Γ)=native C Λ ζ₀ F ((t,s),p) := by
  intro Λ n ζ b k μ s ζ₀ F hFin E hE hi Γ old
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let Y := ArraySpace (Total C.p C.H+1) d
  let q := fun x : X=>((s,x),p)
  let ν := fun x : X=>(sourceRetainedJoint (Λ.condKernel x)
    (axis (β (q x)) (e C ζ₀ (q x))) (β (q x))).fst
  let nread := fun z : X×Y=>reads C Λ ζ₀ ((0,q z.1),z.2)
  have hs : s∈Icc (0:ℝ) (1/16) := VisitGaussianDirection.sampleLength_small g₁ g₂
  have hread (x : X) (y : Y) : F ((t,q x),y)=lead C t s (nread (x,y)) := by
    dsimp only [F,signed,lead,pair,nread,reads,q,V0808DirectNativeKernel.s,V0808DirectNativeKernel.x]
    rw [clip_eq hs]
  have h0 : (∫⁻ x,∫⁻y,ENNReal.ofReal |lead C t s (nread (x,y))| ∂ν x ∂Λ.fst)≠⊤ := by
    unfold V0808DirectFibreTonelli.raw at hFin
    change (∫⁻ x,∫⁻y,ENNReal.ofReal |F ((t,q x),y)| ∂ν x ∂Λ.fst)≠⊤ at hFin
    simpa only [hread] using hFin
  obtain ⟨hI,hEq⟩ := V0808DirectFixedNativeMean.actual C depth hξ hist step H nw time g₁ g₂
    paths hpaths hp E hE hi (lead C t s) (lead_meas C t s) h0
  refine ⟨hI,hEq.trans ?_⟩
  change (∫x,∫y,lead C t s (nread (x,y)) ∂ν x ∂Λ.fst)=∫x,∫y,F ((t,q x),y) ∂ν x ∂Λ.fst
  simp only [hread]
end
end ColdStartV13.V0808DirectLeadingPhysicalMean
#assert_standard_axioms ColdStartV13.V0808DirectLeadingPhysicalMean.actual
#print axioms ColdStartV13.V0808DirectLeadingPhysicalMean.actual
namespace ColdStartV13.V0808DirectLeadingWindowPhysical
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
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
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.V0808DirectNativeLeadingExact (signed)
open ColdStartV13.V0808DirectLeadingPhysicalMean (lead)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (u : C.ClockChoice) (ν : Measure X) [IsProbabilityMeasure ν] :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→
    let ζ₀ := zeroLocal C.p C.H
    let F := signed C Λ ζ₀
    let A := native C Λ ζ₀ F
    Integrable A (window C step) ∧
      (∫w,|A w| ∂window C step) ≤(written C step u Λ ζ₀).toReal ∧
      ∀ᵐ w ∂window C step, w.1.1∈I ∧ 10≤w.2 ∧
       ∀ (H nw time : ℕ) (g₁ g₂ : ℝ),sampleLength (1/16) g₁ g₂=w.1.2 →
       ∀ (paths : Fin nw→List (Edge C.p)),Function.Injective paths →
       let n := (paddedRows C.p H nw g₁ g₂).length
       let ζ : Fin n→ℝ := rootOnly
       let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) ζ))
         (Fin.last n) (precisionGain w.2)
       let k := likelihood C depth ξ hist step w.2
       let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ w.2
       ∀ E : State d (n+1)≃State d (n+1),Continuous E→Continuous E.symm→
       let Γ := μ.map E
       let old := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,
         momentum k (precisionGain w.2) (rawRead b (E.symm y))))
       Integrable (lead C w.1.1 w.1.2 ∘ old) Γ ∧
         (∫y,lead C w.1.1 w.1.2 (old y) ∂Γ)=A w := by
  intro Λ hKL ζ₀ F A
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  obtain ⟨M,hM⟩ := V0808DirectNativeWindow.shared C step Λ ζ₀
  have hB := (V0808DirectLeadingWindow.actual C step u Λ ν hKL ζ₀).2
  have hPay := V0808DirectLeadingRawId.actual C step u Λ ν hKL ζ₀ M hM
  have hg := V0808DirectLeadingReadFields.cost_meas C Λ ζ₀
  obtain ⟨hI,_hTotal⟩ := V0808DirectPositiveRealMass.actual M _ hg (V0808DirectLeadingReadFields.cost_finite C Λ ζ₀) hPay hB
  have hEq : (fun a=>(V0808DirectLeadingReadFields.cost C Λ ζ₀ a).toReal)=F :=
    funext (V0808DirectNativeLeadingExact.fidelity C u Λ ζ₀)
  rw [hEq] at hI
  have hF : Measurable F := hEq ▸ (ENNReal.measurable_toReal.comp hg)
  obtain ⟨hA,hPrice⟩ := V0808DirectNativeLeadingExact.actual C step u Λ ν hKL ζ₀
  refine ⟨hA,hPrice,?_⟩
  let a := volume.restrict I
  let l := law d step
  let π := bracketMeasure (C.L:ℝ)
  let : SFinite l := by unfold l law;infer_instance
  let : SFinite π := by unfold π bracketMeasure;infer_instance
  have ht : ∀ᵐ t ∂a,t∈I := ae_restrict_mem measurableSet_Icc
  have htp : ∀ᵐ z ∂a.prod l,z.1∈I :=
    (Measure.quasiMeasurePreserving_fst (μ:=a) (ν:=l)).ae ht
  have hTime : ∀ᵐ z ∂window C step,z.1.1∈I :=
    (Measure.quasiMeasurePreserving_fst (μ:=a.prod l) (ν:=π)).ae htp
  have hP : ∀ᵐ z ∂window C step,10≤z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=a.prod l) (ν:=π)).ae
      ((V0808OldBracketL1.support C.L).mono (fun _ hz=>hz.1.le))
  have hFibre := V0808DirectFibreTonelli.finite_ae C step Λ ζ₀ M hM F hF hI
  filter_upwards [hTime,hP,hFibre] with z ht hp hz
  refine ⟨ht,hp,?_⟩
  intro H nw time g₁ g₂ hs paths hpaths n ζ b k μ E hE hi Γ old
  have hz' : V0808DirectFibreTonelli.raw C Λ ζ₀ (fun a=>ENNReal.ofReal |F a|)
       ((z.1.1,sampleLength (1/16) g₁ g₂),z.2)≠⊤ := by simpa only [hs] using hz
  have hh := V0808DirectLeadingPhysicalMean.actual C depth hξ hist step H nw time g₁ g₂ paths hpaths
    z.1.1 hp hz' E hE hi
  simpa only [hs] using hh
end
end ColdStartV13.V0808DirectLeadingWindowPhysical
#assert_standard_axioms ColdStartV13.V0808DirectLeadingWindowPhysical.actual
#print axioms ColdStartV13.V0808DirectLeadingWindowPhysical.actual
