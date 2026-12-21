import ColdStartV13.VisitStackAuxiliaryCompactPhase
import ColdStartV13.VisitStackAuxiliaryBPReindex
import ColdStartV13.VisitTerminalRoughSourceKernel

namespace ColdStartV13.VisitTerminalRoughBPPull
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitStackAuxiliaryTreeRestriction
open ColdStartV13.VisitStackAuxiliaryFullLabels (paths)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.VisitTerminalCalibratedDirect ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonMomentStep ColdStartV13.ClockScheduledRetainedColumn
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {d grid rows h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- Same-law pull of any one squared row or vector cost from the original
upper B_p product observer through the actual compact chart to the raw
coefficient-entropy retained X/array disintegration. The row test remains
on that exact tape; no alternative Gaussian coupling is introduced. -/
theorem actual (F : Frame rows q L X) (depth:ℕ) (ξ:ℝ) (hist:ℕ→ℝ×ℝ)
    (step time:ℕ) (hg:1≤grid) (g₁ g₂:ℝ) (ζ:Reduction grid (h+1))
    {p:ℝ}(hp:10≤p) :
    let n := (paddedRows grid (h+1) (Wn grid h) g₁ g₂).length
    let m := physicalCount grid h+Wn grid h
    let e : n=m := paddedRows_length grid (h+1) (Wn grid h) g₁ g₂
    let hh := congrArg (·+1) e
    let ζ' := fun i=>reduceAt ζ (i.cast e)
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff grid (h+1) (Wn grid h) g₁ g₂) ζ' (i.cast e.symm)
    ∀(C:State d (m+1)≃State d (m+1)) (_c:Continuous C)
      (_hs:∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
      (_ht:∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w),
    let μ := (reindex hh (inputLaw F depth ξ hist step (h+1) (Wn grid h) time g₁ g₂ (paths grid h) ζ')).map C
    let O := hi (fun x:State d (m+1)=>x.1) (fun x i=>peek i.castSucc x)
      (peek (Fin.last m)) η p
    let Λ := phaseLaw F depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
    let β := precisionGain p
    let b := full β (retained grid (h+1) ζ (sampleLength (1/16) g₁ g₂))
    ∀(G:Block d m→ℝ≥0∞),Measurable G →
      (∫⁻ z,G (O z) ∂μ.prod (stdGaussian X))=
        ∫⁻ x,∫⁻ y,G (pack (C (x,keep (select (p:=grid) (h:=h)) y)))
          ∂(sourceRetainedJoint (Λ.condKernel x) (axis β b) β).fst ∂Λ.fst := by
  intro n m e hh ζ' η C c hs ht μ O Λ β b G hG
  let Γ := reindex hh (rawLaw F depth ξ hist step (h+1) (Wn grid h) time g₁ g₂ (paths grid h) ζ' p)
  let J : State d (m+1)→ℝ≥0∞ := fun z=>G (pack (C z))
  have mP : Measurable (pack (d:=d) (m:=m)) := (equiv d m).continuous.measurable
  have mG : Measurable (fun z:State d (m+1)=>G (pack z)) := hG.comp mP
  have mJ : Measurable J := mG.comp c.measurable
  have h0 : (μ.prod (stdGaussian X)).map O=(Γ.map C).map pack :=
    VisitStackAuxiliaryBPReindex.actual F depth ξ hist step (h+1) (Wn grid h) time
      g₁ g₂ (paths grid h) ζ' p e C c hs ht
  calc
    _ = ∫⁻ z,G (pack z) ∂Γ.map C :=
      VisitStackAuxiliaryBPReindex.costs μ (Γ.map C) η p h0 G hG
    _ = ∫⁻ z,J z ∂Γ := lintegral_map mG c.measurable
    _ = _ := VisitStackAuxiliaryCompactPhase.actual F depth ξ hist step time hg g₁ g₂ ζ hp J mJ

/-- Transfer the genuine original compact raw Γ's A.E. mark equality,
rather than substituting a pointwise version of the conditional score. -/
theorem compact_ae (F : Frame rows q L X) (depth:ℕ) (ξ:ℝ) (hist:ℕ→ℝ×ℝ)
    (step time:ℕ) (hg:1≤grid) (g₁ g₂:ℝ) (ζ:Reduction grid (h+1))
    {p:ℝ}(hp:10≤p) :
    let n := (paddedRows grid (h+1) (Wn grid h) g₁ g₂).length
    let m := physicalCount grid h+Wn grid h
    let e : n=m := paddedRows_length grid (h+1) (Wn grid h) g₁ g₂
    let hh := congrArg (·+1) e
    let ζ' := fun i=>reduceAt ζ (i.cast e)
    let Γ := reindex hh (rawLaw F depth ξ hist step (h+1) (Wn grid h) time g₁ g₂ (paths grid h) ζ' p)
    let Λ := phaseLaw F depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
    let β := precisionGain p
    let b := full β (retained grid (h+1) ζ (sampleLength (1/16) g₁ g₂))
    ∀(P:State d (m+1)→Prop),MeasurableSet {z|P z} → (∀ᵐ z ∂Γ,P z) →
      ∀ᵐ x ∂Λ.fst,∀ᵐ y ∂(sourceRetainedJoint (Λ.condKernel x) (axis β b) β).fst,
        P (x,keep (select (p:=grid) (h:=h)) y) := by
  intro n m e hh ζ' Γ Λ β b P mP hP
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let T:=fun z:X×ArraySpace (Total grid (h+1)+1) d=>(z.1,keep (select (p:=grid) (h:=h)) z.2)
  have mT:Measurable T:=measurable_fst.prodMk
    ((keep (select (p:=grid) (h:=h))).continuous.measurable.comp measurable_snd)
  have hΓ:=VisitTerminalRoughSourceKernel.law Λ β b T mT Γ
    (VisitStackAuxiliaryCompactPhase.actual F depth ξ hist step time hg g₁ g₂ ζ hp)
  exact VisitTerminalRoughSourceKernel.ae_pull Λ β b T mT Γ hΓ P mP hP

end
end ColdStartV13.VisitTerminalRoughBPPull

#print axioms ColdStartV13.VisitTerminalRoughBPPull.actual


#print axioms ColdStartV13.VisitTerminalRoughBPPull.compact_ae
