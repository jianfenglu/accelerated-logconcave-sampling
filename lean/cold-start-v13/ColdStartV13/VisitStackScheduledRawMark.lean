import ColdStartV13.VisitStackNativeRawActualBundle
import ColdStartV13.VisitActualTraceSlots

namespace ColdStartV13.VisitStackScheduledRawMark
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitController ColdStartV13.VisitActualPositionSourceLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientReadJets ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitStackRetainedArrayScore
open ColdStartV13.VisitStackOriginalRawMark ColdStartV13.RelativeDeBruijn
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "J" => WithLp 2 (X×X)

/-- Change only the proof of the exact width of the same physically
tagged tape. The density, the directional score, and the observed
column are transported together, including the unused spare. -/
theorem reindex_certificate {n m : ℕ} (h : n=m)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X)
    (γ : Measure (State d n)) (b : Fin n→ℝ) (β : ℝ) (k : J→ℝ)
    (hD : γ=densityLaw (vol d n) (physicalRaw (lift b) k))
    (hF : ContDiff ℝ 2 (physicalRaw (lift (d:=d) b) k))
    (hP : ∀y,0<physicalRaw (lift (d:=d) b) k y)
    (hR : ContDiff ℝ 2 (rawRelative ν (lift b) k))
    (hA : ∀ᵐ y ∂γ,∀ v : ArraySpace n d,
      fderiv ℝ (rawRelative ν (lift b) k) y (0,v)=
        inner ℝ (lift (fun i=>β*b i) (z (Λ.condKernel y.1) β
          (normalizedRead β (fun i=>β*b i) y.2))) v) :
    let B : Fin m→ℝ := h ▸ b
    let Γ := reindex h γ
    let f := physicalRaw (lift (d:=d) B) k
    Γ=densityLaw (vol d m) f ∧ ContDiff ℝ 2 f ∧ (∀y,0<f y) ∧
    ContDiff ℝ 2 (rawRelative ν (lift B) k) ∧
    ∀ᵐ y ∂Γ,∀ v : ArraySpace m d,
      fderiv ℝ (rawRelative ν (lift B) k) y (0,v)=
        inner ℝ (lift (fun i=>β*B i) (z (Λ.condKernel y.1) β
          (normalizedRead β (fun i=>β*B i) y.2))) v := by
  subst m
  exact ⟨hD,hF,hP,hR,hA⟩

/-- The original complete source for chronological slots has the same
literal law and transported physical score. The width is not a model
assumption: it is the count of the actual padded physical tags. -/
theorem actual {grid rows : ℕ} {q L : ℝ}
    (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep : ℕ) (ν : Measure X) [IsProbabilityMeasure ν]
    (nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid (depth+1) nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows grid (depth+1) nw g₁ g₂).length
    let m := dim grid depth nw
    let h : n+1=m := congrArg (·+1) (paddedRows_length grid (depth+1) nw g₁ g₂)
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let β := precisionGain p
    let b := observedColumn (spareCompletion (reduced (paddedCoeff grid (depth+1) nw g₁ g₂) ζ))
      (Fin.last n) β
    let B : Fin m→ℝ := h ▸ b
    let e := fun i=>β*B i
    let Γ := reindex h (rawLaw F depth ξ history jstep (depth+1) nw time g₁ g₂ paths ζ p)
    ∃ k : J→ℝ, ContDiff ℝ 2 k ∧ (∀w,0<k w) ∧
      let f := physicalRaw (lift (d:=d) B) k
      Γ=densityLaw (vol d m) f ∧ ContDiff ℝ 2 f ∧ (∀y,0<f y) ∧
      ContDiff ℝ 2 (rawRelative ν (lift B) k) ∧
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
      ∀ᵐ y ∂Γ,∀ v : ArraySpace m d,
        fderiv ℝ (rawRelative ν (lift B) k) y (0,v)=
          inner ℝ (lift e (z (Λ.condKernel y.1) β (normalizedRead β e y.2))) v := by
  intro n m h Λ β b B e Γ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨k,hk,hk₀,hD,hF,hP,hR,hA⟩ := VisitStackOriginalRawMark.actual F depth hξ history jstep ν
    (depth+1) nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  exact ⟨k,hk,hk₀,reindex_certificate h Λ ν _ b β k hD hF hP hR hA⟩
end
end ColdStartV13.VisitStackScheduledRawMark
#print axioms ColdStartV13.VisitStackScheduledRawMark.reindex_certificate
#print axioms ColdStartV13.VisitStackScheduledRawMark.actual
