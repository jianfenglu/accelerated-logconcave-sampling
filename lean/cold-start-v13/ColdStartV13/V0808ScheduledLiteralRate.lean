import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedScheduledMean
import ColdStartV13.V0808ClosedLiteralRate
import ColdStartV13.V0808OriginalRawSlice
import ColdStartV13.V0808MeasuredClockDerivative

/-! The literal post-adjoint derivative of the canonical original
half-clock mean. The physical first time and precision are joint
Borel; the endpoints are supplied only by the exact closed pairing. -/
namespace ColdStartV13.V0808ScheduledLiteralRate
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808ClosedScheduledMean (mean b alpha)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "W" => Ioo (0:ℝ) (1/2)

def clock : Set (ℝ×ℝ) := {z|z.1∈W ∧ 10≤z.2}

def literal (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge C.p))
    (ζ : Fin (paddedRows C.p H nw g₁ g₂).length→ℝ)
    (e : ℝ→State d ((paddedRows C.p H nw g₁ g₂).length+1)≃
      State d ((paddedRows C.p H nw g₁ g₂).length+1)) (z : ℝ×ℝ) : ℝ :=
  let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
  let μ := rawLaw C.frame depth ξ history step H nw time g₁ g₂ paths ζ z.2
  let k := likelihood C depth ξ history step z.2
  V0808ClosedLiteralRate.rate C (prior C) (raw k (b η z.2)) (alpha η z.2) μ e z.1

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge C.p))
    (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    let Y := State d (n+1)
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    ∀ (e : ℝ→Y≃Y),
      (∀t∈I,(∀y,e t y=slice C t y) ∧ ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) →
      let D := literal C depth ξ history step H nw time g₁ g₂ paths ζ e
      Measurable (clock.indicator D) ∧
        ∀t∈W,∀p≥10,HasDerivAt (fun r=>mean C depth ξ history step η (r,p)) (D (t,p)) t := by
  intro n Y η e he D
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  have hN (t : ℝ) (ht : t∈W) (p : ℝ) (hp : 10≤p) :
      HasDerivAt (fun r=>mean C depth ξ history step η (r,p)) (D (t,p)) t := by
    let k := likelihood C depth ξ history step p
    let μ := rawLaw C.frame depth ξ history step H nw time g₁ g₂ paths ζ p
    have hk := (V0808CanonicalOldLikelihood.actual C.frame depth hξ history step).2 p hp
    obtain ⟨hμ,hf,hm,_⟩ := V0808OriginalRawSlice.actual C.frame depth hξ history step H nw time C.p1
      g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk.1 hk.2.1 hk.2.2
    have hC := V0808ClosedLiteralRate.actual C (prior C) (raw k (b η p)) hf (alpha η p) μ
      hm hμ e (fun r hr=>(he r hr).1) t ht
    have hHere := (V0808ClosedScheduledMean.actual C depth hξ history step H nw time g₁ g₂
      paths hpaths ζ hζ₀ hζ₁ hp).2.2 e he
    have hNear := Filter.Eventually.mono (show ∀ᶠ r in 𝓝 t, r∈Ioo (0:ℝ) (1/2) from Ioo_mem_nhds ht.1 ht.2)
      (fun r hr=>(hHere r ⟨hr.1.le,hr.2.le⟩).1)
    exact hC.congr_of_eventuallyEq hNear
  refine ⟨?_,hN⟩
  have hS : MeasurableSet clock :=
    (measurable_fst measurableSet_Ioo).inter (measurable_snd measurableSet_Ici)
  exact V0808MeasuredClockDerivative.actual (mean C depth ξ history step η) D
    (V0808ClosedScheduledMean.measurable_mean C depth hξ history step η) clock hS
    (fun z hz=>hN z.1 hz.1 z.2 hz.2)

end
end ColdStartV13.V0808ScheduledLiteralRate

#assert_standard_axioms ColdStartV13.V0808ScheduledLiteralRate.actual
#print axioms ColdStartV13.V0808ScheduledLiteralRate.actual
