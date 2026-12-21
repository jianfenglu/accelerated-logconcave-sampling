import ColdStartV13.V0808GainGridBareMotion
import ColdStartV13.VisitStackAuxiliaryWeightedN
import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitCoefficientInitialEndpoint

namespace ColdStartV13.V0808GainGridEndpointNative
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientNativeChartData ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitStackAuxiliaryWeightedN
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc)
open ColdStartV13.V0808GainGridBareMotion (source)
open ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitTerminalPhysicalPath
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientActiveBudget
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

/-- The local coefficient continuity equation on the true
auxiliary fitted mark. It uses two fixed-coordinate material fields
from the same physical chart, not an interpolated L² quantity.
The scalar budget G is precisely the remaining paid material leaf. -/
theorem actual (C : Data d) (x : X) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (hj : ((physicalWeights C.p C.H).get j).1=ColdStartV13.ComparisonTableTree.Frame.nodePath i l)
    (ζ : Reduction C.p C.H) (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X)≠⊤) {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p)
    (u : Times) (θ : X→B≃ᵐB) (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z)
    (G : ℝ→ℝ≥0∞) (hG : Measurable G) :
    let β := gain p
    let e := fun τ=>full β (localRetained ζ j s τ)
    let h := fun τ=>tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    let T := chart C.frame r x i l j
    let P := localP (d:=d) j
    let F := physicalN none r (fittedRows C.frame hr hr1 0 (pairWeights C.p r C.q C.L u))
    let B₀ := Bsrc C x r g₁ g₂ i l j θ
    let N := Nrow T P F
    let E := fun τ=>energyAt μ β (e τ) B₀ N
    (∀ᵐ τ ∂volume.restrict (Ioc (0:ℝ) 1),
      Priced (sourceRetainedJoint μ (axis β (e τ)) β).fst
        (fun y=>∑k,(material μ β (e τ) (h τ) B₀ T P F k y)^2) (G τ)) →
    E 1 ≤2*E 0+4*(∫⁻τ in Ioc (0:ℝ) 1,G τ) := by
  intro β e h T P F B₀ N E hPrice
  have hB : ∀k,ContDiff ℝ 1 (B₀ k) := source C x hr hr1 hg i l j u θ hθ
  have hT := (VisitCoefficientNativeChartData.native C x r i l j hj ζ β s 0).1
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc
    C.hlip C.x₀ C.hmode (0:X) u (0:W)).1
  have hF : ContDiff ℝ 2 F :=
    (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  have hN (k) : ContDiff ℝ 2 (N k) :=
    (rowMap P k).contDiff.comp (hF.comp (hT.of_le (by simp)))
  obtain ⟨J,hJ,ho,hd,hc,hlen,_,_⟩ := VisitTerminalPhysicalPath.local_path C.p1 ζ j ⟨hs.1.le,hs.2⟩ hp
  obtain ⟨hβ,_,hβ'⟩ := physical_gain hp
  have H := VisitTerminalMaterialENN.priced μ hβ hβ' hKL (by norm_num : (0:ℝ)≤1)
    e h hJ ho hd hc hlen B₀ hB N hN G hG.aemeasurable hPrice
  simpa [sub_zero,mul_one,E,energyAt,β,e,h,B₀,N] using H
end
end ColdStartV13.V0808GainGridEndpointNative
#print axioms ColdStartV13.V0808GainGridEndpointNative.actual
