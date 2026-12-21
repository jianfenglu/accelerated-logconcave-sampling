import ColdStartV13.VisitCoefficientConcreteMatrices
import ColdStartV13.VisitStackAuxiliaryWeightedN
namespace ColdStartV13.VisitStackAuxiliaryNMaterial
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientMarkScaling ColdStartV13.VisitCoefficientPhysicalMatrixPrice
open ColdStartV13.VisitCoefficientMarkReadback ColdStartV13.VisitCoefficientOrbitMatrix
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockActualAxisWeightedWitness
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockActualJointSkew
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitInverseScoreBanks ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockActualIdealJointBanks ColdStartV13.ClockActualAxisReadout
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitCoefficients
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientConcreteMatrices
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitStackAuxiliaryWeightedN ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitLocalAugmentedReadoutJets
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

set_option maxHeartbeats 650000 in
theorem score_priced (C : Data d) (x : X) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (hj : ((physicalWeights C.p C.H).get j).1=nodePath i l)
    (ζ : Reduction C.p C.H) {s θ β p r : ℝ} (hr : 0<r) (hr1 : r≤1) (u : Times)
    (hs : s∈Ioc (0:ℝ) (1/16)) (hθ : θ∈Icc (0:ℝ) 1)
    (μ : Measure X) [IsProbabilityMeasure μ] (hb : 0<β) (hp : 1≤p) (hβ : β^2=p/(1+p)) :
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let T := chart C.frame r x i l j
    let P := localP (d:=d) j
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    let F := fittedRows C.frame hr hr1 0 (pairWeights C.p r C.q C.L u)
    let N := physicalN none r F
    let c := 12*priceC C.q*C.a
    ∀ (B : Option Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let price := fun y=>(∑ k,(motion μ β e h B k y)^2)+
        4*c^2*(1+p+3)*(2*s)^2*((∑ k,cube C hr hr1 (T y) (Vb y k))/C.a)
      Integrable price law →
      Integrable (fun y=>∑ k,(material μ β e h B T P N k y)^2) law ∧
        (∫ y,∑ k,(material μ β e h B T P N k y)^2 ∂law)≤3*∫ y,price y ∂law := by
  intro e h T P law Vb F N c B hB price hi
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip
    C.x₀ C.hmode (0:X) u (0:W)).1
  have hfN : ContDiff ℝ ω N := VisitCoefficientScoreSmooth.physical none r F f hf hd hiD
  have htest (Z : W) : Tested (some true) N Z (scoreG C hr hr1 Z) c := by
    obtain ⟨_,_,_,h₀,h₁,h₂⟩ := physical_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip
      C.x₀ C.hmode (0:X) u Z
    simp only [physicalReadRows,physicalClockRadius,zero_add] at h₀ h₁ h₂
    let μ₀ := gibbs (scaledPotential C.U C.a)
    let R := fun k : Cube C.p=>r*scale C.p (C.q^2) C.L k
    let Y := C.frame.localSolve r hr hr1 (r • projectBlock none Z) (projectBlock (some false) Z)
      (projectBlock (some true) Z)
    exact VisitCoefficientPhysicalMatrixPrice.native _ N Z _
      (block_hom _ (heat_family μ₀ C.a R Y)) c h₀ h₁ h₂
  have hh := local_mark C x r i l j hj ζ hs hθ μ hb hp hβ B N (fun _=>N)
    (fun y=>scoreG C hr hr1 (T y)) c hB (hfN.of_le (by simp)) (fun _=>hfN.of_le (by simp)) (fun _ _ _=>rfl)
    (fun y=>htest (T y))
  simp only [score_read,←sum_div] at hh
  exact hh hi

end
end ColdStartV13.VisitStackAuxiliaryNMaterial
#print axioms ColdStartV13.VisitStackAuxiliaryNMaterial.score_priced
