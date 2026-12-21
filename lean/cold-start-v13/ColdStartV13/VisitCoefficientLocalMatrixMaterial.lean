import ColdStartV13.VisitCoefficientConcreteMatrices
namespace ColdStartV13.VisitCoefficientLocalMatrixMaterial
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
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

theorem score_priced (C : Data d) (x : X) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (hj : ((physicalWeights C.p C.H).get j).1=nodePath i l)
    (ζ : Reduction C.p C.H) {s θ β p r u : ℝ} (hr : 0<r) (hr1 : r≤1) (terminal : Bool) (hu : u∈Icc (0:ℝ) 1)
    (hs : s∈Ioc (0:ℝ) (1/16)) (hθ : θ∈Icc (0:ℝ) 1)
    (μ : Measure X) [IsProbabilityMeasure μ] (hb : 0<β) (hp : 1≤p) (hβ : β^2=p/(1+p)) :
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let T := chart C.frame r x i l j
    let P := localP (d:=d) j
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    let F := fittedCorrection terminal C.frame hr hr1 0 u
    let N := physicalN none r F
    let c := 12*priceC C.q*C.a
    ∀ (B : Option Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let price := fun y=>(∑ k,(motion μ β e h B k y)^2)+
        4*c^2*(1+p+3)*(2*s)^2*((∑ k,cube C hr hr1 (T y) (Vb y k))/C.a)
      Integrable price law →
      Integrable (fun y=>∑ k,(material μ β e h B T P N k y)^2) law ∧
        (∫ y,∑ k,(material μ β e h B T P N k y)^2 ∂law)≤3*∫ y,price y ∂law := by
  intro e h T P law Vb F N c B hB price hi
  obtain ⟨hf,htest⟩ := score C hr hr1 terminal hu
  have hh := local_mark C x r i l j hj ζ hs hθ μ hb hp hβ B N (fun _=>N)
    (fun y=>scoreG C hr hr1 (T y)) c hB (hf.of_le (by simp)) (fun _=>hf.of_le (by simp)) (fun _ _ _=>rfl)
    (fun y=>htest (T y))
  simp only [score_read,←sum_div] at hh
  exact hh hi

theorem skew_priced (C : Data d) (x : X) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (hj : ((physicalWeights C.p C.H).get j).1=nodePath i l)
    (ζ : Reduction C.p C.H) {s θ β p r u : ℝ} (hr : 0<r) (hr1 : r≤1) (terminal : Bool) (hu : u∈Icc (0:ℝ) 1)
    (hs : s∈Ioc (0:ℝ) (1/16)) (hθ : θ∈Icc (0:ℝ) 1)
    (μ : Measure X) [IsProbabilityMeasure μ] (hb : 0<β) (hp : 1≤p) (hβ : β^2=p/(1+p)) :
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let T := chart C.frame r x i l j
    let P := localP (d:=d) j
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    let F := fittedCorrection terminal C.frame hr hr1 0 u
    let g := endpoint (C.q^2)
    let M := gibbs (scaledPotential C.U C.a)
    ∃ S : X×X→ℝ→X, (∀ z,S z 0=z.2 ∧ ∀ t∈Icc 0 g, HasDerivWithinAt (S z)
        (-r • meanForce M (scaledPotential C.U C.a) (r*Real.sqrt (1-t^2)) (z.1+(r*t) • S z t)) (Icc 0 g) t) ∧
    let A := fun z=>S z g
    let N := corrected (1/2) F (nativeSkew A r)
    let c := VisitSkewMarkPolynomial.P C.q*C.a
    ∀ (B : Option Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let price := fun y=>(∑ k,(motion μ β e h B k y)^2)+
        4*c^2*(1+p+3)*(2*s)^2*((∑ k,cube C hr hr1 (T y) (Vb y k))/C.a+∑ k,axisRef C r S (T y) (Vb y k))
      Integrable price law →
      Integrable (fun y=>∑ k,(material μ β e h B T P N k y)^2) law ∧
        (∫ y,∑ k,(material μ β e h B T P N k y)^2 ∂law)≤3*∫ y,price y ∂law := by
  intro e h T P law Vb F g M
  obtain ⟨S,hS,hw⟩ := orbit C hr hr1
  refine ⟨S,hS,?_⟩
  intro A N c B hB price hi
  obtain ⟨hf,hsmo,heq,htest⟩ := hw terminal hu
  let N₀ := fun Z : W=>corrected (1/2) F (jointSkew (fun w=>mat A (r • projectBlock none Z,w)))
  have hh := local_mark C x r i l j hj ζ hs hθ μ hb hp hβ B N (fun y=>N₀ (T y))
    (fun y=>skewG C hr hr1 S (T y)) c hB (hf.of_le (by simp)) (fun y=>(hsmo (T y)).of_le (by simp))
    (fun y v hv=>heq (T y) v hv) (fun y=>htest (T y))
  simp only [skew_read,sum_add_distrib,←sum_div] at hh
  exact hh hi
end
end ColdStartV13.VisitCoefficientLocalMatrixMaterial
#print axioms ColdStartV13.VisitCoefficientLocalMatrixMaterial.score_priced
#print axioms ColdStartV13.VisitCoefficientLocalMatrixMaterial.skew_priced
