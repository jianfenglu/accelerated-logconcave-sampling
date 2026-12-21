import ColdStartV13.VisitCoefficientFrozenLaw
import ColdStartV13.VisitCoefficientNativeSpeeds
import ColdStartV13.VisitCoefficientJointFramePrice
/-! With the actual physical motion, price the stacked material derivative
in terms of the same frozen mark tests used by the scheduled bank. -/
namespace ColdStartV13.VisitCoefficientScheduledMaterial
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientMixedCosts
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientPhysicalMatrixPrice
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientNativeSpeeds ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ImplicitRowBlockLift
open scoped ContDiff
noncomputable section
variable {d m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "W" => V I

def motion (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ) (B : I→Y→ℝ) (i : I) (y : Y) : ℝ :=
  fderiv ℝ (B i) y (velocity μ β e h y)
def material (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ) (B : I→Y→ℝ)
    (T : Y→W) (P : Y→L[ℝ]W) (F : W→W→L[ℝ]W) (i : I) (y : Y) : ℝ :=
  motion μ β e h B i y-rowAdjoint (arrayV μ β e) (correctedRow μ β e h (Nrow T P F i)) y

theorem local_mark (C : Data d) (x : X) (r : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (hj : ((physicalWeights C.p C.H).get j).1=nodePath i l)
    (ζ : Reduction C.p C.H) {s θ β p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hθ : θ∈Icc (0:ℝ) 1)
    (μ : Measure X) [IsProbabilityMeasure μ] (hb : 0<β) (hp : 1≤p) (hβ : β^2=p/(1+p)) :
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let T := chart C.frame r x i l j
    let P := localP (d:=d) j
    let K := projectBlock (ι:=Fin d) (none : Option Bool)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let A := includeBlock (ι:=Fin d) (some true)
    ∀ (B : Option Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ)
      (F : V (Option Bool×Fin d)→V (Option Bool×Fin d)→L[ℝ]V (Option Bool×Fin d))
      (F₀ : ArraySpace (Total C.p C.H+1) d→V (Option Bool×Fin d)→V (Option Bool×Fin d)→L[ℝ]V (Option Bool×Fin d))
      (G : ArraySpace (Total C.p C.H+1) d→(Option Bool×Fin d→ℝ)→ℝ) (c : ℝ),
      (∀ k,ContDiff ℝ 1 (B k)) → ContDiff ℝ 3 F → (∀ y,ContDiff ℝ 3 (F₀ y)) →
      (∀ y v,K v=K (T y) → F v=F₀ y v) → (∀ y,Tested (some true) (F₀ y) (T y) (G y) c) →
      let Vb := fun y k=>column μ β (normalizedRead β e y) k
      let price := fun y=>(∑ k,(motion μ β e h B k y)^2)+
        4*c^2*(1+p+3)*(2*s)^2*(∑ k,(G y (A (Vb y k)))^2)
      Integrable price law →
      Integrable (fun y=>∑ k,(material μ β e h B T P F k y)^2) law ∧
        (∫ y,∑ k,(material μ β e h B T P F k y)^2 ∂law)≤3*∫ y,price y ∂law := by
  intro e h T P K law A B F F₀ G c hB hF hf same tests Vb price hi
  have hhβ : 1/2≤β^2 := by rw [hβ];apply (le_div_iff₀ (by linarith)).mpr;linarith
  obtain ⟨he,ho,hsp,hu,hv,hH,hM⟩ := local_vectors (d:=d) C.p1 ζ j ⟨hs.1.le,hs.2⟩ hθ hhβ
  obtain ⟨hT,hP,hK,hc,hh,fc,fd⟩ := VisitCoefficientNativeChartData.native C x r i l j hj ζ β s θ
  have htest (y : ArraySpace (Total C.p C.H+1) d) := tests y (z μ β (normalizedRead β e y))
    (Q μ β (normalizedRead β e y)) (1+p) (2*s) (s*reduced C.p C.H ζ j) (θ*(s*reduced C.p C.H ζ j))
    (by linarith) hu hv
  apply VisitCoefficientFrozenLaw.actual μ hb (by linarith : 0≤p) hβ (by linarith [hs.1] : 0<2*s)
    e h he ho hsp T (hT.of_le (by simp)) P hP K hK F hF F₀ hf same
    (fun y k=>fc y (basisDir k)) (fun y k=>fd y (stdOrthonormalBasis ℝ X k)) B hB (fun y k=>hc y (basisDir k)) hh price hi
  intro y
  rw [hH,hM]
  dsimp only [price]
  apply add_le_add_right
  simpa only [Fintype.sum_option,Vb,column] using htest y
end
end ColdStartV13.VisitCoefficientScheduledMaterial
#print axioms ColdStartV13.VisitCoefficientScheduledMaterial.local_mark
