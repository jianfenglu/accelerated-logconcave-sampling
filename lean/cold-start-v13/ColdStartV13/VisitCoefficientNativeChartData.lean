import ColdStartV13.VisitCoefficientPhysicalChart
import ColdStartV13.VisitCoefficientQuietDirections
/-! The selected native chart discharges every frozen-direction and
regularity premise of the projected weighted Bochner estimates. -/
namespace ColdStartV13.VisitCoefficientNativeChartData
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientPhysicalChart
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitProjectionWeights
open scoped ContDiff
noncomputable section
variable {d p H : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

theorem state (F : Frame p q L X) (r : ℝ) (x : X) (i : Clock p) (l : List (Clock p))
    (j : Fin (size p H)) (y : ArraySpace (Total p H+1) d) :
    let T := chart F r x i l j y
    projectBlock none T=r⁻¹ • center F x i l y ∧
    projectBlock (some false) T=readBlock (noise j).castSucc y ∧
    projectBlock (some true) T=readBlock (active j).castSucc y := by
  intro T
  obtain ⟨hw,hg,hz⟩ := localP_read j y
  simp only [T,chart,map_add,hw,hg,hz,add_zero]
  constructor
  · ext k;simp
  constructor <;> ext k <;> simp

theorem native (C : Data d) (x : X) (r : ℝ) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (hj : ((physicalWeights C.p C.H).get j).1=nodePath i l)
    (ζ : Reduction C.p C.H) (β s θ : ℝ) :
    let P := localP (d:=d) j
    let T := chart C.frame r x i l j
    let K := (projectBlock (ι:=Fin d) (none : Option Bool))
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    ContDiff ℝ ω T ∧ ‖P‖≤1 ∧ (∀ y,K (P y)=0) ∧
    (∀ y b,fderiv ℝ T y (P.adjoint b)=P (P.adjoint b)) ∧
    (∀ y v,fderiv ℝ T y (lift h v)=P (lift h v)) ∧
    (∀ y b (t : ℝ),K (T (y+t • P.adjoint b))=K (T y)) ∧
    (∀ y v (t : ℝ),K (T (y+t • lift h v))=K (T y)) := by
  intro P T K h
  have hT : ContDiff ℝ ω T := ((includeBlock (ι:=Fin d) (none : Option Bool)).contDiff.comp
    ((center_smooth C x i l).const_smul _)).add P.contDiff
  have fix (y v : ArraySpace (Total C.p C.H+1) d) (hv : quiet j v) (t : ℝ) : K (T (y+t • v))=K (T y) := by
    rw [(state C.frame r x i l j (y+t • v)).1,(state C.frame r x i l j y).1,translated C.frame x i l j hj y v hv t]
  refine ⟨hT,localP_norm j,fun y=>(localP_read j y).2.2,?_,?_,?_,?_⟩
  · intro y b;exact restricted C.frame r x i l j hj y _ (adj_quiet j b) (hT.differentiable (by simp) y)
  · intro y v;exact restricted C.frame r x i l j hj y _ (tangent_quiet ζ j β s θ v) (hT.differentiable (by simp) y)
  · intro y b t;exact fix _ _ (adj_quiet j b) t
  · intro y v t;exact fix _ _ (tangent_quiet ζ j β s θ v) t
end
end ColdStartV13.VisitCoefficientNativeChartData
#print axioms ColdStartV13.VisitCoefficientNativeChartData.native
