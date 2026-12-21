import ColdStartV13.VisitCoefficientFreshRefresh
import ColdStartV13.VisitCoefficientJointFramePrice
import ColdStartV13.ClockScheduledHstarPrice
/-! Fresh W stays independent of the true ancestral center and of every
z,Q test at any one-coefficient interpolation. -/
namespace ColdStartV13.VisitCoefficientFreshPhysicalCenter
open Finset Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientJointFramePrice
noncomputable section
variable {p H d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p H+1) d
def center (F : Frame p q L X) (x : X) (i : Clock p) (path : List (Clock p)) (y : Y) : X :=
  (inputs F (reads p H d) i path (x,keep y)).1

theorem center_cont (F : Frame p q L X) (x : X) (i : Clock p) (path : List (Clock p)) :
    Continuous (center (H:=H) F x i path) := by
  let R := reads p H d
  obtain ⟨_,h⟩ := F.physicalCenter_lipschitz
    (show LipschitzWith 0 (fun _ : Y=>x) from LipschitzWith.const _)
    ((R.Z.lipschitzWith).comp (keep (m:=Total p H) (d:=d)).lipschitzWith)
    (fun k=>⟨_,(R.W k).lipschitzWith.comp keep.lipschitzWith⟩)
    (fun k=>⟨_,(R.G k).lipschitzWith.comp keep.lipschitzWith⟩) i path
  exact h.continuous

theorem keep_block (k : Fin (Total p H)) (y : Y) : readBlock k (keep y)=readBlock k.castSucc y := by rfl

theorem refresh_center (F : Frame p q L X) (x : X) (i : Clock p) (path : List (Clock p))
    (j : Fin (size p H)) (hj : ((physicalWeights p H).get j).1=nodePath i path) (w : X) (y : Y) :
    center F x i path (refresh (noise j).castSucc w y)=center F x i path y := by
  apply actual_center F x _ _ j i path hj
  intro k _ hk
  simp only [keep_block]
  exact refresh_other _ _ (fun h=>hk (Fin.castSucc_injective _ h)) w y

theorem zero_W (ζ : Reduction p H) (j : Fin (size p H)) (s θ β : ℝ) :
    full β (localRetained ζ j s θ) (noise j).castSucc=0 := by
  have h := noise_ne_active j
  have hz : bare p H ζ (noise j)=0 := by simp only [bare,noise,Fin.cases_succ,Fin.addCases_right]
  simp only [full,Fin.lastCases_castSucc,localRetained,ite_eq_right h,retained,hz,mul_zero]

end
end ColdStartV13.VisitCoefficientFreshPhysicalCenter
#print axioms ColdStartV13.VisitCoefficientFreshPhysicalCenter.refresh_center
