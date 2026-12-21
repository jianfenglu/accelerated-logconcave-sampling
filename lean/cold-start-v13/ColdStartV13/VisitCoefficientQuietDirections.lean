import ColdStartV13.VisitCoefficientFreshPhysicalCenter
/-! Restricted jets of the literal chronological read. All differentiations
used by the two projected Bochner fields freeze exactly the same center. -/
namespace ColdStartV13.VisitCoefficientQuietDirections
open Finset Set MeasureTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitProjectionWeights
noncomputable section
variable {p H d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p H+1) d
local notation "J" => V (Option Bool×Fin d)

def quiet (j : Fin (size p H)) (v : Y) : Prop := ∀ (k : Fin (Total p H)), k ≠ active j → k ≠ noise j → readBlock k.castSucc v=0
theorem adj_quiet (j : Fin (size p H)) (b : J) : quiet j ((localP j).adjoint b) := by
  intro k hk hn
  rw [←port_adj]
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,inner_zero_right]
  have hQ : localP j (port k.castSucc z)=0 := by
    have hw : readBlock (noise j).castSucc (port k.castSucc z)=0 := by
      ext i;change port k.castSucc z ((noise j).castSucc,i)=0
      rw [port_at,ite_eq_right (fun he=>hn (Fin.castSucc_injective _ he.symm))]
    have hg : readBlock (active j).castSucc (port k.castSucc z)=0 := by
      ext i;change port k.castSucc z ((active j).castSucc,i)=0
      rw [port_at,ite_eq_right (fun he=>hk (Fin.castSucc_injective _ he.symm))]
    simp [localP,hw,hg]
  rw [hQ,inner_zero_left]

theorem tangent_quiet (ζ : Reduction p H) (j : Fin (size p H)) (β s θ : ℝ) (z : X) :
    quiet j (lift (tangent β (localRetained ζ j s θ) (localDirection ζ j s)) z) := by
  intro k hk _
  ext i
  change (tangent β (localRetained ζ j s θ) (localDirection ζ j s) k.castSucc)*z i=0
  simp only [tangent,Fin.lastCases_castSucc,localDirection,ite_eq_right hk,zero_mul]

theorem translated (F : Frame p q L X) (x : X) (i : Clock p) (l : List (Clock p))
    (j : Fin (size p H)) (hj : ((physicalWeights p H).get j).1=nodePath i l) (y v : Y) (hv : quiet j v) (t : ℝ) :
    center F x i l (y+t • v)=center F x i l y := by
  apply actual_center F x _ _ j i l hj
  intro k ha hw
  simp only [keep_block,map_add,map_smul,hv k ha hw,smul_zero,add_zero]

def chart (F : Frame p q L X) (r : ℝ) (x : X) (i : Clock p) (l : List (Clock p))
    (j : Fin (size p H)) (y : Y) : J := includeBlock none (r⁻¹ • center F x i l y)+localP j y

theorem restricted (F : Frame p q L X) (r : ℝ) (x : X) (i : Clock p) (l : List (Clock p))
    (j : Fin (size p H)) (hj : ((physicalWeights p H).get j).1=nodePath i l) (y v : Y) (hv : quiet j v)
    (hc : DifferentiableAt ℝ (chart F r x i l j) y) :
    fderiv ℝ (chart F r x i l j) y v=localP j v := by
  let T := chart F r x i l j
  have hline : (fun t : ℝ=>T (y+t • v))=(fun t : ℝ=>T y+t • localP j v) := by
    funext t
    simp only [T,chart,translated F x i l j hj y v hv t,map_add,map_smul,add_assoc]
  have hl : HasDerivAt (fun t : ℝ=>y+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hT : HasFDerivAt T (fderiv ℝ T y) (y+(0:ℝ) • v) := by simpa using hc.hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ=>T y+t • localP j v) (localP j v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (localP j v)).const_add (T y)
  have hleft : HasDerivAt (fun t : ℝ=>T (y+t • v)) (fderiv ℝ T y v) 0 := by
    change HasDerivAt (T ∘ fun t : ℝ=>y+t • v) (fderiv ℝ T y v) 0
    exact hT.comp_hasDerivAt 0 hl
  rw [hline] at hleft
  exact hleft.unique hr
end
end ColdStartV13.VisitCoefficientQuietDirections
#print axioms ColdStartV13.VisitCoefficientQuietDirections.restricted
