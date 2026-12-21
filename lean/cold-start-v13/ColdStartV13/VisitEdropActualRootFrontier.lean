import ColdStartV13.VisitEdropFrontierTelescope
import ColdStartV13.InitialBlockCoordinates

namespace ColdStartV13.VisitEdropActualRootFrontier
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableRead
open ColdStartV13.InitialBlockCoordinates ColdStartV13.VisitEdropFrontierTelescope
open ColdStartV13.ComparisonTableTree.Frame
open scoped BigOperators
noncomputable section
variable {p : ℕ} {q L : ℝ} {E : Type*}

/-- The two omitted roots have literal zero Fejér contribution, so
the original root sum is exactly the interior physical frontier. -/
theorem root_filter [AddCommMonoid E] (f : Clock p→E)
    (h₀ : f 0=0) (h₁ : f (Fin.last ((2^p)^2))=0) :
    ((rootIndices p).map f).sum=∑ i,f i := by
  classical
  have hN : (rootIndices p).Nodup := (List.nodup_finRange _).filter _
  have hS : (rootIndices p).toFinset=(Finset.univ : Finset (Clock p)).filter
      (fun i=>i.val≠0 ∧ i.val≠(2^p)^2) := by
    ext i
    simp [rootIndices]
  rw [← List.sum_toFinset f hN,hS,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val=0
  · have h : i=0 := Fin.ext hi
    subst i
    simp [h₀]
  · by_cases hj : i.val=(2^p)^2
    · have h : i=Fin.last ((2^p)^2) := Fin.ext hj
      subst i
      simp [h₁]
    · simp [hi,hj]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The true B_c root update subtracts exactly half the original
physical level-zero comparison force sum. -/
theorem actual (F : Frame p q L E) (hp : 1≤p) (x z : E) (W G : List (Edge p)→E) :
    initialBlock F (x,z)-z=-(1/2:ℝ) •
      weighted (frontier p 0) (fun a=>F.physicalForce x z W G a.1 a.2) := by
  let f := fun i : Clock p=>fejer (gridN p) i • F.force (rootRadius p i) (F.rootSolve x z i)
  have h₀ : f 0=0 := by
    have h := (fejer_endpoint_zero (gridN p)).1
    simp [f,h]
  have h₁ : f (Fin.last ((2^p)^2))=0 := by
    have h : fejer (gridN p) ((2^p)^2)=0 := by
      rw [←order_gridN p hp]
      exact (fejer_endpoint_zero (gridN p)).2
    simp [f,h]
  have hw : weighted (frontier p 0) (fun a=>F.physicalForce x z W G a.1 a.2)=∑i,f i := by
    unfold weighted ComparisonTableRead.frontier rootNodes
    rw [List.map_map]
    change ((rootIndices p).map (fun i : Clock p=>fejer (gridN p) i • F.physicalForce x z W G i [])).sum=_
    have hForce (i : Clock p) : F.physicalForce x z W G i []=
        F.force (rootRadius p i) (F.rootSolve x z i) := by
      simp [physicalForce,physicalCenter,radius]
    calc
      _ = ((rootIndices p).map f).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        exact congrArg (fun t : E=>fejer (gridN p) i • t) (hForce i)
      _ = _ := root_filter f h₀ h₁
  rw [hw,neg_smul]
  change z-(1/2:ℝ) • (∑ i,f i)-z=-((1/2:ℝ) • (∑ i,f i))
  abel

end
end ColdStartV13.VisitEdropActualRootFrontier
#print axioms ColdStartV13.VisitEdropActualRootFrontier.actual
