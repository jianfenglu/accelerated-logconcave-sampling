import ColdStartV13.VisitInitialOutputMarkedEnergy
import ColdStartV13.VisitInitialCompactOperators

namespace ColdStartV13.VisitEdropInitialRootGeometry
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialCanonicalTail
noncomputable section
variable {d m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A₀" => ℝ×(X×X)
local notation "Op" => (X→L[ℝ]X)
local notation "I" => Icc (0:ℝ) (1/2)

def clamp (t : ℝ) : ℝ := max 0 (min t (1/2))

theorem clamp_mem (t : ℝ) : clamp t∈I :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clamp_eq {t : ℝ} (ht : t∈I) : clamp t=t := by
  unfold clamp
  rw [min_eq_left ht.2,max_eq_right ht.1]

theorem clamp_continuous : Continuous clamp := by
  unfold clamp
  fun_prop

def physicalForce (F : Frame m q L X) (a : A₀) : X := Fout F (clamp a.1) a.2.1 a.2.2

def physicalRootK (F : Frame m q L X) (a : A₀) : Op :=
  canonicalRootK (fderiv ℝ (B F (clamp a.1) a.2.1) a.2.2-1)
    (fderiv ℝ (fun x=>B F (clamp a.1) x a.2.2) a.2.1)

theorem force_slice (F : Frame m q L X) (t : ℝ) (ht : t∈I) (x z : X) :
    physicalForce F (t,(x,z))=Fout F t x z := by
  simp only [physicalForce,clamp_eq ht]

theorem rootK_slice (F : Frame m q L X) (t : ℝ) (ht : t∈I) (x z : X) :
    physicalRootK F (t,(x,z))=canonicalRootK (fderiv ℝ (B F t x) z-1)
      (fderiv ℝ (fun y=>B F t y z) x) := by
  simp only [physicalRootK,clamp_eq ht]

private theorem reparam_continuous : Continuous (fun a : A₀=>(clamp a.1,a.2)) :=
  (clamp_continuous.comp continuous_fst).prodMk continuous_snd

end
end ColdStartV13.VisitEdropInitialRootGeometry
#print axioms ColdStartV13.VisitEdropInitialRootGeometry.force_slice
#print axioms ColdStartV13.VisitEdropInitialRootGeometry.rootK_slice
