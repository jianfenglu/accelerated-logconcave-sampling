import ColdStartV13.VisitStackArrayRows

namespace ColdStartV13.VisitStackFlatRows
open ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
noncomputable section
variable {n d : ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n
local notation "Z" => V (Idx n×Fin d)

def flatten : A→L[ℝ]Z :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx n×Fin d=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun k=>(EuclideanSpace.proj k.2).comp (read k.1)))

@[simp] theorem flatten_coord (a : A) (j : Idx n) (k : Fin d) :
    flatten a (j,k)=read j a k := rfl

def split (z : Z) : A := fromRows fun j=>WithLp.toLp 2 (fun k=>z (j,k))

theorem rows_ext {a b : A} (h : ∀ j : Idx n,read j a=read j b) : a=b := by
  rw [←fromRows_read a,←fromRows_read b,funext h]

@[simp] theorem split_row (z : Z) (j : Idx n) :
    read j (split z)=WithLp.toLp 2 (fun k=>z (j,k)) := read_fromRows _ _

theorem split_flatten (a : A) : split (flatten a)=a := by
  apply rows_ext
  intro j
  apply PiLp.ext
  intro k
  rw [split_row]
  exact flatten_coord a j k

theorem flatten_split (z : Z) : flatten (split z)=z := by
  apply PiLp.ext
  intro k
  rcases k with ⟨j,k⟩
  rw [flatten_coord,split_row]

theorem flatten_energy (a : A) : ‖flatten a‖^2 = ∑ j : Idx n,‖read j a‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp_rw [flatten_coord,←EuclideanSpace.real_norm_sq_eq]

theorem split_norm_le (z : Z) : ‖split z‖≤‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ ≤ ∑ i,‖read i (split z)‖^2 := (energy_compare (split z)).1
    _ = ‖z‖^2 := by rw [←flatten_energy,flatten_split]

def splitCLM : Z→L[ℝ]A :=
  ({ toFun := split
     map_add' := fun x y=>by
       apply rows_ext
       intro j
       rw [map_add,split_row,split_row,split_row]
       rfl
     map_smul' := fun c x=>by
       apply rows_ext
       intro j
       rw [map_smul,split_row,split_row]
       rfl } : Z→ₗ[ℝ]A).mkContinuous 1 (fun z=>by
  change ‖split z‖≤1*‖z‖
  simpa only [one_mul] using split_norm_le z)

/-- The proof chart uses the physical tagged Euclidean array, while
the induction was in a nested max product. Conversion in either
direction has price depending only on the physical number of
rows, retaining the within-row Euclidean geometry exactly. -/
theorem flatten_norm_bounds (a : A) :
    ‖a‖≤‖flatten a‖ ∧ ‖flatten a‖≤Real.sqrt (2*(n:ℝ)+1)*‖a‖ := by
  refine ⟨by simpa only [split_flatten] using split_norm_le (flatten a),?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),flatten_energy]
  exact (energy_compare a).2

#print axioms flatten_norm_bounds
end
end ColdStartV13.VisitStackFlatRows
