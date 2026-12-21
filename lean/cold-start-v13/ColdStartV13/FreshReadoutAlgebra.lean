import ColdStartV13.VisitClockFit

/-! Executed finite cube readout equals the three DCT mode readouts.
This is the tensor-index seam joining interpolation error bounds to
coefficients of the actual v13 row matrix. -/
namespace ColdStartV13.FreshReadoutAlgebra

open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureTensor
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def nodal (p : ℕ) (F : ℝ→ℝ→ℝ→V) (i : Cube p) : V :=
  F (node ((2^p)^2) i.1) (node (2^p) i.2.1) (node (2^p) i.2.2)

def tensored (p : ℕ) (ρ σ ω : ℕ→ℝ) (F : ℝ→ℝ→ℝ→V) : V :=
  gridRead ((2^p)^2) ρ (fun u =>
    gridRead (2^p) σ (fun v => gridRead (2^p) ω (F u v)))

/-- This uses the actual row layout Clock × Axis × Axis and exact
scalar readout weights, not a differently sampled polynomial. -/
theorem tensor_eq_gridRead (p : ℕ) (ρ σ ω : ℕ→ℝ) (F : ℝ→ℝ→ℝ→V) :
    (∑ j, tensor p (readRow ((2^p)^2) ρ) (readRow (2^p) σ) (readRow (2^p) ω) j •
       nodal p F j) = tensored p ρ σ ω F := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,tensor,nodal,tensored,gridRead_eq,
    ← Fin.sum_univ_eq_sum_range,readRow,Finset.smul_sum,smul_smul,mul_assoc]

theorem gridRead_value_cube (p : ℕ) (F : ℝ→ℝ→ℝ→V) (u v z : ℝ) :
    tensored p (fun j => mode j u) (fun j => mode j v) (fun j => mode j z) F =
      interpolateCube ((2^p)^2) (2^p) (2^p) F u v z := by
  unfold tensored interpolateCube interpolateUV interpolate
  have hSwap (u' : ℝ) :
      gridRead (2^p) (fun j => mode j v) (fun v' => gridRead (2^p) (fun j => mode j z) (F u' v')) =
      gridRead (2^p) (fun j => mode j z)
        (fun z' => gridRead (2^p) (fun j=>mode j v) (fun v' => F u' v' z')) :=
    gridRead_comm _ _ _ _ (F u')
  simp_rw [hSwap]
  exact gridRead_comm _ _ _ _ (fun u' z' => gridRead (2^p) (fun j => mode j v) (fun v' => F u' v' z'))

theorem gridRead_slope_cube (p : ℕ) (F : ℝ→ℝ→ℝ→V) (u v z : ℝ) :
    tensored p (fun j => mode j u) (fun j => mode j v) (fun j => modeSlope j z) F =
      interpolateCubeSlopeZ ((2^p)^2) (2^p) (2^p) F u v z := by
  unfold tensored interpolateCubeSlopeZ interpolateSlope interpolateUV interpolate
  have hSwap (u' : ℝ) :
      gridRead (2^p) (fun j => mode j v) (fun v' => gridRead (2^p) (fun j => modeSlope j z) (F u' v')) =
      gridRead (2^p) (fun j => modeSlope j z)
        (fun z' => gridRead (2^p) (fun j=>mode j v) (fun v' => F u' v' z')) :=
    gridRead_comm _ _ _ _ (F u')
  simp_rw [hSwap]
  exact gridRead_comm _ _ _ _ (fun u' z' => gridRead (2^p) (fun j => mode j v) (fun v' => F u' v' z'))

variable [CompleteSpace V]

/-- Replacing mode value by its weighted primitive is precisely
integration of the interpolant in the Bochner/Banach space. -/
theorem gridRead_moments_eq (n : ℕ) (w : ℝ→ℝ) (hw : Continuous w) (v : ℝ) (F : ℝ→V) :
    gridRead n (moments w v) F = ∫ x in (0:ℝ)..v, w x • interpolate n F x := by
  let f (j : ℕ) := (2*endpointFactor n j/(n:ℝ)) • (∑ i ∈ Finset.range (n+1),
    (endpointFactor n i*Real.cos ((j:ℝ)*angle n i)) • F (node n i))
  have hm (j : ℕ) : Continuous (mode j) :=
    (Polynomial.continuous _).comp (continuous_const.sub (continuous_const.mul continuous_id))
  change (∑ j ∈ Finset.range (n+1), moments w v j • f j) =
      ∫ x in (0:ℝ)..v, w x • (∑ j ∈ Finset.range (n+1), mode j x • f j)
  simp only [Finset.smul_sum,smul_smul]
  rw [intervalIntegral.integral_finsetSum (f:=fun j x => (w x*mode j x) • f j)
    (fun j _ => ((hw.mul (hm j)).smul continuous_const).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_smul_const]
  rfl

/-- Primitive in any one coordinate is just the corresponding source
mode primitive, while the other two reads remain untouched. -/
theorem tensored_primitiveU (p : ℕ) (w : ℝ→ℝ) (hw : Continuous w) (u : ℝ)
    (σ ω : ℕ→ℝ) (F : ℝ→ℝ→ℝ→V) :
    tensored p (moments w u) σ ω F =
      ∫ x in (0:ℝ)..u, w x • tensored p (fun j => mode j x) σ ω F := by
  unfold tensored
  exact gridRead_moments_eq _ w hw u _

theorem tensored_primitiveV (p : ℕ) (w : ℝ→ℝ) (hw : Continuous w) (v : ℝ)
    (ρ ω : ℕ→ℝ) (F : ℝ→ℝ→ℝ→V) :
    tensored p ρ (moments w v) ω F =
      ∫ y in (0:ℝ)..v, w y • tensored p ρ (fun j => mode j y) ω F := by
  unfold tensored
  rw [gridRead_comm ((2^p)^2) (2^p),gridRead_moments_eq _ w hw]
  apply intervalIntegral.integral_congr
  intro y _
  exact congrArg (fun z : V => w y • z) (gridRead_comm ((2^p)^2) (2^p) ρ
    (fun j=>mode j y) (fun u v' => gridRead (2^p) ω (F u v'))).symm

omit [CompleteSpace V] in
private theorem tensored_rotateZ (p : ℕ) (ρ σ ω : ℕ→ℝ) (F : ℝ→ℝ→ℝ→V) :
    tensored p ρ σ ω F = gridRead (2^p) ω (fun z =>
      gridRead ((2^p)^2) ρ (fun u => gridRead (2^p) σ (fun v => F u v z))) := by
  unfold tensored
  have h (u : ℝ) : gridRead (2^p) σ (fun v => gridRead (2^p) ω (F u v)) =
      gridRead (2^p) ω (fun z => gridRead (2^p) σ (fun v => F u v z)) := gridRead_comm _ _ _ _ (F u)
  simp_rw [h]
  exact gridRead_comm _ _ _ _ (fun u z => gridRead (2^p) σ (fun v => F u v z))

theorem tensored_primitiveZ (p : ℕ) (w : ℝ→ℝ) (hw : Continuous w) (z : ℝ)
    (ρ σ : ℕ→ℝ) (F : ℝ→ℝ→ℝ→V) :
    tensored p ρ σ (moments w z) F =
      ∫ v in (0:ℝ)..z, w v • tensored p ρ σ (fun j => mode j v) F := by
  simp_rw [tensored_rotateZ]
  exact gridRead_moments_eq _ w hw z _

def Qcube (p : ℕ) (F : ℝ→ℝ→ℝ→V) (u v z : ℝ) : V :=
  interpolateCube ((2^p)^2) (2^p) (2^p) F u v z

def QcubeZ (p : ℕ) (F : ℝ→ℝ→ℝ→V) (u v z : ℝ) : V :=
  interpolateCubeSlopeZ ((2^p)^2) (2^p) (2^p) F u v z

theorem dRow_read (p : ℕ) (R : ℝ) (F : ℝ→ℝ→ℝ→V) (u v z : ℝ) :
    (∑ j, dRow p R u v z j • nodal p F j) =
      ∫ y in (0:ℝ)..v, gradeWeight p R y • Qcube p F u y z := by
  unfold dRow value integ
  rw [tensor_eq_gridRead,tensored_primitiveV _ _ (grade_cont p R)]
  simp only [gridRead_value_cube,Qcube]

theorem zdRow_read (p : ℕ) (R : ℝ) (F : ℝ→ℝ→ℝ→V) (u : ℝ) :
    (∑ j, zdRow p R u j • nodal p F j) =
      ∫ x in (0:ℝ)..u, ∫ y in (0:ℝ)..1, gradeWeight p R y • QcubeZ p F x y (1/2) := by
  change (∑ j, tensor p (readRow ((2^p)^2) (moments (fun _ => 1) u))
    (readRow (2^p) (moments (gradeWeight p R) 1))
    (readRow (2^p) (fun k => modeSlope k (1/2))) j • nodal p F j) = _
  rw [tensor_eq_gridRead,tensored_primitiveU _ _ continuous_const]
  simp only [one_smul]
  apply intervalIntegral.integral_congr
  intro x _
  change tensored p (fun j => mode j x) (moments (gradeWeight p R) 1) (fun k => modeSlope k (1/2)) F = _
  rw [tensored_primitiveV _ _ (grade_cont p R)]
  simp only [gridRead_slope_cube,QcubeZ]

theorem gRow_read (p : ℕ) (F : ℝ→ℝ→ℝ→V) (u : ℝ) :
    (∑ j, gRow p u j • nodal p F j) =
      (∫ x in (0:ℝ)..u, Qcube p F x 0 (1/2))-(∫ x in (0:ℝ)..u, Qcube p F x 1 (1/2)) := by
  change (∑ j, (tensor p (readRow ((2^p)^2) (moments (fun _ => 1) u))
    (readRow (2^p) (fun k => mode k 0)) (readRow (2^p) (fun k => mode k (1/2))) -
    tensor p (readRow ((2^p)^2) (moments (fun _ => 1) u))
    (readRow (2^p) (fun k => mode k 1)) (readRow (2^p) (fun k => mode k (1/2)))) j • nodal p F j) = _
  simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  rw [tensor_eq_gridRead,tensor_eq_gridRead,tensored_primitiveU _ _ continuous_const,
    tensored_primitiveU _ _ continuous_const]
  simp only [one_smul,gridRead_value_cube,Qcube]

theorem zRow_read (p : ℕ) (F : ℝ→ℝ→ℝ→V) (u z : ℝ) :
    (∑ j, zRow p u z j • nodal p F j) =
      (∫ x in (0:ℝ)..z, Qcube p F u 0 x)-(∫ x in (0:ℝ)..(1/2), Qcube p F u 0 x) := by
  change (∑ j, (tensor p (readRow ((2^p)^2) (fun k => mode k u))
    (readRow (2^p) (fun k => mode k 0)) (readRow (2^p) (moments (fun _ => 1) z)) -
    tensor p (readRow ((2^p)^2) (fun k => mode k u))
    (readRow (2^p) (fun k => mode k 0)) (readRow (2^p) (moments (fun _ => 1) (1/2)))) j • nodal p F j) = _
  simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  rw [tensor_eq_gridRead,tensor_eq_gridRead,tensored_primitiveZ _ _ continuous_const,
    tensored_primitiveZ _ _ continuous_const]
  simp only [one_smul,gridRead_value_cube,Qcube]

end
end ColdStartV13.FreshReadoutAlgebra

#print axioms ColdStartV13.FreshReadoutAlgebra.tensor_eq_gridRead
#print axioms ColdStartV13.FreshReadoutAlgebra.gridRead_moments_eq
#print axioms ColdStartV13.FreshReadoutAlgebra.dRow_read
#print axioms ColdStartV13.FreshReadoutAlgebra.zdRow_read
#print axioms ColdStartV13.FreshReadoutAlgebra.gRow_read
#print axioms ColdStartV13.FreshReadoutAlgebra.zRow_read
