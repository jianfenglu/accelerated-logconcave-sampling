import ColdStartV13.VisitDecoderRayReplay
import ColdStartV13.FreshCubeResidual
import ColdStartV13.VisitClockCancellation

/-! The first-output decoder is a literal, closed horizontal slice of
the signed comparison cube. Its time index is zero and its angle is
the exact middle node, not a limiting or rounded angle. -/
namespace ColdStartV13.VisitDecoderFirstSlice

open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureTensor
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.VisitClockCancellation ColdStartV13.VisitRecursiveGaussianActual
open ColdStartV13.VisitDecoderRayReplay ColdStartV13.VisitAuxClock
open ColdStartV13.VisitArrayConditioning ColdStartV13.FreshCubeResidual
open ColdStartV13.FreshReadoutLoss ColdStartV13.FreshReadoutAlgebra
open ColdStartV13.ImplicitRowMap ColdStartV13.Precision
open scoped BigOperators

noncomputable section

def middle (p : ℕ) : Axis p :=
  ⟨2^p/2,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩

def firstSlice (p : ℕ) (v : Axis p) : Cube p := (0,v,middle p)

theorem firstSlice_endpoint (p : ℕ) : firstSlice p (Fin.last (2^p)) = outIndex 0 := rfl

private theorem first_time (p : ℕ) : node ((2^p)^2) (0 : Clock p) = 0 := by
  simp [node,angle]

private theorem middle_node {p : ℕ} (hp : 1≤p) : node (2^p) (middle p) = 1/2 :=
  mid_node hp

private theorem integ_zero (n : ℕ) (w : ℝ→ℝ) (i : Index n) : integ n w 0 i=0 := by
  simp [integ,readRow,datumWeight,moments]

theorem firstSlice_angle {p : ℕ} (hp : 1≤p) (R L : ℝ) (v : Axis p) :
    θAt p R L (firstSlice p v) = 0 := by
  change tilt R L (node (2^p) (middle p))=0
  rw [middle_node hp]
  simp [tilt]

def horizontalRow (p : ℕ) (r R : ℝ) (v w : Axis p) : ℝ :=
  -(r*time p R (node (2^p) v))*r*integ (2^p) (gradeWeight p R) (node (2^p) v) w

/-- The cubic row is exactly zero outside the horizontal slice. No
bounds on angular derivatives or off-slice coordinates enter. -/
theorem firstSlice_coefficient {p : ℕ} (hp : 1≤p) (r δ R L : ℝ)
    (v : Axis p) (j : Cube p) :
    VisitCoefficients.coefficient p r δ R L (firstSlice p v) j =
      if j.1=0 ∧ j.2.2=middle p then horizontalRow p r R v j.2.1 else 0 := by
  have hZ : zdRow p R 0 j = 0 := by
    change integ ((2^p)^2) (fun _ => 1) 0 j.1 *
      integ (2^p) (gradeWeight p R) 1 j.2.1 * slopeMid (2^p) j.2.2 = _
    rw [integ_zero]
    simp
  unfold VisitCoefficients.coefficient
  change ((r*time p R (node (2^p) v)) •
      thetaW p r δ R L (node ((2^p)^2) (0:Clock p)) (node (2^p) v)
        (node (2^p) (middle p)) +
    (r*θAt p R L (firstSlice p v)) •
      thetaG p r δ R L (node ((2^p)^2) (0:Clock p)) (node (2^p) (middle p))) j = _
  rw [firstSlice_angle hp,first_time,middle_node hp,mul_zero,zero_smul,add_zero]
  change (r*time p R (node (2^p) v)) *
    (r*(dRow p R 0 1 (1/2) j-dRow p R 0 1 (1/2) j-
      dRow p R 0 (node (2^p) v) (1/2) j)-(δ/(R^2/L))*zdRow p R 0 j) = _
  simp only [hZ,sub_self,mul_zero,zero_sub,sub_zero,dRow,tensor]
  have ht : value ((2^p)^2) 0 j.1 = if j.1=0 then 1 else 0 := by
    conv_lhs => rw [← first_time p]
    exact value_at_node (by positivity) _ _
  have hzv : value (2^p) (1/2) j.2.2 = if j.2.2=middle p then 1 else 0 := by
    conv_lhs => rw [← middle_node hp]
    exact value_at_node (by positivity) _ _
  rw [ht,hzv]
  by_cases hu : j.1=0 <;> by_cases hz : j.2.2=middle p <;>
    simp [hu,hz,horizontalRow,mul_assoc]

private theorem split_indicator {T : Type*} [Zero T] (P Q : Prop)
    [Decidable P] [Decidable Q] (x : T) :
    (if P ∧ Q then x else 0) = if P then (if Q then x else 0) else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the same slice's force values can contribute to any read. -/
theorem firstSlice_feedback {p : ℕ} (hp : 1≤p) (r δ R L : ℝ)
    (v : Axis p) (f : Cube p→E) :
    (∑ j, VisitCoefficients.coefficient p r δ R L (firstSlice p v) j • f j) =
      ∑ w, horizontalRow p r R v w • f (firstSlice p w) := by
  classical
  simp only [firstSlice_coefficient hp,Fintype.sum_prod_type]
  simp [firstSlice,split_indicator,ite_smul,Finset.sum_ite_irrel]

theorem firstSlice_row_bound {p : ℕ} (hp : 1≤p) (r δ R L : ℝ)
    (v : Axis p) :
    (∑ w, |horizontalRow p r R v w|) =
      ∑ j, |VisitCoefficients.coefficient p r δ R L (firstSlice p v) j| := by
  classical
  symm
  simp only [firstSlice_coefficient hp,Fintype.sum_prod_type]
  simp [apply_ite abs,split_indicator,Finset.sum_ite_irrel]

/-- The surviving force read is literally integration of the 1D
cosine-grid interpolant with the horizontal grade. -/
theorem horizontalRow_quadrature [CompleteSpace E] (p : ℕ) (r R : ℝ)
    (v : Axis p) (f : ℝ→E) :
    (∑ w, horizontalRow p r R v w • f (node (2^p) w)) =
      (-(r*time p R (node (2^p) v))*r) •
        (∫ y in (0:ℝ)..node (2^p) v, gradeWeight p R y • interpolate (2^p) f y) := by
  let c := -(r*time p R (node (2^p) v))*r
  let u := node (2^p) v
  change (∑ w : Axis p, (c * integ (2^p) (gradeWeight p R) u w) • f (node (2^p) w)) = _
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, ← smul_smul (-(r*time p R u)) r]
  apply congrArg (fun z : E => (-(r*time p R u)) • r • z)
  change (∑ w : Axis p, datumWeight (2^p) (moments (gradeWeight p R) u) w • f (node (2^p) w)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => datumWeight (2^p) (moments (gradeWeight p R) u) i •
    f (node (2^p) i)),← gridRead_eq]
  exact gridRead_moments_eq _ _ (grade_cont p R) _ _

variable {A K s d m : ℕ}

/-- On the real selected decoder, the signed implicit fixed point at
output 0 is exactly the endpoint of this 1D subsystem. The time-start
gain and off-slice forces are not needed to define this projection. -/
theorem actual_firstSlice_equation (P : Setup A K s d m) (hp : 1≤s*A) (j : Fin m)
    (z : Hist A s d × Pair d) (v : Axis (s*A)) :
    let c := geometry A K s d j.val
    let q := Precision.q A K
    let L : ℝ := bits A K s
    let r := c.row.radius
    let R := ColdStartV13.VisitScales.R q (r*c.row.speed)
    let T := (actualModel P.large P.grid P.dyadic P.cutoff P.prior).comparison
      (geometry_live P j.isLt.le) z
    T (firstSlice (s*A) v) =
      z.1.1+(r*time (s*A) R (node (2^(s*A)) v)) • z.2.1+
        ∑ w, horizontalRow (s*A) r R v w •
          P.prior.force A K (cubeWidth q L c (firstSlice (s*A) w))
            (T (firstSlice (s*A) w)) := by
  intro c q L r R T
  have h := actual_comparison_equation P.large P.grid P.dyadic P.cutoff
    (geometry_live P j.isLt.le) P.prior z (firstSlice (s*A) v)
  change T (firstSlice (s*A) v) = localRightSide (K:=K) (cfg:=c) z (firstSlice (s*A) v) +
    ∑ w, cubeMatrix q L c (firstSlice (s*A) v) w • P.prior.force A K (cubeWidth q L c w) (T w) at h
  rw [h]
  change z.1.1+(r*time (s*A) R (node (2^(s*A)) v)) • z.2.1+
    (r*θAt (s*A) R L (firstSlice (s*A) v)) • z.2.2+
    (∑ w, VisitCoefficients.coefficient (s*A) r c.row.speed R L (firstSlice (s*A) v) w •
      P.prior.force A K (cubeWidth q L c w) (T w)) = _
  rw [firstSlice_angle hp,mul_zero,zero_smul,add_zero,firstSlice_feedback hp]

end
end ColdStartV13.VisitDecoderFirstSlice

#print axioms ColdStartV13.VisitDecoderFirstSlice.firstSlice_coefficient
#print axioms ColdStartV13.VisitDecoderFirstSlice.firstSlice_row_bound
#print axioms ColdStartV13.VisitDecoderFirstSlice.horizontalRow_quadrature
#print axioms ColdStartV13.VisitDecoderFirstSlice.actual_firstSlice_equation
