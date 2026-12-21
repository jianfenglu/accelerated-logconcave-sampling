import ColdStartV13.VisitStackFlatRows
import ColdStartV13.VisitGramGeometry

namespace ColdStartV13.VisitStackRowEnergyGlue
open ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n

/-- The block-dependent prices multiply the genuine individual
quadratic energies; nested-product wiring contributes no new
cardinality after the physical rows have been flattened. -/
theorem square_mass (w : A) (c H : Idx n→ℝ) (C : ℝ)
    (hH : ∀ i,0≤H i) (hC : ∀ i,(c i)^2≤C^2)
    (h : ∀ i,‖read i w‖^2≤(c i)^2*H i) :
    ‖(flatten (d:=d)) w‖^2≤C^2*∑ i,H i := by
  rw [flatten_energy,mul_sum]
  apply sum_le_sum
  intro i _
  exact (h i).trans (mul_le_mul_of_nonneg_right (hC i) (hH i))

/-- Exact Hilbert--Schmidt decomposition into output rows. The
external test directions may be correlated with all previous rows;
this identity involves no probabilistic independence. -/
theorem derivative_mass {X J : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype J] (e : OrthonormalBasis J ℝ X) (D : X→L[ℝ]A) :
    hsSq e ((flatten (d:=d)).comp D) = ∑ i : Idx n,hsSq e ((read i).comp D) := by
  unfold hsSq
  simp only [comp_apply,flatten_energy]
  exact sum_comm

theorem derivative_mass_le {X J : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype J] (e : OrthonormalBasis J ℝ X) (D : X→L[ℝ]A)
    (H : Idx n→ℝ) (C : ℝ) (h : ∀ i,hsSq e ((read i).comp D)≤C^2*H i) :
    hsSq e ((flatten (d:=d)).comp D)≤C^2*∑ i,H i := by
  rw [derivative_mass,mul_sum]
  exact sum_le_sum fun i _=>h i

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype I]

def curvatureEnergy (B : I→X→L[ℝ]Y) (x : X) : ℝ := ∑ i,‖B i x‖^2

/-- Each summand is the square-root form of an actual curvature
operator. Routing a correction through the same operator family
pays only its ambient upper bound, not its minimum eigenvalue. -/
theorem curvature_route (B : I→X→L[ℝ]Y) (x v : X) {M : ℝ}
    (h : ∀ v,curvatureEnergy B v≤M*‖v‖^2) :
    curvatureEnergy B (x+v)≤2*curvatureEnergy B x+2*M*‖v‖^2 := by
  have hp : curvatureEnergy B (x+v)≤2*curvatureEnergy B x+2*curvatureEnergy B v := by
    unfold curvatureEnergy
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [map_add]
    have hi := pow_le_pow_left₀ (norm_nonneg (B i x+B i v)) (norm_add_le (B i x) (B i v)) 2
    exact hi.trans (by nlinarith only [sq_nonneg (‖B i x‖-‖B i v‖)])
  exact hp.trans (by linarith only [h v])

#print axioms derivative_mass_le
#print axioms curvature_route
end
end ColdStartV13.VisitStackRowEnergyGlue
