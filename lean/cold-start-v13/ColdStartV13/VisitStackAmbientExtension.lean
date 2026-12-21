import ColdStartV13.VisitStackAmbientCurvature

namespace ColdStartV13.VisitStackAmbientExtension
open Set MeasureTheory Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.VisitStackAmbientCurvature ColdStartV13.VisitGrid
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def discreteEnergy {p m : ℕ} (U : E→ℝ) (a : ℝ) (T : Tape d p m) (active : Finset (Clock p))
    (v : E) : ℝ :=
  (∑ j ∈ active,energy U a (T.rootRow j) v)+
    ∑ i, ∑ j,energy U a (T.localRow i j) v

/-- Adding the native continuous and endpoint curvature terms to the
active comparison table can only increase the tested curvature. -/
theorem discrete_le_table {p m : ℕ} {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hsc : StrongConvexOn univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (T : Tape d p m) (active : Finset (Clock p)) (v : E) :
    discreteEnergy U a T active v ≤ tableEnergy U a T v := by
  have hp (P : Point d) := (point_energy hk ha hsc hd hLip x₀ hmode P v).1
  have hRoot : (∑ j ∈ active,energy U a (T.rootRow j) v)≤∑ j,energy U a (T.rootRow j) v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _=>hp (T.rootRow j)
  have hInit : 0≤T.t^2*energy U a T.initialAt v := mul_nonneg (sq_nonneg _) (hp _)
  have hLocal (i : Fin m) :
      (∑ j,energy U a (T.localRow i j) v)≤
        (∑ j,energy U a (T.localRow i j) v)+energy U a (T.localInput i) v+
          energy U a (T.localOutput i) v+∫ b in 0..T.duration i,energy U a (T.flow i b) v := by
    have hInt : 0≤∫ b in 0..T.duration i,energy U a (T.flow i b) v :=
      intervalIntegral.integral_nonneg (μ:=volume) (T.duration_nonneg i) (fun b _=>hp (T.flow i b))
    linarith [hp (T.localInput i), hp (T.localOutput i)]
  have hTot := sum_le_sum fun i (_:i ∈ (univ : Finset (Fin m)))=>hLocal i
  unfold discreteEnergy tableEnergy
  linarith [hp T.endpoint]

#print axioms discrete_le_table
end
end ColdStartV13.VisitStackAmbientExtension
