import ColdStartV13.VisitLocalAugmentedReadoutJets
namespace ColdStartV13.VisitFreshLocalRows
open Set MeasureTheory Real Finset
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitShift
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitScales
open private psize sizes_le thetaW_bound thetaG_bound from ColdStartV13.VisitCoefficients
open scoped BigOperators
noncomputable section
abbrev Times := Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1
def pairWeights (p : ℕ) (r q L : ℝ) (u : Times) : Bool→Cube p→ℝ
  | false => thetaW p r (1/2) (q^2) L u.1 u.2.1 u.2.2
  | true => thetaG p r (1/2) (q^2) L u.1 u.2.2
theorem theta_pair_norm {p : ℕ} {r δ R L u v z : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 1/2 ≤ δ)
    (hR : 0 < R) (hRhi : R ≤ 1/2) (hL : 2 ≤ L) (hα : (psize p:ℝ)*alpha p R ≤ L)
    (hM : L^3 ≤ √(psize p:ℝ)) (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (hz : z∈Icc (0:ℝ) 1) :
    normRow (thetaW p r δ R L u v z) + normRow (thetaG p r δ R L u z) ≤ 112*δ/(R^2*L) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨s1,s2,s3,s4⟩ := sizes_le hR hRhi hL hM
  have A := thetaW_bound hr hδ0 hR hL0 hα hu hv hz (u:=u) (v:=v) (z:=z)
  have B := thetaG_bound (p:=p) (R:=R) hr hδ0 hL0 hu hz (u:=u) (z:=z)
  let E := 1/(R^2*L)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have h1 : r*(24*L/√(psize p:ℝ)) ≤ (2*δ)*(24*E) := by
    rw [show 24*L/√(psize p:ℝ) = 24*(L/√(psize p:ℝ)) by ring]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left s1 (by norm_num)) (by positivity) (by positivity)
  have h2 : δ/(R^2/L)*(16*L/√(psize p:ℝ)) ≤ δ*(16*E) := by
    rw [show δ/(R^2/L)*(16*L/√(psize p:ℝ)) =
      δ*(16*(L/((R^2/L)*√(psize p:ℝ)))) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 (by norm_num)) hδ0
  have h3 : δ*(16/(psize p:ℝ)) ≤ δ*(16*E) := by
    rw [show 16/(psize p:ℝ) = 16*((1:ℝ)/(psize p:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s3 (by norm_num)) hδ0
  have h4 : r*(R^2/L)*(16/√(psize p:ℝ)) ≤ (2*δ)*(16*E) := by
    rw [show r*(R^2/L)*(16/√(psize p:ℝ)) = r*(16*((R^2/L)/√(psize p:ℝ))) by ring]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left s4 (by norm_num)) (by positivity) (by positivity)
  exact (add_le_add A B).trans ((add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq (by unfold E;ring))
theorem pair_weights_le {p : ℕ} {r q L : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hq : 0<q) (hQ : q^2≤1/2) (hL : 2≤L) (hα : (psize p:ℝ)*alpha p (q^2) ≤ L)
    (hM : L^3 ≤ √(psize p:ℝ)) (u : Times) (b : Bool) :
    ∑ j, |pairWeights p r q L u b j| ≤ rowBound p q := by
  have h := theta_pair_norm hr.le hr1 (le_refl (1/2:ℝ)) (sq_pos_of_pos hq) hQ hL hα hM u.1.2 u.2.1.2 u.2.2.2
  have h' : normRow (pairWeights p r q L u b) ≤ 112*(1/2)/((q^2)^2*L) := by
    cases b
    · exact (le_add_of_nonneg_right (normRow_nn _)).trans h
    · exact (le_add_of_nonneg_left (normRow_nn _)).trans h
  have h'' : 112*(1/2)/((q^2)^2*L) ≤ 112/q^4 := by
    have hq4 : 0<q^4 := by positivity
    rw [←pow_mul,show 2*2=4 by norm_num,div_le_div_iff₀ (mul_pos hq4 (by linarith)) hq4]
    nlinarith [mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤L by linarith) hq4.le]
  calc
    _ ≤ ∑ _ : Cube p, (112/q^4) := sum_le_sum fun j _=>((abs_coordinate_le_row _ j).trans h').trans h''
    _ = _ := by simp [rowBound]
#print axioms pair_weights_le
end
end ColdStartV13.VisitFreshLocalRows
