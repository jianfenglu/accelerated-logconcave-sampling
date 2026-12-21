import ColdStartV13.ClockScalarEnergyBridge
import ColdStartV13.GaussianSobolevGrowth
import ColdStartV13.ImplicitRowStarCML

/-! A bounded skew symbol and bounded first scaled coordinate derivatives
give the linear growth bound needed for the true clock trajectories. -/
namespace ColdStartV13.ClockSymbolLinearGrowth
open Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockProductRows ColdStartV13.ClockScalarEnergyBridge
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open scoped NNReal
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => V I

theorem norm_le_sum_coordinates (v : X) : ‖v‖≤∑ i,|v i| := by
  calc
    _ = ‖∑ i,v i • basisDir i‖ := by rw [ColdStartV13.ImplicitRowStarCML.basisDir_sum]
    _ ≤ ∑ i,‖v i • basisDir i‖ := norm_sum_le ..
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have h : ‖(basisDir i : X)‖=1 := by simp [basisDir]
      rw [norm_smul,h,mul_one,Real.norm_eq_abs]

set_option maxHeartbeats 850000 in
theorem linear_growth_of_symbol_caps {ρ : ℝ} (hρ : 0<ρ) (C : Mat I) (S : X→X)
    (hdiv : ∀ z i,S z i=ρ^2*divergence (C i) z)
    {B D : ℝ} (hB : 0≤B) (hD : 0≤D)
    (h0 : ∀ z,Both (jetMatrix ρ z C 0) B)
    (h1 : ∀ z,Both (jetMatrix ρ z C 1) D) :
    ∃ A K : ℝ≥0,∀ z,‖S z‖≤(A:ℝ)*‖z‖+K := by
  have hC₀ (i j : I) (z : X) : |C i j z|≤B := by
    have HH := split_single (h0 z).1 ((Fin.elim0 : Fin 0→I),i) j
    simpa only [inputRows,jetMatrix,jet,List.ofFn_zero,scaledDerivatives] using HH
  have hC₁ (i j : I) (z : X) : |partialD j (C i j) z|≤D/ρ := by
    have HH := split_single (h1 z).1 ((fun _ : Fin 1=>j),i) j
    change |jet ρ (fun _ : Fin 1=>j) (C i j) z|≤D at HH
    have H' : ρ*|partialD j (C i j) z|≤D := by
      simpa only [jet,List.ofFn_succ,List.ofFn_zero,scaledDerivatives,abs_mul,abs_of_pos hρ] using HH
    exact (le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using H')
  let d := (Fintype.card I:ℝ)
  let A : ℝ≥0 := ⟨ρ^2*d^2*B,by dsimp [d]; positivity⟩
  let K : ℝ≥0 := ⟨ρ^2*d^2*(D/ρ),by dsimp [d]; positivity⟩
  refine ⟨A,K,fun z=>?_⟩
  have hpoint (i j : I) : |adjoint j (C i j) z|≤‖z‖*B+D/ρ := by
    have hp : |z j|≤‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    unfold adjoint
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul hp (hC₀ i j z) (abs_nonneg _) (norm_nonneg _)) (hC₁ i j z)
  calc
    ‖S z‖ ≤ ∑ i,|S z i| := norm_le_sum_coordinates _
    _ ≤ ∑ _i : I,ρ^2*(d*(‖z‖*B+D/ρ)) := by
      apply sum_le_sum
      intro i _
      rw [hdiv,abs_mul,abs_of_nonneg (sq_nonneg ρ),divergence]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _=>hpoint i j)).trans_eq
        (by simp [d,nsmul_eq_mul,mul_add]))
    _ = (A:ℝ)*‖z‖+K := by
      change (∑ _i : I,ρ^2*(d*(‖z‖*B+D/ρ)))=(ρ^2*d^2*B)*‖z‖+ρ^2*d^2*(D/ρ)
      simp only [sum_const,card_univ,nsmul_eq_mul]
      change d*(ρ^2*(d*(‖z‖*B+D/ρ)))=_
      ring

end
end ColdStartV13.ClockSymbolLinearGrowth
#print axioms ColdStartV13.ClockSymbolLinearGrowth.linear_growth_of_symbol_caps
