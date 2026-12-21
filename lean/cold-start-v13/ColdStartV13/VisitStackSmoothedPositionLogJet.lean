import ColdStartV13.RegSpaceOperatorNorm
import ColdStartV13.VisitStackPolynomialLogTransport

namespace ColdStartV13.VisitStackSmoothedPositionLogJet

open Set MeasureTheory Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceOperatorNorm
open ColdStartV13.VisitStackPolynomialLogTransport
open scoped ContDiff NNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithm of the actual original heat-smoothed position
density has linearly bounded first derivative and uniformly bounded
higher spatial derivatives. Only the original C¹ convex base potential
with Lipschitz gradient is used. -/
theorem actual_position_log (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r) (n : ℕ) :
    let g := -smoothedPotential (gibbs F) r
    ContDiff ℝ ω g ∧ PolyJets g n 1 := by
  intro g
  let S := smoothedPotential (gibbs F) r
  let P := posteriorForce F r
  have hS : ContDiff ℝ ω S := smoothedPotential_contDiff_omega F ha hF hL hZ hr
  have hP : ContDiff ℝ ω P := posteriorForce_contDiff F ha hF hL hZ hr
  have hD : fderiv ℝ S = (toDual ℝ (V ι)) ∘ P := (toDual_comp_gradient (𝕜:=ℝ) (f:=S)).symm
  let D : ℕ→ℝ := fun j=>(a:ℝ)*(2:ℝ)^j*(j.factorial:ℝ)*r/r^j
  have hD₀ (j : ℕ) : 0≤D j := by dsimp [D];positivity
  have hBound (j : ℕ) (hj : 0<j) (x : V ι) :
      ‖iteratedFDeriv ℝ j P x‖≤D j :=
    posteriorForce_iteratedFDeriv_norm F ha hF hcv hL hZ hr x hj
  have h₁ (x : V ι) : ‖fderiv ℝ P x‖≤D 1 := by
    rw [←norm_iteratedFDeriv_one]
    exact hBound 1 (by decide) x
  let K : NNReal := ⟨D 1,hD₀ 1⟩
  have hLip : LipschitzWith K P :=
    lipschitzWith_of_nnnorm_fderiv_le (hP.differentiable (by simp)) h₁
  have hfirst (x : V ι) : ‖P x‖≤‖P 0‖+D 1*‖x‖ := by
    have hh := hLip.dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right] at hh
    change ‖P x-P 0‖≤D 1*‖x‖ at hh
    exact (norm_le_norm_sub_add (P x) (P 0)).trans
      ((add_le_add hh (le_refl ‖P 0‖)).trans_eq (add_comm _ _))
  let C := 1+‖P 0‖+∑ j∈Finset.range (n+2),D j
  have hSum : 0≤∑ j∈Finset.range (n+2),D j := Finset.sum_nonneg (fun _ _=>hD₀ _)
  have hC : 1≤C := by dsimp [C];linarith [norm_nonneg (P 0)]
  have hOne (j : ℕ) (hj : j≤n+1) : D j≤∑ i∈Finset.range (n+2),D i :=
    Finset.single_le_sum (fun i _=>hD₀ i) (Finset.mem_range.mpr (by omega))
  refine ⟨hS.neg,C,hC,?_⟩
  intro k hk hkn x
  change ‖iteratedFDeriv ℝ k (-S) x‖≤C*(1+‖x‖)^1
  rw [iteratedFDeriv_neg,pow_one]
  change ‖-(iteratedFDeriv ℝ k S x)‖≤_
  rw [norm_neg]
  cases k with
  | zero => omega
  | succ k =>
    rw [←norm_iteratedFDeriv_fderiv,hD,
      (toDual ℝ (V ι)).norm_iteratedFDeriv_comp_left]
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      refine (hfirst x).trans ?_
      have hC0 : ‖P 0‖≤C := by dsimp [C];linarith
      have hC1 : D 1≤C := (hOne 1 (by omega)).trans (by dsimp [C];linarith [norm_nonneg (P 0)])
      rw [mul_add,mul_one]
      exact add_le_add hC0 (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
    · refine (hBound (k+1) (by omega) x).trans ?_
      have hc : D (k+1)≤C := (hOne (k+1) (by omega)).trans
        (by dsimp [C];linarith [norm_nonneg (P 0)])
      exact hc.trans (le_mul_of_one_le_right (by linarith) (by linarith [norm_nonneg x]))

#print axioms actual_position_log
end
end ColdStartV13.VisitStackSmoothedPositionLogJet
