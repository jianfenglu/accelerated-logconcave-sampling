import ColdStartV13.WeightedSobolevCutoff
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ColdStartV13.VisitTerminalBetaPhysicalLogCutoffFamily
open Filter Set
open scoped Topology ContDiff
open private χ χ_smooth χ_support χ_mem χ_approx χ_bound from ColdStartV13.WeightedSobolevCutoff
noncomputable section

/-- Expanding cutoffs on the exact retained product topology, including
the original max-norm products (Y,N,O) and (x,O). A linear Euclidean
chart is used only in the test function; neither measure nor velocity
is mapped. All auxiliary norm factors are confined to cutoff DCT. -/
theorem actual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ κ : ℕ→E→ℝ, ∃ C:ℝ,
      (∀ n,ContDiff ℝ 2 (κ n)) ∧
      (∀ n,HasCompactSupport (κ n)) ∧
      (∀ n x,κ n x∈Icc (0:ℝ) 1) ∧
      (∀ n x,‖fderiv ℝ (κ n) x‖≤C) ∧
      ∀ x,∀ᶠ n in atTop,κ n x=1 ∧ fderiv ℝ (κ n) x=0 := by
  let H:=EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let J : E≃L[ℝ]H := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let K : ℕ→E→ℝ := fun n=>(χ n : H→ℝ) ∘ J
  obtain ⟨C,hC,hB⟩ := χ_bound (E:=H)
  have hD (n : ℕ) (x : E) :
      fderiv ℝ (K n) x = (fderiv ℝ (χ n : H→ℝ) (J x)).comp J.toContinuousLinearMap := by
    exact (((χ_smooth (E:=H) n).differentiable (by simp) (J x)).hasFDerivAt.comp x
      J.toContinuousLinearMap.hasFDerivAt).fderiv
  refine ⟨K,C*‖J.toContinuousLinearMap‖,?_,?_,?_,?_,?_⟩
  · exact fun n=>((χ_smooth (E:=H) n).of_le (by simp)).comp J.contDiff
  · exact fun n=>(χ_support (E:=H) n).comp_homeomorph J.toHomeomorph
  · exact fun n x=>χ_mem n (J x)
  · intro n x
    rw [hD n x]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB n (J x)) (norm_nonneg _))
  · intro x
    filter_upwards [χ_approx (J x)] with n hn
    exact ⟨hn.1,by rw [hD n x,hn.2,ContinuousLinearMap.zero_comp]⟩

end
end ColdStartV13.VisitTerminalBetaPhysicalLogCutoffFamily
#print axioms ColdStartV13.VisitTerminalBetaPhysicalLogCutoffFamily.actual
