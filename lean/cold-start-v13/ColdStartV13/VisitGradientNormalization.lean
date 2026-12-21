import ColdStartV13.VisitModerateRunBudget
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Correctness of the affine raw-gradient adapter

The raw oracle entries are the derivative applied to coordinate basis
vectors. The actual charged adapter returns those same entries for the
rescaled potential with a harmless additive constant removed.
-/

namespace ColdStartV13.VisitGradientNormalization

open VisitModerateRunBudget VisitController

noncomputable section

def coordinateGradient {d : ℕ} (ℓ : Vec d →L[ℝ] ℝ) : Vec d :=
  fun i => ℓ (Pi.single i 1)

theorem normalization_derivative {d : ℕ} (xstar x : Vec d) (scale C : ℝ)
    (U : Vec d → ℝ) (ℓ : Vec d →L[ℝ] ℝ)
    (hU : HasFDerivAt U ℓ (xstar+scale • x)) :
    HasFDerivAt (fun y => U (xstar+scale • y)-C) (scale • ℓ) x := by
  have hinner := ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul scale).const_add xstar
  have hc := (hU.comp x hinner).sub_const C
  have he : ℓ.comp (scale • ContinuousLinearMap.id ℝ (Vec d)) = scale • ℓ := by
    ext1 w
    simp
  rw [he] at hc
  exact hc

theorem normalizedOracleRun_is_gradient {d : ℕ} (xstar x : Vec d) (scale C : ℝ)
    (U : Vec d → ℝ) (rawGradient : Vec d → Vec d) (ℓ : Vec d →L[ℝ] ℝ)
    (hU : HasFDerivAt U ℓ (xstar+scale • x))
    (hraw : rawGradient (xstar+scale • x) = coordinateGradient ℓ) :
    (normalizedOracleRun xstar scale rawGradient x).value =
      coordinateGradient (fderiv ℝ (fun y => U (xstar+scale • y)-C) x) := by
  rw [normalizedOracleRun_exact, hraw, (normalization_derivative xstar x scale C U ℓ hU).fderiv]
  rfl

end
end ColdStartV13.VisitGradientNormalization
