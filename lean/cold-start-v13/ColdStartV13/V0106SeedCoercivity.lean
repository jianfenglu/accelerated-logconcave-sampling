import ColdStartV13.ModerateInitializationMoments
import ColdStartV13.KineticSeedScoreIdentity
import ColdStartV13.StandardAxiomAudit

/-! At the actual cold Gaussian entrance, the position Fisher controls
dimension. This permits a direct entropy payment for that first impulse
without extending a positive-step-only density regularity estimate to j=0. -/
namespace ColdStartV13.V0106SeedCoercivity
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ModerateInitializationMoments ModerateInitializationEntropy ApproxLMCTransfer
open scoped NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual {F : E→ℝ} (hF : Differentiable ℝ F) {a : ℝ≥0}
    (ha : (a:ℝ)≤1/16) {m : ℝ} (hm : 0<m) (hsc : StrongConvexOn univ m F)
    (hc : ∀ x,F 0≤F x) (hL : LipschitzWith a (gradient F)) :
    (Module.finrank ℝ E:ℝ) ≤ 4*(∫x,‖positionRelativeScore F x‖^2 ∂stdGaussian E) := by
  let D : ℝ := Module.finrank ℝ E
  let f := fun x=>‖positionRelativeScore F x‖^2
  have hD : 0≤D := by dsimp [D]; positivity
  have h₁ : a≤1 := by exact_mod_cast (by linarith : (a:ℝ)≤1)
  obtain ⟨hi,_⟩ := initial_fisher hF h₁ hm hsc hc hL
  obtain ⟨hn,en⟩ := stdGaussian_squared_norm (E:=E)
  have pt (x : E) : ‖x‖^2 ≤ 2*f x+(‖x‖^2+D)/4 := by
    let u := ‖positionRelativeScore F x‖
    let v := ‖fderiv ℝ (J F) x‖
    let t := ‖x‖
    have hu : 0≤u := norm_nonneg _
    have hv : 0≤v := norm_nonneg _
    have ht : 0≤t := norm_nonneg _
    have hw : 0≤Real.sqrt D := Real.sqrt_nonneg _
    have hsv : v≤(2*t+Real.sqrt D)/16 := by
      have H := (initial_score_bound hF h₁ hm hsc hc hL x).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
      change v≤(1/16)*(2*t+Real.sqrt D) at H
      linarith
    have htuv : t≤u+v := by
      have e := norm_le_norm_sub_add (innerSL ℝ x) (fderiv ℝ (J F) x)
      rw [innerSL_apply_norm,norm_sub_rev] at e
      exact e
    have hS := (sq_le_sq₀ hv (by positivity)).2 hsv
    have htS := (sq_le_sq₀ ht (by positivity)).2 htuv
    change t^2≤2*u^2+(t^2+D)/4
    nlinarith only [hS,htS,sq_nonneg (u-v),sq_nonneg (2*t-Real.sqrt D),
      Real.sq_sqrt hD,sq_nonneg t,hD]
  have fi : Integrable f (stdGaussian E) := hi
  have gi : Integrable (fun x:E=>(‖x‖^2+D)/4) (stdGaussian E) := (hn.add (integrable_const D)).div_const 4
  have ei := integral_mono hn ((fi.const_mul 2).add gi) pt
  change (∫x:E,‖x‖^2 ∂stdGaussian E)≤∫x:E,2*f x+(‖x‖^2+D)/4 ∂stdGaussian E at ei
  rw [integral_add (fi.const_mul 2) gi,integral_const_mul,integral_div,
    integral_add hn (integrable_const D),integral_const,probReal_univ,one_smul,en] at ei
  change D≤4*∫x,f x ∂stdGaussian E
  change D≤2*(∫x,f x ∂stdGaussian E)+(D+D)/4 at ei
  linarith

end
end ColdStartV13.V0106SeedCoercivity
#assert_standard_axioms ColdStartV13.V0106SeedCoercivity.actual
