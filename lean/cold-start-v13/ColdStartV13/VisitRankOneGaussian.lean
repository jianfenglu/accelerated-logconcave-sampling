import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Exact Gaussian splitting and replacing the projected coordinate

A linear isometric lift embeds the space of momenta into the full
Gaussian array. Its adjoint reads the projection. The residual is
independent of a standard Gaussian projection. Replacing the latter by
a supplied value gives an exact disintegration, expressed as the
pushforward of the product of the projection and residual laws.
-/

namespace ColdStartV13.VisitRankOneGaussian

open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap WithLp
open scoped RealInnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def remainder (J : F →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - J.comp J.adjoint

def replaceProjection (J : F →L[ℝ] E) (p : F) (z : E) : E :=
  z+J (p-J.adjoint z)

theorem replaceProjection_split (J : F →L[ℝ] E) (p : F) (z : E) :
    replaceProjection J p z = remainder J z + J p := by
  simp only [replaceProjection, remainder, sub_apply, id_apply, comp_apply,
    map_sub]
  abel

private theorem read_lift_eq (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) (p : F) :
    J.adjoint (J p) = p :=
  congrArg (fun A : F →L[ℝ] F => A p) hJ

theorem read_remainder_zero (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) (z : E) :
    J.adjoint (remainder J z) = 0 := by
  simp only [remainder, sub_apply, id_apply, comp_apply, map_sub,
    read_lift_eq J hJ, sub_self]

theorem read_replacement (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) (p : F) (z : E) :
    J.adjoint (replaceProjection J p z) = p := by
  rw [replaceProjection_split, map_add, read_remainder_zero J hJ, read_lift_eq J hJ, zero_add]

private theorem inner_remainder_eq (J : F →L[ℝ] E) (a b : E) :
    ⟪a, remainder J b⟫ = ⟪remainder J a, b⟫ := by
  simp only [remainder, sub_apply, id_apply, comp_apply, inner_sub_right, inner_sub_left]
  rw [← J.adjoint_inner_left, ← J.adjoint_inner_right]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

private theorem char_linear (A : E →L[ℝ] F) (t : F) :
    charFun ((stdGaussian E).map A) t = charFun (stdGaussian E) (A.adjoint t) := by
  simp only [charFun_apply]
  rw [integral_map A.continuous.aemeasurable (by fun_prop)]
  congr 1
  funext z
  rw [← A.adjoint_inner_right]

theorem projection_stdGaussian (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) :
    (stdGaussian E).map J.adjoint = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  have hpow : ‖J t‖^2 = ‖t‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← J.adjoint_inner_right, read_lift_eq J hJ]
  have hpowC : (↑‖J t‖ : ℂ)^2 = (↑‖t‖ : ℂ)^2 := by exact_mod_cast hpow
  rw [char_linear, adjoint_adjoint, charFun_stdGaussian, charFun_stdGaussian, hpowC]

theorem projection_indep_remainder (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) :
    IndepFun J.adjoint (remainder J) (stdGaussian E) := by
  rw [indepFun_iff_charFun_prod J.adjoint.continuous.aemeasurable (remainder J).continuous.aemeasurable]
  intro t
  let u := t.ofLp.1
  let v := t.ofLp.2
  let R := remainder J
  have hR : R.adjoint = R := by
    ext1 x
    exact ext_inner_left ℝ fun y => by
      rw [adjoint_inner_right]
      exact (inner_remainder_eq J y x).symm
  have hInner (z : E) :
      ⟪toLp (2:ENNReal) (J.adjoint z,R z), t⟫ = ⟪z,J u+R v⟫ := by
    rw [WithLp.prod_inner_apply, inner_add_right]
    change ⟪J.adjoint z,u⟫+⟪R z,v⟫ = _
    rw [J.adjoint_inner_left, inner_remainder_eq]
  have hc : charFun ((stdGaussian E).map (fun z : E => toLp (2:ENNReal) (J.adjoint z,R z))) t =
      charFun (stdGaussian E) (J u+R v) := by
    simp only [charFun_apply]
    rw [integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp only [hInner z])
  have ho : ⟪J u,R v⟫ = 0 := by
    rw [← J.adjoint_inner_right, read_remainder_zero J hJ, inner_zero_right]
  have hnorm : ‖J u+R v‖^2 = ‖J u‖^2+‖R v‖^2 := by rw [norm_add_sq_real, ho]; ring
  have hnormC : (↑‖J u+R v‖ : ℂ)^2 = (↑‖J u‖ : ℂ)^2+(↑‖R v‖ : ℂ)^2 := by
    exact_mod_cast hnorm
  change _ = charFun ((stdGaussian E).map J.adjoint) u * charFun ((stdGaussian E).map R) v
  rw [hc, char_linear, char_linear, adjoint_adjoint, hR,
    charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, hnormC]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- First draw standard projected momentum, then independently draw
the residual. Translating the residual by the lifted momentum gives
a version of the conditional law at the observed projection. -/
theorem projection_joint_splits (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) :
    (stdGaussian E).map (fun z => (J.adjoint z,z)) =
      ((stdGaussian F).prod ((stdGaussian E).map (remainder J))).map
        (fun (pr : F × E) => (pr.1,pr.2+J pr.1)) := by
  rw [← projection_stdGaussian J hJ,
    ← (projection_indep_remainder J hJ).map_prod_eq_prod_map_map
      J.adjoint.continuous.aemeasurable (remainder J).continuous.aemeasurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, remainder, sub_apply, id_apply, comp_apply,
    sub_add_cancel]

omit [MeasurableSpace F] [BorelSpace F] in
/-- For every fixed supplied momentum, the actual rank-one replacement
samples the translated residual law, not merely a point on the fiber. -/
theorem replacement_law (J : F →L[ℝ] E) (p : F) :
    (stdGaussian E).map (replaceProjection J p) =
      ((stdGaussian E).map (remainder J)).map (fun r => r+J p) := by
  rw [Measure.map_map (by fun_prop) (remainder J).continuous.measurable]
  congr 1
  funext z
  exact replaceProjection_split J p z

end
end ColdStartV13.VisitRankOneGaussian
