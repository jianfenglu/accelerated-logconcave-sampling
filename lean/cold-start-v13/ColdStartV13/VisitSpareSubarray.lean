import ColdStartV13.VisitSpareRead

/-!
# Subarray invariance of the gain read

If two array completions have the same retained normalized momentum
column, they induce the same joint law of the gain read and the retained
array. Both restrictions and both Gaussian extensions are explicit.
-/

namespace ColdStartV13.VisitSpareSubarray

open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitRankOneGaussian VisitSpareAttenuation VisitSpareRead
open scoped RealInnerProductSpace

noncomputable section

variable {E E' F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace H] [BorelSpace H]

omit [MeasurableSpace F] [BorelSpace F] in
private theorem retained_residual_char (Q : F →L[ℝ] E) (R : E →L[ℝ] H)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (hR : R.comp R.adjoint = ContinuousLinearMap.id ℝ H) (t : H) :
    charFun ((stdGaussian E).map (R.comp (remainder Q))) t =
      Complex.exp (-((↑‖t‖ : ℂ)^2-(↑‖(R.comp Q).adjoint t‖ : ℂ)^2)/2) := by
  have h : charFun ((stdGaussian E).map (R.comp (remainder Q))) t =
      charFun (stdGaussian E) ((R.comp (remainder Q)).adjoint t) := by
    simp only [charFun_apply]
    rw [integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only
      rw [← (R.comp (remainder Q)).adjoint_inner_right]
  have hn := remainder_normSq Q hQ (R.adjoint t)
  have ht : ‖R.adjoint t‖^2 = ‖t‖^2 :=
    isometry_normSq R.adjoint (by rw [adjoint_adjoint,hR]) t
  rw [ht] at hn
  have hn' : (↑‖remainder Q (R.adjoint t)‖ : ℂ)^2 =
      (↑‖t‖:ℂ)^2-(↑‖Q.adjoint (R.adjoint t)‖:ℂ)^2 := by exact_mod_cast hn
  rw [h,charFun_stdGaussian,adjoint_comp,adjoint_comp,remainder_selfAdjoint,comp_apply,
    comp_apply,hn']

omit [MeasurableSpace F] [BorelSpace F] in
theorem retained_residual_law (Q : F →L[ℝ] E) (Q' : F →L[ℝ] E')
    (R : E →L[ℝ] H) (R' : E' →L[ℝ] H)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (hQ' : Q'.adjoint.comp Q' = ContinuousLinearMap.id ℝ F)
    (hR : R.comp R.adjoint = ContinuousLinearMap.id ℝ H)
    (hR' : R'.comp R'.adjoint = ContinuousLinearMap.id ℝ H)
    (hCol : R.comp Q = R'.comp Q') :
    (stdGaussian E).map (R.comp (remainder Q)) =
      (stdGaussian E').map (R'.comp (remainder Q')) := by
  apply Measure.ext_of_charFun
  funext t
  rw [retained_residual_char Q R hQ hR,retained_residual_char Q' R' hQ' hR',hCol]

def readKeep (Q : F →L[ℝ] E) (R : E →L[ℝ] H) (z : E) : F × H :=
  (Q.adjoint z,R z)

theorem canonical_read_keep (Q : F →L[ℝ] E) (R : E →L[ℝ] H)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (β σ : ℝ) (p : F) :
    ((stdGaussian E).prod (stdGaussian F)).map
      (readKeep Q R ∘ canonicalGainSample Q β σ p) =
      (((stdGaussian F).map (gainRead β σ p)).prod
        ((stdGaussian E).map (R.comp (remainder Q)))).map
          (fun z : F × H => (z.1,z.2+(R.comp Q) z.1)) := by
  have hG : Measurable (gainRead β σ p) := by unfold gainRead; fun_prop
  have hM : Measurable (R.comp (remainder Q)) := (R.comp (remainder Q)).continuous.measurable
  rw [Measure.map_prod_map _ _ hG hM, ← Measure.prod_swap (μ:=stdGaussian E) (ν:=stdGaussian F),
    Measure.map_map (hG.prodMap hM) measurable_swap,
    Measure.map_map (by fun_prop) ((hG.prodMap hM).comp measurable_swap)]
  congr 1
  funext z
  have hP (f : F) : Q.adjoint (Q f) = f := congrArg (fun A : F →L[ℝ] F => A f) hQ
  change (Q.adjoint (remainder Q z.1 + Q (β • p+σ • z.2)),
      R (remainder Q z.1 + Q (β • p+σ • z.2))) = _
  rw [map_add,read_remainder_zero Q hQ,zero_add,hP,map_add]
  rfl

theorem subarray_gain_read_invariance (Q : F →L[ℝ] E) (Q' : F →L[ℝ] E')
    (R : E →L[ℝ] H) (R' : E' →L[ℝ] H)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (hQ' : Q'.adjoint.comp Q' = ContinuousLinearMap.id ℝ F)
    (hR : R.comp R.adjoint = ContinuousLinearMap.id ℝ H)
    (hR' : R'.comp R'.adjoint = ContinuousLinearMap.id ℝ H)
    (hCol : R.comp Q = R'.comp Q') (β σ : ℝ) (p : F) :
    ((stdGaussian E).prod (stdGaussian F)).map
      (readKeep Q R ∘ canonicalGainSample Q β σ p) =
      ((stdGaussian E').prod (stdGaussian F)).map
        (readKeep Q' R' ∘ canonicalGainSample Q' β σ p) := by
  rw [canonical_read_keep Q R hQ,canonical_read_keep Q' R' hQ',
    retained_residual_law Q Q' R R' hQ hQ' hR hR' hCol,hCol]

end
end ColdStartV13.VisitSpareSubarray
