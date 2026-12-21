import ColdStartV13.VisitSpareAttenuation

/-! The finite-gain read and the standard orthogonal complement of the
attenuated array have an exact independent product law. -/

namespace ColdStartV13.VisitSpareRead

open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitRankOneGaussian VisitSpareAttenuation

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

def readAndComplement (Q : F →L[ℝ] E) (y : E) : F × E :=
  (Q.adjoint y,remainder Q y)

def gainRead (β σ : ℝ) (p g : F) : F := β • p+σ • g

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private theorem readonly_canonical (Q : F →L[ℝ] E)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (β σ : ℝ) (p : F) (z : E × F) :
    readAndComplement Q (canonicalGainSample Q β σ p z) =
      (gainRead β σ p z.2,remainder Q z.1) := by
  have hLift (u : F) : Q.adjoint (Q u) = u := congrArg (fun A : F →L[ℝ] F => A u) hQ
  have hRest (y : E) : remainder Q (remainder Q y) = remainder Q y := by
    conv_lhs => rw [remainder]
    change remainder Q y-Q (Q.adjoint (remainder Q y)) = _
    rw [read_remainder_zero Q hQ,map_zero,sub_zero]
  have hKill (u : F) : remainder Q (Q u) = 0 := by
    change Q u-Q (Q.adjoint (Q u)) = _
    rw [hLift,sub_self]
  unfold canonicalGainSample readAndComplement gainRead
  rw [map_add,read_remainder_zero Q hQ,zero_add,hLift,map_add,hRest,hKill,add_zero]

theorem spare_read_complement_law (J K Q : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ F)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    {a b β σ : ℝ} (hab : a^2+b^2=1) (hβσ : β^2+σ^2=1)
    (hCol : (shrink K a).comp J = β • Q) (p : F) :
    ((stdGaussian E).prod (stdGaussian F)).map
      (readAndComplement Q ∘ attenuateSample J K a b p) =
      ((stdGaussian F).map (gainRead β σ p)).prod
        ((stdGaussian E).map (remainder Q)) := by
  have hA : Measurable (attenuateSample J K a b p) := by
    unfold attenuateSample replaceProjection
    fun_prop
  have hR : Measurable (readAndComplement Q) := by unfold readAndComplement; fun_prop
  have hC : Measurable (canonicalGainSample Q β σ p) := by unfold canonicalGainSample; fun_prop
  have hG : Measurable (gainRead β σ p) := by unfold gainRead; fun_prop
  have hP : Measurable (remainder Q) := (remainder Q).continuous.measurable
  rw [← Measure.map_map hR hA,spare_attenuation_law J K Q hJ hK hQ hab hβσ hCol p,
    Measure.map_map hR hC,Measure.map_prod_map _ _ hG hP,← Measure.prod_swap (μ:=stdGaussian E) (ν:=stdGaussian F),
    Measure.map_map (hG.prodMap hP) measurable_swap]
  congr 1
  funext z
  exact readonly_canonical Q hQ β σ p z

end
end ColdStartV13.VisitSpareRead
