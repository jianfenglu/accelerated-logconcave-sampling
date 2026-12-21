import ColdStartV13.VisitRankOneGaussian

/-!
# Spare-row attenuation of a conditioned Gaussian array

The free Gaussian row is added only in the spare row. Attenuation at
fixed momentum is equivalent to a scalar gain observation along the
new column and a standard independent orthogonal complement.
-/

namespace ColdStartV13.VisitSpareAttenuation

open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitRankOneGaussian
open scoped RealInnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def shrink (K : F →L[ℝ] E) (a : ℝ) : E →L[ℝ] E :=
  remainder K + a • K.comp K.adjoint

theorem remainder_selfAdjoint (J : F →L[ℝ] E) : (remainder J).adjoint = remainder J := by
  unfold remainder
  rw [map_sub,adjoint_id,adjoint_comp,adjoint_adjoint]

private theorem adjoint_smul_real (a : ℝ) (J : F →L[ℝ] E) :
    (a • J).adjoint = a • J.adjoint := by
  rw [map_smulₛₗ]
  rfl

theorem shrink_selfAdjoint (K : F →L[ℝ] E) (a : ℝ) :
    (shrink K a).adjoint = shrink K a := by
  simp only [shrink,map_add,remainder_selfAdjoint,adjoint_smul_real,adjoint_comp,adjoint_adjoint]

private theorem adjoint_lift (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) (p : F) :
    J.adjoint (J p) = p :=
  congrArg (fun T : F →L[ℝ] F => T p) hJ

theorem isometry_normSq (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) (p : F) :
    ‖J p‖^2 = ‖p‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← J.adjoint_inner_right,
    adjoint_lift J hJ]

theorem remainder_normSq (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) (t : E) :
    ‖remainder J t‖^2 = ‖t‖^2-‖J.adjoint t‖^2 := by
  have hO : ⟪J (J.adjoint t),remainder J t⟫ = 0 := by
    rw [← J.adjoint_inner_right, read_remainder_zero J hJ, inner_zero_right]
  have hT : J (J.adjoint t)+remainder J t = t := by simp [remainder]
  have h := norm_add_sq_real (J (J.adjoint t)) (remainder J t)
  rw [hT,hO,isometry_normSq J hJ] at h
  linarith

private theorem norm_smul_sq (a : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) : ‖a • x‖^2 = a^2*‖x‖^2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem shrink_adjoint_balance (K : F →L[ℝ] E)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ F) {a b : ℝ} (hab : a^2+b^2=1) (t : E) :
    ‖(shrink K a).adjoint t‖^2 + ‖(b • K).adjoint t‖^2 = ‖t‖^2 := by
  rw [shrink_selfAdjoint, adjoint_smul_real]
  have hO : ⟪remainder K t, a • K (K.adjoint t)⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, ← K.adjoint_inner_right,
      read_remainder_zero K hK, inner_zero_right, mul_zero]
  change ‖remainder K t+a • K (K.adjoint t)‖^2 + ‖b • K.adjoint t‖^2 = _
  rw [norm_add_sq_real, hO, norm_smul_sq, norm_smul_sq, isometry_normSq K hK,
    remainder_normSq K hK]
  linear_combination ‖K.adjoint t‖^2 * hab

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem gaussianAffine_char (A : E →L[ℝ] E) (B : F →L[ℝ] E) (c t : E) :
    charFun (((stdGaussian E).prod (stdGaussian F)).map
      (fun z : E × F => A z.1 + B z.2 + c)) t =
        Complex.exp (-(↑‖A.adjoint t‖^2 + ↑‖B.adjoint t‖^2) / 2) *
          Complex.exp (↑⟪c,t⟫*Complex.I) := by
  have hmap :
      ((stdGaussian E).prod (stdGaussian F)).map (fun z : E × F => A z.1+B z.2+c) =
        (((stdGaussian E).prod (stdGaussian F)).map (fun z : E × F => A z.1+B z.2)).map
          (fun y => y+c) := by rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap,charFun_map_add_const]
  congr 1
  simp only [charFun_apply]
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_add_left,← A.adjoint_inner_right,← B.adjoint_inner_right,
    Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun z : E => Complex.exp (↑⟪z,A.adjoint t⟫*Complex.I))
    (fun w : F => Complex.exp (↑⟪w,B.adjoint t⟫*Complex.I))]
  rw [← charFun_apply,← charFun_apply,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add]
  congr 1
  ring

def attenuateSample (J K : F →L[ℝ] E) (a b : ℝ) (p : F) (z : E × F) : E :=
  shrink K a (replaceProjection J p z.1) + b • K z.2

def canonicalGainSample (Q : F →L[ℝ] E) (β σ : ℝ) (p : F) (z : E × F) : E :=
  remainder Q z.1 + Q (β • p+σ • z.2)

theorem spare_attenuation_law (J K Q : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ F)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    {a b β σ : ℝ} (hab : a^2+b^2=1) (hβσ : β^2+σ^2=1)
    (hCol : (shrink K a).comp J = β • Q) (p : F) :
    ((stdGaussian E).prod (stdGaussian F)).map (attenuateSample J K a b p) =
      ((stdGaussian E).prod (stdGaussian F)).map (canonicalGainSample Q β σ p) := by
  have hA : attenuateSample J K a b p =
      fun z => ((shrink K a).comp (remainder J)) z.1 + (b • K) z.2 + β • Q p := by
    funext z
    rw [attenuateSample,replaceProjection_split,map_add]
    have hc := congrArg (fun T : F →L[ℝ] E => T p) hCol
    change shrink K a (J p) = β • Q p at hc
    rw [hc]
    change _ = shrink K a (remainder J z.1) + b • K z.2 + β • Q p
    abel
  have hB : canonicalGainSample Q β σ p =
      fun z => remainder Q z.1 + (σ • Q) z.2 + β • Q p := by
    funext z
    simp only [canonicalGainSample,map_add,map_smul,smul_apply]
    abel
  rw [hA,hB]
  apply Measure.ext_of_charFun
  funext t
  rw [gaussianAffine_char,gaussianAffine_char]
  congr 3
  norm_cast
  have hm : J.adjoint ((shrink K a).adjoint t) = β • Q.adjoint t := by
    have hc := congrArg (fun T : F →L[ℝ] E => T.adjoint t) hCol
    simpa only [adjoint_comp,adjoint_smul_real,comp_apply,smul_apply] using hc
  simp only [adjoint_comp,remainder_selfAdjoint,adjoint_smul_real,comp_apply,smul_apply,
    remainder_normSq J hJ,remainder_normSq Q hQ,hm,norm_smul_sq]
  have hn := shrink_adjoint_balance K hK hab t
  simp only [adjoint_smul_real,smul_apply,norm_smul_sq] at hn
  linear_combination -hn + ‖Q.adjoint t‖^2*hβσ

end
end ColdStartV13.VisitSpareAttenuation
