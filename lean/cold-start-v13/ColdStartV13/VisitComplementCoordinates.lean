import ColdStartV13.VisitSpareRead
import ColdStartV13.VisitObservedPhaseWhite

/-! The actual orthogonal complement is a genuine standard Gaussian
on the kernel of the row read, not a singular Gaussian treated as
having an ambient Lebesgue density. -/
namespace ColdStartV13.VisitComplementCoordinates
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitSpareRead ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitJointPhaseWhite
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

abbrev Complement (Q : F →L[ℝ] E) := Q.adjoint.ker

def remComp (Q : F →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F) :
    E →L[ℝ] Complement Q :=
  (remainder Q).codRestrict _ (fun y => read_remainder_zero Q hQ y)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
theorem remComp_apply_coe (Q : F →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (y : E) : (remComp Q hQ y : E) = remainder Q y := rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
theorem remComp_remainder (Q : F →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (y : E) : remComp Q hQ (remainder Q y) = remComp Q hQ y := by
  apply Subtype.ext
  simp only [remComp_apply_coe]
  conv_lhs => rw [remainder]
  change remainder Q y-Q (Q.adjoint (remainder Q y)) = _
  rw [read_remainder_zero Q hQ,map_zero,sub_zero]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
theorem remComp_adjoint_eq (Q : F →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (z : Complement Q) : (remComp Q hQ).adjoint z = (z : E) := by
  apply ext_inner_left ℝ
  intro y
  rw [adjoint_inner_right]
  change ⟪(remComp Q hQ y : E),(z:E)⟫_ℝ = _
  rw [remComp_apply_coe]
  change ⟪y-Q (Q.adjoint y),(z:E)⟫_ℝ = _
  simp only [inner_sub_left]
  rw [← adjoint_inner_right]
  have hz : Q.adjoint (z : E) = 0 := z.property
  rw [hz,inner_zero_right,sub_zero]

omit [MeasurableSpace F] [BorelSpace F] in
/-- The normalized complement law lives on the precise kernel
subspace, with its own inner product and Lebesgue measure. -/
theorem remComp_stdGaussian (Q : F →L[ℝ] E)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F) :
    (stdGaussian E).map (remComp Q hQ) = stdGaussian (Complement Q) := by
  let : CompleteSpace (Complement Q) := FiniteDimensional.complete ℝ (Complement Q)
  let M := remComp Q hQ
  let : IsProbabilityMeasure ((stdGaussian E).map M) :=
    (Measure.isProbabilityMeasure_map_iff M.continuous.measurable.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian,charFun_apply,
    integral_map M.continuous.measurable.aemeasurable (by fun_prop)]
  simp only [M, ← adjoint_inner_right, remComp_adjoint_eq]
  rw [← charFun_apply, charFun_stdGaussian]
  rfl

def readComp (Q : F →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (y : E) : F × Complement Q :=
  (Q.adjoint y,remComp Q hQ y)

/-- Exact linear isometry between the array and the read plus its
kernel coordinates. It identifies the correct nonsingular volume. -/
def readCompIsometry (Q : F →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F) :
    E ≃ₗᵢ[ℝ] WithLp 2 (F × Complement Q) where
  toLinearEquiv := {
    toFun := fun y => WithLp.toLp 2 (readComp Q hQ y)
    invFun := fun z => Q z.ofLp.1 + (z.ofLp.2 : E)
    left_inv := fun y => by
      change Q (Q.adjoint y) + remainder Q y = y
      rw [remainder]
      simp
    right_inv := fun z => by
      let w := z.ofLp
      have h₁ : Q.adjoint (Q w.1) = w.1 :=
        congrArg (fun M : F →L[ℝ] F => M w.1) hQ
      have h₂ : Q.adjoint (w.2 : E) = 0 := w.2.property
      change WithLp.toLp 2 ((Q.adjoint (Q w.1 + (w.2:E))),remComp Q hQ (Q w.1+(w.2:E))) =
        WithLp.toLp 2 w
      apply congrArg (WithLp.toLp 2)
      apply Prod.ext
      · simp [map_add,h₁,h₂]
      · apply Subtype.ext
        change remainder Q (Q w.1+(w.2:E)) = _
        change Q w.1+(w.2:E)-Q (Q.adjoint (Q w.1+(w.2:E))) = _
        simp [map_add,h₁,h₂]
    map_add' := fun x y => by
      simp only [readComp,map_add]
      rw [<- WithLp.toLp_add]
      rfl
    map_smul' := fun c y => by
      simp only [readComp,map_smul]
      rw [<- WithLp.toLp_smul]
      rfl
  }
  norm_map' := fun y => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖Q.adjoint y‖^2 + ‖(remComp Q hQ y : E)‖^2 = _
    rw [remComp_apply_coe, remainder_normSq Q hQ]
    ring


theorem readComp_attenuation (J K Q : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ F)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    {a b β σ : ℝ} (hab : a^2+b^2=1) (hβσ : β^2+σ^2=1)
    (hCol : (shrink K a).comp J = β • Q) (p : F) :
    ((stdGaussian E).prod (stdGaussian F)).map
      (readComp Q hQ ∘ attenuateSample J K a b p) =
        ((stdGaussian F).map (gainRead β σ p)).prod (stdGaussian (Complement Q)) := by
  let T : F×E → F×Complement Q := Prod.map id (remComp Q hQ)
  have hT : Measurable T := measurable_id.prodMap (remComp Q hQ).continuous.measurable
  have hA : Measurable (attenuateSample J K a b p) := by
    unfold attenuateSample replaceProjection
    fun_prop
  have hR : Measurable (readAndComplement Q) := by unfold readAndComplement; fun_prop
  have hf : readComp Q hQ = T ∘ readAndComplement Q := by
    funext x
    change (Q.adjoint x,remComp Q hQ x) = (Q.adjoint x,remComp Q hQ (remainder Q x))
    rw [remComp_remainder]
  rw [hf,Function.comp_assoc,← Measure.map_map hT (hR.comp hA),
    spare_read_complement_law J K Q hJ hK hQ hab hβσ hCol p]
  change Measure.map (Prod.map id (remComp Q hQ))
    (((stdGaussian F).map (gainRead β σ p)).prod ((stdGaussian E).map (remainder Q))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (remComp Q hQ).continuous.measurable, Measure.map_id,
    Measure.map_map (remComp Q hQ).continuous.measurable (remainder Q).continuous.measurable]
  have he : remComp Q hQ ∘ remainder Q = remComp Q hQ := funext (remComp_remainder Q hQ)
  rw [he,remComp_stdGaussian]

end
end ColdStartV13.VisitComplementCoordinates
#print axioms ColdStartV13.VisitComplementCoordinates.remComp_stdGaussian
#print axioms ColdStartV13.VisitComplementCoordinates.readComp_attenuation

#print axioms ColdStartV13.VisitComplementCoordinates.readCompIsometry
