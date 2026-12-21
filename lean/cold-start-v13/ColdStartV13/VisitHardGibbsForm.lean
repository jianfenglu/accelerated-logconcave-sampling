import ColdStartV13.VisitHardCorrection

namespace ColdStartV13.VisitHardGibbsForm
open MeasureTheory ProbabilityTheory Real InnerProductSpace Finset
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumCutoff
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitHardCorrection ColdStartV13.GaussianGibbsIBP
open private qEntry_continuous from ColdStartV13.VisitMomentumPair
open scoped RealInnerProductSpace ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I

theorem gibbs_diag_price (ρ : Measure X) (W : X→ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun z => exp (-W z)) volume) (hLaw : ρ = gibbs W)
    (A : X → X) (hA : ContDiff ℝ 2 A) :
    let Q := fun z => toOperator (qCoordinates W z)
    Integrable (fun z => ⟪A z,Q z (A z)⟫_ℝ) ρ →
    Integrable (fun z => ‖A z‖^2) ρ → Integrable (jacEnergy A) ρ →
    (∫ z, ⟪A z,Q z (A z)⟫_ℝ ∂ρ) ≤ (∫ z, ‖A z‖^2 ∂ρ)+(∫ z, jacEnergy A z ∂ρ) := by
  intro Q ih iv id
  let F := fun (_ : Unit) (i : I) (x : X) => A x i
  have hq : momentumQTest W F = fun z => ⟪A z,Q z (A z)⟫_ℝ := by
    funext z
    simp only [momentumQTest,F,Fintype.sum_unique,q_pair_coords,Q]
  have hf : rowSquare F = fun z => ‖A z‖^2 := by
    funext z
    simp only [rowSquare,F,Fintype.sum_unique,EuclideanSpace.real_norm_sq_eq]
  have hd : rowDerivSquare F = jacEnergy A := funext fun z => vector_test_deriv A
    (hA.differentiable (by norm_num)) z
  have hh := conditional_momentum_form_noncompact W hW
    hZ F (fun _ i => (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hA)
  rw [←hLaw,hq,hf,hd] at hh
  exact hh ih iv id

/-- The lower-right momentum Hessian need not possess a pointwise upper bound.
Noncompact Gibbs form + actual regression lower bound suffice. -/
theorem gibbs_signed_correction (ρ : Measure X) (W : X→ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun z => exp (-W z)) volume) (hLaw : ρ = gibbs W) {p : ℝ} (hp : 0≤p)
    (hLo : ∀ z y : X, -(2*p)*‖y‖^2 ≤ ‖y‖^2 - fderiv ℝ (fderiv ℝ W) z y y)
    (A B : X → X) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    let Q := fun z => toOperator (qCoordinates W z)
    let price := fun (F : X→X) => (1+4*p)*(∫ z, ‖F z‖^2 ∂ρ)+(∫ z, jacEnergy F z ∂ρ)
    (∀ F ∈ ({A,B} : Set (X→X)), Integrable (fun z => ⟪F z,Q z (F z)⟫_ℝ) ρ ∧
      Integrable (fun z => ‖F z‖^2) ρ ∧ Integrable (jacEnergy F) ρ) →
    Integrable (fun z => ⟪A z,Q z (B z)⟫_ℝ) ρ ∧
    (∫ z, |⟪A z,Q z (B z)⟫_ℝ| ∂ρ) ≤ √(price A) * √(price B) := by
  intro Q price h
  let V := fun (F : X → X) z => ⟪F z,Q z (F z)⟫_ℝ+2*(2*p)*‖F z‖^2
  have hV (F : X → X) (hF : ContDiff ℝ 2 F) (hm : F ∈ ({A,B} : Set (X→X))) :
      Integrable (V F) ρ ∧ (∫ z, V F z ∂ρ) ≤ price F := by
    obtain ⟨hq,hn,hd⟩ := h F hm
    have hP := gibbs_diag_price ρ W hW hZ hLaw F hF hq hn hd
    refine ⟨hq.add (hn.const_mul _),?_⟩
    unfold V price
    rw [integral_add hq (hn.const_mul _), integral_const_mul]
    linarith
  have pa := hV A hA (by simp)
  have pb := hV B hB (by simp)
  have hM : Continuous (fun z => ⟪A z,Q z (B z)⟫_ℝ) := by
    simp_rw [show ∀ z, ⟪A z,Q z (B z)⟫_ℝ = ∑ i, ∑ j, A z i*(qEntry W i j z*B z j) from
      fun z => q_pair_coords W z _ _]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hA.continuous).mul
      ((qEntry_continuous W hW i j).mul ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp hB.continuous)))
  have hp₀ : 0 ≤ 2*p := by linarith
  obtain ⟨hI,hbound⟩ := integrated_shifted_form ρ Q A B hp₀
    (fun z => q_symmetric_form W hW z) (fun z y => (hLo z y).trans_eq (q_uses_actual_hessian W hW z y).symm)
    hM.aestronglyMeasurable pa.1 pb.1
  exact ⟨hI,hbound.trans (mul_le_mul (sqrt_le_sqrt pa.2) (sqrt_le_sqrt pb.2) (sqrt_nonneg _) (sqrt_nonneg _))⟩

end
end ColdStartV13.VisitHardGibbsForm
#print axioms ColdStartV13.VisitHardGibbsForm.gibbs_signed_correction
