import ColdStartV13.VisitActualGramField
import ColdStartV13.VisitSmoothNormEnvelope
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Every compact smooth physical matrix test has an arbitrarily
accurate smooth norm majorant with a global strictly positive floor.
Consequently the reweighted h/r² test is both geometrically and
measure-theoretically admissible. -/
namespace ColdStartV13.VisitCompactGramMajorant
open MeasureTheory Filter Set Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGramReweight
open ColdStartV13.VisitActualGramField ColdStartV13.VisitSmoothNormEnvelope
open scoped ContDiff Topology ENNReal RealInnerProductSpace
noncomputable section
variable {E F : Type*}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 {I : Type*} [Fintype I]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem norm_sq_le_hsSq (e : OrthonormalBasis I ℝ E) (L : E →L[ℝ] F) :
    ‖L‖^2 ≤ hsSq e L := by
  have hS := hs_nonneg e L
  suffices h : ‖L‖ ≤ √(hsSq e L) by
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hS)
  apply opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  have hx : L x = ∑ i, ⟪e i,x⟫_ℝ • L (e i) := by
    conv_lhs => rw [←e.sum_repr x]
    simp only [e.repr_apply_apply,map_smul,map_sum]
  have hN : ‖L x‖ ≤ ∑ i, |⟪e i,x⟫_ℝ| * ‖L (e i)‖ := by
    rw [hx]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_smul,Real.norm_eq_abs]
  have hM := sum_mul_sq_le_sq_mul_sq univ (fun i => |⟪e i,x⟫_ℝ|) (fun i => ‖L (e i)‖)
  simp only [sq_abs,e.sum_sq_inner_right] at hM
  have hB : ‖L x‖^2 ≤ (√(hsSq e L)*‖x‖)^2 := by
    rw [mul_pow,Real.sq_sqrt hS,mul_comm (hsSq e L)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans hM
  simpa only [abs_norm] using abs_le_of_sq_le_sq hB (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem compact_smooth_norm_majorant (R : E → E →L[ℝ] F) (hR : ContDiff ℝ 2 R)
    (hC : HasCompactSupport R) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : E → ℝ, ContDiff ℝ 2 r ∧ (∀ x, ε/2 ≤ r x ∧ ‖R x‖ ≤ r x ∧ r x ≤ ‖R x‖+ε) ∧
      ∀ x z, ‖fderiv ℝ r x z‖ ≤ ‖fderiv ℝ R x z‖ := by
  let K := R '' tsupport R ∪ ({0} : Set (E →L[ℝ] F))
  have hK : IsCompact K := (hC.image hR.continuous).union isCompact_singleton
  have hI : range R ⊆ K := by
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ tsupport R
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr (image_eq_zero_of_notMem_tsupport hx)
  obtain ⟨r,hr,hB,hD⟩ := smooth_norm_majorant_for_field R hR hK hI (show 0 < ε/2 by positivity)
  refine ⟨fun x => r x+ε/2,hr.add contDiff_const,?_,?_⟩
  · intro x
    obtain ⟨hlo,hhi⟩ := hB x
    exact ⟨by linarith [norm_nonneg (R x)],by linarith,by linarith⟩
  · intro x z
    rw [((hr.differentiable (by decide) x).hasFDerivAt.add_const (ε/2)).fderiv]
    exact hD x z

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] [NormedAddCommGroup F] in
theorem reweighted_density_integrable (μ : Measure E) (h r : E → ℝ)
    (hM : Measurable h) (hrM : Measurable r) (hI : Integrable h μ)
    (h₀ : ∀ x, 0 < h x) {a : ℝ} (ha : 0 < a) (hA : ∀ x, a ≤ r x) :
    Integrable (fun x => h x/r x^2) μ := by
  refine (hI.const_mul (a⁻¹^2)).mono'
    (hM.div (hrM.pow_const 2)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    have hrx := ha.trans_le (hA x)
    rw [Real.norm_of_nonneg (div_pos (h₀ x) (pow_pos hrx 2)).le,div_eq_mul_inv,← inv_pow,
      mul_comm (h x)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hrx.le) (inv_anti₀ ha (hA x)) 2) (h₀ x).le

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] in
theorem norm_majorant_gradient_budget (e : OrthonormalBasis I ℝ E)
    (R : E → E →L[ℝ] F) (r : E → ℝ) (x : E) (u : E)
    (hU : ∀ i, ⟪e i,u⟫_ℝ = fderiv ℝ r x (e i))
    (hD : ∀ z, ‖fderiv ℝ r x z‖ ≤ ‖fderiv ℝ R x z‖) :
    ‖u‖^2 ≤ ∑ i, hsSq e (fderiv ℝ R x (e i)) := by
  rw [←e.sum_sq_inner_left u]
  exact sum_le_sum fun i _ => calc
    _ = ‖fderiv ℝ r x (e i)‖^2 := by rw [show ⟪u,e i⟫_ℝ = ⟪e i,u⟫_ℝ from real_inner_comm _ _,hU,Real.norm_eq_abs,sq_abs]
    _ ≤ ‖fderiv ℝ R x (e i)‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hD _) 2
    _ ≤ _ := norm_sq_le_hsSq e _

end
end ColdStartV13.VisitCompactGramMajorant
open ColdStartV13.VisitCompactGramMajorant
#print axioms compact_smooth_norm_majorant
#print axioms reweighted_density_integrable
#print axioms norm_majorant_gradient_budget
