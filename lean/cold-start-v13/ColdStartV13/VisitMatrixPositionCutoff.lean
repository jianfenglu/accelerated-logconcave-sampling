import ColdStartV13.WeightedSobolevCutoff
import ColdStartV13.VisitGramGeometry

/-! The exact cutoff data and source pointwise domination for the
matrix-valued position-adjoint. Dimension appears only in an integrable
dominating envelope and never in the resulting adjoint coefficient. -/
namespace ColdStartV13.VisitMatrixPositionCutoff
open MeasureTheory Filter Set Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitGramGeometry
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open scoped ENNReal Topology ContDiff RealInnerProductSpace
noncomputable section
variable {E F : Type*}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 {I : Type*} [Fintype I]

def cutoff (n : ℕ) : E → ℝ := radialSmoothCutoff ((n:ℝ)+1)

omit [FiniteDimensional ℝ E] in
theorem cutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (cutoff n : E → ℝ) :=
  radialSmoothCutoff_contDiff (by positivity)

theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n : E → ℝ) :=
  radialSmoothCutoff_hasCompactSupport (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cutoff_range (n : ℕ) (x : E) : cutoff n x ∈ Icc (0:ℝ) 1 :=
  radialSmoothCutoff_mem_Icc ((n:ℝ)+1) x

omit [FiniteDimensional ℝ E] in
theorem cutoff_uniform_gradient : ∃ C > (0:ℝ), ∀ (n : ℕ) (x : E), ‖fderiv ℝ (cutoff n) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := radialSmoothCutoff_fderiv_bound (E:=E)
  exact ⟨C,hC,fun n x => (h ((n:ℝ)+1) (by positivity) x).trans
    (div_le_self hC.le (by linarith [Nat.cast_nonneg (α:=ℝ) n]))⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cutoff_eventually_local_one (x : E) :
    ∀ᶠ n in atTop, (cutoff n : E → ℝ) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
  have hRt : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hh : ∀ᶠ n : ℕ in atTop, ‖x‖ < (n:ℝ)+1 := hRt.eventually (eventually_gt_atTop ‖x‖)
  filter_upwards [hh] with n hn
  have hne : ∀ᶠ z : E in 𝓝 x, ‖z‖ < (n:ℝ)+1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hn)
  exact hne.mono fun z hz => radialSmoothCutoff_eq_one_of_norm_le (by positivity) hz.le

def cutField (R : E → E →L[ℝ] F) (n : ℕ) (x : E) : E →L[ℝ] F := cutoff n x • R x

omit [FiniteDimensional ℝ E] in
theorem cutField_contDiff (R : E → E →L[ℝ] F) (hR : ContDiff ℝ 2 R) (n : ℕ) :
    ContDiff ℝ 2 (cutField R n) :=
  ((cutoff_contDiff n).of_le (by simp)).smul hR

theorem cutField_compact (R : E → E →L[ℝ] F) (n : ℕ) :
    HasCompactSupport (cutField R n) :=
  (cutoff_compact n).smul_right

def localDiv (e : OrthonormalBasis I ℝ E) (J : E → E) (R : E → E →L[ℝ] F) (x : E) : F :=
  ∑ i, (⟪J x,e i⟫_ℝ • R x (e i) - fderiv ℝ R x (e i) (e i))

def curvatureCost (e : OrthonormalBasis I ℝ E) (H : E → E →L[ℝ] E)
    (R : E → E →L[ℝ] F) (x : E) : ℝ := hsSq e ((R x).comp (H x))

def jetCost (e : OrthonormalBasis I ℝ E) (R : E → E →L[ℝ] F) (x : E) : ℝ :=
  ∑ i, hsSq e (fderiv ℝ R x (e i))

def scoreCost (u : E → E) (R : E → E →L[ℝ] F) (x : E) : ℝ := ‖R x‖^2*‖u x‖^2

omit [FiniteDimensional ℝ E] in
theorem cutField_fderiv (R : E → E →L[ℝ] F) (n : ℕ) (x v : E)
    (hR : DifferentiableAt ℝ R x) :
    fderiv ℝ (cutField R n) x v =
      cutoff n x • fderiv ℝ R x v + (fderiv ℝ (cutoff n) x v) • R x := by
  have hh := (((cutoff_contDiff n).differentiable (by simp) x).hasFDerivAt.smul hR.hasFDerivAt).fderiv
  change fderiv ℝ (cutField R n) x = _ at hh
  rw [hh,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply]
  

omit [FiniteDimensional ℝ E] in
theorem cutField_eventually (R : E → E →L[ℝ] F) (x : E) :
    ∀ᶠ n in atTop, cutField R n x = R x ∧ fderiv ℝ (cutField R n) x = fderiv ℝ R x := by
  filter_upwards [cutoff_eventually_local_one x] with n hn
  have he : cutField R n =ᶠ[𝓝 x] R := hn.mono fun y hy => by simp [cutField,hy]
  exact ⟨he.eq_of_nhds,he.fderiv_eq⟩

omit [FiniteDimensional ℝ E] in
theorem cutField_curvature (e : OrthonormalBasis I ℝ E) (H : E → E →L[ℝ] E)
    (R : E → E →L[ℝ] F) (n : ℕ) (x : E) :
    curvatureCost e H (cutField R n) x = (cutoff n x)^2*curvatureCost e H R x := by
  unfold curvatureCost hsSq cutField
  simp_rw [ContinuousLinearMap.comp_apply,smul_apply,norm_smul,
    Real.norm_of_nonneg (cutoff_range n x).1,mul_pow,Finset.mul_sum]

omit [FiniteDimensional ℝ E] in
theorem cutField_score (u : E → E) (R : E → E →L[ℝ] F) (n : ℕ) (x : E) :
    scoreCost u (cutField R n) x = (cutoff n x)^2*scoreCost u R x := by
  unfold scoreCost cutField
  rw [norm_smul,Real.norm_of_nonneg (cutoff_range n x).1,mul_pow,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem cutField_jet_dominates (e : OrthonormalBasis I ℝ E)
    (R : E → E →L[ℝ] F) (n : ℕ) (x : E) (hR : DifferentiableAt ℝ R x)
    {C : ℝ} (hC : ‖fderiv ℝ (cutoff n) x‖ ≤ C) :
    jetCost e (cutField R n) x ≤
      2*jetCost e R x+2*(Fintype.card I:ℝ)*C^2*hsSq e (R x) := by
  let D := fderiv ℝ (cutoff n) x
  have hNorm (i : I) : |D (e i)| ≤ C :=
    (by simpa [Real.norm_eq_abs,e.norm_eq_one] using D.le_opNorm (e i) : |D (e i)| ≤ ‖D‖).trans hC
  unfold jetCost hsSq
  rw [mul_sum]
  calc
    _ ≤ ∑ i, (2*(∑ j, ‖fderiv ℝ R x (e i) (e j)‖^2)+
          2*C^2*(∑ j, ‖R x (e j)‖^2)) := by
      apply sum_le_sum
      intro i _
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_le_sum
      intro j _
      rw [cutField_fderiv R n x _ hR,add_apply,
        smul_apply,smul_apply]
      have h₁ : ‖cutoff n x • (fderiv ℝ R x (e i)) (e j)‖ ≤ ‖(fderiv ℝ R x (e i)) (e j)‖ := by
        rw [norm_smul,Real.norm_of_nonneg (cutoff_range n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range n x).2
      have h₂ : ‖(D (e i)) • R x (e j)‖ ≤ C*‖R x (e j)‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hNorm i) (norm_nonneg _)
      have h₀ := (norm_add_le (cutoff n x • (fderiv ℝ R x (e i)) (e j))
        ((D (e i)) • R x (e j))).trans (add_le_add h₁ h₂)
      exact (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans
        (by nlinarith [sq_nonneg (‖fderiv ℝ R x (e i) (e j)‖-C*‖R x (e j)‖)])
    _ = _ := by
      rw [sum_add_distrib,←mul_sum]
      simp only [sum_const,card_univ,nsmul_eq_mul]
      ring

end
end ColdStartV13.VisitMatrixPositionCutoff

open ColdStartV13.VisitMatrixPositionCutoff
#print axioms cutField_compact
#print axioms cutField_eventually
#print axioms cutField_jet_dominates
