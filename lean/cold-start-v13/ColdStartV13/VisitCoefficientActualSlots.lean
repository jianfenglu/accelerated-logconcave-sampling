import ColdStartV13.VisitCoefficientReadJets
import ColdStartV13.ClockPathSpareRieszBank

/-! The price table uses the normalized score and spare derivative under a
retained Bayes prior. They equal the actual whole-array z and Q of the
one-coefficient perturbation, without changing any tested vector. -/
namespace ColdStartV13.VisitCoefficientActualSlots
open MeasureTheory Real InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.ClockPathSpareRieszBank ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitActualSpareInterval ColdStartV13.RetainedWarmLikelihood
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem Q_test (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (x u v : X) : inner ℝ (Q μ β x v) u =
      fderiv ℝ (fun y => fderiv ℝ (ell μ β) y u) x v/β^2 := by
  let a := fun y : X => fderiv ℝ (ell μ β) y u
  have ha : ContDiff ℝ 1 a := ((ell_contDiff μ hb).fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hh : (innerSL ℝ u) ∘ (z μ β) = fun y => β⁻¹ * a y := by
    funext y
    change inner ℝ u (z μ β y) = β⁻¹ * (fderiv ℝ (ell μ β) y u)
    rw [real_inner_comm, z_test,div_eq_mul_inv,mul_comm]
  have h₁ := ((innerSL ℝ u).hasFDerivAt.comp x ((z_C1 μ hb).differentiable one_ne_zero x).hasFDerivAt).fderiv
  have h₂ := (((ha.differentiable one_ne_zero x).hasFDerivAt.const_mul β⁻¹)).fderiv
  rw [hh,h₂] at h₁
  have hv := congrArg (fun L : X→L[ℝ]ℝ => L v) h₁
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,innerSL_apply_apply] at hv
  rw [real_inner_comm] at hv
  rw [Q,smul_apply,real_inner_smul_left,← hv]
  dsimp only [a]
  simp only [div_eq_mul_inv,pow_two]
  ring

theorem exact_price_vectors (μ : Measure X) [IsProbabilityMeasure μ] {β b p : ℝ}
    (hp : 10≤p) (hb₀ : 0<β) (hβ : β^2=p/(1+p)) (hb : b^2≤1/128) (A S : X) :
    let r := √(spareVariance (b^2) p)
    let ν := fixedRetainedPrior (retainedPrior μ b A) (b^2) (b • A)
    let y := spareRead b r β A S
    slotVector ν (b^2) p S none = z μ β y ∧
      ∀ i, slotVector ν (b^2) p S (some i) = Q μ β y ((stdOrthonormalBasis ℝ X) i) := by
  intro r ν y
  have hb' : b^2<1 := by linarith
  have hβ' : β^2<1 := by rw [hβ]; apply (div_lt_one₀ (by linarith)).mpr; linarith
  have hS := spare_variance_bounds (sq_nonneg b) hb hp
  have hr : 0<r := Real.sqrt_pos.mpr (by linarith [hS.1])
  have hr2 : r^2=spareVariance (b^2) p := Real.sq_sqrt (by linarith [hS.1])
  have hbr : β^2=b^2+r^2 := by rw [hr2,hβ,spareVariance];ring
  let : IsProbabilityMeasure (retainedPrior μ b A) := isProbabilityMeasure_tilted (integrable_relative_weight μ hb' A)
  let : IsProbabilityMeasure ν := fixedRetainedPrior_probability _ _ _
  have hz (u v : X) := actual_spare_gain_Dz_eq hb' hr hb₀ hβ' hbr μ A S u v
  have hc : r/√(1-b^2) = absoluteGain (b^2) p := rfl
  constructor
  · apply ext_inner_right ℝ
    intro u
    rw [z_test]
    change inner ℝ ((toDual ℝ X).symm (scoreForm ν (b^2) p S)) u = _
    rw [toDual_symm_apply,scoreForm_apply]
    exact (hz u u).1
  · intro i
    let v := (stdOrthonormalBasis ℝ X) i
    apply ext_inner_right ℝ
    intro u
    rw [Q_test μ hβ']
    change inner ℝ ((toDual ℝ X).symm (columnForm ν (b^2) p S v)) u = _
    rw [toDual_symm_apply,columnForm_apply ν (sq_nonneg b) hb hp,normalizedSpareDerivative,smul_apply,smul_eq_mul]
    have h := (hz u v).2
    change fderiv ℝ (fun y => spareCovector ν (b^2) p y u) S v =
      r*(fderiv ℝ (fun a => fderiv ℝ (ell μ β) a u) y v/β^2) at h
    rw [h]
    change r⁻¹*(r*_)=_
    rw [← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]

end
end ColdStartV13.VisitCoefficientActualSlots
#print axioms ColdStartV13.VisitCoefficientActualSlots.Q_test
#print axioms ColdStartV13.VisitCoefficientActualSlots.exact_price_vectors
