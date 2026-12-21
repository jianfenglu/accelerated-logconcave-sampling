import ColdStartV13.VisitPostChartFourthUtilities
import ColdStartV13.VisitNativeLogJacobianTraceBound
import ColdStartV13.VisitChartContinuity
import ColdStartV13.VisitTameChartDensity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
namespace ColdStartV13.VisitPostChartFourthTransport
open MeasureTheory ProbabilityTheory Set Module
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitNativeLogJacobianTraceBound ColdStartV13.VisitFullArrayChart
open ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S" => X×E

theorem log_chain (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (f : S→ℝ) (hd : Differentiable ℝ f) (hf : ∀x,f x≠0) (x : S) :
    absScore (obs C f) (C x)=((absScore f x)-fderiv ℝ (logdet C) x).comp (fderiv ℝ C.symm (C x)) := by
  let k := fun y=>Real.log (f y)-logdet C y
  have hlog : Real.log ∘ obs C f = k ∘ C.symm := by
    funext y
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,k] using congrFun (log_pull (hC.differentiable (by norm_num)) hi f hf) (C.symm y)
  have hd' : Differentiable ℝ (Real.log ∘ f) := hd.log hf
  have hdet := logdet_diff hC hi
  have hD : HasFDerivAt k ((absScore f x)-fderiv ℝ (logdet C) x) x :=
    (hd' x).hasFDerivAt.sub (hdet x).hasFDerivAt
  change fderiv ℝ (Real.log ∘ obs C f) (C x)=_
  rw [hlog]
  have hh : HasFDerivAt k ((absScore f x)-fderiv ℝ (logdet C) x) (C.symm (C x)) := (C.symm_apply_apply x).symm ▸ hD
  exact (hh.comp (C x) (hi (C x)).hasFDerivAt).fderiv

private local instance {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] :
    NormedAddCommGroup (V₁ →L[ℝ] V₂) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] :
    NormedSpace ℝ (V₁ →L[ℝ] V₂) := ContinuousLinearMap.toNormedSpace

private local instance : SeminormedAddCommGroup ((X×E) →L[ℝ] (X×E)) :=
  ContinuousLinearMap.toNormedAddCommGroup.toSeminormedAddCommGroup
private local instance : NormedSpace ℝ ((X×E) →L[ℝ] (X×E)) :=
  ContinuousLinearMap.toNormedSpace
private local instance : Norm ((X×E) →L[ℝ] ((X×E) →L[ℝ] (X×E))) :=
  ContinuousLinearMap.hasOpNorm


set_option maxHeartbeats 1400000 in
theorem point (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (f : S→ℝ) (hd : Differentiable ℝ f) (hf : ∀x,f x≠0) {L H : ℝ} (hL : 0≤L) (hH : 0≤H)
    (hInv : ∀x,‖fderiv ℝ C.symm (C x)‖≤L) (hJet : ∀x,‖fderiv ℝ (fderiv ℝ C) x‖≤H) (x : S) :
    let n : ℝ := finrank ℝ X+finrank ℝ E
    ‖absScore (obs C f) (C x)‖^4 ≤
      16*L^4*(‖absScore f x‖^4+(n*L*H)^4) := by
  intro n
  have hn : 0≤n := by dsimp [n];positivity
  have ht : ‖fderiv ℝ (logdet C) x‖ ≤ n*L*H :=
    (native_logdet_derivative_bound C hC hi x).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hInv x) hn) (hJet x) ((fderiv ℝ (fderiv ℝ C) x).opNorm_nonneg) (mul_nonneg hn hL))
  let A := absScore f x
  let B := fderiv ℝ (logdet C) x
  let D := fderiv ℝ C.symm (C x)
  have hAB : ‖A-B‖≤‖A‖+‖B‖ := norm_sub_le A B
  have hbound : ‖absScore (obs C f) (C x)‖ ≤ (‖A‖+n*L*H)*L := by
    rw [log_chain C hC hi f hd hf x]
    exact ((A-B).opNorm_comp_le D).trans (mul_le_mul (hAB.trans (add_le_add_right ht ‖A‖))
      (hInv x) D.opNorm_nonneg (add_nonneg A.opNorm_nonneg (mul_nonneg (mul_nonneg hn hL) hH)))
  have hfour := pow_le_pow_left₀ (absScore (obs C f) (C x)).opNorm_nonneg hbound 4
  rw [mul_pow] at hfour
  have hs := fourth_add ‖A‖ (n*L*H) A.opNorm_nonneg (mul_nonneg (mul_nonneg hn hL) hH)
  exact hfour.trans ((mul_le_mul_of_nonneg_right hs (pow_nonneg hL 4)).trans_eq (by ring))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
theorem transport (μ : Measure S) [IsProbabilityMeasure μ]
    (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (f : S→ℝ) (hd : Differentiable ℝ f) (hf : ∀x,f x≠0) {L H : ℝ} (hL : 0≤L) (hH : 0≤H)
    (hInv : ∀x,‖fderiv ℝ C.symm (C x)‖≤L) (hJet : ∀x,‖fderiv ℝ (fderiv ℝ C) x‖≤H) :
    fourth (μ.map C) (obs C f) ≤ price (finrank ℝ X+finrank ℝ E) L H (fourth μ f) := by
  let n : ℝ := finrank ℝ X+finrank ℝ E
  have hm (g : S→ℝ) : Measurable (fun x=>ENNReal.ofReal (‖absScore g x‖^4)) := by
    let : MeasurableSpace (S→L[ℝ]ℝ) := borel _
    let : BorelSpace (S→L[ℝ]ℝ) := ⟨rfl⟩
    exact ((measurable_fderiv ℝ (Real.log ∘ g)).norm.pow_const 4).ennreal_ofReal
  unfold fourth
  rw [lintegral_map (hm _) hC.continuous.measurable]
  calc
    _ ≤ ∫⁻x,ENNReal.ofReal (16*L^4)*(ENNReal.ofReal (‖absScore f x‖^4)+ENNReal.ofReal ((n*L*H)^4)) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (point C hC hi f hd hf hL hH hInv hJet x)
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one];rfl
end
end ColdStartV13.VisitPostChartFourthTransport
#print axioms ColdStartV13.VisitPostChartFourthTransport.transport
