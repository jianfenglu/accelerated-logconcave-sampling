import ColdStartV13.VisitMovingChartControls
import ColdStartV13.VisitPricedObservedScore
namespace ColdStartV13.VisitMovingEulerianPrices
open ColdStartV13.VisitMovingChartControls ColdStartV13.VisitFamilyPoly ColdStartV13.VisitJetPolyPrice
open ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitPricedGainFlux ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitStackInverseSecond
noncomputable section
set_option maxHeartbeats 800000
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def W (C : I→E≃E) (v : I→E→E) (i : I) : E→E := v i ∘ (C i).symm
theorem transport {C : I→E≃E} {v : I→E→E} (h : Controls C v) :
    Family (W C v) ∧ Family (fun i=>fderiv ℝ (W C v i)) ∧ Family (fun i=>div (W C v i)) ∧
      Family (fun i=>fderiv ℝ (div (W C v i))) := by
  obtain ⟨K,hK⟩ := h.dI; obtain ⟨J,hJ⟩ := h.ddI; obtain ⟨P,hP⟩ := h.velD; obtain ⟨Q,hQ⟩ := h.velDD
  have hf (i : I) : ContDiff ℝ 2 (W C v i) := (h.velSm i).comp ((h.invsm i).of_le (by norm_num))
  have hD : UniformCap (fun i=>fderiv ℝ (W C v i)) := by
    refine ⟨P*K,fun i x=>?_⟩
    change ‖fderiv ℝ ((v i) ∘ (C i).symm) x‖ ≤ _
    rw [fderiv_comp x ((h.velSm i).differentiable (by norm_num) _) ((h.invsm i).differentiable (by norm_num) _)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hP i _) (hK i x) (norm_nonneg _) P.coe_nonneg)
  have hDD : UniformCap (fun i=>fderiv ℝ (fderiv ℝ (W C v i))) := by
    refine ⟨Q*K^2+P*J,fun i x=>?_⟩
    apply (composition_second_norm (h.velSm i) ((h.invsm i).of_le (by norm_num)) x).trans
    push_cast
    exact add_le_add (mul_le_mul (hQ i _) (pow_le_pow_left₀ (norm_nonneg _) (hK i x) 2) (by positivity) Q.coe_nonneg)
      (mul_le_mul (hP i _) (hJ i x) (norm_nonneg _) P.coe_nonneg)
  have he (i : I) : fderiv ℝ (div (W C v i))=fun x=>tr.comp (fderiv ℝ (fderiv ℝ (W C v i)) x) := by
    funext x
    exact (tr.hasFDerivAt.comp x (((hf i).fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt).fderiv
  exact ⟨h.growth.2.1.pull h.growth.2.2,hD.family,(Family.const tr).apply hD.family,
    by simp only [he]; exact (Family.const tr).compCLM hDD.family⟩
theorem det {C : I→E≃E} {v : I→E→E} (h : Controls C v) :
    UniformCap (fun i=>fderiv ℝ (logdet (C i))) := by
  obtain ⟨K,hK⟩ := h.dI; obtain ⟨M,hM⟩ := h.second
  refine ⟨‖tr (E:=E)‖₊*K*M,fun i x=>?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [chart_logdet_dir (C i) ((h.sm i).of_le (by norm_num)) ((h.invsm i).differentiable (by norm_num)) x u]
  let J := fderiv ℝ (C i).symm (C i x)
  let D := fderiv ℝ (fderiv ℝ (C i)) x
  change ‖tr (J.comp (D u))‖ ≤ _
  have hB := ((tr (E:=E)).le_opNorm (J.comp (D u))).trans (mul_le_mul_of_nonneg_left (J.opNorm_comp_le _) (norm_nonneg _))
  refine hB.trans ?_; push_cast
  calc
    _ ≤ ‖tr (E:=E)‖*((K:ℝ)*((M:ℝ)*‖u‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul (hK i _) ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM i x) (norm_nonneg _))) (norm_nonneg _) K.coe_nonneg
    _ = _ := by ring
theorem observed {C : I→E≃E} {v : I→E→E} (h : Controls C v)
    (p : E→ℝ) (hp : Differentiable ℝ p) (pos : ∀ x,0<p x) (hr : Grows (fderiv ℝ (Real.log ∘ p))) :
    Family (fun i=>fderiv ℝ (Real.log ∘ obs (C i) p)) := by
  let q := fun i x=>Real.log (p x)-logdet (C i) x
  have hq (i : I) : Differentiable ℝ (q i) := (hp.log (fun z=>(pos z).ne')).sub
    (logdet_diff ((h.sm i).of_le (by norm_num)) ((h.invsm i).differentiable (by norm_num)))
  have hD (i : I) : fderiv ℝ (q i)=fun x=>fderiv ℝ (Real.log ∘ p) x - fderiv ℝ (logdet (C i)) x := by
    funext x; exact (((hp x).log (pos x).ne').hasFDerivAt.sub
      ((logdet_diff ((h.sm i).of_le (by norm_num)) ((h.invsm i).differentiable (by norm_num)) x).hasFDerivAt)).fderiv
  have he (i : I) : Real.log ∘ obs (C i) p=q i ∘ (C i).symm := by
    have he := log_pull ((h.sm i).differentiable (by norm_num)) ((h.invsm i).differentiable (by norm_num)) p (fun z=>(pos z).ne')
    funext y
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun he ((C i).symm y)
  have he' (i : I) : fderiv ℝ (Real.log ∘ obs (C i) p)=fun y=>(fderiv ℝ (q i) ((C i).symm y)).comp (fderiv ℝ (C i).symm y) := by
    rw [he]; exact funext (fun y=>fderiv_comp y (hq i _) ((h.invsm i).differentiable (by norm_num) _))
  simp only [he',hD]
  exact (((Family.fixed hr).sub (det h).family).pull h.growth.2.2).compCLM h.dI.family
end
end ColdStartV13.VisitMovingEulerianPrices
#print axioms ColdStartV13.VisitMovingEulerianPrices.transport
#print axioms ColdStartV13.VisitMovingEulerianPrices.observed
