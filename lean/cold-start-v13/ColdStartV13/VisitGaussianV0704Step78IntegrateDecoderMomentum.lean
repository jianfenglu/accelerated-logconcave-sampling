import ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy (of_std)
open MeasureTheory ProbabilityTheory
noncomputable section

private theorem sq_eq {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] {ν : Measure Ω}
    {f : Ω→F} (hf : AEStronglyMeasurable f ν) :
    (∫ w,‖f w‖^2 ∂ν)=(lpNorm f 2 ν)^2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [←one_div,←Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))).symm

/-- Fubini for the unconditioned decoder use of the same fixed-P
paired traversal. The additional standard momentum is integrated
out (its RMS is exactly √d), never frozen at an arbitrary value
and never treated as an independent draw within the traversal. -/
theorem actual {d : ℕ} (D : Space d×Realization d→Space d) (hD : AEStronglyMeasurable D ((stdGaussian (Space d)).prod (baseMeasure d)))
    {e L : ℝ} (he : 0≤e) (hL : 0≤L)
    (h : ∀ P,Integrable (fun w=>‖D (P,w)‖^2) (baseMeasure d) ∧
      (∫ w,‖D (P,w)‖^2 ∂(baseMeasure d))≤(e*(L+‖P‖))^2) :
    let μ := (stdGaussian (Space d)).prod (baseMeasure d)
    Integrable (fun w=>‖D w‖^2) μ ∧
      (∫ w,‖D w‖^2 ∂μ)≤(e*(L+Real.sqrt (d:ℝ)))^2 := by
  intro μ
  let γ := stdGaussian (Space d)
  let : IsProbabilityMeasure γ := by unfold γ; infer_instance
  let f := fun w : Space d×Realization d=>‖D w‖^2
  let g := fun P : Space d=>e*(L+‖P‖)
  have hI := of_std (id : Space d→Space d) (MeasurePreserving.id γ).hasLaw
  have hm : MemLp g 2 γ := ((memLp_const L).add hI.1.norm).const_mul e
  have hG : Integrable (fun P=>‖g P‖^2) γ :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hg (P : Space d) : 0≤g P := mul_nonneg he (add_nonneg hL (norm_nonneg P))
  have hf : AEStronglyMeasurable f μ := by
    unfold f
    simpa only [pow_two,Pi.mul_def] using hD.norm.mul hD.norm
  have hp (P : Space d) : (∫ w,‖f (P,w)‖ ∂(baseMeasure d))=∫w,f (P,w) ∂(baseMeasure d) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun w=>Real.norm_of_nonneg (sq_nonneg _))
  have hF : Integrable f μ := by
    refine (integrable_prod_iff hf).mpr ⟨ae_of_all _ (fun P=>(h P).1),?_⟩
    refine hG.mono' hf.norm.integral_prod_right' (ae_of_all _ (fun P=>?_))
    rw [hp P,Real.norm_of_nonneg (integral_nonneg (fun _=>sq_nonneg _)),Real.norm_of_nonneg (hg P)]
    exact (h P).2
  have hL2 : lpNorm g 2 γ≤e*(L+Real.sqrt (d:ℝ)) := by
    change lpNorm (e • fun P : Space d=>L+‖P‖) 2 γ≤_
    rw [lpNorm_const_smul]
    change ‖e‖ * lpNorm (fun P : Space d=>L+‖P‖) 2 γ≤_
    rw [Real.norm_of_nonneg he]
    apply mul_le_mul_of_nonneg_left _ he
    have hLmem : MemLp (fun _ : Space d=>L) 2 γ := memLp_const L
    have H := lpNorm_add_le (g:=fun P : Space d=>‖P‖) hLmem (by norm_num)
    have hs : lpNorm (fun P : Space d=>‖P‖) 2 γ=lpNorm (id : Space d→Space d) 2 γ :=
      lpNorm_norm hI.1.aestronglyMeasurable 2
    rw [hs,lpNorm_const (by norm_num) (IsProbabilityMeasure.ne_zero γ),probReal_univ,
      Real.one_rpow,mul_one,Real.norm_of_nonneg hL,hI.2] at H
    simpa only [Pi.add_def] using H
  refine ⟨hF,?_⟩
  rw [integral_prod f hF]
  calc
    _ ≤ ∫ P,‖g P‖^2 ∂γ := integral_mono hF.integral_prod_left hG (fun P=>by
      rw [Real.norm_of_nonneg (hg P)]
      exact (h P).2)
    _ = (lpNorm g 2 γ)^2 := sq_eq hm.aestronglyMeasurable
    _ ≤ _ := pow_le_pow_left₀ lpNorm_nonneg hL2 2

end
end ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum
#print axioms ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum.actual
