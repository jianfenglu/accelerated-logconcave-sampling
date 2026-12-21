import ColdStartV13.VisitTerminalBetaPhysicalLogCutoffFamily

namespace ColdStartV13.VisitTerminalBetaWeakLogCutoff
open Set Filter MeasureTheory Real
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extend the exact signed weak Gaussian-law derivative to the
noncompact relative log likelihood. Only the three displayed
same-law absolute integrals are used. The local coefficient
majorants of the native Gaussian sweep discharge them separately. -/
theorem actual (μ : Measure E) (ρ dρ L : E→ℝ) (V : E→E)
    (hρ : Measurable ρ) (hdρ : Measurable dρ) (hV : StronglyMeasurable V)
    (hL : ContDiff ℝ 2 L)
    (hW : ∀φ : E→ℝ,ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x,φ x*dρ x ∂μ)=(∫ x,ρ x*fderiv ℝ φ x (V x) ∂μ))
    (hA : Integrable (fun x=>L x*dρ x) μ)
    (hB : Integrable (fun x=>ρ x*fderiv ℝ L x (V x)) μ)
    (hU : Integrable (fun x=>‖ρ x‖*(‖L x‖*‖V x‖)) μ) :
    (∫ x,L x*dρ x ∂μ)=(∫ x,ρ x*fderiv ℝ L x (V x) ∂μ) := by
  obtain ⟨χ,C,χ_smooth,χ_support,χ_mem,hCut,χ_approx⟩ :=
    VisitTerminalBetaPhysicalLogCutoffFamily.actual E
  let F := fun (n : ℕ) (x : E)=>χ n x*L x
  have hF (n : ℕ) : ContDiff ℝ 2 (F n) := (χ_smooth n).mul hL
  have hDom (n : ℕ) (x : E) :
      ‖ρ x*fderiv ℝ (F n) x (V x)‖ ≤
        C*(‖ρ x‖*(‖L x‖*‖V x‖))+‖ρ x*fderiv ℝ L x (V x)‖ := by
    have hx := χ_mem n x
    have hχ := (norm_of_nonneg hx.1).trans_le hx.2
    have hD := (((χ_smooth n).differentiable (by simp) x).hasFDerivAt.mul
      ((hL.differentiable (by norm_num) x).hasFDerivAt)).fderiv
    change fderiv ℝ (F n) x = _ at hD
    rw [hD,add_apply,smul_apply,smul_apply]
    simp only [smul_eq_mul]
    rw [show ρ x*(χ n x*fderiv ℝ L x (V x)+L x*fderiv ℝ (χ n) x (V x)) =
      L x*(ρ x*fderiv ℝ (χ n) x (V x))+χ n x*(ρ x*fderiv ℝ L x (V x)) by ring]
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ ?_
    · simp only [norm_mul]
      have hT := ((fderiv ℝ (χ n) x).le_opNorm (V x)).trans
        (mul_le_mul_of_nonneg_right (hCut n x) (norm_nonneg _))
      simpa only [mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left hT (by positivity : 0≤‖L x‖*‖ρ x‖)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hχ
  have hLeft : Tendsto (fun n=>∫ x,F n x*dρ x ∂μ) atTop
      (𝓝 (∫ x,L x*dρ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x=>‖L x*dρ x‖) ?_ hA.norm ?_ ?_
    · exact fun n=>((hF n).continuous.measurable.mul hdρ).aestronglyMeasurable
    · intro n
      exact ae_of_all _ (fun x=>by
        rw [show F n x*dρ x=χ n x*(L x*dρ x) by simp only [F,mul_assoc],norm_mul,norm_of_nonneg (χ_mem n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ_mem n x).2)
    · exact ae_of_all _ (fun x=>tendsto_const_nhds.congr' ((χ_approx x).mono (fun n hn=>by simp [F,hn.1])))
  have hRight : Tendsto (fun n=>∫ x,ρ x*fderiv ℝ (F n) x (V x) ∂μ) atTop
      (𝓝 (∫ x,ρ x*fderiv ℝ L x (V x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x=>C*(‖ρ x‖*(‖L x‖*‖V x‖))+‖ρ x*fderiv ℝ L x (V x)‖)
      ?_ ((hU.const_mul C).add hB.norm) (fun n=>ae_of_all _ (hDom n)) ?_
    · intro n
      have hEv : Continuous (fun y : (E→L[ℝ]ℝ)×E=>y.1 y.2) :=
        continuous_fst.clm_apply continuous_snd
      exact hρ.aestronglyMeasurable.mul (hEv.comp_aestronglyMeasurable
        (((hF n).continuous_fderiv (by simp)).aestronglyMeasurable.prodMk hV.aestronglyMeasurable))
    · refine ae_of_all _ (fun x=>tendsto_const_nhds.congr' ((χ_approx x).mono (fun n hn=>?_)))
      have hD := (((χ_smooth n).differentiable (by simp) x).hasFDerivAt.mul
        ((hL.differentiable (by norm_num) x).hasFDerivAt)).fderiv
      change fderiv ℝ (F n) x = _ at hD
      change ρ x*fderiv ℝ L x (V x)=ρ x*fderiv ℝ (F n) x (V x)
      rw [hD,hn.1,hn.2,smul_zero,one_smul,add_zero]
  have hEq (n : ℕ) : (∫ x,F n x*dρ x ∂μ)=(∫ x,ρ x*fderiv ℝ (F n) x (V x) ∂μ) :=
    hW (F n) (hF n) (χ_support n).mul_right
  exact tendsto_nhds_unique hLeft (hRight.congr (fun n=>(hEq n).symm))

end
end ColdStartV13.VisitTerminalBetaWeakLogCutoff
#print axioms ColdStartV13.VisitTerminalBetaWeakLogCutoff.actual
