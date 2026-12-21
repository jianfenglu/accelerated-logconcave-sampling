import ColdStartV13.VisitTerminalBetaPhysicalLogCutoffFamily
import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace ColdStartV13.V0903TimeLogRead
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
variable {E Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

/-- Move the actual noncompact entropy logarithm into a signed current on
the *same* raw tape. This avoids choosing conditional versions of the
time velocity: the cutoff is compact on the observed space only, and both
limits are taken under their original measures. -/
theorem actual (m:Measure E) (P:Measure Z) (T W:Z→E) (mT:Measurable T) (mW:Measurable W)
    (j L:E→ℝ) (mj:Measurable j) (cL:ContDiff ℝ 2 L)
    (weak:∀φ:E→ℝ,ContDiff ℝ 2 φ→HasCompactSupport φ→
      (∫x,φ x*j x ∂m)=(∫z,fderiv ℝ φ (T z) (W z) ∂P))
    (hL:Integrable (fun x=>L x*j x) m)
    (hF:Integrable (fun z=>fderiv ℝ L (T z) (W z)) P)
    (hW:Integrable (fun z=>‖L (T z)‖*‖W z‖) P) :
    (∫x,L x*j x ∂m)=(∫z,fderiv ℝ L (T z) (W z) ∂P) := by
  obtain ⟨χ,C,cχ,sχ,rχ,bχ,tχ⟩ := VisitTerminalBetaPhysicalLogCutoffFamily.actual E
  let F := fun k x=>χ k x*L x
  have smooth (k:ℕ) : ContDiff ℝ 2 (F k) := (cχ k).mul cL
  have D (k:ℕ) (x y:E) : fderiv ℝ (F k) x y=χ k x*fderiv ℝ L x y+L x*fderiv ℝ (χ k) x y := by
    have du := (((cχ k).differentiable (by norm_num) x).hasFDerivAt.mul (cL.differentiable (by norm_num) x).hasFDerivAt).fderiv
    rw [show fderiv ℝ (F k) x=_ from du]
    rfl
  have dom (k:ℕ) (z:Z) : ‖fderiv ℝ (F k) (T z) (W z)‖≤
      ‖fderiv ℝ L (T z) (W z)‖+C*(‖L (T z)‖*‖W z‖) := by
    rw [D]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_of_nonneg (rχ _ _).1]
    refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (rχ _ _).2) ?_
    exact (mul_le_mul_of_nonneg_left (((fderiv ℝ (χ k) (T z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bχ _ _) (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)
  have R : Tendsto (fun k=>∫z,fderiv ℝ (F k) (T z) (W z) ∂P) atTop (𝓝 (∫z,fderiv ℝ L (T z) (W z) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun z=>‖fderiv ℝ L (T z) (W z)‖+C*(‖L (T z)‖*‖W z‖))
    · intro k
      let H := fun z : (E→L[ℝ]ℝ)×E=>z.1 z.2
      have cH : Continuous H := continuous_fst.clm_apply continuous_snd
      exact (cH.measurable.comp ((((smooth k).continuous_fderiv (by norm_num)).measurable.comp mT).prodMk mW)).aestronglyMeasurable
    · exact hF.norm.add (hW.const_mul C)
    · intro k
      exact ae_of_all _ (dom k)
    · exact ae_of_all _ (fun z=>tendsto_const_nhds.congr' ((tχ (T z)).mono fun k hk=>by
      change fderiv ℝ L (T z) (W z)=fderiv ℝ (F k) (T z) (W z)
      rw [D,hk.1,hk.2,zero_apply];ring))
  have H : Tendsto (fun k=>∫x,F k x*j x ∂m) atTop (𝓝 (∫x,L x*j x ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun x=>‖L x*j x‖)
    · exact fun k=>((smooth k).continuous.measurable.mul mj).aestronglyMeasurable
    · exact hL.norm
    · intro k
      exact ae_of_all _ fun x=>by
        rw [show F k x*j x=χ k x*(L x*j x) by dsimp [F];ring,norm_mul,norm_of_nonneg (rχ _ _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (rχ _ _).2
    · exact ae_of_all _ (fun x=>tendsto_const_nhds.congr' ((tχ x).mono fun k h=>by simp [F,h.1]))
  have e (k:ℕ) := weak (F k) (smooth k) (sχ k).mul_right
  exact tendsto_nhds_unique H (R.congr (fun k=>(e k).symm))
end
end ColdStartV13.V0903TimeLogRead
#assert_standard_axioms ColdStartV13.V0903TimeLogRead.actual
