import ColdStartV13.VisitTerminalBetaGaussianRowBound
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace ColdStartV13.VisitTerminalBetaGaussianMass
open Set Filter Real MeasureTheory
open ColdStartV13.VisitTerminalBetaGaussianJet
open ColdStartV13.VisitTerminalBetaGaussianRowBound (bound)
open scoped Topology
noncomputable section

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The exact old-side beta varying Gaussian numerator. For the
probability density use F=1. Only integrable physical first raw
moment is needed, and the derivative bound does not grow with the
retained observation being tested. -/
theorem data (μ : Measure A) (Z : A→E×E) (hZ : Measurable Z)
    (F : A→ℝ) (hF : Measurable F) (hI : Integrable (fun x=>(1+‖Z x‖)*|F x|) μ)
    (χ : ℝ) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) (o : E) :
    Integrable (fun x=>weight χ b (Z x) o*F x) μ ∧
    Integrable (fun x=>weight χ b (Z x) o*rate χ b (Z x) o*F x) μ ∧
    HasDerivAt (fun t=>∫ x,weight χ t (Z x) o*F x ∂μ)
      (∫ x,weight χ b (Z x) o*rate χ b (Z x) o*F x ∂μ) b := by
  let C := fun t=>((1+2*var χ t)/(var χ t))*(1+|1+(t^2)⁻¹|)+ |varDeriv χ t| / (var χ t)
  let D := {t:ℝ|t≠0 ∧ 0<var χ t ∧ C t<C b+1}
  have hV : ContinuousAt (var χ) b := (variance_derivative χ hb).continuousAt
  have hC : ContinuousAt C b := by
    have hv₀ := hv.ne'
    have hb₀ : b^2≠0 := pow_ne_zero _ hb
    dsimp only [C,varDeriv]
    fun_prop (disch:=assumption)
  have hD : D∈𝓝 b := by
    have hn : ∀ᶠ t : ℝ in 𝓝 b, t ≠ 0 := isOpen_ne.mem_nhds hb
    have hN : ∀ᶠ t in 𝓝 b, 0 < var χ t := hV.tendsto.eventually_const_lt hv
    have hC' : ∀ᶠ t in 𝓝 b, C t < C b + 1 :=
      hC.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
    exact hn.and (hN.and hC')
  let W := fun t x=>weight χ t (Z x) o*F x
  let W' := fun t x=>weight χ t (Z x) o*rate χ t (Z x) o*F x
  have mW (t : ℝ) : Measurable (W t) := by
    have hz : Continuous (fun z : E×E=>weight χ t z o) := by
      dsimp [weight,VisitTerminalBetaGaussianJet.center,VisitTerminalBetaReadVelocity.row]
      fun_prop
    exact (hz.measurable.comp hZ).mul hF
  have mW' (t : ℝ) : Measurable (W' t) := by
    have hz : Continuous (fun z : E×E=>weight χ t z o*rate χ t z o) := by
      dsimp [weight,rate,VisitTerminalBetaGaussianJet.center,centerDeriv,VisitTerminalBetaReadVelocity.row]
      fun_prop
    exact (hz.measurable.comp hZ).mul hF
  have hW : Integrable (W b) μ := by
    refine hI.mono' (mW b).aestronglyMeasurable (ae_of_all _ fun x=>?_ )
    have hwp : 0 ≤ weight χ b (Z x) o := (exp_pos _).le
    rw [show ‖W b x‖=weight χ b (Z x) o*|F x| by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hwp]]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))).trans
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hB : Integrable (fun x=>(C b+1)*((1+‖Z x‖)*|F x|)) μ := hI.const_mul _
  have hBD (x : A) (t : ℝ) (ht : t∈D) :
      ‖W' t x‖≤(C b+1)*((1+‖Z x‖)*|F x|) := by
    have hvp := ht.2.1
    have hCd (z : E×E) : ‖centerDeriv z t‖≤(1+|1+(t^2)⁻¹|)*‖z‖ := by
      unfold centerDeriv
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul]
      have ha : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have hb : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      exact add_le_add ha (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    have hx := bound χ hvp (Z x) o
    have hn : 0≤(1+2*var χ t)/(var χ t) := by positivity
    have hZ₀ : 0≤‖Z x‖ := norm_nonneg _
    have hS : ‖Z x‖≤1+‖Z x‖ := by linarith
    have hS₁ : 1≤1+‖Z x‖ := le_add_of_nonneg_right hZ₀
    have hF₀ : 0≤|F x| := abs_nonneg _
    have hCap :
        |weight χ t (Z x) o*rate χ t (Z x) o|≤C t*(1+‖Z x‖) := by
      apply hx.trans
      unfold C
      rw [add_mul,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((hCd (Z x)).trans (mul_le_mul_of_nonneg_left hS (by positivity))) hn)
        (le_mul_of_one_le_right (by positivity) hS₁)
    rw [show ‖W' t x‖=|weight χ t (Z x) o*rate χ t (Z x) o| * |F x| by
      rw [Real.norm_eq_abs,abs_mul]]
    apply (mul_le_mul_of_nonneg_right hCap hF₀).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.2.2.le (mul_nonneg (by positivity) hF₀)
  exact ⟨hW,hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=W) (F':=W') hD
    (Eventually.of_forall fun t=>(mW t).aestronglyMeasurable) hW (mW' b).aestronglyMeasurable
    (ae_of_all _ hBD) hB (ae_of_all _ fun x t ht=>((VisitTerminalBetaGaussianJet.actual χ ht.1 ht.2.1 (Z x) o).mul_const (F x)))⟩

theorem actual (μ : Measure A) (Z : A→E×E) (hZ : Measurable Z)
    (F : A→ℝ) (hF : Measurable F) (hI : Integrable (fun x=>(1+‖Z x‖)*|F x|) μ)
    (χ : ℝ) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) (o : E) :
    HasDerivAt (fun t=>∫ x,weight χ t (Z x) o*F x ∂μ)
      (∫ x,weight χ b (Z x) o*rate χ b (Z x) o*F x ∂μ) b :=
  (data μ Z hZ F hF hI χ hb hv o).2.2

end
end ColdStartV13.VisitTerminalBetaGaussianMass
#print axioms ColdStartV13.VisitTerminalBetaGaussianMass.data
#print axioms ColdStartV13.VisitTerminalBetaGaussianMass.actual
