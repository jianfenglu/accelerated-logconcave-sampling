import ColdStartV13.VisitTerminalBetaJointTameDomain
import ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope

namespace ColdStartV13.VisitTerminalBetaProjectedContinuity
open Real Set MeasureTheory
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalBetaGaussianJet (var rate varDeriv center centerDeriv weight)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope (gaussian_integrable)
open scoped Topology
noncomputable section
variable {S A E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuity of both literal Haar density and β tangent in the
original retained physical coordinates. The same uniform old Gaussian
envelope treats all retained points; no measurable version is chosen
for either derivative by disintegration. -/
theorem actual (f : S×A→ℝ) (hf : TameRatio f 1) (Z : A→L[ℝ](E×E))
    (k K χ : ℝ) (hK : 0<K) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) :
    let F := fun t (w : S×E)=>∫ y,f (w.1,y)*density k K χ t (Z y) w.2 ∂(volume : Measure A)
    let Df := fun t (w : S×E)=>∫ y,(f (w.1,y)*density k K χ t (Z y) w.2)*
      (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t)) ∂(volume : Measure A)
    ∃ D : Set ℝ, D∈𝓝 b ∧ ∀ t∈D, Continuous (F t) ∧ Continuous (Df t) := by
  intro F Df
  obtain ⟨D,hD,U,L,H,a,d,r,A₁,B₁,C₁,hU,hL,hH,ha,hd,hr,hA₁,hB₁,hC₁,h⟩ :=
    VisitTerminalBetaJointTameDomain.actual f hf Z k K χ hK hb hv
  refine ⟨D,hD,?_⟩
  intro t ht
  obtain ⟨ht₀,hv₀,hT⟩ := h t ht
  let G := fun (w : S×E) (y : A)=>f (w.1,y)*density k K χ t (Z y) w.2
  let J := fun w y=>G w y*(rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t))
  have hZ : Continuous (fun z : (S×E)×A=>Z z.2) := Z.continuous.comp continuous_snd
  have hf' : Continuous (fun z : (S×E)×A=>f (z.1.1,z.2)) :=
    hf.1.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hG : Continuous (Function.uncurry G) := by
    change Continuous (fun z : (S×E)×A=>f (z.1.1,z.2)*density k K χ t (Z z.2) z.1.2)
    refine hf'.mul ?_
    dsimp [density,weight,VisitTerminalBetaGaussianJet.center,VisitTerminalBetaReadVelocity.row]
    fun_prop
  have hJ : Continuous (Function.uncurry J) := by
    change Continuous (fun z : (S×E)×A=>Function.uncurry G z*
      (rate χ t (Z z.2) z.1.2+k*varDeriv χ t/(var χ t)))
    refine hG.mul ?_
    dsimp [rate,VisitTerminalBetaGaussianJet.center,centerDeriv,VisitTerminalBetaReadVelocity.row]
    fun_prop
  have hU' (w : S×E) (y : A) : ‖G w y‖≤U*exp (-r*‖y‖^2) := by
    obtain ⟨hp,hu,_,_⟩ := hT w.1 w.2 y
    rw [norm_of_nonneg hp.le]
    apply hu.trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_nonneg ha.le (sq_nonneg ‖w.1‖),mul_nonneg hd.le (sq_nonneg ‖w.2‖)])) hU.le
  have hH' (w : S×E) (y : A) : ‖J w y‖≤H*exp (-(r/2)*‖y‖^2) := by
    apply ((hT w.1 w.2 y).2.2.2).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_nonneg ha.le (sq_nonneg ‖w.1‖),mul_nonneg (by positivity : 0≤d/2) (sq_nonneg ‖w.2‖)])) hH
  refine ⟨?_,?_⟩
  · exact continuous_of_dominated (μ:=(volume : Measure A)) (F:=G)
      (fun w=>(hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun w=>ae_of_all _ (hU' w)) ((gaussian_integrable hr).const_mul U)
      (ae_of_all _ (fun y=>hG.comp (continuous_id.prodMk continuous_const)))
  · exact continuous_of_dominated (μ:=(volume : Measure A)) (F:=J)
      (fun w=>(hJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun w=>ae_of_all _ (hH' w)) ((gaussian_integrable (by positivity : 0<r/2)).const_mul H)
      (ae_of_all _ (fun y=>hJ.comp (continuous_id.prodMk continuous_const)))

end
end ColdStartV13.VisitTerminalBetaProjectedContinuity
#print axioms ColdStartV13.VisitTerminalBetaProjectedContinuity.actual
