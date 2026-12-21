import ColdStartV13.VisitTerminalBetaJointTameDomain
import ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope

namespace ColdStartV13.VisitTerminalBetaProjectedTameDomain
open Real Set Filter MeasureTheory
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalBetaGaussianJet (var rate varDeriv center centerDeriv weight)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope (gaussian_integrable gaussian_positive)
open scoped Topology
noncomputable section
variable {S A E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact positive normalized Haar marginal and its time tangent
have uniform local *absolute* Gaussian masses. The old fibre is
integrated in true Haar volume and the same density remains in its
log; no reciprocal conditional tail estimate is involved. -/
theorem actual (f : S×A→ℝ) (hf : TameRatio f 1) (Z : A→L[ℝ](E×E))
    (k K χ : ℝ) (hK : 0<K) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) :
    let F := fun t (w : S×E)=>∫ y,f (w.1,y)*density k K χ t (Z y) w.2 ∂(volume : Measure A)
    let Df := fun t (w : S×E)=>∫ y,(f (w.1,y)*density k K χ t (Z y) w.2)*
      (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t)) ∂(volume : Measure A)
    ∃ D : Set ℝ, D∈𝓝 b ∧
    ∃ U L H a d : ℝ, 0<U ∧ 0<L ∧ 0≤H ∧ 0<a ∧ 0<d ∧
      ∀ t∈D, t≠0 ∧ 0<var χ t ∧ ∀ w,
        L*exp (-d*‖w‖^2)≤F t w ∧
        F t w≤U*exp (-a*‖w‖^2) ∧ ‖Df t w‖≤H*exp (-a*‖w‖^2) := by
  intro F Df
  obtain ⟨D,hD,U,L,H,a,d,r,A₁,B₁,C₁,hU,hL,hH,ha,hd,hr,hA₁,hB₁,hC₁,h⟩ :=
    VisitTerminalBetaJointTameDomain.actual f hf Z k K χ hK hb hv
  let a' := min a (d/2)
  let d' := A₁+B₁
  have ha' : 0<a' := lt_min ha (by positivity)
  have hd' : 0<d' := add_pos hA₁ hB₁
  let M := fun q : ℝ=>∫ y:A,exp (-q*‖y‖^2) ∂volume
  have hm (q : ℝ) (hq : 0<q) : 0<M q := gaussian_positive hq
  refine ⟨D,hD,U*M r,L*M C₁,H*M (r/2),a',d',
    mul_pos hU (hm r hr),mul_pos hL (hm C₁ hC₁),
    mul_nonneg hH (hm (r/2) (by positivity)).le,ha',hd',?_⟩
  intro t ht
  obtain ⟨ht₀,hv₀,hT⟩ := h t ht
  refine ⟨ht₀,hv₀,?_⟩
  intro w
  let s := w.1
  let o := w.2
  let G := fun y=>f (s,y)*density k K χ t (Z y) o
  let J := fun y=>G y*(rate χ t (Z y) o+k*varDeriv χ t/(var χ t))
  have hG : Continuous G := by
    have hf' : Continuous (fun y : A=>f (s,y)) :=
      hf.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hZ : Continuous (fun y:A=>Z y) := Z.continuous
    change Continuous (fun y : A=>f (s,y)*density k K χ t (Z y) o)
    refine hf'.mul ?_
    dsimp [density,weight,VisitTerminalBetaGaussianJet.center,VisitTerminalBetaReadVelocity.row]
    fun_prop
  have hJ : Continuous J := by
    have hZ : Continuous (fun y:A=>Z y) := Z.continuous
    dsimp [J,rate,VisitTerminalBetaGaussianJet.center,centerDeriv,VisitTerminalBetaReadVelocity.row]
    fun_prop
  have hLower (y:A) : (L*exp (-(A₁*‖s‖^2+B₁*‖o‖^2)))*exp (-C₁*‖y‖^2)≤G y := by
    rw [mul_assoc,←exp_add,show -(A₁*‖s‖^2+B₁*‖o‖^2)+(-C₁*‖y‖^2)=
      -(A₁*‖s‖^2+B₁*‖o‖^2+C₁*‖y‖^2) by ring]
    exact (hT s o y).2.2.1
  have hUpper (y:A) : G y≤(U*exp (-(a*‖s‖^2+d*‖o‖^2)))*exp (-r*‖y‖^2) := by
    rw [mul_assoc,←exp_add,show -(a*‖s‖^2+d*‖o‖^2)+(-r*‖y‖^2)=
      -(a*‖s‖^2+d*‖o‖^2+r*‖y‖^2) by ring]
    exact (hT s o y).2.1
  have hTangent (y:A) : ‖J y‖≤(H*exp (-(a*‖s‖^2+(d/2)*‖o‖^2)))*exp (-(r/2)*‖y‖^2) := by
    rw [mul_assoc,←exp_add,show -(a*‖s‖^2+(d/2)*‖o‖^2)+(-(r/2)*‖y‖^2)=
      -(a*‖s‖^2+(d/2)*‖o‖^2+(r/2)*‖y‖^2) by ring]
    exact (hT s o y).2.2.2
  obtain ⟨_,hl,hu⟩ := VisitTerminalBetaMarginalGaussianEnvelope.actual G hG.measurable
    (fun y=>(hT s o y).1.le) hr hC₁ hUpper hLower
  have hI := (gaussian_integrable (A:=A) (by positivity : 0<r/2)).const_mul
    (H*exp (-(a*‖s‖^2+(d/2)*‖o‖^2)))
  have hJI : Integrable J volume := hI.mono' hJ.aestronglyMeasurable (ae_of_all _ hTangent)
  have hDJ := (norm_integral_le_integral_norm (μ:=(volume : Measure A)) J).trans
    (integral_mono hJI.norm hI hTangent)
  have hs : ‖s‖≤‖w‖ := by change ‖w.1‖≤‖w‖;rw [Prod.norm_def]; exact le_max_left _ _
  have ho : ‖o‖≤‖w‖ := by change ‖w.2‖≤‖w‖;rw [Prod.norm_def]; exact le_max_right _ _
  have hRetU : a'*‖w‖^2≤a*‖s‖^2+(d/2)*‖o‖^2 := by
    change a'*(max ‖s‖ ‖o‖)^2≤_
    rcases le_total ‖s‖ ‖o‖ with h0|h0
    · rw [max_eq_right h0]
      exact (mul_le_mul_of_nonneg_right (min_le_right a (d/2)) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [max_eq_left h0]
      exact (mul_le_mul_of_nonneg_right (min_le_left a (d/2)) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
  have hRetL : A₁*‖s‖^2+B₁*‖o‖^2≤d'*‖w‖^2 := by
    rw [show d'=A₁+B₁ from rfl,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg s) hs 2) hA₁.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg o) ho 2) hB₁.le)
  refine ⟨?_,?_,?_⟩
  · have h' := exp_le_exp.mpr (neg_le_neg hRetL)
    calc
      _ = (L*M C₁)*exp (-(d'*‖w‖^2)) := by rw [neg_mul]
      _ ≤ (L*M C₁)*exp (-(A₁*‖s‖^2+B₁*‖o‖^2)) :=
        mul_le_mul_of_nonneg_left h' (mul_nonneg hL.le (hm C₁ hC₁).le)
      _ = (L*exp (-(A₁*‖s‖^2+B₁*‖o‖^2)))*M C₁ := by ring
      _ ≤ _ := hl
  · have h' := exp_le_exp.mpr (neg_le_neg (hRetU.trans
      (by nlinarith only [mul_nonneg hd.le (sq_nonneg ‖o‖)] : _≤a*‖s‖^2+d*‖o‖^2)))
    calc
      F t w ≤ (U*exp (-(a*‖s‖^2+d*‖o‖^2)))*M r := hu
      _ = (U*M r)*exp (-(a*‖s‖^2+d*‖o‖^2)) := by ring
      _ ≤ (U*M r)*exp (-(a'*‖w‖^2)) :=
        mul_le_mul_of_nonneg_left h' (mul_nonneg hU.le (hm r hr).le)
      _ = _ := by rw [neg_mul]
  · rw [integral_const_mul] at hDJ
    calc
      ‖Df t w‖≤ (H*exp (-(a*‖s‖^2+(d/2)*‖o‖^2)))*M (r/2) := hDJ
      _ = (H*M (r/2))*exp (-(a*‖s‖^2+(d/2)*‖o‖^2)) := by ring
      _≤ (H*M (r/2))*exp (-(a'*‖w‖^2)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hRetU))
          (mul_nonneg hH (hm (r/2) (by positivity)).le)
      _ = _ := by rw [neg_mul]

end
end ColdStartV13.VisitTerminalBetaProjectedTameDomain
#print axioms ColdStartV13.VisitTerminalBetaProjectedTameDomain.actual
