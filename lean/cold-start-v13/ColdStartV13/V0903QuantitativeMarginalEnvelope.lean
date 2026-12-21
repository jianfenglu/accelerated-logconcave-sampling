import ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope
import ColdStartV13.StandardAxiomAudit

/-! A Gaussian upper envelope survives a noisy linear read while dropping
an arbitrary finite-dimensional complement. No moment or density version
of the discarded conditional distribution is postulated. -/
namespace ColdStartV13.V0903QuantitativeMarginalEnvelope
open Real MeasureTheory
noncomputable section
variable {H V E:Type*} [NormedAddCommGroup H][NormedSpace ℝ H]
    [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
    [NormedAddCommGroup E][NormedSpace ℝ E]

theorem actual (f:H×V→ℝ) (hf:∀x,0≤f x) (D:H×V→L[ℝ]E)
    {a C σ c:ℝ} (ha:0<a) (hC:0≤C) (hs:0<σ) (hc:0≤c)
    (up:∀z,f z≤C*exp (-a*‖z‖^2)):
    let F:=fun w:H×E=>c*(∫k:V,f (w.1,k)*exp (-‖w.2-D (w.1,k)‖^2/(2*σ^2)))
    ∃A≥0,∃u>0,∀w,F w≤A*exp (-u*‖w‖^2):=by
  intro F
  let b:=1+2*‖D‖^2
  let u:=min (a/(2*b)) (1/(4*σ^2))
  let G:=fun k:V=>exp (-(a/2)*‖k‖^2)
  have hb:0<b:=by dsimp [b];positivity
  have hu:0<u:=lt_min (by positivity) (by positivity)
  have u1:u*b≤a/2:=by
    have t: u≤a/(2*b):=min_le_left _ _
    have v: u*(2*b)≤a:=(le_div_iff₀ (by positivity)).1 t
    linarith
  have u2:2*u≤1/(2*σ^2):=by
    have t:u≤1/(4*σ^2):=min_le_right _ _
    apply (le_div_iff₀ (by positivity)).2
    linarith only [(le_div_iff₀ (by positivity)).1 t]
  have iG:Integrable G volume:=VisitTerminalBetaMarginalGaussianEnvelope.gaussian_integrable (by positivity)
  let Z:=∫k:V,G k
  have hZ:0≤Z:=integral_nonneg (fun _=>exp_nonneg _)
  refine ⟨c*(C*Z),by positivity,u,hu,?_⟩
  intro w
  have point(k:V):
      f (w.1,k)*exp (-‖w.2-D (w.1,k)‖^2/(2*σ^2))≤
        (C*exp (-u*‖w‖^2))*G k:=by
    let z: H×V:=(w.1,k)
    let l:=‖w.2-D z‖
    have w2:‖w.2‖≤l+‖D‖*‖z‖:=calc
      _=‖(w.2-D z)+D z‖:=by rw [sub_add_cancel]
      _≤l+‖D z‖:=norm_add_le _ _
      _≤_:=add_le_add_right (D.le_opNorm _) _
    have sw:‖w.2‖^2≤2*l^2+2*‖D‖^2*‖z‖^2:=by
      have e:=pow_le_pow_left₀ (norm_nonneg _) w2 2
      nlinarith only [e,sq_nonneg (l-‖D‖*‖z‖)]
    have wy:‖w.1‖≤‖z‖:=le_max_left _ _
    have wk:‖k‖≤‖z‖:=le_max_right _ _
    have out:‖w‖^2≤b*‖z‖^2+2*l^2:=by
      rw [Prod.norm_def]
      rcases le_total ‖w.1‖ ‖w.2‖ with h|h
      · rw [max_eq_right h];dsimp only [b];nlinarith only [sw,sq_nonneg ‖z‖]
      · rw [max_eq_left h];dsimp only [b]
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) wy 2,
          mul_nonneg (sq_nonneg ‖D‖) (sq_nonneg ‖z‖),sq_nonneg l]
    have bd: -a*‖z‖^2-l^2/(2*σ^2) ≤ -u*‖w‖^2-(a/2)*‖k‖^2 := by
      rw [div_eq_mul_inv]
      have t₂:=mul_le_mul_of_nonneg_right u2 (sq_nonneg l)
      rw [one_div] at t₂
      nlinarith only [mul_le_mul_of_nonneg_left out hu.le,
        mul_le_mul_of_nonneg_right u1 (sq_nonneg ‖z‖),t₂,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) wk 2) ha.le]
    calc
      _≤(C*exp (-a*‖z‖^2))*exp (-l^2/(2*σ^2)):=mul_le_mul_of_nonneg_right (up z) (exp_nonneg _)
      _=C*exp (-a*‖z‖^2-l^2/(2*σ^2)):=by rw [sub_eq_add_neg,exp_add,neg_div,mul_assoc]
      _≤C*exp (-u*‖w‖^2-(a/2)*‖k‖^2):=mul_le_mul_of_nonneg_left (exp_le_exp.mpr bd) hC
      _=_:=by rw [sub_eq_add_neg,exp_add,mul_assoc];simp only [G,neg_mul]
  have integ:=integral_mono_of_nonneg (ae_of_all volume (fun k:V=>mul_nonneg (hf (w.1,k)) (exp_nonneg _)))
    (iG.const_mul (C*exp (-u*‖w‖^2))) (ae_of_all volume point)
  change c*_≤_
  rw [integral_const_mul] at integ
  have val:=mul_le_mul_of_nonneg_left integ hc
  dsimp [Z]
  nlinarith only [val]

end
end ColdStartV13.V0903QuantitativeMarginalEnvelope
#assert_standard_axioms ColdStartV13.V0903QuantitativeMarginalEnvelope.actual
