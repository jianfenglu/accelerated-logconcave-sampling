import ColdStartV13.VisitFreshCenteredSkew
import ColdStartV13.VisitFreshActualDM
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal ContDiff
namespace ColdStartV13.VisitFreshGrowthJets
noncomputable section
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedAddCommGroup (F→L[ℝ]G) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedSpace ℝ (F→L[ℝ]G) := ContinuousLinearMap.toNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- The full norm of the first derivative of the true two-row skew field.
Only the first raw derivative of M and the known slope of Q enter. -/
theorem skew_derivative (M : E→E→L[ℝ]E) (Q : E→E) (Q₀ : E) (c : ℝ) (hc : 0≤c)
    (hM : Differentiable ℝ M) (hQ : Differentiable ℝ Q) (m dm : ℝ) (L : ℝ≥0)
    (hm : ∀ z,‖M z‖≤m) (hdm : ∀ z,‖fderiv ℝ M z‖≤dm) (hL : LipschitzWith L Q) (z : E×E) :
    let V := fun p : E×E=>c • (M p.1 p.2,Q₀-Q p.1)
    ‖fderiv ℝ V z‖≤c*(m+dm*‖z‖+L) := by
  intro V
  have hm0 := (norm_nonneg _).trans (hm z.1)
  have hdm0 := (norm_nonneg _).trans (hdm z.1)
  let A := ContinuousLinearMap.fst ℝ E E
  let B := ContinuousLinearMap.snd ℝ E E
  have h1 := ((hM z.1).hasFDerivAt.comp z A.hasFDerivAt).clm_apply B.hasFDerivAt
  have h2 := (hasFDerivAt_const (x:=z) Q₀).sub ((hQ z.1).hasFDerivAt.comp z A.hasFDerivAt)
  have hd := ((h1.prodMk h2).const_smul c).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : fderiv ℝ V z v = c • (M z.1 v.2+(fderiv ℝ M z.1 v.1) z.2,-(fderiv ℝ Q z.1 v.1)) := by
    change (fderiv ℝ (fun p : E×E=>c • (M p.1 p.2,Q₀-Q p.1)) z) v=_
    rw [show fderiv ℝ (fun p : E×E=>c • (M p.1 p.2,Q₀-Q p.1)) z=_ from hd]
    simp [A,B]
  rw [he,norm_smul,Real.norm_of_nonneg hc,Prod.norm_def, norm_neg,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have hmv := ((M z.1).le_opNorm v.2).trans (mul_le_mul (hm _) (norm_snd_le v) (norm_nonneg _) hm0)
  have hdmv := ((fderiv ℝ M z.1).le_opNorm v.1).trans (mul_le_mul (hdm _) (norm_fst_le v) (norm_nonneg _) hdm0)
  have hva := ((fderiv ℝ M z.1 v.1).le_opNorm z.2).trans (mul_le_mul hdmv (norm_snd_le z) (norm_nonneg _) (by positivity))
  have hq := ((fderiv ℝ Q z.1).le_opNorm v.1).trans (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hL) (norm_fst_le v) (norm_nonneg _) L.coe_nonneg)
  apply max_le
  · exact (norm_add_le _ _).trans ((add_le_add hmv hva).trans (by nlinarith only [mul_nonneg L.coe_nonneg (norm_nonneg v)]))
  · exact hq.trans (by nlinarith only [mul_nonneg (add_nonneg hm0 (mul_nonneg hdm0 (norm_nonneg z))) (norm_nonneg v)])

/-- The four terms of D_VΔ reduce to first and second native jets at one
point. The quadratic growth price is enough for all fixed-order Gaussian
moments and does not involve the absolute size of dotΦ at that center. -/
theorem directional (Φ dΦ : E→H) (V : E→E) (hΦ : ContDiff ℝ 2 Φ)
    (hdΦ : Differentiable ℝ dΦ) (hV : Differentiable ℝ V) (z : E)
    (P₁ P₂ Pv A B : ℝ) (h1 : ‖fderiv ℝ Φ z‖≤P₁) (h2 : ‖fderiv ℝ (fderiv ℝ Φ) z‖≤P₂)
    (hv : ‖fderiv ℝ dΦ z‖≤Pv) (ha : ‖V z‖≤A*(1+‖z‖)) (hb : ‖fderiv ℝ V z‖≤B*(1+‖z‖)) :
    let Δ := fun a=>dΦ a-fderiv ℝ Φ a (V a)
    ‖fderiv ℝ Δ z (V z)‖ ≤ (Pv*A+P₁*B*A+P₂*A^2)*(1+‖z‖)^2 := by
  intro Δ
  let U := V z
  let T := fderiv ℝ Φ
  let R := 1+‖z‖
  have hR : 1≤R := by dsimp [R];linarith [norm_nonneg z]
  have hR' : 0<R := lt_of_lt_of_le zero_lt_one hR
  have hA : 0≤A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ha) hR'
  have hB : 0≤B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) hR'
  have h1' := (norm_nonneg _).trans h1
  have h2' := (norm_nonneg _).trans h2
  have hv' := (norm_nonneg _).trans hv
  have hT : Differentiable ℝ T := (hΦ.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero
  have h0 := ((hdΦ z).hasFDerivAt.sub ((hT z).hasFDerivAt.clm_apply (hV z).hasFDerivAt)).fderiv
  have he : fderiv ℝ Δ z U = fderiv ℝ dΦ z U-(T z (fderiv ℝ V z U)+(fderiv ℝ T z U) U) := by
    rw [show fderiv ℝ Δ z=_ from h0];rfl
  rw [he]
  have hx := ((fderiv ℝ dΦ z).le_opNorm U).trans (mul_le_mul hv ha (norm_nonneg _) hv')
  have hy := ((fderiv ℝ V z).le_opNorm U).trans (mul_le_mul hb ha (norm_nonneg _) (by positivity))
  have hy' := ((T z).le_opNorm _).trans (mul_le_mul h1 hy (norm_nonneg _) h1')
  have hw := ((fderiv ℝ T z).le_opNorm U).trans (mul_le_mul h2 ha (norm_nonneg _) h2')
  have hw' := ((fderiv ℝ T z U).le_opNorm U).trans (mul_le_mul hw ha (norm_nonneg _) (by positivity))
  apply (norm_sub_le _ _).trans
  apply (add_le_add le_rfl (norm_add_le _ _)).trans
  apply (add_le_add hx (add_le_add hy' hw')).trans
  change Pv*(A*R)+(P₁*(B*R*(A*R))+(P₂*(A*R))*(A*R))≤(Pv*A+P₁*B*A+P₂*A^2)*R^2
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hv' hA) hR'.le) (sub_nonneg.mpr hR)]
#print axioms skew_derivative
#print axioms directional
end
end ColdStartV13.VisitFreshGrowthJets
