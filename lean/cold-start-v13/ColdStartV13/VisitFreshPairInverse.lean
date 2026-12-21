import ColdStartV13.VisitFreshChartPrices
import ColdStartV13.VisitFreshPairHessian
namespace ColdStartV13.VisitFreshPairInverse
open Set MeasureTheory Real
open scoped ContDiff NNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem uniform_fibre_lipschitz (e : X→E≃E) (c : X×E→E)
    (he : ∀ x z,e x z=z+c (x,z)) (hc : Differentiable ℝ c)
    (h : ∀ p,‖fderiv ℝ c p‖≤1/2) (x : X) :
    LipschitzWith 2 (e x) ∧ LipschitzWith 2 (e x).symm := by
  have hl : LipschitzWith (1/2:NNReal) c :=
    lipschitzWith_of_nnnorm_fderiv_le hc (fun p=>by exact_mod_cast h p)
  have h0 (u v : E) : ‖c (x,u)-c (x,v)‖≤(1/2)*‖u-v‖ := by
    have hb := hl.dist_le_mul (x,u) (x,v)
    rw [dist_prod_same_left] at hb
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hb
  have h1 (u v : E) : e x u - e x v = (u-v)+(c (x,u)-c (x,v)) := by rw [he,he];abel
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm,h1]
    exact (norm_add_le _ _).trans (by have hh := h0 u v;change _≤2*‖u-v‖;linarith [norm_nonneg (u-v)])
  · apply LipschitzWith.of_dist_le_mul
    intro y z
    let u := (e x).symm y
    let v := (e x).symm z
    have h2 : u-v=(y-z)-(c (x,u)-c (x,v)) := by
      rw [← show e x u-e x v=y-z by simp [u,v],h1];abel
    change dist u v ≤ (2:ℝ)*dist y z
    rw [dist_eq_norm,dist_eq_norm]
    have hh := norm_sub_le (y-z) (c (x,u)-c (x,v))
    rw [←h2] at hh
    linarith only [hh,h0 u v]

theorem tapeJacobian_C2 (ψ : X×E→E) (h : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 2 (fun q : X×E => fderiv ℝ (fun u=>ψ (q.1,u)) q.2) := by
  let I := ContinuousLinearMap.inr ℝ X E
  let J := (ContinuousLinearMap.compL ℝ E (X×E) E).flip I
  have he : (fun q : X×E => fderiv ℝ (fun u=>ψ (q.1,u)) q.2) = J ∘ fderiv ℝ ψ := by
    funext z
    have hi : HasFDerivAt (fun u : E=>(z.1,u)) I z.2 := (hasFDerivAt_const (x:=z.2) z.1).prodMk (hasFDerivAt_id _)
    exact ((h.differentiable (by norm_num : (3:ℕ∞ω)≠0) z).hasFDerivAt.comp z.2 hi).fderiv
  rw [he]
  exact J.contDiff.comp (h.fderiv_right (m:=2) (by norm_num))
#print axioms uniform_fibre_lipschitz
#print axioms tapeJacobian_C2
end
end ColdStartV13.VisitFreshPairInverse