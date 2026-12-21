import ColdStartV13.VisitStackAllLogJacobian
import ColdStartV13.VisitStackExponentialDensityJet

namespace ColdStartV13.VisitStackPolynomialLogTransport
open Real ContinuousLinearMap
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitStackAllLogJacobian
open ColdStartV13.VisitStackExponentialDensityJet ColdStartV13.VisitStackJacobianEnvelope
open scoped ContDiff NNReal
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def PolyJets (g : X→ℝ) (n m : ℕ) : Prop :=
  ∃ C : ℝ,1≤C ∧ ∀ j,1≤j→j≤n→∀ x,‖iteratedFDeriv ℝ j g x‖≤C*(1+‖x‖)^m

theorem poly_comp (g : Y→ℝ) (T : X→Y) {n m : ℕ}
    (hg : ContDiff ℝ ω g) (hT : ContDiff ℝ ω T)
    (hJ : PolyJets g n m) (hb : Bounded T n) {K : NNReal} (hL : LipschitzWith K T) :
    PolyJets (g ∘ T) n m := by
  obtain ⟨A,hA,hA'⟩ := hJ
  obtain ⟨B,hB,hB'⟩ := hb
  let P := 1+‖T 0‖+(K:ℝ)
  have hP : 1≤P := by dsimp [P]; linarith [norm_nonneg (T 0),K.coe_nonneg]
  let C := (n.factorial:ℝ)*A*P^m*B^n
  have hC : 1≤C := by
    dsimp [C]
    have hn : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hA) (one_le_pow₀ hP))
      (one_le_pow₀ hB)
  refine ⟨C,hC,?_⟩
  intro j hj hjn x
  let Q := (1+‖x‖)^m
  have hG : 1+‖T x‖≤P*(1+‖x‖) := by
    have h₁ := hL.dist_le_mul x 0
    rw [dist_eq_norm,dist_zero_right] at h₁
    have h₂ := (norm_le_norm_sub_add (T x) (T 0)).trans (add_le_add h₁ le_rfl)
    dsimp [P]
    nlinarith [mul_nonneg (norm_nonneg (T 0)) (norm_nonneg x),
      norm_nonneg x,show 0≤(K:ℝ) from K.coe_nonneg]
  let f := g-(fun _=>g (T x))
  have hf : ContDiff ℝ ω f := hg.sub contDiff_const
  have hE : f ∘ T = (g ∘ T)-(fun _=>g (T x)) := rfl
  rw [←positive_sub_const (g ∘ T) (hg.comp hT) (g (T x)) (show 0<j by omega),←hE]
  have hF (i : ℕ) (hi : i≤j) : ‖iteratedFDeriv ℝ i f (T x)‖≤A*P^m*Q := by
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      change ‖g (T x)-g (T x)‖≤A*P^m*Q
      rw [sub_self,norm_zero]
      dsimp [Q]
      positivity
    | succ i =>
      dsimp only [f]
      rw [positive_sub_const g hg (g (T x)) (Nat.succ_pos i)]
      refine (hA' (i+1) (by omega) (by omega) (T x)).trans ?_
      rw [mul_assoc,←mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hG m) (by linarith)
  have hD (i : ℕ) (hi : 1 ≤ i) (hij : i≤j) : ‖iteratedFDeriv ℝ i T x‖≤B^i :=
    (hB' i hi (hij.trans hjn) x).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi)
  have hm := norm_iteratedFDeriv_comp_le hf hT (by simp : (j:ℕ∞ω)≤ω) x hF hD
  have hfac : (j.factorial:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hjn
  have hQ : 0≤Q := by dsimp [Q];positivity
  exact hm.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right hfac (by positivity : 0≤A*P^m*Q))
    (pow_le_pow_right₀ hB hjn) (by positivity) (by positivity)).trans_eq (by dsimp [C,Q];ring))

theorem poly_add (f g : X→ℝ) {n m : ℕ} (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g)
    (hF : PolyJets f n m) (hG : Bounded g n) : PolyJets (f+g) n m := by
  obtain ⟨A,hA,hF'⟩ := hF
  obtain ⟨B,hB,hG'⟩ := hG
  refine ⟨A+B,by linarith,?_⟩
  intro j hj hjn x
  rw [iteratedFDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp))]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  have h₁ : 1≤(1+‖x‖)^m := one_le_pow₀ (by linarith [norm_nonneg x])
  exact add_le_add (hF' j hj hjn x)
    ((hG' j hj hjn x).trans (le_mul_of_one_le_right (by linarith) h₁))

/-- Power growth for the exact density of the genuine inverse chart
and its native Jacobian, before marginalizing any raw coordinate. -/
theorem chart_density_ratio {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (g : S→ℝ) (hg : ContDiff ℝ ω g)
    (e : S≃S) (hF : ContDiff ℝ ω e) (hI : ContDiff ℝ ω e.symm)
    {Kf Ki : NNReal} (hLf : LipschitzWith Kf e) (hLi : LipschitzWith Ki e.symm)
    {n m : ℕ} (hP : PolyJets g n m) (hBi : Bounded e.symm (n+1)) :
    let f := fun y=>|(fderiv ℝ e.symm y).det| *exp (g (e.symm y))
    ContDiff ℝ ω f ∧ ∃ C≥1,∀ x,‖iteratedFDeriv ℝ n f x‖≤C*(1+‖x‖)^(m*n)*f x := by
  intro f
  let J := fun y : S=>Real.log |(fderiv ℝ e.symm y).det|
  have hDn : Bounded e.symm n := by
    obtain ⟨C,hC,hJ⟩ := hBi
    exact ⟨C,hC,fun j hj hjn=>hJ j hj (by omega)⟩
  obtain ⟨hJ,hJB⟩ := native_log_jacobian e hF hI hLf hLi hBi
  have hG := hg.comp hI
  obtain ⟨C,hC,hc⟩ := poly_add (g ∘ e.symm) J hG hJ (poly_comp g e.symm hg hI hP hDn hLi) hJB
  have hZ (y : S) : 0 < |(fderiv ℝ e.symm y).det| := by
    obtain ⟨_,l,a,b,hl,ha,hb,hdet,_⟩ := inverse_absdet_bounds e
      (hF.of_le (by simp)) (hI.of_le (by simp)) hLf hLi
    exact hl.trans_le (hdet y).1
  have hE : f=fun y=>exp (((g ∘ e.symm)+J) y) := by
    funext y
    change _=exp (g (e.symm y)+J y)
    rw [exp_add,show exp (J y)=|(fderiv ℝ e.symm y).det| from exp_log (hZ y),mul_comm]
  rw [hE]
  refine ⟨(hG.add hJ).exp,(n.factorial:ℝ)*C^n,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ hC)
  · intro x
    exact exp_ratio ((g ∘ e.symm)+J) (hG.add hJ) hC hc x

#print axioms chart_density_ratio
end
end ColdStartV13.VisitStackPolynomialLogTransport
