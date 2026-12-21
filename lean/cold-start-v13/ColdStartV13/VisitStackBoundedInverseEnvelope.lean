import ColdStartV13.VisitStackCompactInverseJets

namespace ColdStartV13.VisitStackBoundedInverseEnvelope
open Set ContinuousLinearMap
open ColdStartV13.VisitStackFiniteJetEnvelope
open ColdStartV13.VisitStackCompactInverseJets
open scoped ContDiff
noncomputable section
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [FiniteDimensional ℝ S]
local notation "Op" => S→L[ℝ]S

/-- A native operator-valued function landing in the near-identity
ball inherits a finite derivative envelope after inversion. The
chain estimate works on the actual open invertible neighborhood,
not a made-up extension across singular matrices. -/
theorem inverse_comp (F : S→Op) {n : ℕ} (hF : ContDiff ℝ ω F) (hB : Bounded F n)
    (hs : ∀ x,F x∈Metric.closedBall (1:Op) (1/2)) :
    Bounded (Ring.inverse ∘ F) n := by
  obtain ⟨D,hD,hBD⟩ := hB
  choose C hC hBC using (fun k : ℕ=>bounded_inverse_jet (S:=S) k)
  let A := ∑ j ∈ Finset.range (n+1), C j
  have hA (j : ℕ) (hj : j≤n) : C j≤A :=
    Finset.single_le_sum (f:=C) (fun i _=>zero_le_one.trans (hC i)) (by simp;omega)
  have hA1 : 1≤A := (hC 0).trans (hA 0 (Nat.zero_le _))
  have hF₀ : Set.range F ⊆ Metric.ball (1:Op) (3/4) := by
    rintro _ ⟨x,rfl⟩
    change dist (F x) 1 < 3/4
    exact (show dist (F x) 1≤1/2 from hs x).trans_lt (by norm_num)
  let C₀ := (n.factorial:ℝ)*A*D^n
  have hfac : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hC₀ : 1≤C₀ := by
    dsimp [C₀]
    exact (one_le_mul_of_one_le_of_one_le hfac hA1).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD))
  refine ⟨C₀,hC₀,?_⟩
  intro k hk hk' x
  have hC' (j : ℕ) (hj : j≤k) :
      ‖iteratedFDerivWithin ℝ j (Ring.inverse:Op→Op) (Metric.ball (1:Op) (3/4)) (F x)‖≤A := by
    have hx := hF₀ (mem_range_self x)
    rw [(iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball) hx]
    exact (hBC j (F x) (hs x)).trans (hA j (hj.trans hk'))
  have hD' (j : ℕ) (hj : 1≤j) (hj' : j≤k) :
      ‖iteratedFDeriv ℝ j F x‖≤D^j :=
    (hBD j hj (hj'.trans hk') x).trans (by simpa only [pow_one] using pow_le_pow_right₀ hD hj)
  have h := norm_iteratedFDeriv_comp_le' hF₀ Metric.isOpen_ball.uniqueDiffOn
    inverse_contDiff_ball hF (by simp : (k:ℕ∞ω)≤ω) x hC' hD'
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk') (by linarith))
    (pow_le_pow_right₀ hD hk') (by positivity) (by positivity))

/-- Once the original chart and its exact inverse are analytic,
the global derivative envelopes of the latter follow inductively
from the original displacement envelopes and the compact operator
inverse lemma. No density or score growth assumption is made here. -/
theorem analytic_inverse_bounded (P : S→S) (hP : ContDiff ℝ ω P)
    (e : S≃S) (he : ∀ x,e x=x+P x) (hI : ContDiff ℝ ω e.symm)
    (hsmall : ∀ x,‖fderiv ℝ P x‖≤1/2) {n : ℕ} (hB : Bounded P n) :
    Bounded e.symm n := by
  let f := fun x : S=>x+P x
  have hf : ContDiff ℝ ω f := contDiff_id.add hP
  have he' : (e:S→S)=f := funext he
  have hForm : fderiv ℝ e.symm = Ring.inverse ∘ (fderiv ℝ f ∘ e.symm) := by
    funext y
    have e₀ := actual_inverse_fderiv e P he (hP.differentiable (by simp)) (hI.differentiable (by simp)) hsmall y
    have hf₀ := ((hasFDerivAt_id (e.symm y)).add ((hP.differentiable (by simp) (e.symm y)).hasFDerivAt)).fderiv
    change fderiv ℝ f (e.symm y)=_ at hf₀
    change fderiv ℝ e.symm y=Ring.inverse (fderiv ℝ f (e.symm y))
    rw [hf₀]
    exact e₀
  have hrange (y : S) : fderiv ℝ f (e.symm y)∈Metric.closedBall (1:Op) (1/2) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hf₀ := ((hasFDerivAt_id (e.symm y)).add ((hP.differentiable (by simp) (e.symm y)).hasFDerivAt)).fderiv
    change fderiv ℝ f (e.symm y)=_ at hf₀
    rw [hf₀]
    change ‖ContinuousLinearMap.id ℝ S+fderiv ℝ P (e.symm y)-ContinuousLinearMap.id ℝ S‖≤1/2
    rw [add_sub_cancel_left]
    exact hsmall _
  obtain ⟨C₀,hC₀,h₀⟩ := bounded_inverse_jet (S:=S) 0
  have hone (y : S) : ‖iteratedFDeriv ℝ 1 e.symm y‖≤C₀ := by
    rw [←norm_iteratedFDeriv_fderiv (n:=0),hForm,norm_iteratedFDeriv_zero]
    have := h₀ _ (hrange y)
    rwa [norm_iteratedFDeriv_zero] at this
  have hstep : ∀ k≤n,Bounded e.symm k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨1,le_refl _,fun k hk hk' _=>by omega⟩
    | succ k ih =>
      intro hk
      have hg := ih (by omega)
      obtain ⟨C,hC,hB⟩ := hB
      have hfB : Bounded f (k+1) := ⟨1+C,by linarith,fun j hj hj' y=>by
        have h := hB j hj (hj'.trans hk) y
        change ‖iteratedFDeriv ℝ j ((fun x : S=>x)+P) y‖≤_
        change ‖iteratedFDeriv ℝ j ((id:S→S)+P) y‖≤1+C
        rw [iteratedFDeriv_add (show ContDiff ℝ j (id:S→S) from contDiff_id) (hP.of_le (by simp))]
        refine (norm_add_le _ _).trans ?_
        have hi : ‖iteratedFDeriv ℝ j (fun x : S=>x) y‖≤1 := by
          rcases eq_or_lt_of_le hj with h₁|h₁
          · subst j
            rw [norm_iteratedFDeriv_one]
            change ‖fderiv ℝ (id:S→S) y‖≤1
            rw [fderiv_id]
            exact norm_id_le
          · change ‖iteratedFDeriv ℝ j (id:S→S) y‖≤1
            obtain ⟨i,rfl⟩ : ∃ i : ℕ, j=i+2 := ⟨j-2,by omega⟩
            rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
              show fderiv ℝ (id:S→S)=(fun _=>ContinuousLinearMap.id ℝ S) from funext (fun _=>fderiv_id),
              iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
            norm_num
        exact add_le_add hi h⟩
      have hFD := VisitStackFiniteJetEnvelope.fderiv hfB
      have hComp := VisitStackFiniteJetEnvelope.comp (fderiv ℝ f) e.symm (hf.fderiv_right (by simp)) hI hFD hg
      have hK := inverse_comp (fderiv ℝ f ∘ e.symm) ((hf.fderiv_right (by simp)).comp hI) hComp hrange
      rw [←hForm] at hK
      obtain ⟨D,hD,hK⟩ := hK
      refine ⟨max C₀ D,(hC₀.trans (le_max_left _ _)),?_⟩
      intro j hj hj' y
      cases j with
      | zero => omega
      | succ j =>
        rcases Nat.eq_zero_or_pos j with rfl|hp
        · exact (hone y).trans (le_max_left _ _)
        · rw [←norm_iteratedFDeriv_fderiv (n:=j)]
          exact (hK j (by omega) (by omega) y).trans (le_max_right _ _)
  exact hstep n le_rfl

#print axioms inverse_comp
#print axioms analytic_inverse_bounded
end
end ColdStartV13.VisitStackBoundedInverseEnvelope
