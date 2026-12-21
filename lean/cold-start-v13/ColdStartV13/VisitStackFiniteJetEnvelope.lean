import ColdStartV13.VisitStackAnalyticNearIdentity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Banach

namespace ColdStartV13.VisitStackFiniteJetEnvelope
open Set ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Uniform derivative bounds of positive order; the coordinate
map itself need not be bounded on the original Gaussian fibre. -/
def Bounded (f : X→Y) (n : ℕ) : Prop :=
  ∃ C : ℝ,1≤C ∧ ∀ k,1≤k→k≤n→∀ x,‖iteratedFDeriv ℝ k f x‖≤C

theorem positive_sub_const (f : X→Y) (hf : ContDiff ℝ ω f) (c : Y) {n : ℕ} (hn : 0<n) :
    iteratedFDeriv ℝ n (f-fun _=>c)=iteratedFDeriv ℝ n f := by
  rw [iteratedFDeriv_sub (hf.of_le (by simp)) contDiff_const,iteratedFDeriv_const_of_ne hn.ne',sub_zero]

/-- Finite Faà di Bruno bounds do not require the function values of
an unbounded coordinate chart: subtract the value at the exact test
point and use only positive-order jets. -/
theorem comp (g : Y→Z) (f : X→Y) {n : ℕ} (hg : ContDiff ℝ ω g) (hf : ContDiff ℝ ω f)
    (hG : Bounded g n) (hF : Bounded f n) :
    Bounded (g ∘ f) n := by
  obtain ⟨A,hA,hG⟩ := hG
  obtain ⟨B,hB,hF⟩ := hF
  let C := (n.factorial:ℝ)*A*B^n
  have hfac : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hpow : 1≤B^n := one_le_pow₀ hB
  have hC : 1≤C := by
    dsimp [C]
    exact (one_le_mul_of_one_le_of_one_le hfac hA).trans (le_mul_of_one_le_right (by positivity) hpow)
  refine ⟨C,hC,?_⟩
  intro k hk hk' x
  let h := g-fun _=>g (f x)
  have hh : ContDiff ℝ ω h := hg.sub contDiff_const
  have he : h ∘ f = (g ∘ f)-fun _=>g (f x) := rfl
  have hEq := positive_sub_const (g ∘ f) (hg.comp hf) (g (f x)) (show 0<k by omega)
  rw [←hEq,←he]
  have hBound (j : ℕ) (hj : j≤k) : ‖iteratedFDeriv ℝ j h (f x)‖≤A := by
    rcases j with _|j
    · rw [norm_iteratedFDeriv_zero]
      change ‖g (f x)-g (f x)‖≤A
      rw [sub_self,norm_zero]
      linarith
    · exact (congrArg (fun D=>‖D (f x)‖) (positive_sub_const g hg (g (f x)) (Nat.succ_pos j))).le.trans
        (hG (j+1) (by omega) (by omega) (f x))
  have hPow (j : ℕ) (hj : 1≤j) (hj' : j≤k) :
      ‖iteratedFDeriv ℝ j f x‖≤B^j :=
    (hF j hj (hj'.trans hk') x).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hj)
  have h := norm_iteratedFDeriv_comp_le hh hf (by simp : (k:ℕ∞ω)≤ω) x hBound hPow
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk') (by linarith))
    (pow_le_pow_right₀ hB hk') (by positivity) (by positivity))

theorem fderiv {f : X→Y} {k : ℕ} (h : Bounded f (k+1)) :
    Bounded (fderiv ℝ f) k := by
  obtain ⟨C,hC,hB⟩ := h
  refine ⟨C,hC,?_⟩
  intro n hn hn' x
  rw [norm_iteratedFDeriv_fderiv]
  exact hB (n+1) (by omega) (by omega) x

#print axioms comp
#print axioms fderiv
end
end ColdStartV13.VisitStackFiniteJetEnvelope
