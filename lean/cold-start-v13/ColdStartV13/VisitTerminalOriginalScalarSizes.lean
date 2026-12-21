import ColdStartV13.Precision
import ColdStartV13.VisitMatrixEntropyEndpoints
namespace ColdStartV13.VisitTerminalOriginalScalarSizes
open Real
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
noncomputable section
set_option maxHeartbeats 500000

/-- Literal selected finite dimension and normalized smoothness fit the exact
terminal mixed bound's analytic constants. No independent parameter
increase beyond manuscript selection. -/
theorem actual {A d:ℕ}{ε:ℝ}(hA:90≤A)(hd:0<d):
    let s:=Precision.depthExponent A (Precision.size d ε)
    let K:=2^s
    let L:=Precision.bits A K s
    1≤L ∧ 0<dimension (Fin d) ∧ log (dimension (Fin d))≤L ∧
      0<Precision.a A K ∧ Precision.a A K≤1:=by
  intro s K L
  have hfit:=Precision.selected_fit A (Precision.size d ε)
  have hKA:A^2≤K:=hfit.1
  have hK:16≤K:=by have h:=Nat.pow_le_pow_left hA 2;omega
  have hK₁:1≤K:=by omega
  have hs:4≤s:=Precision.exponent_ge_four hK rfl
  have hL:1≤L:=by
    change 0< K^2*(s*A)
    exact Nat.mul_pos (pow_pos (show 0<K by omega) _) (Nat.mul_pos (by omega) (by omega))
  have dR:(0:ℝ)<d:=by exact_mod_cast hd
  have dim:dimension (Fin d)=(d:ℝ):=by simp [dimension]
  have dW:(d:ℝ)≤Precision.W K:=
    ((le_max_left (d:ℝ) ε⁻¹).trans (le_max_left _ 16)).trans hfit.2
  have eqK:(K:ℝ)=(2:ℝ)^s:=by exact_mod_cast (show K=2^s from rfl)
  have log2:log (2:ℝ)≤1:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h ⊢
    exact h
  have aR:(1:ℝ)≤A:=by exact_mod_cast (show 1≤A by omega)
  have hlog:log (d:ℝ)≤(L:ℝ):=by
    calc
      _≤log (Precision.W K):=Real.log_le_log dR dW
      _=((K:ℝ)^2*(s:ℝ))*log (2:ℝ):=by
        unfold Precision.W
        rw [log_pow]
        push_cast
        have hKlog:log (K:ℝ)=(s:ℝ)*log 2:=by rw [eqK,log_pow]
        rw [hKlog]
        ring
      _≤((K:ℝ)^2*(s:ℝ))*(A:ℝ):=mul_le_mul_of_nonneg_left (log2.trans aR) (by positivity)
      _=_:=by dsimp [L,Precision.bits];push_cast;ring
  have nR:(1:ℝ)≤(Precision.n A K:ℝ):=by unfold Precision.n Precision.M₀;push_cast;exact one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hK₁))
  have qR:Precision.q A K≤1:=by
    unfold Precision.q
    exact (inv_le_one₀ (by positivity)).2 (one_le_pow₀ nR)
  refine ⟨hL,by rw [dim];exact dR,by rw [dim];exact hlog,Precision.a_pos hK₁,?_⟩
  unfold Precision.a
  exact pow_le_one₀ (Precision.q_pos hK₁).le qR
end
end ColdStartV13.VisitTerminalOriginalScalarSizes
#print axioms ColdStartV13.VisitTerminalOriginalScalarSizes.actual
