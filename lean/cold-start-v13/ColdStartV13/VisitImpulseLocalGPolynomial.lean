import ColdStartV13.VisitCoefficientAllClockRows
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Polynomial certificates for the actual local spare clock, §6.5.
The local rule is Clenshaw–Curtis, not the initial Fejér rule. -/
namespace ColdStartV13.VisitImpulseLocalGPolynomial
open Set Finset MeasureTheory Polynomial
open scoped Polynomial
open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureError
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitCoefficientAllClockRows ColdStartV13.LocalResidualNodes
noncomputable section

def modeP (j:ℕ):ℝ[X]:=
  (Polynomial.Chebyshev.T ℝ (j:ℤ)).comp (Polynomial.C 1-Polynomial.C 2*Polynomial.X)

theorem mode_nat (j:ℕ):(modeP j).natDegree≤j:=by
  have hf : (Polynomial.C (1:ℝ)-Polynomial.C 2*Polynomial.X).natDegree≤1:=by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le ..).trans (by simp)
  unfold modeP
  calc
    _≤(Polynomial.Chebyshev.T ℝ (j:ℤ)).natDegree*
        (Polynomial.C (1:ℝ)-Polynomial.C 2*Polynomial.X).natDegree:=natDegree_comp_le
    _≤j:=by rw [Polynomial.Chebyshev.natDegree_T,Int.natAbs_natCast]
            exact (Nat.mul_le_mul_left j hf).trans_eq (Nat.mul_one _)

theorem mode_eval (j:ℕ) (u:ℝ):(modeP j).eval u=mode j u:=by
  simp [modeP,mode,eval_comp]

def primitive (P:ℝ[X]):ℝ[X]:=
  ∑ j∈range (P.natDegree+1),Polynomial.C (P.coeff j/(j+1:ℝ))*Polynomial.X^(j+1)

theorem primitive_nat (P:ℝ[X]):(primitive P).natDegree≤P.natDegree+1:=by
  unfold primitive
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem primitive_eval (P:ℝ[X]) (u:ℝ):(primitive P).eval u=∫v in (0:ℝ)..u,P.eval v:=by
  simp_rw [Polynomial.eval_eq_sum_range (p:=P)]
  rw [intervalIntegral.integral_finsetSum]
  · unfold primitive
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    ring
  · intro j _
    exact (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _

def basis (dot:Bool) (j:ℕ):ℝ[X]:=if dot then modeP j else primitive (modeP j)

theorem basis_nat (dot:Bool) (j:ℕ):(basis dot j).natDegree≤j+1:=by
  cases dot
  · exact (primitive_nat (modeP j)).trans (Nat.succ_le_succ (mode_nat j))
  · exact (mode_nat j).trans (Nat.le_succ _)

def readP (N:ℕ) (dot:Bool) (i:Index N):ℝ[X]:=
  ∑ j∈range (N+1),Polynomial.C ((2*endpointFactor N j/(N:ℝ))*
      (endpointFactor N i*Real.cos ((j:ℝ)*angle N i))) * basis dot j

theorem read_nat (N:ℕ) (dot:Bool) (i:Index N):(readP N dot i).natDegree≤N+1:=by
  unfold readP
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans <| (basis_nat dot j).trans
    (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem read_eval (N:ℕ) (dot:Bool) (i:Index N) (u:ℝ):
    (readP N dot i).eval u=if dot then value N u i else integ N (fun _=>1) u i:=by
  have hp(k:ℕ):(primitive (modeP k)).eval u=moments (fun _=>1) u k:=by
    rw [primitive_eval]
    simp only [mode_eval,moments,one_mul]
  cases dot <;> simp only [readP,basis,ite_true,Bool.false_eq_true,ite_false,eval_finsetSum,eval_mul,eval_C,
    hp,mode_eval,value,integ,readRow,datumWeight] <;>
    apply sum_congr rfl <;> intro j _ <;> ring

def spareCoef (p:ℕ) (j:Cube p):ℝ:=
  (1/2:ℝ)*(value (2^p) 0 j.2.1-value (2^p) 1 j.2.1)*value (2^p) (1/2) j.2.2

def spareP (p:ℕ) (dot:Bool) (j:Cube p):ℝ[X]:=
  Polynomial.C (spareCoef p j)*readP ((2^p)^2) dot j.1

theorem spare_nat (p:ℕ) (dot:Bool) (j:Cube p):
    (spareP p dot j).natDegree≤((2^p)^2)+1:=
  (natDegree_C_mul_le _ _).trans (read_nat _ dot j.1)

theorem spare_eval (p:ℕ) (dot:Bool) (u:ℝ) (j:Cube p):
    (spareP p dot j).eval u=coeff p 0 0 0 u dot true true j:=by
  rw [spareP,eval_mul,eval_C,read_eval]
  cases dot
  · let N:ℕ:=(2^p)^2
    let m:ℕ:=2^p
    change spareCoef p j * integ N (fun _=>1) u j.1 =
      (1/2:ℝ)*(tensor p (integ N (fun _=>1) u) (value m 0) (value m (1/2)) j-
        tensor p (integ N (fun _=>1) u) (value m 1) (value m (1/2)) j)
    unfold spareCoef tensor
    ring
  · change spareCoef p j * value ((2^p)^2) u j.1 = (1/2:ℝ)*gRate p u j
    unfold spareCoef gRate tensor
    ring

/-- Literal scheduled Clenshaw–Curtis weights, with both endpoints. -/
def localRule {E:Type*} [AddCommMonoid E] [SMul ℝ E] (p:ℕ) (v:ℝ→E):E:=
  ∑ j:Clock p,clenshawCurtis (gridN p) j • v (node ((2^p)^2) j)

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem localRule_poly (p:ℕ) (hp:1≤p) {I:Type*} (s:Finset I) (P:I→ℝ[X]) (a:I→E)
    (h:∀ j∈s,(P j).natDegree≤(2^p)^2+1):
    localRule p (polyFamily s P a)=∫t in (0:ℝ)..1,polyFamily s P a t:=by
  have hdeg:∀j∈s,(P j).natDegree≤order (gridN p)+1:=by
    simpa only [order_gridN p hp] using h
  have he:=clenshawCurtis_polyFamily_exact (n:=gridN p) s P a hdeg
  unfold vectorRule at he
  unfold localRule
  rw [Fin.sum_univ_eq_sum_range
    (fun j:ℕ=>clenshawCurtis (gridN p) j • polyFamily s P a (node ((2^p)^2) j))]
  simpa only [clenshawCurtis,order_gridN p hp] using he

end
end ColdStartV13.VisitImpulseLocalGPolynomial
#print axioms ColdStartV13.VisitImpulseLocalGPolynomial.spare_eval
#print axioms ColdStartV13.VisitImpulseLocalGPolynomial.spare_nat
#print axioms ColdStartV13.VisitImpulseLocalGPolynomial.localRule_poly
