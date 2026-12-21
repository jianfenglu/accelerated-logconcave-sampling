import ColdStartV13.V13SignedAngularGeometryCoreBundle
open Set Finset
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularGradTape

namespace ColdStartV13.SignedAngularOutsideScore
noncomputable section
variable {X R I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing R] [NormedAlgebra ℝ R] [Fintype I] [Fintype J]

/-- Pointwise evaluation in the exact smooth-function subring. -/
def evalAt (chartDomain : Set X) (p:X) : field (R:=R) chartDomain →+* R where
  toFun:=fun F=>F.val p
  map_zero':=rfl
  map_one':=rfl
  map_add':=fun _ _=>rfl
  map_mul':=fun _ _=>rfl

omit [Fintype I] [Fintype J] in
theorem deriv_outside {chartDomain:Set X} (hS:IsOpen chartDomain) (u:X)
    (A:field (R:=R) chartDomain) (p:X) (hp:p∉chartDomain):
    (D (R:=R) hS u A).val p=0:=by
  change dirField chartDomain u A.val p=0
  exact ite_eq_right hp

/-- The actual outer spatial derivative of every rank-one Gaussian
term is zero off its chart, because the native D operator uses zero
there. No extension of the original force is asserted or required. -/
theorem grad_outside {chartDomain:Set X} (hS:IsOpen chartDomain)
    (p:X) (hp:p∉chartDomain) (scale:field (R:=R) chartDomain)
    (dIn:I→X) (dOut:J→X) (score:I→field (R:=R) chartDomain)
    (col:I→J→field (R:=R) chartDomain) (U:field (R:=R) chartDomain):
    (gradDiv hS scale dIn dOut score col U).val p=0:=by
  let e:field (R:=R) chartDomain→+*R:=evalAt chartDomain p
  let T:I→J→field (R:=R) chartDomain:=
    fun i j=>D hS (dOut j) ((score i*U-D hS (dIn i) U)*col i j)
  have hD(i:I)(j:J):e (T i j)=0:=deriv_outside hS (dOut j) _ p hp
  have hIn(i:I):e (∑j:J,T i j)=∑j:J,e (T i j):=map_sum e (T i) Finset.univ
  have hOut:e (∑i:I,∑j:J,T i j)=∑i:I,e (∑j:J,T i j):=
    map_sum e (fun i:I=>∑j:J,T i j) Finset.univ
  have hSum:e (∑i:I,∑j:J,T i j)=0:=by
    rw [hOut]
    simp_rw [hIn,hD]
    simp
  have hG:gradDiv hS scale dIn dOut score col U=scale*∑i:I,∑j:J,T i j:=
    gradDiv_read hS scale dIn dOut score col U
  change e (gradDiv hS scale dIn dOut score col U)=0
  rw [hG,e.map_mul,hSum,mul_zero]

end
end ColdStartV13.SignedAngularOutsideScore
#print axioms ColdStartV13.SignedAngularOutsideScore.deriv_outside
#print axioms ColdStartV13.SignedAngularOutsideScore.grad_outside
