import ColdStartV13.VisitFreshFittedClock
import ColdStartV13.VisitGaussianZeroMismatch
namespace ColdStartV13.VisitCoefficientAllClockRows
open Set Finset MeasureTheory ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficients ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitGaussianInitialMismatch
noncomputable section
variable {d p:ℕ} {q ℓ r:ℝ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def coeff (p:ℕ) (q ℓ r u:ℝ) (dot b term:Bool) : Cube p→ℝ :=
  if dot then (if b then fun j=>(1/2:ℝ)*gRate p u j else wClockRate term p q ℓ r u)
  else if b then zeroRowG p u else if term then thetaW p r (1/2) (q^2) ℓ u 1 (1/2) else zeroRowW p q ℓ r u

def datum (dot b:Bool) (z:Z) : E := if dot then 0 else if b then z.2 else z.1
def native (T:Frame p q ℓ E) (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (dot b term:Bool) (z:Z) : E :=
  if dot then deriv (fun v=>clock b term T hr hr1 x v z) u else clock b term T hr hr1 x u z

theorem native_eq (T:Frame p q ℓ E) (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (dot b term:Bool) (z:Z) :
    native T hr hr1 x u dot b term z=datum dot b z+
       ∑j,coeff p q ℓ r u dot b term j • actualForce T hr hr1 (x,z) j := by
  cases dot
  · cases b <;> cases term <;>
      simp [native,datum,coeff,clock,coord,localClock,wClock,fittedC,fittedG,phi0_eq]
  · cases b
    · change deriv (fun v=>wClock term T hr hr1 x v (WithLp.toLp 2 z)) u=(0:E)+_
      rw [(actual_wClock_hasDerivAt term T hr hr1 x u (WithLp.toLp 2 z)).deriv,zero_add]
      rfl
    · change deriv (fun v=>fittedG T hr hr1 v (x,z)) u=(0:E)+_
      rw [(fittedG_hasDerivAt T hr hr1 u (x,z)).deriv,zero_add,smul_sum]
      simp only [coeff,ite_true,smul_smul]

theorem error (T:Frame p q ℓ E) (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (dot b term:Bool)
    (Q:Cube p→Z→E) (S:Z→E) (μ:Measure Z) :
    let w:=coeff p q ℓ r u dot b term
    let H:=fun j z=>actualForce T hr hr1 (x,z) j-Q j z
    let e:=fun z=>datum dot b z+(∑j,w j • Q j z)-S z
    let D:=fun z=>native T hr hr1 x u dot b term z-S z
    MemLp e 2 μ→(∀j,MemLp (H j) 2 μ)→
      MemLp D 2 μ ∧ rms μ D≤rms μ e+∑j,|w j| *rms μ (H j) := by
  intro w H e D me mh
  have eq z:D z=e z+∑j,w j • H j z:=by
    change native T hr hr1 x u dot b term z-S z=_
    rw [native_eq]
    simp only [e,H,w,smul_sub,sum_sub_distrib]
    abel
  have mD:=mem_linear μ w H e D mh me eq
  exact ⟨mD,linear_error μ w H mh e D me mD eq⟩
end
end ColdStartV13.VisitCoefficientAllClockRows
#print axioms ColdStartV13.VisitCoefficientAllClockRows.native_eq
#print axioms ColdStartV13.VisitCoefficientAllClockRows.error

