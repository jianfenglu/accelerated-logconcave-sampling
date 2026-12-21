import ColdStartV13.V13SignedAngularComposedReadoutBudget
import ColdStartV13.ImplicitRowPhysicalScale
open Finset
open ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowPhysicalScale
open ColdStartV13.ImplicitRowLeastBudget
namespace ColdStartV13.SignedAngularRadiusCancellation
noncomputable section

/-- Original physical force-jet scales produce no inverse-radius
factor after differentiating B=DQ in the scaled variable ∇=ρD.
The remaining factorial depends only on the derivative order. -/
theorem radius_cancel (a r ρ:ℝ) (ha:0<a) (hr:0<r) (hρ:0<ρ) (j:ℕ) :
    ((j+1).factorial:ℝ)*(ρ^j/(a*r))*(a*(128*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1))=
      ((j+1).factorial:ℝ)*(128:ℝ)^(j+1):=by
  rw [pow_succ (128*r),pow_succ (r*ρ),mul_pow (128:ℝ) r j,mul_pow r ρ j,pow_succ (128:ℝ)]
  field_simp [ha.ne',hr.ne',hρ.ne']

theorem finite_order_budget (L j:ℕ) (hj:j≤2*L):
    ((j+1).factorial:ℝ)*(128:ℝ)^(j+1) ≤ (128*(2*(L:ℝ)+1))^(j+1):=by
  have hF:((j+1).factorial:ℝ)≤((j+1:ℕ):ℝ)^(j+1):=by exact_mod_cast Nat.factorial_le_pow (j+1)
  have hJ:((j+1:ℕ):ℝ)≤2*(L:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hj 1
  calc
    _ ≤ ((j+1:ℕ):ℝ)^(j+1)*(128:ℝ)^(j+1):=mul_le_mul_of_nonneg_right hF (by positivity)
    _ ≤ (2*(L:ℝ)+1)^(j+1)*(128:ℝ)^(j+1):=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJ _) (by positivity)
    _ = _:=by rw [←mul_pow,mul_comm (2*(L:ℝ)+1)]

variable {K S:Type*} [Fintype K] [Fintype S]

/-- Both rectangular split and one-tested-slot control enjoy the
same true physical radius cancellation. -/
theorem scaled_force_tensor {a r ρ:ℝ} (ha:0<a) (hr:0<r) (hρ:0<ρ)
    (L j:ℕ) (hj:j≤2*L) (T:Tensor S K) (H:S→(K→ℝ)→ℝ) (hH:∀i w,0≤H i w)
    (hT:allSplits T (a*(128*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1)) ∧
      allTests T H (a*(128*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1))) :
    let C := (128*(2*(L:ℝ)+1))^(j+1)
    let M := ((j+1).factorial:ℝ)*(ρ^j/(a*r))
    allSplits (fun x=>M*T x) C ∧ allTests (fun x=>M*T x) H C:=by
  intro C M
  have hM:0≤M:=by dsimp [M]; positivity
  obtain ⟨hs,ht⟩:=scaled_controls hT.1 hT.2 hM
  have hsc:M*(a*(128*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1))=((j+1).factorial:ℝ)*(128:ℝ)^(j+1):=
    radius_cancel a r ρ ha hr hρ j
  rw [hsc] at hs ht
  exact (budgetSet_mono (T:=fun _:Unit=>fun x=>M*T x) (H:=H) hH
    (show ((j+1).factorial:ℝ)*(128:ℝ)^(j+1)∈
      budgetSet (fun _:Unit=>fun x=>M*T x) H from ⟨by positivity,fun _=>⟨hs,ht⟩⟩)
      (finite_order_budget L j hj)).2 ()
end
end ColdStartV13.SignedAngularRadiusCancellation
#print axioms ColdStartV13.SignedAngularRadiusCancellation.scaled_force_tensor

