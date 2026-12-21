import ColdStartV13.VisitTerminalBlockPrice
import ColdStartV13.VisitStackInverseUniform
namespace ColdStartV13.VisitTerminalCenterBudget
open ColdStartV13.VisitTerminalBlockPrice
open scoped NNReal
noncomputable section
def lg (j:ℕ) : ℝ≥0 := 4*((j:ℝ≥0)+1)
def hs (K j:ℕ) (B:ℝ≥0) : ℝ≥0 := 512*B*((K:ℝ≥0)+1)^2*((j:ℝ≥0)+1)
theorem small {A K s:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hc:A^2≤K) :
    (D A K hK:ℝ)*((K:ℝ)+1)≤1/8 := by
  have h := ColdStartV13.VisitStackInverseUniform.scheduled_quarter hA hK hdy hc
  change ((K:ℝ)+1)*(1+2*(K:ℝ))*(size A K)≤1/4 at h
  change size A K*((K:ℝ)+1)≤_
  have hk : (16:ℝ)≤K := by exact_mod_cast hK
  nlinarith only [h,mul_nonneg (show 0≤2*(K:ℝ)-1 by linarith) (mul_nonneg (by positivity : 0≤(K:ℝ)+1) (size_pos (A:=A) hK).le)]
theorem increase {K j:ℕ} {B:ℝ≥0} (hj:j≤K) (hS:(B:ℝ)*((K:ℝ)+1)≤1/8) :
    lg j+2+2*B*max (lg j) 1≤lg (j+1) ∧
    hs K j B+2*B*hs K j B+12*B*(max (lg j) 1)^2≤hs K (j+1) B := by
  have h1 : 1≤lg j := by apply NNReal.coe_le_coe.mp; push_cast [lg]; linarith only [show 0≤(j:ℝ) by positivity]
  rw [max_eq_left h1]
  have hj' : (j:ℝ)≤K := by exact_mod_cast hj
  have hjS : (B:ℝ)*((j:ℝ)+1)≤1/8 := (mul_le_mul_of_nonneg_left (by linarith : (j:ℝ)+1≤(K:ℝ)+1) B.coe_nonneg).trans hS
  have hJ : ((j:ℝ)+1)^2≤((K:ℝ)+1)^2 := by gcongr
  constructor
  · apply NNReal.coe_le_coe.mp
    simp only [lg,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one,NNReal.coe_one]
    nlinarith only [hjS]
  · apply NNReal.coe_le_coe.mp
    push_cast [hs,lg]
    nlinarith only [mul_le_mul_of_nonneg_right hjS (by positivity : 0≤(B:ℝ)*((K:ℝ)+1)^2),
      mul_le_mul_of_nonneg_left hJ B.coe_nonneg, mul_nonneg B.coe_nonneg (sq_nonneg ((K:ℝ)+1))]
end
end ColdStartV13.VisitTerminalCenterBudget
#print axioms ColdStartV13.VisitTerminalCenterBudget.increase
