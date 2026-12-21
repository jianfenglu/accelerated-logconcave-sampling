import ColdStartV13.LocalZeroGainClock
import ColdStartV13.VisitClockCancellation

/-! Actual Eq. (cube) local momentum residual vanishes at every
quadrature time on the same implicit tensor table. -/
open private ColdStartV13.VisitCoefficients.prim ColdStartV13.VisitCoefficients.ones from ColdStartV13.VisitCoefficients
open private ColdStartV13.LocalZeroGainClock.mode_smooth from ColdStartV13.LocalZeroGainClock

namespace ColdStartV13.LocalResidualNodes
open ColdStartV13.Quadrature ColdStartV13.QuadratureReconstruct ColdStartV13.QuadratureTail ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitClockCancellation ColdStartV13.LocalZeroGainBlock
open ColdStartV13.ComparisonTableTree
open Finset
open scoped BigOperators

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

def fittedC (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (z : E×(E×E)) : E :=
  z.2.1 + ∑ j, thetaW p r (1/2) (q^2) L u 1 (1/2) j • actualForce F hr hr1 z j

def fittedG (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (z : E×(E×E)) : E :=
  (phi0 F hr hr1 u z).2

def outForce (F : Frame p q L E) (r : ℝ) (x C : E) : E :=
  F.force (r*q^2) (x+(r*endpoint (q^2)) • C)

def localResidual (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (z : E×(E×E)) : E :=
  (1/2:ℝ) • (F.force r z.1-outForce F r z.1 (fittedC F hr hr1 u z)) -
    deriv (fun t => fittedG F hr hr1 t z) u

private theorem moment_hasDerivAt (j : ℕ) (u : ℝ) :
    HasDerivAt (fun t => moments ColdStartV13.VisitCoefficients.ones t j) (mode j u) u := by
  have hC := (ColdStartV13.LocalZeroGainClock.mode_smooth j).continuous
  simpa only [moments,ColdStartV13.VisitCoefficients.ones,one_mul] using
    intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=u)
      (hC.intervalIntegrable 0 u) hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt

private theorem prim_hasDerivAt (n : ℕ) (j : Index n) (u : ℝ) :
    HasDerivAt (fun t => ColdStartV13.VisitCoefficients.prim n t j) (value n u j) u := by
  unfold ColdStartV13.VisitCoefficients.prim integ value readRow datumWeight
  exact HasDerivAt.fun_sum (fun i _ => (moment_hasDerivAt i u).mul_const _)

def gRate (p : ℕ) (u : ℝ) (j : Cube p) : ℝ :=
  tensor p (value ((2^p)^2) u) (value (2^p) 0) (value (2^p) (1/2)) j -
    tensor p (value ((2^p)^2) u) (value (2^p) 1) (value (2^p) (1/2)) j

theorem gRow_hasDerivAt (p : ℕ) (j : Cube p) (u : ℝ) :
    HasDerivAt (fun t => gRow p t j) (gRate p u j) u := by
  unfold gRow gRate tensor
  exact (((prim_hasDerivAt ((2^p)^2) j.1 u).mul_const _).mul_const _).sub
    (((prim_hasDerivAt ((2^p)^2) j.1 u).mul_const _).mul_const _)

theorem gRate_at_node (hp : 1 ≤ p) (i : Clock p) (j : Cube p) :
    gRate p (node ((2^p)^2) i) j = (if j=startIndex i then (1:ℝ) else 0) -
      (if j=outIndex i then 1 else 0) := by
  let n : ℕ := 2^p
  let mid : Axis p := ⟨n/2,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
  let hi : Axis p := ⟨n,Nat.lt_succ_self _⟩
  let lo : Axis p := 0
  have hn : 0 < n := by unfold n; positivity
  have hLo : node n lo = 0 := by simp [lo,node,angle]
  have hHi : node n hi = 1 := last_node p
  have hMid : node n mid = 1/2 := mid_node hp
  have hs : startIndex i = (i,lo,mid) := rfl
  have ho : outIndex i = (i,hi,mid) := rfl
  change value (n^2) (node (n^2) i) j.1*value n 0 j.2.1*value n (1/2) j.2.2 -
    value (n^2) (node (n^2) i) j.1*value n 1 j.2.1*value n (1/2) j.2.2 = _
  conv_lhs => rw [← hMid,← hLo,← hHi]
  rw [hs,ho,value_at_node (pow_pos hn _) _ i,value_at_node hn _ lo,value_at_node hn _ hi,
    value_at_node hn _ mid]
  have hlohi : lo ≠ hi := by intro hh; rw [hh,hHi] at hLo; norm_num at hLo
  rcases j with ⟨k,v,z⟩
  by_cases h0 : k=i <;> by_cases haveL : v=lo <;> by_cases haveH : v=hi <;> by_cases haveM : z=mid <;>
    simp [h0,haveL,haveH,haveM,hlohi,Ne.symm hlohi]

set_option maxHeartbeats 850000 in
theorem fittedG_hasDerivAt (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (u : ℝ) (z : E×(E×E)) :
    HasDerivAt (fun t => fittedG F hr hr1 t z)
      ((1/2:ℝ) • ∑ j, gRate p u j • actualForce F hr hr1 z j) u := by
  have he : (fun t => fittedG F hr hr1 t z) =
      (fun t => z.2.2+(1/2:ℝ) • ∑ j, gRow p t j • actualForce F hr hr1 z j) := by
    funext t
    rw [fittedG,phi0_eq]
    simp only [zeroRowG,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  rw [he]
  exact ((HasDerivAt.fun_sum (fun j _ => (gRow_hasDerivAt p j u).smul_const _)).const_smul _).const_add _

theorem actual_output_force (hp : 1 ≤ p) (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (i : Clock p) (z : E×(E×E)) :
    actualForce F hr hr1 z (outIndex i) =
      outForce F r z.1 (fittedC F hr hr1 (node ((2^p)^2) i) z) := by
  let j := outIndex i
  obtain ⟨ht,hθ⟩ := out_coords hp i (q^2) L
  obtain ⟨hR,_⟩ := out_copy hp i (sq_pos_of_pos F.q_pos) F.q_ceil L
  have h := F.localSolve_eq r hr hr1 z.1 z.2.1 z.2.2 j
  change tAt p (q^2) j = endpoint (q^2) at ht
  change θAt p (q^2) L j = 0 at hθ
  change scale p (q^2) L j = q^2 at hR
  change actualForce F hr hr1 z j = _
  have hA (k : Cube p) : localMatrix p q L r j k = (r*endpoint (q^2)) *
      thetaW p r (1/2) (q^2) L (node ((2^p)^2) i) 1 (1/2) k := by
    change (r*tAt p (q^2) j)*thetaW p r (1/2) (q^2) L
      (node ((2^p)^2) j.1) (node (2^p) j.2.1) (node (2^p) j.2.2) k +
      (r*θAt p (q^2) L j)*thetaG p r (1/2) (q^2) L (node ((2^p)^2) j.1) (node (2^p) j.2.2) k = _
    rw [ht,hθ,mul_zero,zero_mul,add_zero]
    change _ * thetaW p r (1/2) (q^2) L (node ((2^p)^2) i) (node (2^p) (2^p)) (node (2^p) (2^p/2)) k = _
    rw [last_node,mid_node hp]
  have hRF : localRight p q L r z.1 z.2.1 z.2.2 j =
      z.1+(r*endpoint (q^2)) • z.2.1 := by
    simp [localRight,ht,hθ]
  change F.force (r*scale p (q^2) L j) (F.localSolve r hr hr1 z.1 z.2.1 z.2.2 j) = _
  rw [hR,h,hRF]
  unfold outForce fittedC
  congr 1
  simp only [hA,mul_smul,← Finset.smul_sum,smul_add,add_assoc]
  rfl

set_option maxHeartbeats 1100000 in
theorem actual_residual_at_quadrature (hp : 1 ≤ p) (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (i : Clock p) (z : E×(E×E)) :
    localResidual F hr hr1 (node ((2^p)^2) i) z = 0 := by
  have hG := (fittedG_hasDerivAt F hr hr1 (node ((2^p)^2) i) z).deriv
  have h0 := zero_gain_force hp F hr hr1 z.1 z.2.1 z.2.2 i
  unfold localResidual
  rw [hG,← actual_output_force hp]
  simp_rw [gRate_at_node hp,sub_smul,ite_smul,zero_smul,one_smul,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (1/2:ℝ) • (F.force r z.1 - actualForce F hr hr1 z (outIndex i)) -
    (1/2:ℝ) • (actualForce F hr hr1 z (startIndex i)-actualForce F hr hr1 z (outIndex i)) = 0
  rw [show actualForce F hr hr1 z (startIndex i) = F.force r z.1 from h0,sub_self]

end
end ColdStartV13.LocalResidualNodes
