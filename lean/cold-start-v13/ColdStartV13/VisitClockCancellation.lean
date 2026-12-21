import ColdStartV13.ComparisonTableTree

open private ColdStartV13.QuadratureTensor.kernel_read ColdStartV13.QuadratureTensor.gridWeight from ColdStartV13.QuadratureTensor

/-!
# Source endpoint clock as an exact row of the local tensor

Both endpoint gain samples are extracted by the cosine interpolation
row at its own nodes. The time primitive at one has exactly the source
Clenshaw–Curtis weights, using the existing moment theorem.
-/
namespace ColdStartV13.VisitClockCancellation

open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureExact ColdStartV13.QuadratureReconstruct
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitCoefficients
open Finset
open scoped BigOperators

noncomputable section

theorem value_at_node {n : ℕ} (hn : 0 < n) (i k : Index n) :
    value n (node n k) i = if i=k then 1 else 0 := by
  have hMode (j : ℕ) : mode j (node n k) = Real.cos ((j : ℝ)*angle n k) := by
    rw [mode,node,show 1-2*((1-Real.cos (angle n k))/2) = Real.cos (angle n k) by ring,
      Polynomial.Chebyshev.T_real_cos]
    norm_cast
  change datumWeight n (fun j => mode j (node n k)) i = _
  simp_rw [hMode]
  simpa only [Fin.val_inj,ColdStartV13.QuadratureTensor.gridWeight,datumWeight] using ColdStartV13.QuadratureTensor.kernel_read hn i.val k.val
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ k.isLt)

theorem primitive_clenshaw (n : ℕ) (j : Index (order n)) :
    integ (order n) (fun _ => 1) 1 j = clenshawCurtis n j := by
  let D := order n
  have hm (k : ℕ) (hk : k ∈ range (D+1)) :
      moments (fun _ => 1) 1 k =
        ∑ ℓ ∈ range (D+1), clenshawCurtis n ℓ * Real.cos ((k:ℝ)*angle D ℓ) := by
    rw [moments]
    simp only [one_mul]
    change (∫ x in (0:ℝ)..1, (Polynomial.Chebyshev.T ℝ (k:ℤ)).eval (1-2*x)) = _
    exact (integrate_shifted_cosine k).trans (cosineMoment_exact_clenshawCurtis
      (n:=n) (by have := mem_range.mp hk; omega)).symm
  unfold integ readRow datumWeight
  have hsum : (∑ k ∈ range (D+1), moments (fun _ => 1) 1 k *
    ((2*endpointFactor D k/(D:ℝ))*(endpointFactor D j*Real.cos ((k:ℝ)*angle D j)))) =
      ∑ k ∈ range (D+1), ∑ ℓ ∈ range (D+1), clenshawCurtis n ℓ *
        (Real.cos ((k:ℝ)*angle D ℓ)*
          ((2*endpointFactor D k/(D:ℝ))*(endpointFactor D j*Real.cos ((k:ℝ)*angle D j)))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hm k hk,Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  change (∑ k ∈ range (D+1), moments (fun _ => 1) 1 k *
    ((2*endpointFactor D k/(D:ℝ))*(endpointFactor D j*Real.cos ((k:ℝ)*angle D j)))) = _
  rw [hsum,Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ ℓ ∈ range (D+1), clenshawCurtis n ℓ * (if j.val=ℓ then 1 else 0) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => congrArg (fun t => clenshawCurtis n ℓ*t) ?_
      exact ColdStartV13.QuadratureTensor.kernel_read (order_pos n) j.val ℓ
        (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ (mem_range.mp hℓ))
    _ = _ := by simp [mul_ite, show ¬ D < j.val from by have := j.isLt; omega]

theorem time_primitive_weight {p : ℕ} (hp : 1 ≤ p) (i : Clock p) :
    integ ((2^p)^2) (fun _ => 1) 1 i = outputWeight p i := by
  let j : Index (order (gridN p)) := ⟨i.val, by rw [order_gridN p hp]; exact i.isLt⟩
  have h := primitive_clenshaw (gridN p) j
  change datumWeight (order (gridN p)) _ i.val = clenshawCurtis (gridN p) i.val at h
  rw [order_gridN p hp] at h
  exact h

def startIndex {p : ℕ} (i : Clock p) : Cube p :=
  (i,0,⟨2^p/2,by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩)




theorem gRow_at_one {p : ℕ} (hp : 1 ≤ p) (j : Cube p) :
    gRow p 1 j = outputWeight p j.1 *
      ((if j=startIndex j.1 then (1:ℝ) else 0)-(if j=outIndex j.1 then 1 else 0)) := by
  let n : ℕ := 2^p
  let mid : Axis p := ⟨n/2,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
  let hi : Axis p := ⟨n,Nat.lt_succ_self _⟩
  let lo : Axis p := 0
  have hn : 0 < n := by unfold n; positivity
  have hLo : node n lo = 0 := by simp [lo,node,angle]
  have hHi : node n hi = 1 := last_node p
  have hMid : node n mid = 1/2 := mid_node hp
  have hs : startIndex j.1 = (j.1,lo,mid) := rfl
  have ho : outIndex j.1 = (j.1,hi,mid) := rfl
  change integ (n^2) (fun _=>1) 1 j.1*value n 0 j.2.1*value n (1/2) j.2.2 -
    integ (n^2) (fun _=>1) 1 j.1*value n 1 j.2.1*value n (1/2) j.2.2 = _
  conv_lhs => rw [time_primitive_weight hp,← hMid,← hLo,← hHi]
  rw [hs,ho]
  rw [value_at_node hn _ lo,value_at_node hn _ hi,value_at_node hn _ mid]
  have hlohi : lo ≠ hi := by intro hh; rw [hh,hHi] at hLo; norm_num at hLo
  rcases j with ⟨i,v,z⟩
  by_cases haveL : v=lo <;> by_cases haveH : v=hi <;> by_cases haveM : z=mid <;>
    simp [haveL,haveH,haveM,hlohi,Ne.symm hlohi]

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact cancellation, as a weighted sum on the real fitted cube.
Neither a surrogate table nor a quadrature-error assumption occurs. -/
theorem clock_row_action {p : ℕ} (hp : 1 ≤ p) (Q : Cube p → E) :
    ∑ j, gRow p 1 j • Q j =
      ForceTree.mean (outputWeight p) (fun i => Q (startIndex i)-Q (outIndex i)) := by
  classical
  simp only [gRow_at_one hp,ForceTree.mean,mul_smul,sub_smul,Finset.sum_sub_distrib,smul_sub]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [startIndex,outIndex,ite_smul,smul_ite]

theorem fitted_clock_endpoint {p : ℕ} (hp : 1 ≤ p) (δ : ℝ) (G Qzero : E) (Q : Cube p → E)
    (hZero : ∀ i : Clock p, Q (startIndex i)=Qzero) :
    G+δ • (∑ j, gRow p 1 j • Q j) =
      G+δ • (Qzero-ForceTree.mean (outputWeight p) (fun i => Q (outIndex i))) := by
  have hw : ∑ i : Clock p, outputWeight p i = 1 := by
    unfold outputWeight
    rw [Fin.sum_univ_eq_sum_range]
    change ∑ i ∈ range ((2^p)^2+1), clenshawCurtis (gridN p) i = 1
    rw [← order_gridN p hp]
    exact weight_mass_one _ _
  rw [clock_row_action hp,ForceTree.mean_sub]
  simp only [hZero,ForceTree.mean]
  rw [← Finset.sum_smul, hw,one_smul]

end Normed

theorem start_geometry {p : ℕ} (hp : 1 ≤ p) (R L : ℝ) (i : Clock p) :
    tAt p R (startIndex i) = 0 ∧ θAt p R L (startIndex i) = 0 ∧
    scale p R L (startIndex i) = 1 := by
  have hLo : node (2^p) (0:ℕ) = 0 := by simp [node,angle]
  have ht : tAt p R (startIndex i) = 0 := by
    change time p R (node (2^p) (0:ℕ)) = 0
    rw [hLo,time_zero]
  have hz : θAt p R L (startIndex i) = 0 := by
    change tilt R L (node (2^p) (2^p/2)) = 0
    rw [mid_node hp]
    simp [tilt]
  exact ⟨ht,hz,by simp [scale,ht,hz,VisitShift.radial]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual implicit cube has a constant zero-gain slice at the
central angle used by the source clock. Every time node gives
the same force. -/
theorem zero_gain_force {p : ℕ} (hp : 1 ≤ p) {q L r : ℝ}
    (F : ComparisonTableTree.Frame p q L E) (hr : 0<r) (hr1 : r≤1) (x W G : E) (i : Clock p) :
    let j := startIndex i
    F.force (r*scale p (q^2) L j) (F.localSolve r hr hr1 x W G j) = F.force r x := by
  intro j
  obtain ⟨ht,hz,hs⟩ := start_geometry hp (q^2) L i
  change tAt p (q^2) j=0 at ht
  change θAt p (q^2) L j=0 at hz
  change scale p (q^2) L j=1 at hs
  have hlocal := F.localSolve_eq r hr hr1 x W G j
  have hrhs : ComparisonTableTree.localRight p q L r x W G j = x := by
    simp [ComparisonTableTree.localRight,ht,hz]
  have hMatrix (k : Cube p) : ComparisonTableTree.localMatrix p q L r j k = 0 := by
    simp [ComparisonTableTree.localMatrix,coefficient,ht,hz]
  rw [hrhs] at hlocal
  simp only [hMatrix,zero_smul,Finset.sum_const_zero,add_zero] at hlocal
  rw [hs,mul_one,hlocal]

/-- Equation (impl-G) on the actual implicit local force cube. -/
theorem frame_clock_endpoint {p : ℕ} (hp : 1 ≤ p) {q L r : ℝ}
    (F : ComparisonTableTree.Frame p q L E) (hr : 0<r) (hr1 : r≤1) (x W G : E) :
    let Q := fun j : Cube p =>
      F.force (r*scale p (q^2) L j) (F.localSolve r hr hr1 x W G j)
    G+(1/2:ℝ) • (∑ j, gRow p 1 j • Q j) =
      G+(1/2:ℝ) • (F.force r x-ForceTree.mean (outputWeight p) (fun i => Q (outIndex i))) := by
  intro Q
  exact fitted_clock_endpoint hp (1/2:ℝ) G (F.force r x) Q (zero_gain_force hp F hr hr1 x W G)

end
end ColdStartV13.VisitClockCancellation
