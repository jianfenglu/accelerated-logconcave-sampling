import ColdStartV13.VisitRootMomentumInverse

namespace ColdStartV13.VisitFreshInitialPricing
open Set MeasureTheory
open ColdStartV13.ImplicitRowMap ColdStartV13.QuadratureFit ColdStartV13.Quadrature
open ColdStartV13.InitialRow ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.GibbsCurvature ColdStartV13.Precision ColdStartV13.VisitRootMomentumInverse
open private sampleEnergy_le from ColdStartV13.QuadratureFitTransfer
open scoped NNReal BigOperators
noncomputable section

/-- The true signed Fejér primitive has l1 cost at most 1/2, independently
of the number of nodes. Testing with the signs of the actual primitive
coefficients avoids a cardinality loss. Includes the degenerate clock v=0. -/
theorem primitive_row_l1 (p : ℕ) (hp : 1 ≤ p) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ∑ j : Clock p, |primitiveWeight p hp v j| ≤ 1/2 := by
  classical
  rcases hv.1.eq_or_lt with h0|hpos
  · subst v
    simp [primitiveWeight]
  let w := primitiveWeight p hp v
  let e : Clock p ≃ Grid (gridN p) := finCongr (congrArg (fun k => k+1) (order_gridN p hp).symm)
  let h := fun i : Grid (gridN p) => if 0≤w (e.symm i) then (1:ℝ) else -1
  have hh (i) : |h i| ≤ 1 := by dsimp [h]; split <;> norm_num
  have hs (j : Clock p) : w j*h (e j) = |w j| := by
    simp only [h,Equiv.symm_apply_apply]
    split <;> rename_i hj
    · rw [abs_of_nonneg hj,mul_one]
    · rw [abs_of_neg (lt_of_not_ge hj),mul_neg,mul_one]
  have hM : 2 ≤ 2^p := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hp
  let W := ∫ x in (0:ℝ)..v, (weightedFit (gridN p) (2^p) h).eval x
  have hE := sampleEnergy_le h (by norm_num : 0≤(1:ℝ)) hh
  have hW : W ≤ 1 := (le_abs_self W).trans ((weightedFit_primitive_stability h hM (order_gridN p hp) hv.1 hv.2).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num,hE⟩))
  have hsum : ∑ j : Clock p, rootCoeff p v j*h (e j) = -(v/4)*W := by
    rw [← scalar_action hM (order_gridN p hp) h v]
    exact Fintype.sum_equiv e _ _ (fun j => by rw [rootCoeff_exact hp]; rfl)
  have hp' (j : Clock p) : rootCoeff p v j*h (e j) = -(v/2)*|w j| := by
    rw [rootCoeff_eq_primitive p hp]
    change (-(v/2)*w j)*h (e j) = _
    rw [mul_assoc,hs]
  simp_rw [hp'] at hsum
  rw [←Finset.mul_sum] at hsum
  apply (mul_le_mul_iff_right₀ (show 0<v/2 by positivity)).mp
  change (v/2)*(∑ j, |w j|) ≤ (v/2)*(1/2)
  calc _ = (v/4)*W := by linarith
       _ ≤ (v/4)*1 := mul_le_mul_of_nonneg_left hW (by positivity)
       _ = _ := by ring

/-- Schedule-free root contraction: on the true matrix the two row constants
are ≤1/4 (original) and ≤1/2 (rank-one inverse), not a large cube surrogate. -/
theorem genuine_root_rows (p : ℕ) (hp : 1 ≤ p) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (i : Clock p) :
    ∑ j : Clock p, |rootMatrix p i j| ≤ 1/4 ∧
    ∑ j : Clock p, |adjusted (rootMatrix p) (clockTime p) (primitiveWeight p hp v) i j| ≤ 1/2 := by
  let t := node ((2^p)^2) i
  have ht : t ∈ Icc (0:ℝ) 1 := node_mem_unitInterval _ _
  have hn : |clockTime p i| ≤ 1/2 := by
    change |t/2| ≤ 1/2
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have ha : ∑ j : Clock p, |rootMatrix p i j| ≤ 1/4 := by
    change (∑ j, |rootCoeff p t j|) ≤ _
    simp_rw [rootCoeff_eq_primitive p hp,abs_mul,abs_neg]
    rw [←Finset.mul_sum]
    exact (mul_le_mul hn (primitive_row_l1 p hp ht) (Finset.sum_nonneg (fun j _ => abs_nonneg _))
      (by norm_num : 0≤(1/2:ℝ))).trans_eq (by norm_num)
  refine ⟨ha,?_⟩
  calc
    _ ≤ ∑ j : Clock p, (|rootMatrix p i j|+|clockTime p i| * |primitiveWeight p hp v j|) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [adjusted,abs_mul] using abs_add_le (rootMatrix p i j) (clockTime p i*primitiveWeight p hp v j)
    _ = _ := Finset.sum_add_distrib
    _ ≤ 1/4+(1/2)*(1/2) := by
      rw [←Finset.mul_sum]
      exact add_le_add ha (mul_le_mul hn (primitive_row_l1 p hp hv)
        (Finset.sum_nonneg (fun j _ => abs_nonneg _)) (by norm_num))
    _ = _ := by norm_num

section Estimate
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem read_change {f : I → E → E} {a : NNReal} (hf : ∀ j, LipschitzWith a (f j))
    {w : I → ℝ} (hw : ∑ j, |w j| ≤ 1/2) (x y : I→E) :
    ‖weightRead w f x-weightRead w f y‖ ≤ (1/2)*(a:ℝ)*‖x-y‖ := by
  unfold weightRead
  rw [←Finset.sum_sub_distrib]
  simp_rw [←smul_sub]
  calc _ ≤ ∑ i, ‖w i • (f i (x i)-f i (y i))‖ := norm_sum_le _ _
       _ ≤ ∑ i, |w i| * ((a:ℝ)*‖x-y‖) := by
         apply Finset.sum_le_sum
         intro i _
         rw [norm_smul,Real.norm_eq_abs]
         exact mul_le_mul_of_nonneg_left (((hf i).norm_sub_le ..).trans
           (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) a.coe_nonneg)) (abs_nonneg _)
       _ ≤ _ := by rw [← Finset.sum_mul,mul_assoc]; gcongr
private theorem right_change {s : I→ℝ} (hs : ∀ i, |s i| ≤ 1/2) (x z x' z' : E) :
    ‖right s x z-right s x' z'‖ ≤ ‖x-x'‖+(1/2)*‖z-z'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  change ‖(x+s i • z)-(x'+s i • z')‖ ≤ _
  rw [show (x+s i • z)-(x'+s i • z') = (x-x')+s i • (z-z') by rw [smul_sub]; abel]
  exact (norm_add_le ..).trans (add_le_add le_rfl (by rw [norm_smul,Real.norm_eq_abs]; gcongr; exact hs i))

variable [CompleteSpace E]
/-- Quantitative *joint* center/tape near-identity bound for the original
and inverse momentum from their actual affine right sides and exact solve.
Only a Lipschitz force is needed; there is no parameter cost from cardinality. -/
theorem momentum_perturbation_price (A : I→I→ℝ) (s w : I→ℝ) (f : I→E→E)
    {a : NNReal} (ha : (a:ℝ)≤1) (hf : ∀ j, LipschitzWith a (f j))
    (haRow : ∀ i, ∑ j, |A i j| ≤ ((1/2:NNReal):ℝ))
    (hbRow : ∀ i, ∑ j, |adjusted A s w i j| ≤ ((1/2:NNReal):ℝ))
    (hs : ∀ i, |s i| ≤ 1/2) (hw : ∑ j, |w j| ≤ 1/2)
    (hc : a*(1/2:NNReal)<1) :
    let e := momentumEquiv A s w f hf haRow hbRow hc
    ∀ x z x' z',
    ‖(e x z-z)-(e x' z'-z')‖ ≤ (a:ℝ)*(‖x-x'‖+(1/2)*‖z-z'‖) ∧
    ‖((e x).symm z-z)-((e x').symm z'-z')‖ ≤ (a:ℝ)*(‖x-x'‖+(1/2)*‖z-z'‖) := by
  intro e x z x' z'
  let R := right s x z
  let R' := right s x' z'
  have hn : 0 < 1-(a:ℝ)*(1/2:NNReal) := by norm_num; linarith
  have aux (M : I→I→ℝ) (hm : ∀ i, ∑ j, |M i j| ≤ ((1/2:NNReal):ℝ)) :
      ‖weightRead w f (solve M f hf hm hc R) - weightRead w f (solve M f hf hm hc R')‖ ≤
        (a:ℝ)*(‖x-x'‖+(1/2)*‖z-z'‖) := by
    have h := solve_dist_bound M f hf hm hc R R'
    have h' : ‖solve M f hf hm hc R - solve M f hf hm hc R'‖ ≤ 2*‖R-R'‖ := by
      refine h.trans ((div_le_iff₀ hn).2 ?_)
      have h1 : 1/2 ≤ 1-(a:ℝ)*(1/2:NNReal) := by norm_num; linarith
      have ht := mul_le_mul_of_nonneg_left h1 (show 0≤2*‖R-R'‖ by positivity)
      linarith
    calc
      _ ≤ (1/2)*(a:ℝ)*‖solve M f hf hm hc R-solve M f hf hm hc R'‖ := read_change hf hw _ _
      _ ≤ (1/2)*(a:ℝ)*(2*‖R-R'‖) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = (a:ℝ)*‖R-R'‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (right_change hs x z x' z') a.coe_nonneg
  constructor
  · change ‖((z- _)-z)-((z'- _)-z')‖ ≤ _
    have he (u v u' v' : E) : (u-v-u)-(u'-v'-u') = -(v-v') := by abel
    rw [he,norm_neg]
    exact aux _ haRow
  · change ‖((z+ _)-z)-((z'+ _)-z')‖ ≤ _
    simp only [add_sub_cancel_left]
    exact aux _ hbRow
end Estimate

open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ComparisonMomentStep ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing

/-- The true, scheduled B_{v/2}, not x+(v/2)B. Direct contraction on the actual
original and inverse rows gives a global numerical price for both displacements;
the cardinality, dimension and entering center do not appear. -/
theorem actual_root_price {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀≤U x) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ e : Space d → Space d ≃ Space d,
       (∀ x z, e x z = z - ∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j)) ∧
       ∀ x z x' z',
       ‖(e x z-z)-(e x' z'-z')‖ ≤ a A K*(‖x-x'‖+(1/2)*‖z-z'‖) ∧
       ‖((e x).symm z-z)-((e x').symm z'-z')‖ ≤ a A K*(‖x-x'‖+(1/2)*‖z-z'‖) := by
  intro p F hp
  let w := primitiveWeight p hp v
  let f := fun j : Clock p => F.force (rootRadius p j)
  have hL : (F.lip:ℝ) = a A K := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = t
    rcases t with ⟨_,_,_,_,_,_,_⟩
    rfl
  have ha : (F.lip:ℝ)≤1 := by
    rw [hL]
    have h := scheduled_row_inputs hA hK hdy hCut
    exact pow_le_one₀ h.2.1.le (h.2.2.1.trans (by norm_num))
  have hhalf : ((1/2:NNReal):ℝ) = 1/2 := by norm_num
  have hrow (i : Clock p) : ∑ j, |rootMatrix p i j| ≤ ((1/2:NNReal):ℝ) := by
    rw [hhalf]
    exact (genuine_root_rows p hp hv i).1.trans (by norm_num)
  have hrow' (i : Clock p) : ∑ j, |adjusted (rootMatrix p) (clockTime p) w i j| ≤ ((1/2:NNReal):ℝ) := by
    rw [hhalf]
    exact (genuine_root_rows p hp hv i).2
  have hc : F.lip*(1/2:NNReal)<1 := by
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_mul,hhalf,NNReal.coe_one]
    linarith
  let e := momentumEquiv (rootMatrix p) (clockTime p) w f F.root_force_lip hrow hrow' hc
  refine ⟨e,?_,?_⟩
  · intro x z
    have he := residual_solve (rootMatrix p) f F.root_force_lip F.root_row F.root_contract (rootRight p x z)
    have hh : solve (rootMatrix p) f F.root_force_lip hrow hc (right (clockTime p) x z) = F.rootSolve x z := by
      change solve (rootMatrix p) f F.root_force_lip hrow hc (rootRight p x z) = _
      rw [← he,solve_residual]
      rfl
    change z-weightRead w f (solve (rootMatrix p) f F.root_force_lip hrow hc _) = _
    rw [hh]
    rfl
  · have hs (i : Clock p) : |clockTime p i| ≤ 1/2 := by
      have h := node_mem_unitInterval ((2^p)^2) i
      rw [clockTime,abs_of_nonneg (by linarith [h.1])]
      linarith [h.2]
    intro x z x' z'
    have h := momentum_perturbation_price (rootMatrix p) (clockTime p) w f ha F.root_force_lip hrow hrow' hs
       (primitive_row_l1 p hp hv) hc x z x' z'
    simpa only [hL] using h

#print axioms actual_root_price
#print axioms momentum_perturbation_price

#print axioms primitive_row_l1
#print axioms genuine_root_rows
end
end ColdStartV13.VisitFreshInitialPricing