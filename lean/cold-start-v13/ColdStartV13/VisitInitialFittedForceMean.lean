import ColdStartV13.VisitInitialSignedNeumann
import ColdStartV13.VisitLiteralTimeVelocity

namespace ColdStartV13.VisitInitialFittedForceMean
open MeasureTheory Set Finset Polynomial InnerProductSpace
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialFibreMarkedEnergy
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitArrayConditioning
open scoped RealInnerProductSpace BigOperators
noncomputable section

private theorem cardPoly_physical_mean {m : ℕ} (hm : 1≤m) (j : Clock m) :
    (∫t in (0:ℝ)..(1/2),(cardPoly m hm j).eval (2*t))=(1/2:ℝ)*fejer (gridN m) j := by
  let i : Grid (gridN m) := ⟨j.val,by rw [order_gridN m hm]; exact j.isLt⟩
  have hM : 2≤2^m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hm
  have h := weightedFit_integral_mean (Pi.single i (1:ℝ)) hM (order_gridN m hm)
  have hi : (∫v in (0:ℝ)..1,(cardPoly m hm j).eval v)=fejer (gridN m) j := by
    change (∫v in (0:ℝ)..1,(weightedFit (gridN m) (2^m) (Pi.single i 1)).eval v)=_
    rw [h]
    classical
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j' _ hj'
      simp [Pi.single_eq_of_ne hj']
    · simp
  rw [intervalIntegral.integral_comp_mul_left (fun v=>(cardPoly m hm j).eval v) (by norm_num : (2:ℝ)≠0)]
  norm_num [smul_eq_mul,hi]

/-- The actual initial fitted force integrated against one frozen raw
momentum mark equals the original weighted sum of force values. -/
theorem physical_fitted_mean {m d : ℕ} {q L : ℝ}
    (F : Frame m q L (Space d)) (hm : 1≤m) (x z v : Space d) :
    (∫t in (0:ℝ)..(1/2),⟪v,fitted F hm t x z⟫_ℝ) =
      ∑ j : Clock m,((1/2:ℝ)*fejer (gridN m) j)*⟪v,QF F x z j⟫_ℝ := by
  let f := fun (j : Clock m) t=>(cardPoly m hm j).eval (2*t)*⟪v,QF F x z j⟫_ℝ
  have hf (j : Clock m) : Continuous (f j) := by
    exact (((cardPoly m hm j).continuous).comp (continuous_const.mul continuous_id)).mul continuous_const
  have he (t : ℝ) : ⟪v,fitted F hm t x z⟫_ℝ = ∑ j,f j t := by
    unfold fitted
    simp only [inner_sum,real_inner_smul_right,f,QF]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _=>(hf j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f,intervalIntegral.integral_mul_const,cardPoly_physical_mean hm j]

/-- The exact true initial clock force defect, after scalar testing
against any fixed raw momentum mark, is precisely the signed Fejér
functional of the actual output force. -/
theorem actual_defect_signed {m d : ℕ} {q L : ℝ}
    (F : Frame m q L (Space d)) (hm : 1≤m) (x z v : Space d)
    (hF : IntervalIntegrable (fun t=>⟪v,Fout F t x z⟫_ℝ) volume 0 (1/2)) :
    (∫t in (0:ℝ)..(1/2),⟪v,Fout F t x z-fitted F hm t x z⟫_ℝ) =
      signedFejer m (fun t=>⟪v,Fout F t x z⟫_ℝ) := by
  have hf : IntervalIntegrable (fun t=>⟪v,fitted F hm t x z⟫_ℝ) volume 0 (1/2) := by
    have hs : Continuous (fun t=>fitted F hm t x z) := by
      unfold fitted
      exact continuous_finsetSum _ (fun j _=>((cardPoly m hm j).continuous.comp
        (continuous_const.mul continuous_id)).smul continuous_const)
    exact (continuous_const.inner hs).intervalIntegrable _ _
  simp only [inner_sub_right]
  rw [intervalIntegral.integral_sub hF hf,physical_fitted_mean F hm x z v]
  unfold signedFejer
  congr 1
  have h (j : Clock m) :
     ((1/2:ℝ)*fejer (gridN m) j)*⟪v,QF F x z j⟫_ℝ =
       ((1/2:ℝ)*fejer (gridN m) j)*⟪v,Fout F (node ((2^m)^2) j/2) x z⟫_ℝ := by
    rw [actual_node_force F x z j]
  simp_rw [h]
  exact Fin.sum_univ_eq_sum_range (fun j=>((1/2:ℝ)*fejer (gridN m) j)*
    ⟪v,Fout F (node ((2^m)^2) j/2) x z⟫_ℝ) _

#print axioms physical_fitted_mean
#print axioms actual_defect_signed
end
end ColdStartV13.VisitInitialFittedForceMean
