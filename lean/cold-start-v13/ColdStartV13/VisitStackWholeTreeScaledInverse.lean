import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackScaledObservedRead

namespace ColdStartV13.VisitStackWholeTreeScaledInverse
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitStackScaledObservedRead (inverse_lip_of_displacement)
open scoped NNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- Euclidean output accumulation charges each physical block once.
The linear count is a conservative bound, independent of spatial d. -/
theorem array_lip (f : S→A) {B : NNReal}
    (h : ∀ k,LipschitzWith B (fun y=>readBlock k (f y))) :
    LipschitzWith (((m:NNReal)+1)*B) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  let p := (B:ℝ)*dist x y
  have hp : 0≤p := mul_nonneg B.coe_nonneg dist_nonneg
  have hR (k : Fin m) : ‖readBlock k (f x-f y)‖≤p := by
    rw [map_sub,←dist_eq_norm]
    exact (h k).dist_le_mul x y
  have hn : ‖f x-f y‖^2≤(m:ℝ)*p^2 := by
    rw [full_energy]
    calc
      _ ≤ ∑ _ : Fin m,p^2 := Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hR i) 2)
      _ = _ := by simp
  have hm : (m:ℝ)≤((m:ℝ)+1)^2 := by nlinarith [sq_nonneg (m:ℝ)]
  have hM : ‖f x-f y‖^2≤(((m:ℝ)+1)*p)^2 :=
    hn.trans ((mul_le_mul_of_nonneg_right hm (sq_nonneg p)).trans_eq (mul_pow _ _ _).symm)
  have hB : ‖f x-f y‖≤((m:ℝ)+1)*p :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hM
  simpa only [p,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,mul_assoc] using hB

theorem diagonal_norm (r : Fin m→ℝ) (hr : ∀j,r j≠0) (hR : ∀j,|r j|≤1) :
    ‖(scale (d:=d) r hr).toContinuousLinearMap‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [full_energy,full_energy]
  apply Finset.sum_le_sum
  intro j _
  change ‖readBlock j (scale r hr a)‖^2≤‖readBlock j a‖^2
  rw [scaled_read,norm_smul,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hR j)) 2

/-- The actual full-tree inverse is bounded after the literal radius
conjugation. No claim about the operator norm of L⁻¹ is used. -/
theorem actual (C : S≃S) (hC : ∀ y,(C y).1=y.1)
    (r : Fin m→ℝ) (hr : ∀j,r j≠0) (hR : ∀j,|r j|≤1)
    {B : NNReal} (hB : ((((m:NNReal)+1)*B):ℝ)≤1/2)
    (hRow : ∀ k,LipschitzWith B (fun v : S=>
      let u := (v.1,(scale r hr).symm v.2);readBlock k ((C u).2-u.2))) :
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    let C₀ := (L.symm.toEquiv.trans C).trans L.toEquiv
    LipschitzWith 2 C₀.symm := by
  intro L C₀
  let f : S→A := fun v=>(C (L.symm v)).2-(L.symm v).2
  have hf : LipschitzWith (((m:NNReal)+1)*B) f := array_lip f hRow
  let Q : A→L[ℝ]S :=
    (0:A→L[ℝ]X).prod (scale r hr).toContinuousLinearMap
  have hQ : ‖Q‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    change ‖((0:X),scale r hr a)‖≤‖a‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact ((scale r hr).toContinuousLinearMap.le_opNorm a).trans
      (mul_le_of_le_one_left (norm_nonneg _) (diagonal_norm r hr hR))
  have hEq : (fun y : S=>C₀ y-y)=Q ∘ f := by
    funext y
    apply Prod.ext
    · change (C (L.symm y)).1-y.1=0
      rw [hC]
      exact sub_self _
    · change scale r hr (C (L.symm y)).2-y.2=scale r hr ((C (L.symm y)).2-(L.symm y).2)
      rw [map_sub]
      have he : scale r hr ((L.symm y).2)=y.2 := (scale r hr).apply_symm_apply _
      rw [he]
  have hd : LipschitzWith (((m:NNReal)+1)*B) (fun y : S=>C₀ y-y) := by
    rw [hEq]
    have hQL : LipschitzWith 1 Q := Q.lipschitzWith.weaken (NNReal.coe_le_coe.mp hQ)
    simpa only [one_mul] using hQL.comp hf
  exact inverse_lip_of_displacement (T:=((m:NNReal)+1)*B) C₀ (by exact_mod_cast hB) hd

end
end ColdStartV13.VisitStackWholeTreeScaledInverse
#print axioms ColdStartV13.VisitStackWholeTreeScaledInverse.array_lip
#print axioms ColdStartV13.VisitStackWholeTreeScaledInverse.diagonal_norm
#print axioms ColdStartV13.VisitStackWholeTreeScaledInverse.actual
