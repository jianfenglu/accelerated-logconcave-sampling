import ColdStartV13.VisitGaussianBlocks

/-! Exact source arithmetic makes all standardized leaf variables and
inactive-reference auxiliaries dead. In particular the augmented comparison
model never needs a corresponding real random draw for those slots. -/
namespace ColdStartV13.VisitZeroVarianceSlots

open ColdStartV13.VisitShiftVariance ColdStartV13.VisitGaussianBlocks
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning ColdStartV13.VisitShift
open ColdStartV13.VisitScales
open scoped BigOperators

noncomputable section

def refDraw {p d : ℕ} (cfg : Config p d) (σ : ℝ)
    (run : Fin cfg.row.refs.length → Space d) (j : Fin cfg.row.refs.length) : Space d :=
  match cfg.scope.getRow (cfg.row.refs.get j).1 with
  | some r => (√σ/r.speed) • run j
  | none => 0

theorem normalizedReference_zero {p d : ℕ} (cfg : Config p d)
    (j : Fin cfg.row.refs.length) (h : (cfg.row.refs.get j).2=0) :
    normalizedReference cfg j=0 := by
  have hAux (a : Addr p × ℝ) (hh : a.2=0) :
      (match cfg.scope.getRow a.1 with
      | some r => a.2/r.speed
      | none => 0)/cfg.row.radius=0 := by
    cases cfg.scope.getRow a.1 <;> simp [hh]
  exact hAux (cfg.row.refs.get j) h

theorem reference_ignores_inactive {p d : ℕ} (q : ℝ) (k : ℕ) (cfg : Config p d)
    (N : Space d) (f g : Fin cfg.row.refs.length → Space d)
    (h : ∀ j, (cfg.row.refs.get j).2≠0 → f j=g j) :
    referenceProjection q k cfg (packingWithFirst (N,f)) =
      referenceProjection q k cfg (packingWithFirst (N,g)) := by
  ext i
  rw [projection_coord,projection_coord,pack_first_coord,pack_first_coord]
  simp_rw [pack_tail_coord]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (cfg.row.refs.get j).2=0
  · simp [normalizedReference_zero cfg j hj]
  · rw [h j hj]

theorem shift_at_zero {p d : ℕ} (q : ℝ) (cfg : Config p d)
    (hω : 0<endpoint (R q (cfg.row.radius*cfg.row.speed)))
    (N : Space d) (f : Fin cfg.row.refs.length → Space d) :
    referenceProjection q 0 cfg (packingWithFirst (N,f))=N := by
  ext i
  rw [projection_coord,pack_first_coord]
  simp only [ForceTree.noiseVariance,zero_mul,sub_zero,Real.sqrt_zero,Finset.sum_const_zero,add_zero]
  rw [Real.sqrt_sq hω.le,mul_comm,mul_div_cancel_right₀ _ hω.ne']

theorem output_ignores_zero_variance (p d : ℕ) (G : Space d)
    (f : VisitGrid.Clock p→Space d) :
    sourceReturnProjection p d 0 (G,f) = -G := by
  ext i
  rw [source_return_coordinate]
  simp [ForceTree.noiseVariance]

def comparisonReturn {d : ℕ} (q : Space d) (δ σ : ℝ) (Z : Space d) : Space d :=
  q+(√σ/δ) • Z

theorem leaf_return {d : ℕ} (Q : Space d) (δ : ℝ) (Z : Space d) :
    comparisonReturn Q δ 0 Z = Q := by
  simp [comparisonReturn]

theorem source_return_exact {p d : ℕ} (n : ℕ) (Q Gstar : Space d) (δ : ℝ) (hδ : δ≠0)
    (Qi Z : VisitGrid.Clock p → Space d) :
    let σ := ForceTree.noiseVariance (outputWeight p) n
    let σ' := ForceTree.noiseVariance (outputWeight p) (n+1)
    comparisonReturn Q δ σ' (sourceReturnProjection p d n (Gstar,Z)) =
      Q+ForceTree.mean (outputWeight p) (fun i => comparisonReturn (Qi i) δ σ (Z i)-Qi i) -
        δ⁻¹ • Gstar := by
  intro σ σ'
  have hv : 0<σ' := by
    change 0 < 1 + ForceTree.sqMass (outputWeight p)*σ
    have hsq : 0≤ForceTree.sqMass (outputWeight p) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hs : 0≤σ := noiseVariance_nonneg _ _
    positivity
  have hsqrt : √σ'≠0 := (Real.sqrt_pos.mpr hv).ne'
  ext i
  change Q i+(√σ'/δ)*sourceReturnProjection p d n (Gstar,Z) i =
    Q i + (∑ j, outputWeight p j •
      (comparisonReturn (Qi j) δ σ (Z j)-Qi j)) i - δ⁻¹*Gstar i
  rw [source_return_coordinate]
  change Q i+(√σ'/δ)*(((∑ j : VisitGrid.Clock p, √σ*outputWeight p j*Z j i)-Gstar i)/√σ') =
    Q i + (∑ j, outputWeight p j •
      (comparisonReturn (Qi j) δ σ (Z j)-Qi j)) i - δ⁻¹*Gstar i
  have hh : (∑ j, outputWeight p j •
      (comparisonReturn (Qi j) δ σ (Z j)-Qi j)) i =
      (∑ j : VisitGrid.Clock p, √σ*outputWeight p j*Z j i)/δ := by
    rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change outputWeight p j * (Qi j i + (√σ/δ)*Z j i-Qi j i) = _
    ring
  rw [hh]
  field_simp [hδ,hsqrt]
  ring

end
end ColdStartV13.VisitZeroVarianceSlots
