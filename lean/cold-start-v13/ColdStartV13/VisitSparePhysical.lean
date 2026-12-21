import ColdStartV13.VisitArrayConditioning
import ColdStartV13.VisitSpareRead

/-!
# Instantiation at the actual last (spare) row

The first coordinate and every physical quadrature coordinate are
unchanged by the analytical OU attenuation. Only the final spare
coefficient is reduced. Its range does not require any stochastic
hypothesis: it follows from the implemented length and product weights.
-/

namespace ColdStartV13.VisitSparePhysical

open VisitArrayConditioning VisitGaussianDirection VisitOuterArithmetic VisitProjectionWeights
open VisitSpareAttenuation VisitSpareRead VisitRankOneGaussian
open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset WithLp Real

noncomputable section

def basis {m : ℕ} (j : Fin m) (i : Fin m) : ℝ := if i=j then 1 else 0

theorem basis_adjoint {m d : ℕ} (j : Fin m) (z : ArraySpace m d) (i : Fin d) :
    (lift (basis j)).adjoint z i = z (j,i) := by
  rw [adjoint_apply_coord]
  simp [basis,ite_mul]

theorem basis_unit {m : ℕ} (j : Fin m) : ∑ i, (basis j i)^2 = 1 := by
  simp [basis,apply_ite (fun v : ℝ => v^2)]

def scaledSpare {m : ℕ} (e : Fin m → ℝ) (j : Fin m) (a : ℝ) (i : Fin m) : ℝ :=
  if i=j then a*e i else e i

theorem shrink_spare_apply {m d : ℕ} (j : Fin m) (a : ℝ)
    (z : ArraySpace m d) (ij : Fin m × Fin d) :
    shrink (lift (basis j)) a z ij = (if ij.1=j then a else 1)*z ij := by
  change z ij - lift (basis j) ((lift (basis j)).adjoint z) ij +
    a * lift (basis j) ((lift (basis j)).adjoint z) ij = _
  rw [lift_apply,basis_adjoint,basis]
  by_cases h : ij.1=j
  · rcases ij with ⟨i,k⟩
    change i = j at h
    subst i
    simp
  · simp [h]

theorem attenuation_changes_only_spare {m d : ℕ} (e : Fin m → ℝ) (j : Fin m)
    (a b : ℝ) (p : Space d) (z : ArraySpace m d × Space d) (ij : Fin m × Fin d) :
    attenuateSample (lift e) (lift (basis j)) a b p z ij =
      if ij.1=j then a * replaceProjection (lift e) p z.1 ij + b*z.2 ij.2
      else replaceProjection (lift e) p z.1 ij := by
  change shrink (lift (basis j)) a (replaceProjection (lift e) p z.1) ij +
    b * (lift (basis j) z.2 ij) = _
  rw [shrink_spare_apply,lift_apply,basis]
  split_ifs <;> ring

theorem column_after_shrink {m d : ℕ} (e : Fin m → ℝ) (j : Fin m) (a : ℝ) :
    (shrink (lift (d:=d) (basis j)) a).comp (lift e) = lift (scaledSpare e j a) := by
  ext x ij
  rw [comp_apply,shrink_spare_apply,lift_apply,lift_apply,scaledSpare]
  split_ifs <;> ring

theorem scaledSpare_normSq {m : ℕ} (e : Fin m → ℝ) (j : Fin m) (a : ℝ) :
    ∑ i, (scaledSpare e j a i)^2 = (∑ i, (e i)^2)+(a^2-1)*(e j)^2 := by
  calc
    _ = ∑ i, ((e i)^2 + if i=j then (a^2-1)*(e i)^2 else 0) := by
      apply sum_congr rfl
      intro i _
      unfold scaledSpare
      split_ifs <;> ring
    _ = _ := by rw [sum_add_distrib]; simp

def spareID (p H : ℕ) : Fin (actualCount p H) := Fin.last ((physicalWeights p H).length+1)

def spareSize (p H : ℕ) (g₁ g₂ : ℝ) : ℝ :=
  actualDirection p H g₁ g₂ (spareID p H)

theorem spareSize_eq (p H : ℕ) (g₁ g₂ : ℝ) :
    spareSize p H g₁ g₂ =
      √(1-(sampleLength (1/16) g₁ g₂)^2*(1+squares Prod.snd (physicalWeights p H))) := by
  let s := sampleLength (1/16) g₁ g₂
  let ws := physicalWeights p H
  let rho := √(1-s^2*(1+squares Prod.snd ws))
  have hNorm : ((ws.map Prod.snd).map (fun w => w^2)).sum = squares Prod.snd ws := by
    simp [squares,List.map_map,Function.comp_def]
  have hW : actualWeights p H g₁ g₂ = (s :: (ws.map Prod.snd).map (fun w => s*w)) ++ [rho] := by
    simp only [actualWeights,projectionDirection,s,ws,rho,hNorm]
  have hI : (spareID p H).val = (s :: (ws.map Prod.snd).map (fun w => s*w)).length := by
    simp [spareID,ws,Nat.add_comm]
  unfold spareSize actualDirection
  simp only [List.get_eq_getElem,Fin.val_cast]
  rw [List.getElem_of_append hW hI.symm]

theorem spareSize_budget {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    0 < spareSize p H g₁ g₂ ∧ 127/128 ≤ (spareSize p H g₁ g₂)^2 ∧
      (spareSize p H g₁ g₂)^2 ≤ 1 := by
  rw [spareSize_eq]
  let s := sampleLength (1/16) g₁ g₂
  let W := squares Prod.snd (physicalWeights p H)
  have hW₀ : 0 ≤ W := squares_nonneg _ _
  have hW₁ : W ≤ 1 := physicalWeights_sq_le_one hp H
  have hs := sampleLength_small g₁ g₂
  have hs2 : s^2 ≤ (1/16:ℝ)^2 := pow_le_pow_left₀ hs.1 hs.2 2
  have ha : s^2*(1+W) ≤ (1/16:ℝ)^2*2 := by
    exact mul_le_mul hs2 (by linarith) (by linarith) (by positivity)
  have hn : 0 ≤ s^2*(1+W) := by positivity
  have hr : 0 < 1-s^2*(1+W) := by linarith
  change 0 < √(1-s^2*(1+W)) ∧ _ ∧ _
  rw [Real.sq_sqrt hr.le]
  exact ⟨Real.sqrt_pos.mpr hr,by linarith,by linarith⟩

def precisionGain (u : ℝ) : ℝ := √(u/(1+u))

def spareGain {m : ℕ} (e : Fin m → ℝ) (j : Fin m) (β : ℝ) : ℝ :=
  √(β^2-(1-(e j)^2)) / e j

def observedColumn {m : ℕ} (e : Fin m → ℝ) (j : Fin m) (β : ℝ) (i : Fin m) : ℝ :=
  scaledSpare e j (spareGain e j β) i / β

private theorem precisionGain_bounds {u : ℝ} (hu : 10 ≤ u) :
    0 < precisionGain u ∧ 10/11 ≤ (precisionGain u)^2 ∧ (precisionGain u)^2 ≤ 1 := by
  have hD : 0 < 1+u := by linarith
  have hQ : 0 < u/(1+u) := div_pos (by linarith) hD
  unfold precisionGain
  rw [Real.sq_sqrt hQ.le]
  refine ⟨Real.sqrt_pos.mpr hQ,(le_div_iff₀ hD).mpr ?_,(div_le_iff₀ hD).mpr ?_⟩ <;> linarith

private theorem column_geometry {m : ℕ} (e : Fin m → ℝ) (j : Fin m) (β : ℝ)
    (hUnit : ∑ i, (e i)^2 = 1) (hSpare : 0 < e j)
    (hLow : 1-(e j)^2 ≤ β^2) (hHigh : β^2 ≤ 1) (hβ : 0 < β) :
    (spareGain e j β)^2 ≤ 1 ∧ ∑ i, (observedColumn e j β i)^2 = 1 := by
  have hGamma : 0 ≤ β^2-(1-(e j)^2) := sub_nonneg.mpr hLow
  have hSp : 0 < (e j)^2 := pow_pos hSpare _
  have hSquare : (spareGain e j β)^2 = (β^2-(1-(e j)^2))/(e j)^2 := by
    unfold spareGain
    rw [div_pow,Real.sq_sqrt hGamma]
  refine ⟨?_,?_⟩
  · rw [hSquare]
    exact (div_le_iff₀ hSp).mpr (by linarith)
  · simp only [observedColumn,div_pow,← sum_div,scaledSpare_normSq,hUnit,hSquare]
    field_simp [hβ.ne',hSpare.ne']
    ring

theorem actual_spare_attenuation {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ)
    {u : ℝ} (hu : 10 ≤ u) (P : Space d) :
    let β := precisionGain u
    let e := actualDirection p H g₁ g₂
    let j := spareID p H
    let a := spareGain e j β
    let Q := lift (observedColumn e j β)
    ((stdGaussian (ArraySpace (actualCount p H) d)).prod (stdGaussian (Space d))).map
      (readAndComplement Q ∘ attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) P) =
        ((stdGaussian (Space d)).map (gainRead β (√(1-β^2)) P)).prod
          ((stdGaussian (ArraySpace (actualCount p H) d)).map (remainder Q)) := by
  dsimp only
  let β := precisionGain u
  let e := actualDirection p H g₁ g₂
  let j := spareID p H
  let a := spareGain e j β
  let Q := lift (d:=d) (observedColumn e j β)
  have hE := actualDirection_unit_sum hp H g₁ g₂
  obtain ⟨hR,hRlo,_⟩ := spareSize_budget hp H g₁ g₂
  obtain ⟨hβ,hβlo,hβhi⟩ := precisionGain_bounds hu
  have hp' : 1-(e j)^2 ≤ β^2 := by
    change 127/128 ≤ (e j)^2 at hRlo
    linarith
  obtain ⟨ha,hQ⟩ := column_geometry e j β hE hR hp' hβhi hβ
  apply spare_read_complement_law _ _ _ (lift_isometry _ hE)
    (lift_isometry _ (basis_unit j)) (lift_isometry _ hQ)
  · rw [Real.sq_sqrt (sub_nonneg.mpr ha)]
    ring
  · rw [Real.sq_sqrt (sub_nonneg.mpr hβhi)]
    ring
  · rw [column_after_shrink]
    ext x ij
    rw [lift_apply]
    change scaledSpare e j a ij.1*x ij.2 = β*(observedColumn e j β ij.1*x ij.2)
    unfold observedColumn a
    have hβN : β ≠ 0 := hβ.ne'
    field_simp [hβN]

end
end ColdStartV13.VisitSparePhysical
