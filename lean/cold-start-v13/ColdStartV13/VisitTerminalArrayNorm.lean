import ColdStartV13.VisitTerminalFullArrayPack
namespace ColdStartV13.VisitTerminalArrayNorm
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitSparePhysical ColdStartV13.ComparisonPhysicalDraws
noncomputable section
theorem ins {m d:ℕ} (i:Fin m) : ‖lift (d:=d) (basis i)‖≤1 := by
  have he := ContinuousLinearMap.norm_adjoint_comp_self (lift (d:=d) (basis i))
  rw [lift_isometry _ (basis_unit i)] at he
  have h := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=Space d)
  nlinarith only [he,h,sq_nonneg (‖lift (d:=d) (basis i)‖-1)]
theorem rd {m d:ℕ} (i:Fin m) (x:State d m) : ‖peek i x‖≤‖x‖ := by
  have he : peek i x=(lift (basis i)).adjoint x.2 := by ext k; exact (basis_adjoint i x.2 k).symm
  rw [he]
  refine ((lift (basis i)).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ins i)).trans (le_max_right _ _)
theorem pack_le (p h d:ℕ) : ‖pack p h d‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]
  refine max_le (max_le (le_max_left _ _) (rd _ _)) ?_
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2; intro i
  exact max_le (rd _ _) (rd _ _)
theorem elem_le {p h d:ℕ} (j:Ix p h) (x:B p h d) : ‖elem j x‖≤‖x‖ := by
  cases j with
  | none => exact (le_max_right _ _).trans (le_max_left _ _)
  | some j =>
    cases j with
    | inl w => exact (le_max_left _ _).trans ((norm_le_pi_norm x.2 w).trans (le_max_right _ _))
    | inr w => exact (le_max_right _ _).trans ((norm_le_pi_norm x.2 w).trans (le_max_right _ _))
theorem fill_le (p h d:ℕ) : ‖fill p h d‖≤(M p h:ℝ)+1 := by
  have hi := Fintype.card_le_of_injective (slot (p:=p) (h:=h)) slot_inj
  have hcard : (Fintype.card (Ix p h):ℝ)≤(M p h:ℝ) := by exact_mod_cast (by simpa only [Fintype.card_fin] using hi : Fintype.card (Ix p h)≤M p h)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity); intro x
  apply max_le
  · have hx : ‖x.1.1‖≤‖x‖ := (le_max_left _ _).trans (le_max_left _ _)
    exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [show 0≤(M p h:ℝ) by positivity]))
  · change ‖(∑j:Ix p h,(lift (basis (slot j))).comp (elem j)) x‖≤_
    simp only [sum_apply,ContinuousLinearMap.comp_apply]
    calc
      _ ≤ ∑ j:Ix p h, ‖lift (basis (slot j)) (elem j x)‖ := norm_sum_le _ _
      _ ≤ ∑ _:Ix p h, ‖x‖ := Finset.sum_le_sum (fun j _=>((lift (basis (slot j))).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ins _)).trans (elem_le j x)))
      _ ≤ _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; gcongr; linarith
end
end ColdStartV13.VisitTerminalArrayNorm
#print axioms ColdStartV13.VisitTerminalArrayNorm.fill_le
