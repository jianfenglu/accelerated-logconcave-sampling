import ColdStartV13.VisitTerminalWholePrice
namespace ColdStartV13.VisitTerminalDeltaChart
open ColdStartV13.VisitTerminalWholePrice ColdStartV13.VisitTerminalTreePrice
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitFreshRootHigher
open scoped NNReal
noncomputable section
variable {I S B Z : Type*} [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S]
 [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
/-- The output of the complete finite tree is I+Delta. Its Lipschitz defect is controlled
by the *individual corrections*, not by the Lipschitz factor of the entire chart. -/
theorem delta (lvl:I→ℕ) (c:I→Bank S I B→Z) (f:I→Z→B≃B) {L M U V:ℝ≥0}
    (hc:∀i,Price (c i) L M) (hf:∀i,Price (fun x:Z×B=>f i x.1 x.2-x.2) U V) (k:ℕ) :
    Price (fun x=>full lvl c f k x-x) (U*max L 1) (fwdH L M U V) := by
  let D := Bank S I B
  have zeS : Price (fun _:D=>(0:S)) 0 0 := Price.linear (0:D→L[ℝ]S) (by simp)
  have zeB : Price (fun _:D=>(0:B)) 0 0 := Price.linear (0:D→L[ℝ]B) (by simp)
  have hh (i:I) : Price (fun x:D=>(full lvl c f k x).2 i-x.2 i) (U*max L 1) (fwdH L M U V) := by
    simp only [every_row]
    by_cases h:lvl i<k
    · simp only [h,ite_true]
      have he : Price (earlier (S:=S) (B:=B) lvl (lvl i)) 1 0 := by
        rw [←funext (select_eq (S:=S) (B:=B) lvl (lvl i))]; exact Price.linear _ (select_norm _ _)
      have hci : Price ((c i) ∘ earlier lvl (lvl i)) L M := by simpa using (hc i).comp he
      have hr : Price (fun x:D=>x.2 i) 1 0 := Price.linear ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ S (I→B))) (read_norm i)
      have hP : Price (fun x:D=>(c i (earlier lvl (lvl i) x),x.2 i)) (max L 1) M := by simpa using pair hci hr
      exact (hf i).comp hP
    · simp only [h,ite_false,sub_self]
      exact zeB.enlarge zero_le zero_le
  have heq : (fun x=>full lvl c f k x-x) = fun x:D=>((0:S),fun i=>(full lvl c f k x).2 i-x.2 i) := by
    funext x; refine Prod.ext ?_ rfl
    change (full lvl c f k x).1-x.1=0; rw [unchanged,sub_self]
  rw [heq]
  simpa using pair zeS (Price.pi' hh)
variable {X:Type*} [NormedAddCommGroup X]
/-- A global inverse already exists; first derivative can be priced directly in the
raw block sup norm, independent of depth and inverse radius. -/
theorem inv_two (E:X≃X) {L:ℝ≥0} (hL:(L:ℝ)≤1/2) (h:LipschitzWith L (fun x=>E x-x)) :
    LipschitzWith 2 E.symm := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  rw [dist_eq_norm,dist_eq_norm]
  have hs := h.norm_sub_le (E.symm x) (E.symm y)
  simp only [E.apply_symm_apply] at hs
  have he : E.symm x-E.symm y=(x-y)-((x-E.symm x)-(y-E.symm y)) := by abel
  have hh : ‖E.symm x-E.symm y‖≤‖x-y‖+‖(x-E.symm x)-(y-E.symm y)‖ := by
    calc
      _ = ‖(x-y)-((x-E.symm x)-(y-E.symm y))‖ := congrArg norm he
      _ ≤ _ := norm_sub_le _ _
  have h2 := mul_le_mul_of_nonneg_right hL (norm_nonneg (E.symm x-E.symm y))
  change _≤2*‖x-y‖; linarith
end
end ColdStartV13.VisitTerminalDeltaChart
#print axioms ColdStartV13.VisitTerminalDeltaChart.delta
#print axioms ColdStartV13.VisitTerminalDeltaChart.inv_two
