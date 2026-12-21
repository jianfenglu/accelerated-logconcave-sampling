import ColdStartV13.VisitTerminalTreePrice
import ColdStartV13.VisitTerminalAllNodeTape
namespace ColdStartV13.VisitTerminalWholePrice
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTerminalTreePrice ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitController
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitArrayConditioning
noncomputable section
open ColdStartV13.VisitGrid ColdStartV13.ComparisonPhysicalDraws
open scoped NNReal
variable {I S B Z : Type*} [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S]
 [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
def fwdL (L U:ℝ≥0) := max 1 (U*max L 1)
def fwdH (L M U V:ℝ≥0) := U*M+V*(max L 1)^2
/-- Forward D and D² do not compound with depth: the global map at each row is
the local function of the original raw-ancestor center. -/
theorem forward (lvl:I→ℕ) (c:I→Bank S I B→Z) (f:I→Z→B≃B) {L M U V:ℝ≥0}
    (hc:∀i,Price (c i) L M) (hf:∀i,Price (fun x:Z×B=>f i x.1 x.2) U V) (k:ℕ) :
    Price (full lvl c f k) (fwdL L U) (fwdH L M U V) := by
  have he (j:ℕ) : Price (earlier (S:=S) (B:=B) lvl j) 1 0 := by
    rw [←funext (select_eq (S:=S) (B:=B) lvl j)]; exact Price.linear _ (select_norm _ _)
  have hr (i:I) : Price (fun x:Bank S I B=>x.2 i) 1 0 := Price.linear ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ S (I→B))) (read_norm i)
  have hh (i:I) : Price (fun x:Bank S I B=>(full lvl c f k x).2 i) (fwdL L U) (fwdH L M U V) := by
    simp only [every_row]
    by_cases h:lvl i<k
    · simp only [h,ite_true]
      have hc' : Price ((c i) ∘ earlier lvl (lvl i)) L M := by simpa using (hc i).comp (he _)
      have hP : Price (fun x:Bank S I B=>(c i (earlier lvl (lvl i) x),x.2 i)) (max L 1) M := by simpa using pair hc' (hr i)
      exact ((hf i).comp hP).enlarge (le_max_right _ _) le_rfl
    · simp only [h,ite_false]
      exact (hr i).enlarge (le_max_left _ _) bot_le
  have h0 : Price (Prod.fst : Bank S I B→S) 1 0 := Price.linear (ContinuousLinearMap.fst ℝ S (I→B)) (base_norm (I:=I) (S:=S) (B:=B))
  have heq : ⇑(full lvl c f k)=(fun x:Bank S I B=>(x.1,fun j=>(full lvl c f k x).2 j)) := funext (fun x=>Prod.ext (unchanged lvl c f k x) rfl)
  rw [heq]
  simpa [fwdL] using pair h0 (Price.pi' hh)
/-- Explicit inverse recursion only over tree depths; max (not sum or product) over
all siblings. This price can be specialized to actual center and block estimates. -/
def invBudget (b h:ℝ≥0) : ℕ→ℝ≥0×ℝ≥0
  | 0=>(1,0)
  | k+1=>(b*(invBudget b h k).1,b*(invBudget b h k).2+h*(invBudget b h k).1^2)
theorem inverse (lvl:I→ℕ) (c:I→Bank S I B→Z) (f:I→Z→B≃B) {L M U V:ℝ≥0}
    (hc:∀i,Price (c i) L M) (hi:∀i,Price (fun x:Z×B=>(f i x.1).symm x.2) U V) (k:ℕ) :
    let R := invBudget (fwdL L U) (fwdH L M U V) k
    Price (full lvl c f k).symm R.1 R.2 := by
  induction k with
  | zero => exact Price.linear (ContinuousLinearMap.id ℝ _) (by change ‖ContinuousLinearMap.id ℝ _‖ ≤ (1:ℝ); exact ContinuousLinearMap.norm_id_le)
  | succ k ih =>
    have h := price_layer lvl c (fun i z=>(f i z).symm) hc hi k
    exact h.comp ih
theorem gather_priced {p depth d:ℕ} (i:Clock p) (hi:i∈rootIndices p) (l:List (Clock p)) (h:l.length≤depth) :
    Priced (gather (d:=d) i hi l h) := by
  induction l with
  | nil => exact Priced.linear (ContinuousLinearMap.fst ℝ (Space d×Space d) (N p depth→Space d×Space d))
  | cons j l ih =>
    have hl : l.length<depth := by simpa only [List.length_cons,Nat.succ_le_iff] using h
    exact (ih hl.le).pair (Priced.linear ((ContinuousLinearMap.proj (atNode i hi l hl)).comp (ContinuousLinearMap.snd ℝ (Space d×Space d) (N p depth→Space d×Space d))))
end
end ColdStartV13.VisitTerminalWholePrice
#print axioms ColdStartV13.VisitTerminalWholePrice.forward
#print axioms ColdStartV13.VisitTerminalWholePrice.inverse
