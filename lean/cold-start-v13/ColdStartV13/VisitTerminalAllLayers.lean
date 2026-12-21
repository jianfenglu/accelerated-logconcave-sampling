import ColdStartV13.VisitTerminalUnitTaggedDensity
import Mathlib.Analysis.Calculus.ContDiff.Operations
namespace ColdStartV13.VisitTerminalAllLayers
open Set
noncomputable section
variable {I S B Z : Type*} [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S]
 [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
abbrev Bank (S I B : Type*) := S × (I→B)
def earlier (lvl:I→ℕ) (k:ℕ) (x:Bank S I B) : Bank S I B :=
  (x.1,fun i=>if lvl i<k then x.2 i else 0)
theorem earlier_C (lvl:I→ℕ) (k:ℕ) : ContDiff ℝ 3 (earlier (S:=S) (B:=B) lvl k) := by
  apply contDiff_fst.prodMk
  apply contDiff_pi.mpr; intro i
  by_cases h : lvl i<k
  · simpa only [h,ite_true,Function.comp_def] using (contDiff_apply ℝ B i).comp (contDiff_snd : ContDiff ℝ 3 (Prod.snd : Bank S I B→_))
  · simpa only [h,ite_false] using (contDiff_const : ContDiff ℝ 3 (fun _:Bank S I B=>(0:B)))
def setLayer (lvl:I→ℕ) (center:I→Bank S I B→Z) (f:I→Z→B→B) (k:ℕ) (x:Bank S I B) : Bank S I B :=
  (x.1,fun i=>if lvl i=k then f i (center i (earlier lvl k x)) (x.2 i) else x.2 i)
omit [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem earlier_set (lvl:I→ℕ) (center:I→Bank S I B→Z) (f:I→Z→B→B) {i k:ℕ} (hik:i≤k) (x:Bank S I B) :
    earlier lvl i (setLayer lvl center f k x)=earlier lvl i x := by
  refine Prod.ext ?_ ?_; · rfl
  funext j
  by_cases h : lvl j < i
  · simp [earlier,setLayer,h,(lt_of_lt_of_le h hik).ne]
  · simp [earlier,h]
theorem set_C (lvl:I→ℕ) (center:I→Bank S I B→Z) (hc:∀i,ContDiff ℝ 3 (center i))
    (f:I→Z→B→B) (hf:∀i,ContDiff ℝ 3 (Function.uncurry (f i))) (k:ℕ) :
    ContDiff ℝ 3 (setLayer lvl center f k) := by
  apply contDiff_fst.prodMk
  apply contDiff_pi.mpr; intro i
  have hR : ContDiff ℝ 3 (fun x:Bank S I B=>x.2 i) := (contDiff_apply ℝ B i).comp contDiff_snd
  by_cases h : lvl i=k
  · simp only [h,ite_true]
    exact (hf i).comp (((hc i).comp (earlier_C lvl k)).prodMk hR)
  · simpa only [h,ite_false] using hR
def layer (lvl:I→ℕ) (center:I→Bank S I B→Z) (f:I→Z→B≃B) (k:ℕ) : Bank S I B ≃ Bank S I B where
  toFun := setLayer lvl center (fun i z=>f i z) k
  invFun := setLayer lvl center (fun i z=>(f i z).symm) k
  left_inv x := by
    refine Prod.ext ?_ ?_; · rfl
    funext i
    change (if _ then (f i _).symm _ else _)=_
    rw [earlier_set lvl center _ (le_refl k)]
    by_cases h : lvl i=k <;> simp [h,setLayer]
  right_inv x := by
    refine Prod.ext ?_ ?_; · rfl
    funext i
    change (if _ then (f i _) _ else _)=_
    rw [earlier_set lvl center _ (le_refl k)]
    by_cases h : lvl i=k <;> simp [h,setLayer]
/-- Install the descendants *first*. Distinct siblings update simultaneously, always
reading their genuine raw ancestry before any ancestor is changed. -/
def full (lvl:I→ℕ) (center:I→Bank S I B→Z) (f:I→Z→B≃B) : ℕ→Bank S I B≃Bank S I B
  | 0 => Equiv.refl _
  | k+1 => (layer lvl center f k).trans (full lvl center f k)
omit [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem unchanged (lvl:I→ℕ) (center:I→Bank S I B→Z) (f:I→Z→B≃B) (k:ℕ) (x:Bank S I B) :
    (full lvl center f k x).1=x.1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih _
omit [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem every_row (lvl:I→ℕ) (center:I→Bank S I B→Z) (f:I→Z→B≃B) (k:ℕ) (i:I) (x:Bank S I B) :
    (full lvl center f k x).2 i=if lvl i<k then f i (center i (earlier lvl (lvl i) x)) (x.2 i) else x.2 i := by
  induction k generalizing x with
  | zero => simp [full]
  | succ k ih =>
    change (full lvl center f k (setLayer lvl center (fun j z=>f j z) k x)).2 i=_
    rw [ih]
    rcases lt_trichotomy (lvl i) k with h|h|h
    · simp only [h,ite_true,earlier_set lvl center _ h.le]
      simp [setLayer,h.ne,Nat.lt_succ_of_lt h]
    · simp [h,setLayer]
    · simp [setLayer,h.not_gt,h.ne',not_lt.mpr (Nat.succ_le_of_lt h)]
theorem jets (lvl:I→ℕ) (center:I→Bank S I B→Z) (hc:∀i,ContDiff ℝ 3 (center i)) (f:I→Z→B≃B)
    (hf:∀i,ContDiff ℝ 3 (fun a:Z×B=>f i a.1 a.2))
    (hi:∀i,ContDiff ℝ 3 (fun a:Z×B=>(f i a.1).symm a.2)) (k:ℕ) :
    ContDiff ℝ 3 (full lvl center f k) ∧ ContDiff ℝ 3 (full lvl center f k).symm := by
  induction k with
  | zero => exact ⟨contDiff_id,contDiff_id⟩
  | succ k ih => exact ⟨ih.1.comp (set_C lvl center hc (fun i z=>f i z) hf k),(set_C lvl center hc (fun i z=>(f i z).symm) hi k).comp ih.2⟩
end
end ColdStartV13.VisitTerminalAllLayers
#print axioms ColdStartV13.VisitTerminalAllLayers.every_row
#print axioms ColdStartV13.VisitTerminalAllLayers.jets
