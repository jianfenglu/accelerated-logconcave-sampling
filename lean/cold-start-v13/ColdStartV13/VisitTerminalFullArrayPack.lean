import ColdStartV13.VisitTerminalAllLabels
import ColdStartV13.VisitTerminalActualTreeShear
namespace ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitSparePhysical ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTraceExtension ColdStartV13.ComparisonPhysicalDraws
noncomputable section
set_option maxHeartbeats 1000000
abbrev M (p h:ℕ) := dim p h (size p h)
def getRow {p h d:ℕ} (j:Ix p h) : State d (M p h)→L[ℝ]Space d := peek (slot j)
def pack (p h d:ℕ) : State d (M p h)→L[ℝ]B p h d :=
  ((ContinuousLinearMap.fst ℝ _ _).prod (getRow none)).prod
    (ContinuousLinearMap.pi (fun j=>(getRow (some (.inl j))).prod (getRow (some (.inr j)))))
def elem {p h d:ℕ} (j:Ix p h) : B p h d→L[ℝ]Space d :=
  match j with
  | none => (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  | some (.inl w) => (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.snd ℝ _ _))
  | some (.inr w) => (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj w).comp (ContinuousLinearMap.snd ℝ _ _))
def fill (p h d:ℕ) : B p h d→L[ℝ]State d (M p h) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (∑ j:Ix p h,(lift (basis (slot j))).comp (elem j))
theorem block_lift {m d:ℕ} (a b:Fin m) (y:Space d) : readBlock a (lift (basis b) y)=if a=b then y else 0 := by
  by_cases he:a=b
  · subst b; ext v; simp [readBlock_apply,lift_apply,basis]
  · ext v; simp [readBlock_apply,lift_apply,basis,he]
theorem inserted {p h d:ℕ} (k:Fin (M p h)) (x:B p h d) :
    peek k (fill p h d x)=∑j:Ix p h,if k=slot j then elem j x else 0 := by
  change readBlock k ((∑j:Ix p h,(lift (basis (slot j))).comp (elem j)) x)=_
  simp only [sum_apply,ContinuousLinearMap.comp_apply,map_sum,block_lift]
theorem picked {p h d:ℕ} (j:Ix p h) (x:B p h d) : getRow j (fill p h d x)=elem j x := by
  rw [getRow,inserted]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; split_ifs with he
    · exact False.elim (hb (slot_inj he).symm)
    · rfl
  · simp
theorem outside {p h d:ℕ} (k:Fin (M p h)) (hk:∀j:Ix p h,slot j≠k) (x:B p h d) :
    peek k (fill p h d x)=0 := by
  rw [inserted]; simp [fun j=>(hk j).symm]
theorem right_inv (p h d:ℕ) : (pack p h d).comp (fill p h d)=ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext; intro x
  refine Prod.ext ?_ ?_
  · refine Prod.ext rfl ?_
    exact picked none x
  · funext j
    exact Prod.ext (picked (some (.inl j)) x) (picked (some (.inr j)) x)
def native {p h d:ℕ} (E:B p h d≃B p h d) :=
  parallelChart (pack p h d) (fill p h d) (right_inv p h d) E
theorem actual {p h d:ℕ} (E:B p h d≃B p h d) (hE:ContDiff ℝ 3 E) (hI:ContDiff ℝ 3 E.symm) :
    ContDiff ℝ 3 (native E) ∧ ContDiff ℝ 3 (native E).symm ∧
    (∀x, pack p h d (native E x)=E (pack p h d x)) ∧
    (∀x, peek (Fin.last (physicalCount p h+size p h)) (native E x)=peek (Fin.last _) x) ∧
    (∀x w, native E (x+atom (Fin.last (physicalCount p h+size p h)) w)=native E x+atom (Fin.last _) w) := by
  let last := Fin.last (physicalCount p h+size p h)
  have hs (x:B p h d) : peek last (fill p h d x)=0 := outside last not_spare x
  have hAtom (w:Space d) : pack p h d (atom last w)=0 := by
    have hz (j:Ix p h) : getRow j (atom last w)=0 := by
      rw [getRow,peek_atom]; simp only [show slot j≠last from not_spare j,ite_false]
    refine Prod.ext ?_ ?_
    · exact Prod.ext rfl (hz none)
    · funext j; exact Prod.ext (hz (some (.inl j))) (hz (some (.inr j)))
  obtain ⟨hc,hi⟩ := parallelChart_jets _ _ (right_inv p h d) E hE hI
  refine ⟨hc,hi,read_replace _ _ (right_inv p h d) E,?_,?_⟩
  · intro x; change peek last (x+fill p h d _)=_
    rw [map_add,hs,add_zero]
  · intro x w
    change x+atom last w+fill p h d (E (pack p h d (x+atom last w))-pack p h d (x+atom last w))=_
    rw [map_add,hAtom,add_zero]
    change _=x+fill p h d _+atom last w
    abel
end
end ColdStartV13.VisitTerminalFullArrayPack
#print axioms ColdStartV13.VisitTerminalFullArrayPack.actual
