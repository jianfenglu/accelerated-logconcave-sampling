import ColdStartV13.VisitActualTraceSlots
import ColdStartV13.VisitTraceExtension
namespace ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceSlots ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning
noncomputable section
set_option maxHeartbeats 650000
def write {m n d : ℕ} (r : Slots m n) (z : Space d × ArraySpace m d) (a : Tape (Space d) n) :=
  z + r.fill (a-r.pack z)
theorem read_write {m n d : ℕ} (r : Slots m n) (hr : r.rows.Nodup)
    (z : Space d × ArraySpace m d) (a : Tape (Space d) n) : r.pack (write r z a) = a := by
  exact read_replace r.pack r.fill (pack_fill r hr) (fun _ => a) z
theorem off_write {m n d : ℕ} (r : Slots m n) (k : Fin m) (hk : k ∉ r.rows)
    (z : Space d × ArraySpace m d) (a : Tape (Space d) n) :
    peek k (write r z a) = peek k z := by
  simp only [write,map_add,peek_fill_zero _ _ hk,add_zero]
theorem write_twice {m n d : ℕ} (r : Slots m n) (hr : r.rows.Nodup) (z : Space d × ArraySpace m d)
    (a b : Tape (Space d) n) : write r (write r z a) b = write r z b := by
  change write r z a + r.fill (b-r.pack (write r z a)) = _
  rw [read_write r hr]
  simp only [write,map_sub]
  abel
def chart {m n d : ℕ} (r : Slots m n) (hr : r.rows.Nodup) (e : Tape (Space d) n ≃ Tape (Space d) n) :=
  parallelChart r.pack r.fill (pack_fill r hr) e
theorem chart_write {m n d : ℕ} (r : Slots m n) (hr : r.rows.Nodup) (e : Tape (Space d) n ≃ Tape (Space d) n)
    (z : Space d × ArraySpace m d) (a : Tape (Space d) n) :
    chart r hr e (write r z a) = write r z (e a) := by
  change write r (write r z a) (e (r.pack (write r z a))) = _
  rw [read_write _ hr,write_twice _ hr]
theorem spare_not_used {p depth nw : ℕ} (i : Clock p) (hi : i ∈ rootIndices p)
    (l : List (Clock p)) (hn : l.length ≤ nw) (hd : l.length ≤ depth) :
    Fin.last (physicalCount p depth+nw) ∉ (slots depth nw i l hn).rows := by
  intro h
  have hl := mem_slots i l hn _ h
  simp only [Fin.val_last] at hl
  have hp : 0 < physicalCount p depth := Nat.zero_lt_succ _
  rcases hl with h|⟨k,hk,he⟩|⟨s,hs,he⟩
  · omega
  · omega
  · have hv := picked_val_lt (physical_path_present i hi s (lt_of_lt_of_le hs hd))
    change (ColdStartV13.ComparisonPhysicalDraws.pickSlot (depth+1) (nodePath i s)).val < physicalCount p depth at hv
    omega
theorem chart_off {m n d : ℕ} (r : Slots m n) (hr : r.rows.Nodup) (e : Tape (Space d) n ≃ Tape (Space d) n)
    (k : Fin m) (hk : k ∉ r.rows) (z : Space d × ArraySpace m d) :
    peek k (chart r hr e z) = peek k z ∧ peek k ((chart r hr e).symm z) = peek k z :=
  ⟨off_write _ _ hk _ _, off_write _ _ hk _ _⟩
end
end ColdStartV13.VisitNativeTraceReinsertion
#print axioms ColdStartV13.VisitNativeTraceReinsertion.chart_write
#print axioms ColdStartV13.VisitNativeTraceReinsertion.spare_not_used
#print axioms ColdStartV13.VisitNativeTraceReinsertion.chart_off
