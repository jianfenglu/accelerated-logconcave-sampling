import ColdStartV13.VisitNativeTraceReinsertion
import ColdStartV13.VisitTriangularTrace

namespace ColdStartV13.VisitNativeFixedPosition
open ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitArrayConditioning
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def position (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (n : ℕ)→Tape E n →L[ℝ] E
  | 0 => ContinuousLinearMap.fst ℝ E E
  | n+1 => (position E n).comp (ContinuousLinearMap.fst ℝ (Tape E n) (E×E))

theorem position_extend {n : ℕ} (e : Tape E n ≃ Tape E n)
    (C : Tape E n→E) (f : E→(E×E)≃(E×E))
    (h : ∀ z,position E n (e z)=position E n z) :
    ∀ z, position E (n+1) (extend e C f z)=position E (n+1) z := by
  intro z
  exact h z.1

theorem position_pack {m n d : ℕ} (r : Slots m n) (z : Space d×ArraySpace m d) :
    position (Space d) n (r.pack z)=z.1 := by
  induction r with
  | root k => rfl
  | next r w g ih =>
    exact ih

theorem position_fill {m n d : ℕ} (r : Slots m n) (a : Tape (Space d) n) :
    (r.fill a).1=position (Space d) n a := by
  induction r with
  | root k => rfl
  | next r w g ih =>
    change (r.fill a.1).1+(0+0)=position (Space d) _ a.1
    simpa only [add_zero] using ih a.1

theorem chart_fixed {m n d : ℕ} (r : Slots m n) (hr : r.rows.Nodup)
    (e : Tape (Space d) n ≃ Tape (Space d) n)
    (he : ∀ a,position (Space d) n (e a)=position (Space d) n a)
    (z : Space d×ArraySpace m d) :
    (chart r hr e z).1=z.1 := by
  change z.1+(r.fill (e (r.pack z)-r.pack z)).1=z.1
  rw [position_fill,map_sub,he,sub_self,add_zero]

#print axioms chart_fixed
end
end ColdStartV13.VisitNativeFixedPosition
