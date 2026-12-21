import ColdStartV13.VisitTerminalAllLabels
namespace ColdStartV13.VisitTerminalRealizeInput
open WithLp
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitLocalActualRayEnvelope
noncomputable section
set_option maxHeartbeats 900000
def oldSlot {p h:ℕ} : Option (N p h)→Fin (actualCount p (h+1))
  | none => rootSlot p (h+1)
  | some w => pickSlot (h+1) (key w)
theorem old_inj {p h:ℕ} : Function.Injective (oldSlot (p:=p) (h:=h)) := by
  rintro (_|x) (_|y) he
  · rfl
  · have hval := congrArg Fin.val he
    change 0=(pickSlot (h+1) (key y)).val at hval
    have := picked_val_pos (H:=h+1) (key y); omega
  · have hval := congrArg Fin.val he
    change (pickSlot (h+1) (key x)).val=0 at hval
    have := picked_val_pos (H:=h+1) (key x); omega
  · exact congrArg some (key_injective (picked_val_inj (present x) (present y) (congrArg Fin.val he)))
def array {n d:ℕ} (Y:Fin n→Space d) : ArraySpace n d := toLp 2 (fun k:Fin n×Fin d=>Y k.1 k.2)
theorem row_array {n d:ℕ} (Y:Fin n→Space d) (i:Fin n) : readBlock i (array Y)=Y i := rfl
def put {p h d:ℕ} (v:Option (N p h)→Space d) : ArraySpace (actualCount p (h+1)) d :=
  array (Function.extend oldSlot v (fun _=>0))
theorem get_put {p h d:ℕ} (v:Option (N p h)→Space d) (j:Option (N p h)) : readBlock (oldSlot j) (put v)=v j :=
  old_inj.extend_apply v (fun _=>0) j
def draw {p h d:ℕ} (g₁ g₂:ℝ) (v:B p h d) : Input p (h+1) d :=
  let A := put (fun i:Option (N p h)=>i.elim v.1.2 (fun w=>(v.2 w).2))
  let W := put (fun i:Option (N p h)=>i.elim 0 (fun w=>(v.2 w).1))
  let Q := lift (d:=d) (actualDirection p (h+1) g₁ g₂)
  ((v.1.1,Q.adjoint A),A,W)
theorem identity_replacement {m d:ℕ} (Q:Space d→L[ℝ]ArraySpace m d) (A:ArraySpace m d) :
    replaceProjection Q (Q.adjoint A) A=A := by simp [replaceProjection]
/-- Every native joint array tuple has a concrete realization as an algorithmic input.
This compares deterministic code only; it does not assert the artificial realization
has the physical history law. The physical law itself lives on the original native array. -/
theorem realized {p h d:ℕ} (g₁ g₂:ℝ) (v:B p h d) : source g₁ g₂ (draw g₁ g₂ v)=v := by
  let g := fun i:Option (N p h)=>i.elim v.1.2 (fun w=>(v.2 w).2)
  let w := fun i:Option (N p h)=>i.elim (0:Space d) (fun w=>(v.2 w).1)
  let Q := lift (d:=d) (actualDirection p (h+1) g₁ g₂)
  refine Prod.ext ?_ ?_
  · refine Prod.ext rfl ?_
    change readBlock (oldSlot none) (replaceProjection Q (Q.adjoint (put g)) (put g))=_
    rw [identity_replacement]; exact get_put g none
  · funext j
    refine Prod.ext ?_ ?_
    · exact get_put w (some j)
    · change readBlock (oldSlot (some j)) (replaceProjection Q (Q.adjoint (put g)) (put g))=_
      rw [identity_replacement]; exact get_put g (some j)
end
end ColdStartV13.VisitTerminalRealizeInput
#print axioms ColdStartV13.VisitTerminalRealizeInput.realized
