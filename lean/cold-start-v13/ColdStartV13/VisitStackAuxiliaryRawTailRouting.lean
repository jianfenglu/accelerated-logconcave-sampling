import ColdStartV13.VisitStackBookLagStep
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitCoefficientFreshRefresh

namespace ColdStartV13.VisitStackAuxiliaryRawTailRouting
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitStackBookLagStep
open ColdStartV13.VisitCoefficientFreshRefresh
open scoped RealInnerProductSpace
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => X×A

/-- Reinserting the last W and G directions of the chronological
trace never moves the physical position or any other source slot. -/
theorem fill_tail (r : Slots m n) (w g : Fin m) (z : X×X) :
    (Slots.next r w g).fill ((0 : Tape X n),z) =
      ((0 : X),port w z.1+port g z.2) := by
  change r.fill (0 : Tape X n)+(atom w z.1+atom g z.2)=_
  rw [map_zero,zero_add]
  change ((0:X)+0,port w z.1+port g z.2)=((0:X),port w z.1+port g z.2)
  rw [zero_add]

/-- Earlier rows retain exactly the same raw physical coordinates
when a later pair is appended to the chronological Book. -/
theorem fill_prefix (r : Slots m n) (w g : Fin m) (z : Tape X n) :
    (Slots.next r w g).fill (z,(0 : X×X))=r.fill z := by
  change r.fill z+(atom w (0:X)+atom g (0:X))=_
  simp only [map_zero,add_zero]

theorem raw_prefix (r : Slots m n) (w g : Fin m) (p : S→L[ℝ]ℝ) :
    rawPrefix (p.comp (Slots.next r w g).fill)=p.comp r.fill := by
  apply ContinuousLinearMap.ext
  intro z
  change p ((Slots.next r w g).fill (z,(0:X×X)))=p (r.fill z)
  rw [fill_prefix]

/-- Terminal root insertion keeps the same position coordinate zero
for pure block tests, so the ambient momentum formula still applies. -/
theorem fill_root (w : Fin m) (z : X) :
    (Slots.root w).fill ((0 : X),z)=((0:X),port w z) := rfl

def pairPort (w g : Fin m) : (X×X)→L[ℝ]A :=
  (port w).comp (ContinuousLinearMap.fst ℝ X X)+
    (port g).comp (ContinuousLinearMap.snd ℝ X X)

/-- Restricting the literal ambient raw log derivative in an actual
Book gives exactly its momentum covector on the last physical ports.
No regression onto a surrogate W/G distribution is involved. -/
theorem raw_tail (r : Slots m n) (w g : Fin m) (p : S→L[ℝ]ℝ) (v : A)
    (hp : ∀ u : A,p (0,u)=inner ℝ v u) :
    rawTail (p.comp (Slots.next r w g).fill)=(innerSL ℝ v).comp (pairPort w g) := by
  apply ContinuousLinearMap.ext
  intro z
  change p ((Slots.next r w g).fill ((0 : Tape X n),z))=
    inner ℝ v (port w z.1+port g z.2)
  rw [fill_tail]
  exact hp _
end
end ColdStartV13.VisitStackAuxiliaryRawTailRouting
#print axioms ColdStartV13.VisitStackAuxiliaryRawTailRouting.fill_tail
#print axioms ColdStartV13.VisitStackAuxiliaryRawTailRouting.raw_tail
#print axioms ColdStartV13.VisitStackAuxiliaryRawTailRouting.fill_prefix
#print axioms ColdStartV13.VisitStackAuxiliaryRawTailRouting.raw_prefix
#print axioms ColdStartV13.VisitStackAuxiliaryRawTailRouting.fill_root
