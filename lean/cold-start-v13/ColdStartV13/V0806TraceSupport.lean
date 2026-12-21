import ColdStartV13.VisitNativeTraceRead

namespace ColdStartV13.V0806TraceSupport
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitNativeTraceRead
noncomputable section
variable {m n d : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace m d

/-- No injectivity of the row list is required: equality of packed
states already recovers the position and all *used* coordinates. -/
theorem unpack_eq (r : Slots m n) (x y : S) (h : r.pack x=r.pack y) :
    x.1=y.1 ∧ ∀j∈r.rows,peek j x=peek j y := by
  induction r with
  | root j =>
    change (x.1,peek j x)=(y.1,peek j y) at h
    refine ⟨congrArg (fun v : X×X=>v.1) h,?_⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact congrArg Prod.snd h
  | next r a b ih =>
    obtain ⟨hX,hR⟩ := ih (congrArg Prod.fst h)
    refine ⟨hX,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with e|hj
    · subst j; exact congrArg (fun z=>z.2.1) h
    rcases List.mem_cons.mp hj with e|hj
    · subst j; exact congrArg (fun z=>z.2.2) h
    exact hR j hj

/-- A chronological chart is uniquely fixed by its action on the
packed trace and literal identity on every ambient complement row.
This includes unused physical and padded labels, not merely the spare. -/
theorem ext (r : Slots m n) (x y : S) (h : r.pack x=r.pack y)
    (hc : ∀j∉r.rows,peek j x=peek j y) : x=y := by
  obtain ⟨hX,hR⟩ := unpack_eq r x y h
  refine Prod.ext hX ?_
  apply PiLp.ext
  rintro ⟨j,k⟩
  exact congrArg (fun z : X=>z k) (if hj : j∈r.rows then hR j hj else hc j hj)

#print axioms ext
end
end ColdStartV13.V0806TraceSupport
