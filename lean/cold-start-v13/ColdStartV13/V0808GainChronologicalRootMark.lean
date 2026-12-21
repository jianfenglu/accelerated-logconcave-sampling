import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806NativeMarkedTape
import ColdStartV13.VisitNativeTraceRead

/-! Retain the actual chronological root covector across appended
local blocks. The root port depends on the original raw tape,
original physical root clock/program, and exact root array covector.
It does not require equality of the two full charts or their references. -/
namespace ColdStartV13.V0808GainChronologicalRootMark
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitNativeTraceRead (Slots peek)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagStep (rawPrefix)
open ColdStartV13.VisitStackPaidLagPacking (appendMarks)
open ColdStartV13.V0806NativeMarkedTape (Direct unique)
noncomputable section

variable {d m n : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "S" => X×ArraySpace m d

def rootProgram : {n : ℕ}→Program X n→Program X 0
  | _, .root t f => .root t f
  | _, .block P _ _ _ => rootProgram P

def rootPoint : {n : ℕ}→Tape X n→B
  | 0, y => y
  | n+1, y => rootPoint (n:=n) y.1

def rootInject : (n : ℕ)→B→L[ℝ]Tape X n
  | 0 => ContinuousLinearMap.id ℝ B
  | n+1 => (ContinuousLinearMap.inl ℝ (Tape X n) B).comp (rootInject n)

def rootTag : {n : ℕ}→Slots m n→Fin m
  | _, .root i => i
  | _, .next r _ _ => rootTag r

def rootMark : {n : ℕ}→(ReadIdx n→X)→Bool→X
  | 0, q => q
  | n+1, q => rootMark (n:=n) (fun i=>q (.inl i))

theorem pack_root (r : Slots m n) (y : S) :
    rootPoint (r.pack y)=(y.1,peek (rootTag r) y) := by
  induction r with
  | root i => rfl
  | next r w g ih => exact ih

theorem fill_root (r : Slots m n) (y : B) :
    r.fill (rootInject n y)=(Slots.root (rootTag r)).fill y := by
  induction r with
  | root i => rfl
  | @next n r w g ih =>
    change r.fill (rootInject n y)+(ColdStartV13.VisitNativeTraceRead.atom w (0:X)+
      ColdStartV13.VisitNativeTraceRead.atom g (0:X))=(Slots.root (rootTag r)).fill y
    rw [map_zero,map_zero,zero_add,add_zero,ih]

private theorem transport_covector {μ : Measure X} {P : Program X 0}
    {y : B} {p q : B→L[ℝ]ℝ} {b : Bool→X}
    (hpq : p=q) (h : Direct μ .root P y p b) : Direct μ .root P y q b := by
  cases hpq
  exact h

/-- Recursing through exactly the chosen original rows leaves the root
direct witness with the actual restricted raw covector. -/
theorem cut {μ : Measure X} {R : Radii n} {P : Program X n} {y : Tape X n}
    {p : Tape X n→L[ℝ]ℝ} {m₀ : ReadIdx n→X} (h : Direct μ R P y p m₀) :
    Direct μ .root (rootProgram P) (rootPoint y) (p.comp (rootInject n)) (rootMark m₀) := by
  induction h with
  | root t f θ hθ v p =>
    exact transport_covector (ContinuousLinearMap.comp_id p).symm
      (Direct.root (μ:=μ) t f θ hθ v p)
  | @append n R P r hr a b f θ hθ v p m₀ hm ih =>
    change Direct μ .root (rootProgram P) (rootPoint v.1) (p.comp (rootInject (n+1)))
      (rootMark m₀)
    have he : p.comp (rootInject (n+1))=(rawPrefix p).comp (rootInject n) := by
      apply ContinuousLinearMap.ext
      intro z
      rfl
    exact transport_covector he.symm ih

/-- Same original raw input, same physical root label, same original
root program. This is the exact criterion for cancelling the root
part at uniform ζ=0 on a chronological path. -/
theorem same_selected_root {k : ℕ} {μ : Measure X} {R₁ : Radii n} {R₂ : Radii k}
    {P₁ : Program X n} {P₂ : Program X k} (r₁ : Slots m n) (r₂ : Slots m k)
    (y : S) (p : S→L[ℝ]ℝ) {m₁ : ReadIdx n→X} {m₂ : ReadIdx k→X}
    (h₁ : Direct μ R₁ P₁ (r₁.pack y) (p.comp r₁.fill) m₁)
    (h₂ : Direct μ R₂ P₂ (r₂.pack y) (p.comp r₂.fill) m₂)
    (hp : rootProgram P₁=rootProgram P₂) (hi : rootTag r₁=rootTag r₂) :
    rootMark m₁=rootMark m₂ := by
  have h₁' := cut h₁
  have h₂' := cut h₂
  have hRead : rootPoint (r₁.pack y)=rootPoint (r₂.pack y) := by
    rw [pack_root,pack_root,hi]
  have hCov : (p.comp r₁.fill).comp (rootInject n)=(p.comp r₂.fill).comp (rootInject k) := by
    apply ContinuousLinearMap.ext
    intro z
    change p (r₁.fill (rootInject n z))=p (r₂.fill (rootInject k z))
    rw [fill_root,fill_root,hi]
  rw [hp,hRead] at h₁'
  exact unique (transport_covector hCov h₁') h₂'

end
end ColdStartV13.V0808GainChronologicalRootMark
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRootMark.cut
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRootMark.same_selected_root
#print axioms ColdStartV13.V0808GainChronologicalRootMark.same_selected_root
