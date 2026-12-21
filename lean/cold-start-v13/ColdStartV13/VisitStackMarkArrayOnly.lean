import ColdStartV13.VisitStackBookLagAssembly
import ColdStartV13.VisitStackRoutedSmall
import ColdStartV13.VisitNativeTraceRead

namespace ColdStartV13.VisitStackMarkArrayOnly
open MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackBookLagStep
open ColdStartV13.VisitStackBookLagAssembly ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitStackScaledReadRows
open scoped RealInnerProductSpace
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => X×A
local notation "T" => Tape X n

/-- The native physical mark family ignores the raw position covector.
The same actual mark vector is accepted after replacing the raw
covector by another whose array restriction is literally the same. -/
theorem array_congr {ν : Measure X} {R : Radii n} {P : Program X n}
    {c : T≃T} {j : Fin (n+1)→T→ℝ} {y : T} {p : T→L[ℝ]ℝ}
    {M : ReadIdx n→X} (hM : Marked ν R P c j y p M) :
    ∀ q : T→L[ℝ]ℝ, (∀ a : Array X n,p (pack 0 a)=q (pack 0 a)) →
      Marked ν R P c j y q M := by
  induction hM with
  | root t f θ y p =>
    intro q h
    have hp : p.comp (ContinuousLinearMap.inr ℝ X X)=q.comp (ContinuousLinearMap.inr ℝ X X) := by
      apply ContinuousLinearMap.ext
      intro u
      exact h u
    rw [hp]
    exact Marked.root (μ:=ν) t f θ y q
  | @append n R P c j r hr g₁ g₂ f θ y p M mh ih =>
    intro q h
    have hPrefix : ∀ a : Array X n,rawPrefix p (pack 0 a)=rawPrefix q (pack 0 a) := by
      intro a
      exact h (show Array X (n+1) from (a,0))
    have hTail : rawTail p=rawTail q := by
      apply ContinuousLinearMap.ext
      intro v
      change p (0,v)=q (0,v)
      have h₀ := h (show Array X (n+1) from (0,v))
      change p (pack (0:X) (0:Array X n),v)=q (pack (0:X) (0:Array X n),v) at h₀
      rw [pack_zero] at h₀
      exact h₀
    have hOut := Marked.append hr g₁ g₂ f θ y q M (ih (rawPrefix q) hPrefix)
    rw [←hTail] at hOut
    exact hOut

theorem fill_position (r : Slots m n) (x : X) (v : Array X n) :
    (r.fill (pack x v)).1=x := by
  induction r with
  | root => rfl
  | next r w g ih =>
    change (r.fill (pack x v.1)).1+(0+0)=x
    rw [ih,zero_add,add_zero]

def arrayCovector (z : A) : S→L[ℝ]ℝ :=
  ((toDual ℝ A) z).comp (ContinuousLinearMap.snd ℝ X A)

/-- On the genuine full raw tape, replace the complete covector in
the assembled marks by the one physical array score. This is the
exact same vector after restriction through every original tag. -/
theorem ambient {ν : Measure X} {R : Radii n} {P : Program X n}
    {c : T≃T} {j : Fin (n+1)→T→ℝ} {y : T} {M : ReadIdx n→X}
    (r : Slots m n) (p : S→L[ℝ]ℝ) (z : A)
    (hp : ∀a : A,p (0,a)=inner ℝ z a)
    (hM : Marked ν R P c j y (p.comp (r.fill (d:=d))) M) :
    Marked ν R P c j y ((arrayCovector z).comp (r.fill (d:=d))) M := by
  apply array_congr hM
  intro v
  let w := r.fill (pack 0 v)
  have hw : w=(0,w.2) :=
    Prod.ext (fill_position r (0:X) v) rfl
  simp only [ContinuousLinearMap.comp_apply,arrayCovector,toDual_apply_apply]
  change p w=inner ℝ z w.2
  exact (congrArg p hw).trans (hp w.2)

end
end ColdStartV13.VisitStackMarkArrayOnly
#print axioms ColdStartV13.VisitStackMarkArrayOnly.array_congr
#print axioms ColdStartV13.VisitStackMarkArrayOnly.fill_position
#print axioms ColdStartV13.VisitStackMarkArrayOnly.ambient
