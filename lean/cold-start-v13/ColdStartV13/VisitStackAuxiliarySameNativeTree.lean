import ColdStartV13.VisitTerminalFullArrayPack

namespace ColdStartV13.VisitStackAuxiliarySameNativeTree
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "T" => State d (M p h)

/-- Reading the original root and every actual W/G row pins the full
native chart pointwise, including its complement. This is what allows
the old density strict witness and the literal local Book to be the
same C, not two couplings agreeing only after freezing one row. -/
theorem actual (C D : T≃T)
    (hC : ∃ E : B p h d≃B p h d,C=native E)
    (hD : ∃ E : B p h d≃B p h d,D=native E)
    (hY : ∀x,(C x).1=(D x).1)
    (hZ : ∀x,peek (slot none) (C x)=peek (slot none) (D x))
    (hRow : ∀ x (w : N p h),
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
      (peek (slot (some (.inl w))) (D x),peek (slot (some (.inr w))) (D x))) :
    C=D := by
  obtain ⟨E,rfl⟩ := hC
  obtain ⟨F,rfl⟩ := hD
  apply Equiv.ext
  intro x
  have hp : pack p h d (native E x)=pack p h d (native F x) := by
    exact Prod.ext (Prod.ext (hY x) (hZ x)) (funext (hRow x))
  have hE : pack p h d (native E x)=E (pack p h d x) :=
    read_replace _ _ (right_inv p h d) E x
  have hF : pack p h d (native F x)=F (pack p h d x) :=
    read_replace _ _ (right_inv p h d) F x
  have hEF := hE.symm.trans (hp.trans hF)
  change x+fill p h d (E (pack p h d x)-pack p h d x)=
    x+fill p h d (F (pack p h d x)-pack p h d x)
  rw [hEF]

/-- Form only the root shear from the exact original post-root block:
its root value is determined from Y and the raw starting X. -/
theorem final (C D : T≃T)
    (hC : ∃ E : B p h d≃B p h d,C=native E)
    (hD : ∃ E : B p h d≃B p h d,D=native E)
    (hYC : ∀x,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x))
    (hYD : ∀x,(D x).1=x.1+(1/2:ℝ) • peek (slot none) (D x))
    (hY : ∀x,(C x).1=(D x).1)
    (hRow : ∀ x (w : N p h),
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
      (peek (slot (some (.inl w))) (D x),peek (slot (some (.inr w))) (D x))) :
    C=D := by
  apply actual C D hC hD hY _ hRow
  intro x
  have e := hY x
  rw [hYC,hYD,add_left_cancel_iff] at e
  have f := congrArg (fun v : X=>(2:ℝ) • v) e
  simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using f

end
end ColdStartV13.VisitStackAuxiliarySameNativeTree
#print axioms ColdStartV13.VisitStackAuxiliarySameNativeTree.actual
#print axioms ColdStartV13.VisitStackAuxiliarySameNativeTree.final
