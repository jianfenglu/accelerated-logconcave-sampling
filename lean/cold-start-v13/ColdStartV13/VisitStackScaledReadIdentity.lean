import ColdStartV13.VisitStackScaledObservedRead
import ColdStartV13.VisitStackScaledReadRows

namespace ColdStartV13.VisitStackScaledReadIdentity
open ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackScaledObservedRead
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}
local notation "A" => Array E n

/-- On raw readouts, scaling leaves the physical center unchanged
and multiplies just each local W/G input by that block's radius. -/
def scaleReads : {n : ℕ}→Radii n→Reads E n→Reads E n
  | _,.root => id
  | _,.append R r _ => fun z=>(scaleReads R z.1,(z.2.1,r • z.2.2))

theorem scaled_reads (R : Radii n) (P : Program E n) (x : E) (a b : A) :
    readInputs (scaled R P) x (forward R a) (forward R b)=scaleReads R (readInputs P x a b) := by
  induction R with
  | root =>
    cases P
    rfl
  | @append n R r hr ih =>
    cases P with
    | block P a₀ b₀ f =>
      change (readInputs (scaled R P) x (forward R a.1) (forward R b.1),
        (center (scaled R P) (pack x (forward R b.1)),r • a.2))=
        (scaleReads R (readInputs P x a.1 b.1),(center P (pack x b.1),r • a.2))
      rw [ih,pack_forward,(center_and_chart_conjugate R P).1]

/-- The scaled-input read from the inverse observed chart recovers
exactly the same original physical clock read and paid radii on
the same full tape. -/
theorem actual_inverse_scaled_read (R : Radii n) (P : Program E n)
    (e : E×A≃E×A) (h : ∀ z,(e z).1=z.1 ∧ (e z).2=observedArray (scaled R P) z)
    (x : E) (a : A) :
    let b := observedArray P (x,a)
    let z := (x,forward R b)
    readInputs (scaled R P) z.1 (e.symm z).2 z.2 =
      scaleReads R (readInputs P x a b) := by
  intro b z
  have he : e (x,forward R a)=z := by
    apply Prod.ext
    · exact (h (x,forward R a)).1
    · refine (h (x,forward R a)).2.trans ?_
      exact observed_conjugate R P (x,a)
  have hs : e.symm z=(x,forward R a) := by rw [←he,e.symm_apply_apply]
  rw [hs]
  exact scaled_reads R P x a b

#print axioms scaled_reads
#print axioms actual_inverse_scaled_read
end
end ColdStartV13.VisitStackScaledReadIdentity
