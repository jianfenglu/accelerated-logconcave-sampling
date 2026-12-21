import ColdStartV13.VisitStackTriangularDet
import Mathlib.Algebra.BigOperators.Fin

namespace ColdStartV13.VisitStackNativeDetBook
open Finset ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackTriangularDet ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackScaledExtension
open scoped ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

instance tapeFinite (n : ℕ) : FiniteDimensional ℝ (Tape E n) := by
  induction n with
  | zero => exact inferInstanceAs (FiniteDimensional ℝ (E×E))
  | succ n ih =>
    let _ : FiniteDimensional ℝ (Tape E n) := ih
    exact inferInstanceAs (FiniteDimensional ℝ (Tape E n×(E×E)))

/-- The book is structurally tied to the actual chart. Every entry
records the inverse determinant of exactly the physical local
observation at its own observed ancestor center. -/
inductive Physical : {n : ℕ}→Program E n→(Tape E n≃Tape E n)→(Fin (n+1)→Tape E n→ℝ)→Prop
  | root (r : ℝ) (f : E×E→E) (e : E→E≃E)
      (h : ∀z : E×E,e z.1 z.2=f z)
      (he : ContDiff ℝ 3 (fun z : E×E=>e z.1 z.2))
      (hi : ContDiff ℝ 3 (fun z : E×E=>(e z.1).symm z.2)) :
      Physical (.root r f) (extend (Equiv.refl E) id e) (fun _ z=>|(fderiv ℝ (e z.1).symm z.2).det|)
  | block {n : ℕ} {P : Program E n} {c : Tape E n≃Tape E n} {J : Fin (n+1)→Tape E n→ℝ}
      (hJ : Physical P c J)
      (a b : ℝ) (f : E×(E×E)→E×E) (e : E→(E×E)≃(E×E))
      (h : ∀z : E×(E×E),e z.1 z.2=f z)
      (he : ContDiff ℝ 3 (fun z : E×(E×E)=>e z.1 z.2))
      (hi : ContDiff ℝ 3 (fun z : E×(E×E)=>(e z.1).symm z.2)) :
      Physical (.block P a b f) (extend c (center P) e)
        (Fin.snoc (fun j z=>J j z.1) (fun z=>|(fderiv ℝ (e (center P z.1)).symm z.2).det|))

/-- Native exact product with actual projection to observed centers.
No independent copies of a local stage and no extra determinant costs. -/
theorem product {n : ℕ} (P : Program E n) (h : KnownFibres P) :
    ∃ (c : Tape E n≃Tape E n) (J : Fin (n+1)→Tape E n→ℝ),
      (∀z,c z=chart P z) ∧ ContDiff ℝ 3 c ∧ ContDiff ℝ 3 c.symm ∧ Physical P c J ∧
      (∀y,|(fderiv ℝ c.symm y).det|=∏j,J j y) := by
  induction h with
  | root r f e h he hi =>
    let c := extend (Equiv.refl E) id e
    let J : Fin 1→E×E→ℝ := fun _ z=>|(fderiv ℝ (e z.1).symm z.2).det|
    have hs := extend_jets (Equiv.refl E) id e contDiff_id contDiff_id contDiff_id he hi
    refine ⟨c,J,fun z=>Prod.ext rfl (h z),hs.1,hs.2,.root r f e h he hi,?_⟩
    intro y
    have hT := inverse_append (Equiv.refl E) id e y differentiableAt_id differentiableAt_id
      (hi.differentiable (by simp) (y.1,y.2))
    rw [show (∏j,J j y)=J 0 y from Fin.prod_univ_one _]
    change |(fderiv ℝ (extend (Equiv.refl E) id e).symm y).det|=_
    rw [hT]
    change |(fderiv ℝ (id:E→E) y.1).det| * J 0 y=J 0 y
    rw [fderiv_id]
    change |LinearMap.det (LinearMap.id : E→ₗ[ℝ]E)| * J 0 y=J 0 y
    simp [LinearMap.det_id]
  | @block n P hP a b f e h he hi ih =>
    obtain ⟨C,J,hC,hS,hI,hJ,hD⟩:=ih
    let c := extend C (center P) e
    let k : Fin (n+2)→Tape E (n+1)→ℝ :=
      Fin.snoc (fun j z=>J j z.1) (fun z=>|(fderiv ℝ (e (center P z.1)).symm z.2).det|)
    have hCenter := center_smooth P
    have hs := tape_extend_jets C (center P) e hS hI hCenter he hi
    refine ⟨c,k,?_,hs.1,hs.2,.block hJ a b f e h he hi,?_⟩
    · intro z
      change (C z.1,e (center P (C z.1)) z.2)=
        (chart P z.1,f (center P (chart P z.1),z.2))
      rw [hC]
      exact Prod.ext rfl (h (center P (chart P z.1),z.2))
    · intro y
      rw [Fin.prod_univ_castSucc]
      simp only [k,Fin.snoc_castSucc,Fin.snoc_last]
      rw [←hD]
      exact inverse_append C (center P) e y (hI.differentiable (by simp) _)
        (hCenter.differentiable (by simp) _) (hi.differentiable (by simp) _)
end
end ColdStartV13.VisitStackNativeDetBook
#print axioms ColdStartV13.VisitStackNativeDetBook.product
