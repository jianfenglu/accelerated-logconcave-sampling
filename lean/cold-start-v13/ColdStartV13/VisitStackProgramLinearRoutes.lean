import ColdStartV13.VisitStackProgramRoutes

namespace ColdStartV13.VisitStackProgramLinearRoutes
open ContinuousLinearMap ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackRawObservedEquation
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Center : {n : ℕ}→Program E n→(E×Array E n)→L[ℝ]E
  | _, .root a _ =>
      ContinuousLinearMap.fst ℝ E E + a • ContinuousLinearMap.snd ℝ E E
  | n+1, .block P a b _ =>
      let T := Array E n
      let S := E×E
      let q := ContinuousLinearMap.snd ℝ E (T×S)
      let pre := (ContinuousLinearMap.fst ℝ E (T×S)).prod ((ContinuousLinearMap.fst ℝ T S).comp q)
      let last := (ContinuousLinearMap.snd ℝ T S).comp q
      (Center P).comp pre + a • ((ContinuousLinearMap.fst ℝ E E).comp last)
        + b • ((ContinuousLinearMap.snd ℝ E E).comp last)

theorem center_eq {n : ℕ} (P : Program E n) (x : E) (a : Array E n) :
    Center P (x,a)=center P (pack x a) := by
  induction P with
  | root r f => rfl
  | @block n P r s f ih =>
    change Center P (x,a.1)+r • a.2.1+s • a.2.2=
      center P (pack x a.1)+r • a.2.1+s • a.2.2
    rw [ih]

def allReads : {n : ℕ}→Program E n→(E×(Array E n×Array E n))→L[ℝ]Reads E n
  | _, .root .. =>
      (ContinuousLinearMap.fst ℝ E (E×E)).prod
        ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E×E)))
  | n+1, .block P _ _ _ =>
      let T := Array E n
      let S := E×E
      let p := ContinuousLinearMap.fst ℝ E ((T×S)×(T×S))
      let q := ContinuousLinearMap.snd ℝ E ((T×S)×(T×S))
      let a := (ContinuousLinearMap.fst ℝ (T×S) (T×S)).comp q
      let b := (ContinuousLinearMap.snd ℝ (T×S) (T×S)).comp q
      let a₀ := (ContinuousLinearMap.fst ℝ T S).comp a
      let b₀ := (ContinuousLinearMap.fst ℝ T S).comp b
      let a₁ := (ContinuousLinearMap.snd ℝ T S).comp a
      ((allReads P).comp (p.prod (a₀.prod b₀))).prod (((Center P).comp (p.prod b₀)).prod a₁)

theorem allReads_eq {n : ℕ} (P : Program E n) (x : E) (a b : Array E n) :
    allReads P (x,a,b)=readInputs P x a b := by
  induction P with
  | root r f => rfl
  | @block n P r s f ih =>
    change (allReads P (x,a.1,b.1),(Center P (x,b.1),a.2)) =
      (readInputs P x a.1 b.1,(center P (pack x b.1),a.2))
    rw [ih,center_eq]

def Lx {n : ℕ} (P : Program E n) : E→L[ℝ]Reads E n :=
  (allReads P).comp (inl ℝ E (Array E n×Array E n))
def La {n : ℕ} (P : Program E n) : Array E n→L[ℝ]Reads E n :=
  (allReads P).comp ((inr ℝ E (Array E n×Array E n)).comp
    (inl ℝ (Array E n) (Array E n)))
def Lb {n : ℕ} (P : Program E n) : Array E n→L[ℝ]Reads E n :=
  (allReads P).comp ((inr ℝ E (Array E n×Array E n)).comp
    (inr ℝ (Array E n) (Array E n)))

/-- Explicit decomposition into the original position, raw-tape and
already-observed ancestor linear routes. The middle term never reads
an ancestor's raw tape in place of its observed value. -/
theorem routed_exact {n : ℕ} (P : Program E n) (x : E) (a b : Array E n) :
    readInputs P x a b=Lx P x+La P a+Lb P b := by
  rw [←allReads_eq]
  change allReads P (x,a,b)=allReads P (x,0,0)+allReads P (0,a,0)+allReads P (0,0,b)
  rw [←map_add,←map_add]
  congr 1
  simp only [Prod.mk_add_mk,add_zero,zero_add]

#print axioms routed_exact
end
end ColdStartV13.VisitStackProgramLinearRoutes
