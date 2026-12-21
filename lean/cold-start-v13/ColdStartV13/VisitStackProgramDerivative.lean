import ColdStartV13.VisitStackProgramRegularity

namespace ColdStartV13.VisitStackProgramDerivative
open ContinuousLinearMap ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The last primitive correction, in the precise raw row space. -/
def lastCorrection (f : E×(E×E)→E×E) (x : E×(E×E)) := f x-x.2

/-- Coordinate form of the full source derivative: every actual
local read uses only the corresponding source-direction slot.
No dense derivative in unrelated input rows is introduced. -/
theorem correction_derivative_succ {n : ℕ} {P : Program E n} {a b : ℝ}
    {f : E×(E×E)→E×E} (h : smooth 1 (.block P a b f))
    (x v : Reads E (n+1)) :
    fderiv ℝ (readCorrection (Program.block P a b f)) x v =
      (fderiv ℝ (readCorrection P) x.1 v.1, fderiv ℝ (lastCorrection f) x.2 v.2) := by
  obtain ⟨hP,hf⟩ := h
  have h₁ := ((correction_reg P hP).differentiable one_ne_zero x.1).hasFDerivAt
  have h₂ := ((hf.sub contDiff_snd).differentiable one_ne_zero x.2).hasFDerivAt
  let F := (fderiv ℝ (readCorrection P) x.1).comp
    (ContinuousLinearMap.fst ℝ (Reads E n) (E×(E×E)))
  let G := (fderiv ℝ (lastCorrection f) x.2).comp
    (ContinuousLinearMap.snd ℝ (Reads E n) (E×(E×E)))
  let z : Reads E n×(E×(E×E)) := x
  let g : Reads E n×(E×(E×E))→Array E n×(E×E) := fun z=>(readCorrection P z.1,lastCorrection f z.2)
  have hd : HasFDerivAt g (F.prod G) z :=
    (h₁.comp z (hasFDerivAt_fst (𝕜:=ℝ) (p:=z))).prodMk
      (h₂.comp z (hasFDerivAt_snd (𝕜:=ℝ) (p:=z)))
  change fderiv ℝ g z v = _
  exact DFunLike.congr_fun hd.fderiv v

/-- The other row's cross derivative is identically absent even
after differentiating the derivative field, a distinction used when
testing the radius-normalized stack Hessian. -/
theorem correction_last_jet_field {n : ℕ} {P : Program E n} {a b : ℝ}
    {f : E×(E×E)→E×E} (h : smooth 1 (.block P a b f)) (v : Reads E (n+1)) :
    (fun x : Reads E (n+1)=> (fderiv ℝ (readCorrection (Program.block P a b f)) x v).2) =
      (fun x : Reads E (n+1)=> fderiv ℝ (lastCorrection f) x.2 v.2) := by
  funext x
  rw [correction_derivative_succ h]

#print axioms correction_last_jet_field
end
end ColdStartV13.VisitStackProgramDerivative
