import ColdStartV13.VisitStackActualReferenceProduct
import ColdStartV13.VisitStackObservedLagSum

namespace ColdStartV13.VisitStackActualRelativeLog
open Set MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackThermalProgram
open ColdStartV13.VisitStackConditionalReference ColdStartV13.VisitStackNativeDetBook
open ColdStartV13.VisitStackScaledObservedRead ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitFreshPullback
open private gaussianPDF'_pos from ColdStartV13.VisitFreshPullback
open scoped BigOperators ContDiff
noncomputable section

variable {d n : ℕ}
local notation "E" => Space d
local notation "T" => Tape E n
local notation "A" => Array E n

theorem gamma_positive (z : T) : 0<gammaTape z := by
  induction n with
  | zero => exact gaussianPDF'_pos _
  | succ n ih =>
    exact mul_pos (ih z.1) (mul_pos (gaussianPDF'_pos _) (gaussianPDF'_pos _))

def observed (c : T≃T) (f : T→ℝ) (z : T) :=
  |(fderiv ℝ c.symm z).det| * f (c.symm z)

def relative (f ref : T→ℝ) (z : T) : ℝ := Real.log (f z)-Real.log (ref z)

/-- The two true relative likelihoods have exactly the old summed
log defects. Raw density need not be Gaussian; only its reference
factor is used and no normalizing constant is recomputed. -/
theorem actual {μ : Measure E} [IsProbabilityMeasure μ] {R : Radii n}
    {P : Program E n} {r : ℝ} {c : T≃T}
    {j : Fin (n+1)→T→ℝ} (B : Book μ R P r c j) (hr : 0<r)
    (f : T→ℝ) (hf : ∀z,0<f z) :
    (fun y=>relative (observed c f) (obsRef μ P r) y-relative f (rawRef μ) (c.symm y))=
      fun y=>∑i,j i y := by
  funext y
  have hraw : 0<rawRef μ (c.symm y) := mul_pos (heat_pos μ (by norm_num) _) (gamma_positive _)
  have hobs : 0<obsRef μ P r y := mul_pos (heat_pos μ hr _) (gamma_positive _)
  have hExp : 0<∏i,Real.exp (j i y) := prod_pos (fun i _=>Real.exp_pos _)
  have hFactor := VisitStackActualReferenceProduct.actual B y
  have hdet : 0 < |(fderiv ℝ c.symm y).det| :=
    pos_of_mul_pos_left (hFactor.symm ▸ mul_pos hobs hExp) hraw.le
  have hLog := congrArg Real.log hFactor
  rw [Real.log_mul hdet.ne' hraw.ne',Real.log_mul hobs.ne' hExp.ne',
    Real.log_prod (fun i _=>(Real.exp_pos (j i y)).ne')] at hLog
  simp only [Real.log_exp] at hLog
  unfold relative observed
  rw [Real.log_mul hdet.ne' (hf _).ne']
  linarith

/-- Put the exact log telescope on the original scaled observed
position and array. The single coordinate conjugacy is used on
both likelihoods and on all marked factors. -/
theorem scaled {μ : Measure E} [IsProbabilityMeasure μ] {R : Radii n}
    {P : Program E n} {r : ℝ} {c : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book μ R P r c j) (hr : 0<r) (f : T→ℝ) (hf : ∀z,0<f z) :
    let D := (scalePair R).symm.trans (tapeIso n : (E×A)≃L[ℝ]T)
    let e := (D.toEquiv.trans c).trans D.symm.toEquiv
    let raw := relative f (rawRef μ) ∘ D
    let obs := relative (observed c f) (obsRef μ P r) ∘ D
    (fun y=>obs y-raw (e.symm y))=fun y=>∑i,j i (D y) := by
  intro D e raw obs
  funext y
  have H := congrFun (actual B hr f hf) (D y)
  change relative (observed c f) (obsRef μ P r) (D y)-
    relative f (rawRef μ) (D (D.symm (c.symm (D y))))=_
  rw [D.apply_symm_apply]
  exact H
end
end ColdStartV13.VisitStackActualRelativeLog
#print axioms ColdStartV13.VisitStackActualRelativeLog.actual
#print axioms ColdStartV13.VisitStackActualRelativeLog.scaled
