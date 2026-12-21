import ColdStartV13.VisitTerminalFirstProjectionLaw
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ColdStartV13.VisitTerminalFirstProjectionScore
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitTerminalFirstProjectionReference (read)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open scoped ContDiff
noncomputable section

variable {Y X E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem inverse (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X)))
    (s : Y×(X×X)) (n : Complement Q) :
    (read Q hQ).symm (s,n)=(s.1,Q (WithLp.toLp 2 s.2)+(n:E)) := rfl

def insert (Q : WithLp 2 (X×X)→L[ℝ]E) : Complement Q→L[ℝ](Y×E) :=
  (0:Complement Q→L[ℝ]Y).prod (Complement Q).subtypeL

/-- The D₁ fibre's relative score is exactly the full relative
array score restricted to the true discarded orthogonal complement;
no volume or Gibbs partition enters this derivative. -/
theorem actual (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X)))
    (ℓ : Y×E→ℝ) (hℓ : ContDiff ℝ 1 ℓ) (hpos : ∀ y,0<ℓ y)
    (s : Y×(X×X)) {Z : ℝ} (hZ : 0<Z) (n : Complement Q) :
    let a := fun m : Complement Q=>(read Q hQ).symm (s,m)
    let f := fun m=>ℓ (a m)*stdDensity m/Z
    fderiv ℝ (fun m=>log (f m)+(1/2)*‖m‖^2) n=
      (fderiv ℝ (log ∘ ℓ) (a n)).comp (insert (Y:=Y) Q) := by
  intro a f
  let B := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ (Complement Q)
  have hB : 0<B := by dsimp [B];positivity
  have hL : (fun m=>log (f m)+(1/2)*‖m‖^2)=fun m=>(log ∘ ℓ) (a m)+(log B-log Z) := by
    funext m
    have hm : stdDensity m=B*exp (-‖m‖^2/2) := rfl
    change log (ℓ (a m)*stdDensity m/Z)+(1/2)*‖m‖^2=_
    rw [log_div (mul_ne_zero (hpos _).ne' (stdDensity_pos _).ne') hZ.ne',
      log_mul (hpos _).ne' (stdDensity_pos _).ne',hm,log_mul hB.ne' (exp_pos _).ne',log_exp]
    simp only [Function.comp_apply]
    ring
  have hA : HasFDerivAt a (insert (Y:=Y) Q) n := by
    simp only [a,inverse]
    exact (hasFDerivAt_const s.1 n).prodMk (((Complement Q).subtypeL.hasFDerivAt).const_add _)
  have hh := (((hℓ.log (fun y=>(hpos y).ne')).differentiable (by norm_num) (a n)).hasFDerivAt.comp n hA)
  rw [hL,fderiv_add_const]
  exact hh.fderiv

end
end ColdStartV13.VisitTerminalFirstProjectionScore
#print axioms ColdStartV13.VisitTerminalFirstProjectionScore.actual
