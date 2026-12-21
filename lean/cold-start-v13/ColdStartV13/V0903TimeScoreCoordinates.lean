import ColdStartV13.VisitTerminalBetaGaussianDominatedPolynomialL2
import ColdStartV13.VisitTerminalBetaTameLogGradient
import ColdStartV13.VisitTerminalGaussianScore
import ColdStartV13.StandardAxiomAudit
namespace ColdStartV13.V0903TimeScoreCoordinates
open Real MeasureTheory InnerProductSpace ContinuousLinearMap
open VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff pairDensity)
open VisitFiniteGaussianProjection (TameRatio)
open RelativeDeBruijn (densityLaw logRatio)
noncomputable section
variable {E X:Type*} [NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedAddCommGroup X][InnerProductSpace ℝ X][CompleteSpace X]

/-- Riesz coordinate of the actual full or sheared retained log ratio.
Its argument L injects the chosen position or momentum row. -/
def mark (K:E→ℝ)(L:X→L[ℝ]E)(y:E):X:=(toDual ℝ X).symm ((fderiv ℝ K y).comp L)

theorem mark_apply (K:E→ℝ)(L:X→L[ℝ]E)(y:E)(v:X):
    inner ℝ (mark K L y) v=fderiv ℝ K y (L v):=toDual_symm_apply

theorem continuous_mark (K:E→ℝ) (cK:ContDiff ℝ 2 K) (L:X→L[ℝ]E):
    Continuous (mark K L) :=
  (toDual ℝ X).symm.continuous.comp ((cK.continuous_fderiv (by norm_num)).clm_comp continuous_const)

variable [FiniteDimensional ℝ X]
omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem gaussian (k:E→ℝ)(ck:Differentiable ℝ k)(pk:∀x,0<k x)(y:E×X)(v:X):
    fderiv ℝ (log ∘ pairDensity k) y (0,v)= -inner ℝ v y.2 := by
  let L:=fst ℝ E X
  let R:=snd ℝ E X
  let g:=fun w:X=>log (stdDensity w)
  have h:(log ∘ pairDensity k)=((log ∘ k) ∘ L)+(g ∘ R) := funext (fun w=>
    log_mul (pk w.1).ne' (stdDensity_pos w.2).ne')
  have left:=((ck.log (fun x=>(pk x).ne') y.1).hasFDerivAt.comp y L.hasFDerivAt)
  have d:Differentiable ℝ g:= (stdDensity_contDiff.log (fun x:X=>(stdDensity_pos x).ne')).differentiable (by norm_num)
  have right:=(d y.2).hasFDerivAt.comp y R.hasFDerivAt
  have sum : fderiv ℝ (((log ∘ k) ∘ L)+(g ∘ R)) y=((fderiv ℝ (log ∘ k) y.1).comp L)+((fderiv ℝ g y.2).comp R):=(left.add right).fderiv
  rw [h,sum]
  change fderiv ℝ (log ∘ k) y.1 0+fderiv ℝ g y.2 v=_
  rw [map_zero,zero_add,show g=(fun w:X=>log (stdDensity w)) from rfl,
    VisitTerminalGaussianScore.log_normal,real_inner_comm]

variable [MeasurableSpace E][BorelSpace E]

/-- Analytic L² domain (not a quantitative price): polynomial bounds
on both true normalized log derivatives are paid by the genuine upper
Gaussian density at the same clock. -/
theorem domain (m:Measure E) (gm:HasGaussianMass m) (p q:E→ℝ) (cp:Continuous p)
    (pp:∀y,0<p y) (lp:ContDiff ℝ 2 (log ∘ p)) (lq:ContDiff ℝ 2 (log ∘ q)) (tq:TameRatio q 1)
    {u a K:ℝ}(hu:0<u)(ha:0<a)(ku:0≤K)(r:ℕ)(pu:∀y,p y≤u*exp (-a*‖y‖^2))
    (db:∀y,‖fderiv ℝ (log ∘ p) y‖≤K*(1+‖y‖)^r)(L:X→L[ℝ]E):
    MemLp (mark (logRatio p q) L) 2 (densityLaw m p) := by
  obtain ⟨_,_,C,hC,bq⟩:=VisitTerminalBetaTameLogGradient.actual q tq
  let F:=logRatio p q
  have cf:ContDiff ℝ 2 F:=lp.sub lq
  have cm:=continuous_mark F cf L
  apply VisitTerminalBetaGaussianDominatedPolynomialL2.actual m gm p cp.measurable (fun y=>(pp y).le) hu ha pu _
    (r+1) (mul_nonneg (add_nonneg ku hC) (norm_nonneg L)) cm.aestronglyMeasurable cm.aestronglyMeasurable
  intro y
  have DX:=(((lp.differentiable (by norm_num) y).hasFDerivAt).sub (lq.differentiable (by norm_num) y).hasFDerivAt).fderiv
  change fderiv ℝ F y=_ at DX
  have e:‖mark F L y‖=‖(fderiv ℝ F y).comp L‖:=(toDual ℝ X).symm.norm_map _
  have one:1≤1+‖y‖:=by simp
  have d:‖fderiv ℝ F y‖≤(K+C)*(1+‖y‖)^(r+1):=by
    rw [DX]
    apply (norm_sub_le _ _).trans
    rw [add_mul]
    exact add_le_add ((db _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) ku))
      ((bq _).trans (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using
      (pow_le_pow_right₀ one (show 1≤r+1 by omega))) hC))
  rw [e]
  exact (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right d (norm_nonneg L)).trans_eq (by ring))

/-- At a single true receiver the domain includes both every coordinate
of its relative score and every continuous linear observation of the
receiver. The latter gives the harmless O term of the Gaussian score. -/
def Domain (m:Measure E) (p q:E→ℝ):Prop:=
  (∀y,0<p y) ∧ ContDiff ℝ 2 p ∧ ContDiff ℝ 2 (logRatio p q) ∧
    (∀L:X→L[ℝ]E,MemLp (mark (logRatio p q) L) 2 (densityLaw m p)) ∧
    ∀O:E→L[ℝ]X,MemLp O 2 (densityLaw m p)

theorem complete (m:Measure E)(gm:HasGaussianMass m)(p q:E→ℝ)(cp:Continuous p)
    (pp:∀y,0<p y)(lp:ContDiff ℝ 2 (log ∘ p))(lq:ContDiff ℝ 2 (log ∘ q))(tq:TameRatio q 1)
    {u a K:ℝ}(hu:0<u)(ha:0<a)(ku:0≤K)(r:ℕ)(pu:∀y,p y≤u*exp (-a*‖y‖^2))
    (db:∀y,‖fderiv ℝ (log ∘ p) y‖≤K*(1+‖y‖)^r):Domain (X:=X) m p q := by
  have ca:ContDiff ℝ 2 p:=by
    have eq:(fun y=>exp ((log ∘ p) y))=p:=funext (fun y=>exp_log (pp y))
    exact eq ▸ lp.exp
  refine ⟨pp,ca,lp.sub lq,domain m gm p q cp pp lp lq tq hu ha ku r pu db,?_⟩
  intro O
  apply VisitTerminalBetaGaussianDominatedPolynomialL2.actual m gm p cp.measurable (fun y=>(pp y).le) hu ha pu O 1
    (norm_nonneg O) O.continuous.aestronglyMeasurable O.continuous.aestronglyMeasurable
  intro y
  rw [pow_one]
  exact (O.le_opNorm y).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg O))

end
end ColdStartV13.V0903TimeScoreCoordinates
#assert_standard_axioms ColdStartV13.V0903TimeScoreCoordinates.gaussian
#assert_standard_axioms ColdStartV13.V0903TimeScoreCoordinates.complete
