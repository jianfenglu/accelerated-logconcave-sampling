import ColdStartV13.VisitTerminalBetaFlatWeakVectorField
import ColdStartV13.VisitTerminalNativeUpperScores
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeLeadingScore
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitTerminalComplementLift (vec lift)
open VisitTerminalBetaFlatWeakFrame (Tape Obs dir line read)
open VisitTerminalBetaFlatWeakScore (source)
open VisitTerminalBetaFlatWeakVectorField (field)
open VisitComplementDensity (pairDensity stdDensity_pos pairDensity_contDiff)
open RelativeDeBruijn (densityLaw logRatio)
noncomputable section
variable {I J:Type*}[Fintype I][Fintype J]
local notation "X" => vec J
local notation "A" => Tape X I J
local notation "S" => Obs X J

/-- Move in the noisy O direction itself: the old bank moves by βe and
the fresh coordinate by σ. The norm identity makes O move by v and
e⊥n leaves N fixed. This works for the retained and sheared
projections without taking any conditional derivative. -/
theorem geometry (n e:vec I) (β σ:ℝ) (eu:inner ℝ e e=1) (ne:inner ℝ n e=0)
    (norm:β^2+σ^2=1) (v:X) :
    read (Y:=X) n (β • e,σ) (dir (β • e,σ) v)=((0,0),v) := by
  rw [VisitTerminalBetaFlatWeakFrame.read_apply,VisitTerminalBetaFlatWeakFrame.line_dir]
  change ((0,(lift n).adjoint (lift (β • e) v)),(inner ℝ (β • e) (β • e)+σ*σ) • v)=_
  rw [VisitTerminalBetaFlatWeakFrame.adjoint_lift,real_inner_smul_right,ne,mul_zero,zero_smul,
    real_inner_smul_left,real_inner_smul_right,eu,mul_one]
  rw [show β*β+σ*σ=1 by nlinarith only [norm],one_smul]

theorem source_smul (f:X×vec (I×J)→ℝ) (x:A) (e:vec I) (β:ℝ) (v:X) :
    source f x (β • e) v=β*inner ℝ v (field f x e) := by
  rw [VisitTerminalBetaFlatWeakVectorField.inner_eq]
  let L:=fderiv ℝ (log ∘ f) x.1
  have sl:lift (β • e) v=β • lift e v:=by ext ij;change (β*e ij.1)*v ij.2=β*(e ij.1*v ij.2);ring
  dsimp only [source]
  rw [adjoint_inner_right,adjoint_inner_right,sl,real_inner_smul_left,
    show ((0:X),β • lift e v)=β • ((0:X),lift e v) from Prod.ext (smul_zero _).symm rfl,
    map_smul,smul_eq_mul]
  ring

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

/-- The old β·momentum on the original flattened native law conditions
to the observed relative O-score. The fixed retained map D can either
keep Y,N or replace them by Y+cN; the same native Gaussian displacement
verifies both score gauges. -/
theorem flat (m:Measure A)[m.IsAddHaarMeasure](μ:Measure E)[μ.IsAddHaarMeasure]
    (f:X×vec (I×J)→ℝ)(cf:ContDiff ℝ 2 f)(pf:∀x,0<f x)
    [IsProbabilityMeasure (densityLaw m (pairDensity (E:=X) f))]
    (p q:E→ℝ)(cp:ContDiff ℝ 2 p)(pp:∀x,0<p x)(cq:ContDiff ℝ 2 q)(pq:∀x,0<q x)
    (n e:vec I)(β σ:ℝ)(eu:inner ℝ e e=1)(ne:inner ℝ n e=0)(norm:β^2+σ^2=1)
    (D:S→L[ℝ]E)(O:E→L[ℝ]X)(L:X→L[ℝ]E)(ho:∀z,O (D z)=z.2)(col:∀v,D ((0,0),v)=L v)
    (v:X)(hq:∀y,fderiv ℝ (log ∘ q) y (L v)= -inner ℝ v (O y))
    (law:(densityLaw m (pairDensity (E:=X) f)).map (D.comp (read n (β • e,σ)))=densityLaw μ p)
    (iM:Integrable (fun x:A=>β*inner ℝ v (field f x e)) (densityLaw m (pairDensity (E:=X) f)))
    (iW:Integrable (fun x=>fderiv ℝ (logRatio p q) x (L v)) (densityLaw μ p))
    (iO:Integrable (fun y=>inner ℝ v (O y)) (densityLaw μ p)) :
    let T:=D.comp (read n (β • e,σ))
    let B:=densityLaw m (pairDensity (E:=X) f)
    B[(fun x:A=>β*inner ℝ v (field f x e))|MeasurableSpace.comap T inferInstance]=ᵐ[B]
      (fun x=>fderiv ℝ (logRatio p q) (T x) (L v)) := by
  intro T B
  let d:=dir (Y:=X) (β • e,σ) v
  let W:=fun y=>fderiv ℝ (logRatio p q) y (L v)
  have dR:ContDiff ℝ 2 (logRatio p q):=(cp.log (fun x=>(pp x).ne')).sub (cq.log (fun x=>(pq x).ne'))
  have mW:Measurable W:=((dR.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have pF (x:A):0<pairDensity f x:=mul_pos (pf _) (stdDensity_pos _)
  have cc:ContDiff ℝ 2 (pairDensity (E:=X) f):=(cf.comp contDiff_fst).mul (VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)
  apply VisitTerminalUpperScoreRegression.true_score m μ _ _ (cc.differentiable (by norm_num)) pF
    (cp.differentiable (by norm_num)) pp T law d (fun y=>inner ℝ v (O y))
    ((continuous_const.inner O.continuous).measurable) _ W mW _ _ iM iW iO
  · intro x
    have eq : O (T x)=line (β • e,σ) x := ho (read n (β • e,σ) x)
    rw [←source_smul,←VisitTerminalBetaFlatWeakScore.cancel f (cf.differentiable (by norm_num)) pf x (β • e,σ) v,eq]
  · intro y
    have dw:=(((cp.log (fun x=>(pp x).ne')).differentiable (by norm_num) y).hasFDerivAt.sub
      ((cq.log (fun x=>(pq x).ne')).differentiable (by norm_num) y).hasFDerivAt).fderiv
    change fderiv ℝ (logRatio p q) y=_ at dw
    have td:T d=L v:=by rw [show T d=D (read n (β • e,σ) (dir (β • e,σ) v)) from rfl,geometry n e β σ eu ne norm,col]
    change fderiv ℝ (logRatio p q) y (L v)=_
    rw [dw,sub_apply,td]
    change fderiv ℝ (log ∘ p) y (L v)-fderiv ℝ (log ∘ q) y (L v)=_
    rw [hq,sub_neg_eq_add]

end
end ColdStartV13.V0903TimeLeadingScore
#assert_standard_axioms ColdStartV13.V0903TimeLeadingScore.flat
