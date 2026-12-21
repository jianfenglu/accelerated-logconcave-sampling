import ColdStartV13.V0903ClockShearScoreRegression
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Dimension-free vector position regression on the true sheared
projection. Basis tests identify the very same vector conditional field;
no summation of separate transportation/KL bounds is involved. -/
namespace ColdStartV13.V0903ClockShearVector
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open V0903ClockShearScoreRegression (retain)
open RelativeDeBruijn (densityLaw)
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E O:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
  [MeasurableSpace E][BorelSpace E][NormedAddCommGroup O][NormedSpace ℝ O]
  [FiniteDimensional ℝ O][MeasurableSpace O][BorelSpace O]
local instance : CompleteSpace E:=FiniteDimensional.complete ℝ E
local notation "A" => E×(E×O)
local notation "B" => E×O

def spatial {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V] (f:E×V→ℝ)(z:E×V):E:=
  (toDual ℝ E).symm ((fderiv ℝ (Real.log ∘ f) z).comp (inl ℝ E V))

omit [MeasurableSpace E] [BorelSpace E] in
theorem test {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V] (f:E×V→ℝ)(z:E×V)(q:E):
    inner ℝ (spatial f z) q=fderiv ℝ (Real.log ∘ f) z (q,0):=toDual_symm_apply

theorem ce (m:Measure A)[m.IsAddHaarMeasure](n:Measure B)[n.IsAddHaarMeasure]
    (f:A→ℝ)(g:B→ℝ)(df:Differentiable ℝ f)(pf:∀x,0<f x)
    (dg:ContDiff ℝ 1 g)(pg:∀x,0<g x)[IsProbabilityMeasure (densityLaw m f)](c:ℝ):
    let P:=densityLaw m f
    let N:=densityLaw n g
    let T:=retain (O:=O) c
    P.map T=N → Integrable (spatial f) P → Integrable (spatial g) N →
    (spatial g ∘ T)=ᵐ[P] P[spatial f|MeasurableSpace.comap T inferInstance]:=by
  intro P N T law iF iG
  let b:=stdOrthonormalBasis ℝ E
  have each(i:Fin (Module.finrank ℝ E)):∀ᵐ z ∂P,inner ℝ (b i) (spatial g (T z))=
      inner ℝ (b i) (P[spatial f|MeasurableSpace.comap T inferInstance] z):=by
    let q:=b i
    let L:=innerSL ℝ q
    have e (y:A):L (spatial f y)=fderiv ℝ (Real.log ∘ f) y (q,0,0):=(real_inner_comm _ _).trans (test f y q)
    have v (y:B):L (spatial g y)=fderiv ℝ (Real.log ∘ g) y (q,0):=(real_inner_comm _ _).trans (test g y q)
    have dk:T ((q,0,0):A)=(q,0):=by simp [T,retain]
    have cc:Continuous (spatial g):=by
      unfold spatial
      have h:Continuous (fderiv ℝ (Real.log ∘ g)):=(dg.log (fun z=>(pg z).ne')).continuous_fderiv (by norm_num)
      fun_prop
    have s:=VisitTerminalUpperScoreRegression.true_score m n f g df pf (dg.differentiable (by norm_num)) pg T law
      ((q,0,0):A) (fun _=>0) measurable_const (L ∘ spatial f) (L ∘ spatial g)
      (L.continuous.comp cc).measurable (fun z=>by simp only [Function.comp_apply,e,add_zero])
      (fun z=>by simp only [Function.comp_apply,v,dk,add_zero]) (L.integrable_comp iF) (L.integrable_comp iG) (by simp)
    have l:=L.comp_condExp_comm (m:=MeasurableSpace.comap T inferInstance) iF
    exact s.symm.trans l.symm
  filter_upwards [ae_all_iff.mpr each] with z h
  exact ext_inner_left_basis b.toBasis h

/-- Full vector form on the original source: force = −∇J, and reference
conditioning is done under the actual reference measure, not the target. -/
theorem actual (m:Measure A)[m.IsAddHaarMeasure](n:Measure B)[n.IsAddHaarMeasure]
    (f F:A→ℝ)(g G:B→ℝ)(df:Differentiable ℝ f)(pf:∀x,0<f x)
    (dF:Differentiable ℝ F)(pF:∀x,0<F x)(dg:ContDiff ℝ 1 g)(pg:∀x,0<g x)
    (dG:ContDiff ℝ 1 G)(pG:∀x,0<G x)
    [IsProbabilityMeasure (densityLaw m f)][IsProbabilityMeasure (densityLaw m F)](c:ℝ)
    (J:E→ℝ)(dj:ContDiff ℝ 1 J)(H:E×O→ℝ)(pH:∀z,0<H z)
    (prod:∀x z,F (x,z)=H z*Real.exp (-J x))
    (K L:Kernel B E)[IsMarkovKernel K][IsMarkovKernel L]:
    let P:=densityLaw m f
    let R:=densityLaw m F
    let N:=densityLaw n g
    let S:=densityLaw n G
    let T:=retain (O:=O) c
    let W:=fun y:E=> -gradient J y
    let w:=fun z:A=>W z.1
    let U:=spatial f-w
    let u:=spatial g-spatial G
    let avg:=fun (M:Kernel B E) (x:B)=>∫v,W (x.1-c • v) ∂M x
    P.map T=N → R.map T=S →
    P.map (fun z=>(T z,z.2.1))=P.map T ⊗ₘ K →
    R.map (fun z=>(T z,z.2.1))=R.map T ⊗ₘ L →
    Integrable (spatial f) P → Integrable w P → Integrable (spatial g) N →
    Integrable w R → Integrable (spatial G) S →
    (u ∘ T)=ᵐ[P] fun z=>P[U|MeasurableSpace.comap T inferInstance] z+
      (avg K (T z)-avg L (T z)):=by
  intro P R N S T W w U u avg lP lR kP kR iA iw ia iwR ir
  have ww:spatial F=w:=by
    funext z
    apply ext_inner_right ℝ;intro q
    change inner ℝ (spatial F z) q=inner ℝ (-gradient J z.1) q
    rw [test,inner_neg_left]
    exact (V0903ClockShearScoreRegression.reference F dF pF J (dj.differentiable (by norm_num)) H pH prod z.1 q z.2).trans
      (congrArg Neg.neg (toDual_symm_apply : inner ℝ (gradient J z.1) q=fderiv ℝ J z.1 q)).symm
  have ac:P≪R:=(withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
    dF.continuous.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ (fun x=>(ENNReal.ofReal_pos.mpr (pF x)).ne')))
  have a:=ce m n f g df pf dg pg c lP iA ia
  have r:=ce m n F G dF pF dG pG c lR (ww.symm ▸ iwR) ir
  rw [ww] at r
  have mW:StronglyMeasurable W:=((toDual ℝ E).symm.continuous.comp (dj.continuous_fderiv one_ne_zero)).neg.stronglyMeasurable
  have k:=V0903ClockShearScoreRegression.force P K c W mW iw kP
  have l:=V0903ClockShearScoreRegression.force R L c W mW iwR kR
  have b:=condExp_sub (m:=MeasurableSpace.comap T inferInstance) iA iw
  filter_upwards [a,ac.ae_le r,k,ac.ae_le l,b] with z ha hr hk hl hb
  change spatial g (T z)-spatial G (T z)=_
  change P[U|MeasurableSpace.comap T inferInstance] z=P[spatial f|MeasurableSpace.comap T inferInstance] z-
    P[w|MeasurableSpace.comap T inferInstance] z at hb
  change spatial g (T z)=P[spatial f|MeasurableSpace.comap T inferInstance] z at ha
  change spatial G (T z)=R[w|MeasurableSpace.comap T inferInstance] z at hr
  change P[w|MeasurableSpace.comap T inferInstance] z=avg K (T z) at hk
  change R[w|MeasurableSpace.comap T inferInstance] z=avg L (T z) at hl
  rw [ha,hr,hb,←hk,←hl]
  abel

end
end ColdStartV13.V0903ClockShearVector
#assert_standard_axioms ColdStartV13.V0903ClockShearVector.actual
