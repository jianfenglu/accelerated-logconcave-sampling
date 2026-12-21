import ColdStartV13.VisitComplementDensity
import ColdStartV13.V0903TimeScoreCoordinates

/-! Product Gaussian noise does not change the score of a retained
position coordinate. Both augmentations of the original tape, and both
standard normal factors of the observed reference, use this same jet. -/
namespace ColdStartV13.V0903QuantitativeFirstCoordinate
open Real MeasureTheory InnerProductSpace ContinuousLinearMap
open VisitComplementDensity (pairDensity stdDensity stdDensity_pos stdDensity_contDiff)
open RelativeDeBruijn (logRatio)
noncomputable section
variable {A X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
  [NormedAddCommGroup X][InnerProductSpace ℝ X]

theorem first (f:A→ℝ)(df:Differentiable ℝ f)(pf:∀z,0<f z)(y:A×X)(v:A):
    fderiv ℝ (log ∘ pairDensity (E:=X) f) y (v,0)=fderiv ℝ (log ∘ f) y.1 v:=by
  let f₁:=log ∘ f
  let f₂:=fun x:X=>log (stdDensity x)
  let L:=fst ℝ A X
  let R:=snd ℝ A X
  have e:log ∘ pairDensity (E:=X) f=f₁ ∘ L+f₂ ∘ R:=funext
    (fun x=>log_mul (pf x.1).ne' (stdDensity_pos x.2).ne')
  have d₁:=((df.log (fun x=>(pf x).ne') y.1).hasFDerivAt.comp y L.hasFDerivAt)
  have d₂:Differentiable ℝ f₂:=(stdDensity_contDiff.log (fun x:X=>(stdDensity_pos x).ne')).differentiable (by norm_num)
  have D:fderiv ℝ (f₁ ∘ L+f₂ ∘ R) y=(fderiv ℝ f₁ y.1).comp L+(fderiv ℝ f₂ y.2).comp R:=
    (d₁.add ((d₂ y.2).hasFDerivAt.comp y R.hasFDerivAt)).fderiv
  rw [e,D]
  change fderiv ℝ f₁ y.1 v+fderiv ℝ f₂ y.2 0=_
  rw [map_zero,add_zero]

theorem twice (f:A→ℝ)(df:Differentiable ℝ f)(pf:∀z,0<f z)(w:(A×X)×X)(q:A):
    fderiv ℝ (log ∘ pairDensity (E:=X) (pairDensity (E:=X) f)) w ((q,0),0)=
      fderiv ℝ (log ∘ f) w.1.1 q:=by
  have dc:Differentiable ℝ (pairDensity (E:=X) f):=
    (df.comp (fst ℝ A X).differentiable).mul
      ((stdDensity_contDiff.differentiable (by norm_num)).comp (snd ℝ A X).differentiable)
  rw [first _ dc (fun z=>mul_pos (pf z.1) (stdDensity_pos z.2)),first f df pf]

theorem relative (F:(X×X)×X→ℝ)(dF:Differentiable ℝ F)(pF:∀z,0<F z)
    (r J:X→ℝ)(dj:Differentiable ℝ J)(e:∀y,r y=exp (-J y))(w:(X×X)×X)(q:X):
    fderiv ℝ (logRatio F (pairDensity (E:=X) (pairDensity (E:=X) r))) w ((q,0),0)=
      fderiv ℝ (log ∘ F) w ((q,0),0)+fderiv ℝ J w.1.1 q:=by
  let g:=pairDensity (E:=X) (pairDensity (E:=X) r)
  have gr:r=(fun t=>exp (-J t)):=funext e
  have pr(t:X):0<r t:=e t ▸ exp_pos _
  have dr:Differentiable ℝ r:=by rw [gr];exact dj.neg.exp
  have ds:Differentiable ℝ (stdDensity (E:=X)):=stdDensity_contDiff.differentiable (by norm_num)
  have dr₂:Differentiable ℝ (pairDensity (E:=X) r):=
    (dr.comp (fst ℝ X X).differentiable).mul (ds.comp (snd ℝ X X).differentiable)
  have dg:Differentiable ℝ g:=
    (dr₂.comp (fst ℝ (X×X) X).differentiable).mul (ds.comp (snd ℝ (X×X) X).differentiable)
  have pg(t):0<g t:=mul_pos (mul_pos (pr _) (stdDensity_pos _)) (stdDensity_pos _)
  have DG:=(dg.log (fun z=>(pg z).ne') w).hasFDerivAt
  have DF:=((dF.log (fun z=>(pF z).ne')) w).hasFDerivAt
  have DL:fderiv ℝ (logRatio F g) w=fderiv ℝ (log ∘ F) w-fderiv ℝ (log ∘ g) w:=(DF.sub DG).fderiv
  have t:(log ∘ r)= -J:=funext (fun x=>by simp only [Function.comp_apply,e,log_exp,Pi.neg_apply])
  change fderiv ℝ (logRatio F g) w _=_
  rw [DL]
  change fderiv ℝ (log ∘ F) w _-fderiv ℝ (log ∘ g) w ((q,0),0)=_
  rw [twice r dr pr,t,(dj w.1.1).hasFDerivAt.neg.fderiv]
  simp
end
end ColdStartV13.V0903QuantitativeFirstCoordinate
#assert_standard_axioms ColdStartV13.V0903QuantitativeFirstCoordinate.twice
#assert_standard_axioms ColdStartV13.V0903QuantitativeFirstCoordinate.relative
