import ColdStartV13.VisitTerminalGaussianScore
import ColdStartV13.StandardAxiomAudit

/-! The exact discarded derivative on both sides of the lower Gaussian
read: position is shifted at -c, the transverse n row at unit speed,
and the one noisy momentum coordinate stays fixed. -/
namespace ColdStartV13.V0903QuantitativeSecondJet
open Real InnerProductSpace ContinuousLinearMap
open VisitTerminalSpatialMotion (Tape read line dir line_dir)
open VisitTerminalReadGeometry (ip2)
open VisitTerminalGaussianScore (Base old extra den source)
open VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open scoped RealInnerProductSpace
noncomputable section
variable {C X : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]

def tangent (n:C) (c:ℝ) (q:X) : Tape X C X := dir (n,0) q-c • (q,0,0)
def base (J:X→ℝ) (c:ℝ) (q:X) (w:X×(X×X)):ℝ:=inner ℝ q w.2.1-c*fderiv ℝ J w.1 q

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem moved (n e:C) (hn:inner ℝ n n=1) (h:inner ℝ n e=0) (b σ c:ℝ) (q:X):
    read n (b • e,σ) (tangent n c q)=(-c • q,q,0):=by
  let R:=read (S:=X) (E:=X) n (b • e,σ)
  have r1:R (dir (n,0) q)=(0,q,0):=by
    change ((0:X),line (n,0) (dir (n,0) q),line (b • e,σ) (dir (n,0) q))=_
    simp only [line_dir,ip2,real_inner_smul_right,h,hn,mul_zero,zero_mul,add_zero,
      one_smul,zero_smul]
  have r2:R ((q,0,0):Tape X C X)=(q,0,0):=by
    change (q,(0:C→L[ℝ]X) n+(0:ℝ) • (0:X),(0:C→L[ℝ]X) (b • e)+σ • (0:X))=_
    simp
  change R _=_
  rw [tangent,map_sub,map_smul,r1,r2]
  simp [Prod.smul_mk,neg_smul]

omit [MeasurableSpace X] [BorelSpace X] in
theorem source_test (f:Base X C X→ℝ) (df:Differentiable ℝ f)(pf:∀z,0<f z)
    (J:X→ℝ)(n e:C) (b σ c:ℝ) (q:X)(z:Tape X C X):
    fderiv ℝ (log ∘ den f) z (tangent n c q)+base J c q (read n (b • e,σ) z)=
      source f z q n-c*(fderiv ℝ (log ∘ f) (old z) (q,0)+fderiv ℝ J z.1 q):=by
  let u:=fun y:X=>log (stdDensity y)
  have de:log ∘ den f=((log ∘ f) ∘ old)+(u ∘ extra):=by
    funext y;exact log_mul (pf _).ne' (stdDensity_pos _).ne'
  have dl:=((df.log (fun y=>(pf y).ne')) (old z)).hasFDerivAt.comp z
    (old (S:=X) (C:=C) (E:=X)).hasFDerivAt
  have dg:=(((stdDensity_contDiff.log (fun y:X=>(stdDensity_pos y).ne')).differentiable (by norm_num))
    (extra z)).hasFDerivAt.comp z (extra (S:=X) (C:=C) (E:=X)).hasFDerivAt
  have pos:fderiv ℝ (log ∘ den f) z (q,0,0)=fderiv ℝ (log ∘ f) (old z) (q,0):=by
    have D : fderiv ℝ (((log ∘ f) ∘ old)+(u ∘ extra)) z =
        (fderiv ℝ (log ∘ f) (old z)).comp old+(fderiv ℝ u (extra z)).comp extra := (dl.add dg).fderiv
    rw [de,D]
    change _+fderiv ℝ u (extra z) 0=_
    rw [map_zero,add_zero];rfl
  have normal:=VisitTerminalGaussianScore.cancel f df pf z (n,0) q
  rw [tangent,map_sub,map_smul,pos]
  change _-c*_+(inner ℝ q (line (n,0) z)-c*fderiv ℝ J z.1 q)=_
  linarith only [normal]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem observed_test (f:X×(X×X)→ℝ)(df:Differentiable ℝ f)(pf:∀z,0<f z)
    (J:X→ℝ)(dj:Differentiable ℝ J) (c:ℝ)(q:X)(w:X×(X×X)):
    fderiv ℝ (fun z:X×(X×X)=>log (f z)+J z.1+(1/2)*‖z.2.1‖^2) w (-c • q,q,0)=
      fderiv ℝ (log ∘ f) w (-c • q,q,0)+base J c q w:=by
  let N := (fst ℝ X X).comp (snd ℝ X (X×X))
  let Y := fst ℝ X (X×X)
  have dl:=((df.log (fun y=>(pf y).ne')) w).hasFDerivAt
  have dJ:=(dj w.1).hasFDerivAt.comp w Y.hasFDerivAt
  have dn:=((hasStrictFDerivAt_norm_sq (N w)).hasFDerivAt.comp w N.hasFDerivAt).const_mul (1/2:ℝ)
  have h : fderiv ℝ (fun z:X×(X×X)=>log (f z)+J z.1+(1/2)*‖z.2.1‖^2) w =
      ((fderiv ℝ (log ∘ f) w)+(fderiv ℝ J w.1).comp Y)+(1/2:ℝ) • ((2:ℕ) • innerSL ℝ (N w)).comp N :=
    ((dl.add dJ).add dn).fderiv
  rw [h]
  simp only [_root_.add_apply,smul_apply,comp_apply,innerSL_apply_apply,two_nsmul,smul_eq_mul]
  change fderiv ℝ (log ∘ f) w (-c • q,q,0)+fderiv ℝ J w.1 (-c • q)+(1/2:ℝ)*(inner ℝ w.2.1 q+inner ℝ w.2.1 q)=_
  have hi:inner ℝ w.2.1 q=inner ℝ q w.2.1:=real_inner_comm _ _
  rw [map_smul,hi]
  dsimp only [base,smul_eq_mul]
  ring

end
end ColdStartV13.V0903QuantitativeSecondJet
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondJet.moved
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondJet.source_test
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondJet.observed_test
