import ColdStartV13.VisitTerminalOriginalWindowRegular
import ColdStartV13.VisitTerminalIntegratedPhysicalBracket
import ColdStartV13.VisitTerminalActualRetainedCovariance
import ColdStartV13.VisitTerminalOriginalSideOrder
import ColdStartV13.VisitTerminalNativeImpulseEnvelope
import ColdStartV13.VisitTerminalProjectionStrict
namespace ColdStartV13.VisitTerminalPhysicalWindowMass
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalActualCompactGain (chart safeStd safePos)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity)
open ColdStartV13.VisitTerminalRowLikelihood (w var residual num post)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalFixedSideKernel (slice)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.HeatEquation (prefactor)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 640000
variable {X K:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The retained true density and the original single-row Bayes numerator
use the identical Gaussian weight, not an independent auxiliary row. The
constant below depends on the row variance and the fixed Y-stratum's
prior mass, but is independent of the observation o. -/
theorem actual (g:X×K→ℝ){j:ℕ}(ht:TameRatio g j)(hg:∀z,0<g z)
    (C:X×K→L[ℝ]X)(R:K→X×X)(y:X)
    {s β χ p h:ℝ}(hv:0<var β χ p h)(hs:(safeStd s)^2=var β χ p h)
    (hc:∀k,s • C (y,k)=β • ((R k).1+h • (R k).2)):
    let Z:=∫k:K,g (y,k)
    let μ:=densityLaw (volume:Measure K) (fun k=>g (y,k)/Z)
    let T:=(chart C s).symm
    let m:=fun z:X×X=>∫k:K,pairDensity g (T (z,k))
    let H:=fun o U=>∫k:K,g (y,k)*(w β χ p h (R k) o*U k)
    (∀o U,num μ R β χ p h o U=H o U/Z) ∧
    (∀o U,post μ R β χ p h o U=H o U/H o (fun _=>1)) ∧
    (∀o,m (y,o)=prefactor X 1*(H o (fun _=>1))) ∧
    ∀o,m (y,o)=((prefactor X 1*Z)/prefactor X (var β χ p h))*dens μ R β χ p h o:=by
  intro Z μ T m H
  have z0:0<Z:=(slice g ht y).2
  have hq:Measurable (ENNReal.ofReal ∘ fun k:K=>g (y,k)/Z):=
    ((ht.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable.div_const Z).ennreal_ofReal
  have n(o:X)(U:K→ℝ):num μ R β χ p h o U=H o U/Z:=by
    unfold num
    change (∫k:K,w β χ p h (R k) o*U k ∂(volume:Measure K).withDensity
      (ENNReal.ofReal ∘ fun k=>g (y,k)/Z))=H o U/Z
    rw [integral_withDensity_eq_integral_toReal_smul hq (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
    change _=(∫k:K,g (y,k)*(w β χ p h (R k) o*U k))/Z
    rw [div_eq_mul_inv,←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ (fun k=>by
      change (ENNReal.ofReal (g (y,k)/Z)).toReal*(w β χ p h (R k) o*U k)=
        (g (y,k)*(w β χ p h (R k) o*U k))*Z⁻¹
      rw [ENNReal.toReal_ofReal (div_nonneg (hg _).le z0.le),div_eq_mul_inv]
      ring)
  have e(o:X):m (y,o)=prefactor X 1*H o (fun _=>1):=by
    change (∫k:K,pairDensity g (T ((y,o),k)))=
      prefactor X 1*(∫k:K,g (y,k)*(w β χ p h (R k) o*1))
    rw [←integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ (fun k=>?_ )
    change g (y,k)*stdDensity ((safeStd s)⁻¹ • (o-s • C (y,k)))=
      prefactor X 1*(g (y,k)*(w β χ p h (R k) o*1))
    have he:‖(safeStd s)⁻¹ • (o-s • C (y,k))‖^2/2=
        ‖residual β h (R k) o‖^2/(2*var β χ p h):=by
      rw [hc,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (safePos s).le),mul_pow,inv_pow,hs,VisitTerminalRowLikelihood.residual,norm_sub_rev]
      field_simp [hv.ne']
    simp only [stdDensity,w,prefactor,mul_one,neg_div,he]
    ring
  refine ⟨n,?_,e,?_⟩
  · intro o U
    unfold post
    rw [n,n,div_div_div_cancel_right₀ z0.ne']
  · intro o
    rw [e,dens,n]
    have hP:0<prefactor X (var β χ p h):=by unfold prefactor;positivity
    field_simp [z0.ne',hP.ne']
end
end ColdStartV13.VisitTerminalPhysicalWindowMass
#print axioms ColdStartV13.VisitTerminalPhysicalWindowMass.actual
namespace ColdStartV13.VisitTerminalPositionLogFromNativeQuotient
open Set Real Filter MeasureTheory
open ColdStartV13.VisitTerminalPositionCovariance (num deriv_num)
open ColdStartV13.VisitTerminalPositionTame (envelope)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 650000
variable {Y K:Type*}
 [NormedAddCommGroup Y][NormedSpace ℝ Y]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

/-- The relative position score of the retained original fixed-N read is
the same tilted mean of the pre-read position score. The row likelihood W
does not depend on Y, because the observed row is orthogonal to the fixed
N direction and uses no entering-position coordinate. -/
theorem actual (p:Y×K→ℝ){j:ℕ}(hp:TameRatio p j)(p0:∀z,0<p z)
    (W:K→ℝ)(mW:Measurable W)(hW:∀k,|W k|≤1)
    (y e:Y)(hN:0<num volume p y W)
    (J:Y→ℝ)(hJ:DifferentiableAt ℝ J y)(c:ℝ):
    let U:=fun k=>fderiv ℝ (log ∘ p) (y,k) (e,0)
    HasDerivAt
      (fun t:ℝ=>log (num volume p (y+t • e) W)+J (y+t • e)+c)
      (num volume p y (fun k=>W k*U k)/(num volume p y W)+fderiv ℝ J y e) 0:=by
  intro U
  obtain ⟨B,hB,hB'⟩:=envelope p hp W (D:=1) (by norm_num) 0
    (fun k=>by simpa only [pow_zero,one_mul] using hW k)
  have dN:=deriv_num volume p hp.1 W mW B hB hB' y e
  have eU:(∫k,fderiv ℝ p (y,k) (e,0)*W k)=num volume p y (fun k=>W k*U k):=by
    unfold num
    apply integral_congr_ae
    refine ae_of_all _ fun k=>?_ 
    have hw:(fderiv ℝ (log ∘ p) (y,k))=(p (y,k))⁻¹ • fderiv ℝ p (y,k):=
      ((hp.1.differentiable_one (y,k)).hasFDerivAt.log (p0 (y,k)).ne').fderiv
    change fderiv ℝ p (y,k) (e,0)*W k=p (y,k)*(W k*(fderiv ℝ (log ∘ p) (y,k) (e,0)))
    rw [hw,smul_apply,smul_eq_mul]
    field_simp [(p0 (y,k)).ne']
  rw [eU] at dN
  have hn:num volume p (y+(0:ℝ) • e) W≠0:=by simpa only [zero_smul,add_zero] using hN.ne'
  have ht:HasDerivAt (fun t:ℝ=>y+t • e) e 0:=by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const e).const_add y)
  have hJ':HasFDerivAt J (fderiv ℝ J y) (y+(0:ℝ) • e):=by
    simpa only [zero_smul,add_zero] using hJ.hasFDerivAt
  have H:=((dN.log hn).add (hJ'.comp_hasDerivAt (0:ℝ) ht)).add_const c
  simpa only [id_eq,zero_smul,add_zero,Function.comp_def,Pi.add_apply] using H
end
end ColdStartV13.VisitTerminalPositionLogFromNativeQuotient
#print axioms ColdStartV13.VisitTerminalPositionLogFromNativeQuotient.actual
namespace ColdStartV13.VisitTerminalNNormalizationCancellation
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 620000
variable {X K:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The exact normalizer at fixed N cancels from the next nuisance fibre
and from the original Y score. This identifies both versions of κ on
the same Haar fibre; it does not identify unrelated disintegrations. -/
theorem actual (g:(X×X)×K→ℝ)(hg:ContDiff ℝ 1 g)(hp:∀z,0<g z)
    (N y i:X){m:ℝ}(hm:0<m)(k:K):
    let gN:=fun z:X×K=>g ((z.1,N),z.2)/m
    densityLaw (volume:Measure K) (fun u=>gN (y,u)/(∫w:K,gN (y,w)))=
      densityLaw volume (fun u=>g ((y,N),u)/(∫w:K,g ((y,N),w))) ∧
    fderiv ℝ (Real.log ∘ gN) (y,k) (i,0)=fderiv ℝ (Real.log ∘ g) ((y,N),k) ((i,0),0) :=by
  intro gN
  constructor
  · congr 1
    funext u
    change (g ((y,N),u)/m)/(∫w:K,g ((y,N),w)/m)=_
    rw [integral_div,div_div_div_cancel_right₀ hm.ne']
  · let C: (X×K)→L[ℝ]((X×X)×K):=
      ((ContinuousLinearMap.fst ℝ X K).prod 0).prod (ContinuousLinearMap.snd ℝ X K)
    let t:=fun z:X×K=>C z+((0,N),0)
    have et(z:X×K):t z=((z.1,N),z.2):=by
      change ((z.1+0,0+N),z.2+0)=_
      simp only [add_zero,zero_add]
    have dt:HasFDerivAt t C (y,k):=C.hasFDerivAt.add_const _
    have eq:(Real.log ∘ gN)=(Real.log ∘ g) ∘ t-fun _=>log m:=by
      funext z
      change log (g ((z.1,N),z.2)/m)=log (g (t z))-log m
      rw [et,log_div (hp _).ne' hm.ne']
    have hG:=((hg.log (fun x=>(hp x).ne')).differentiable_one (t (y,k))).hasFDerivAt
    have hD:fderiv ℝ (log ∘ gN) (y,k)=(fderiv ℝ (log ∘ g) (t (y,k))).comp C:=by
      rw [eq]
      change fderiv ℝ (fun z=>((log ∘ g) ∘ t) z-log m) (y,k)=_
      exact ((hG.comp (y,k) dt).sub_const (log m)).fderiv
    rw [hD]
    change fderiv ℝ (log ∘ g) (t (y,k)) ((i,0),0)=_
    rw [et]
end
end ColdStartV13.VisitTerminalNNormalizationCancellation
#print axioms ColdStartV13.VisitTerminalNNormalizationCancellation.actual
namespace ColdStartV13.VisitTerminalObservedPositionLift
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeMarks
open ColdStartV13.VisitTerminalOriginalMarks (pos bx_eq)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitPostChartFourthTransport (absScore)
open scoped RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 650000

/-- No extra Y term is introduced by the physical split into the original
fixed N and the remaining nuisance bank. Exact old relative position
functional comes from the same analytic Haar density; its volume scalar
and the independent Gaussian have zero derivative in this direction. -/
theorem actual {m d:ℕ}(f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hpos:∀z,0<f z)
    (n:C m)(hn:inner ℝ n n=1)(x:R m d)(q:Space d){c:ℝ}(hc:0<c):
    let P:=physical (d:=d) n hn
    let A:=(bc m d).trans P
    let g:=fun z=>pairDensity f (A.symm z)*c
    fderiv ℝ (log ∘ g) (A x) ((q,0),0)=
      absScore f x.1 (((bc m d).symm (q,0)).1) :=by
  intro P A g
  let B:=P.symm.toContinuousLinearMap
  have xB:B (A x)=bc m d x:=by
    change P.symm (P (bc m d x))=_
    rw [P.symm_apply_apply]
  have e(q₀:((Space d×Space d)×Space (rank d n))):g q₀=oldDen f (B q₀)*c:=rfl
  have hL:(log ∘ g)=(log ∘ oldDen f) ∘ B+fun _=>log c:=by
    funext z
    change log (g z)=log (oldDen f (B z))+log c
    rw [e,log_mul ((regular f hf hpos).2 _).ne' hc.ne']
  have C:ContDiff ℝ 2 (log ∘ oldDen f):=((regular f hf hpos).1.log (fun _=>((regular f hf hpos).2 _).ne'))
  have dL:=(((C.differentiable (by norm_num) (B (A x))).hasFDerivAt.comp (A x) B.hasFDerivAt).add_const (log c))
  have hD:fderiv ℝ (log ∘ g) (A x)=(fderiv ℝ (log ∘ oldDen f) (B (A x))).comp B:=by
    rw [hL]
    change fderiv ℝ (fun z=>((log ∘ oldDen f) ∘ B) z+log c) (A x)=_
    exact dL.fderiv
  rw [hD]
  change fderiv ℝ (log ∘ oldDen f) (B (A x)) (B ((q,0),0))=_
  have eB:B ((q,0),0)=(q,0):=P.symm_apply_eq.2 (fixed n hn (bc m d x) q).2.symm
  rw [xB,eB,VisitTerminalNativeMarks.split f hf hpos]
  have e0:((bc m d).symm (q,0)).2=0:=by rw [bx_eq];rfl
  rw [e0,inner_zero_right,sub_zero]
end
end ColdStartV13.VisitTerminalObservedPositionLift
#print axioms ColdStartV13.VisitTerminalObservedPositionLift.actual
