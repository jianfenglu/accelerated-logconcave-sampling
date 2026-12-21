import ColdStartV13.VisitTerminalOriginalFibreReads
import ColdStartV13.VisitTerminalPhysicalScoreJetPredecessors
namespace ColdStartV13.VisitTerminalFixedNReadDirection
open Set Real ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 810000

def insertSide {m d:ℕ}(n:C m):(Space d×Space (rank d n))→L[ℝ]((Space d×Space d)×Space (rank d n)):=
  ((0:(Space d×Space (rank d n))→L[ℝ]Space d).prod (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

def read {m d:ℕ}(n r:C m)(hn:inner ℝ n n=1):
    (Space d×Space (rank d n))→L[ℝ]Space d:=
  (row r).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((physical n hn).symm.toContinuousLinearMap.comp (insertSide n)))

/-- The literal physical row depends on the fixed N and old nuisance,
and is independent of retained Y. This pins the exact density quotient,
its Gaussian variance, and the native conditional covariance in Y. -/
theorem actual {m d:ℕ}(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hw:h*(p+2)≤3/2):
    let _X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let A:=(bc m d).trans (physical n hn)
    let χ:=(rho η)⁻¹^2
    let e:=act η
    let l:=ldir η
    let C:=fixedRead n e l hn χ h
    let s:=scaledGain χ h p
    let b:=gain p
    let W:=read n e hn
    let D:=read n (e-l) hn
    0<var b χ p h ∧ (safeStd s)^2=var b χ p h ∧
      ∀y N k,pair e l (A.symm ((y,N),k))=(W (N,k),D (N,k)) ∧
        s • C (y,k)=b • (W (N,k)+h • D (N,k)):=by
  intro X n hn A χ e l C s b W D
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have r:=VisitTerminalJointFactor.usable hχ hχ' hh hh₁ hp hw
  have hb:0<b:=VisitTerminalJointFactor.gain_pos (by linarith)
  have hy:0<var b χ p h:=mul_pos (sq_pos_of_pos hb) r
  have hs:(safeStd s)^2=var b χ p h:=by
    rw [VisitTerminalActualCompactGain.physical_noise hχ hχ' hh hh₁ hp hw,mul_pow,sq_sqrt r.le]
    rfl
  refine ⟨hy,hs,?_⟩
  intro y N k
  let z:=A.symm ((y,N),k)
  let B:=(physical n hn).symm ((y,N),k)
  have hB:bc m d z=B:=(bc m d).apply_symm_apply _
  have pr(r:VisitTerminalPaddedFrame.C m):slot r z=read n r hn (N,k):=by
    change (bc m d z).2 r=((physical n hn).symm ((0,N),k)).2 r
    exact (congrArg (fun x:Space d×(VisitTerminalPaddedFrame.C m→L[ℝ]Space d)=>x.2 r) hB).trans rfl
  have he:pair e l z=(W (N,k),D (N,k)):=congrArg₂ Prod.mk (pr e) (pr (e-l))
  refine ⟨he,?_⟩
  have H:=congrArg Prod.snd (VisitTerminalOriginalObsPointwise.actual η i hη hh hh₁ hp hw z (0:X))
  change VisitTerminalMarkedBayes.center b h (pair e l z)+sqrt (var b χ p h) • (0:X)=
    s • C ((A z).1.1,(A z).2)+safeStd s • (0:X) at H
  rw [show A z=((y,N),k) from A.apply_symm_apply _,he] at H
  simpa only [VisitTerminalMarkedBayes.center,smul_zero,add_zero] using H.symm
end
end ColdStartV13.VisitTerminalFixedNReadDirection
#print axioms ColdStartV13.VisitTerminalFixedNReadDirection.actual
namespace ColdStartV13.VisitTerminalPhysicalWindowScores
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalActualCompactGain (chart safeStd)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalRowLikelihood (w var residual num post)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalPaidPhysical (density)
open ColdStartV13.VisitTerminalFixedSideKernel (slice)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalTwoMomentumAdjoints (d)
open ColdStartV13.VisitPositionMixedScore (posScore momScore posScore_eq_gradient momScore_eq_gradient)
open ColdStartV13.HeatEquation (prefactor)
open scoped ContDiff RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 1000000
variable {I K:Type*}[Fintype I]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
local notation "X" => ColdStartV13.GaussianSobolev.V I

/-- The exact same fixed-N noisy-row density delivers both true conditional
position and momentum scores used in the signed scalar h pairing. The
physical row is independent of Y when N is held fixed. -/
theorem actual (g:X×K→ℝ){j:ℕ}(ht:TameRatio g j)(hg:∀z,0<g z)
    (C:X×K→L[ℝ]X)(R:K→X×X)(hR:Measurable R)(J:X→ℝ)(hJ:Differentiable ℝ J)(s β χ p h c:ℝ)
    (hv:0<var β χ p h)(hs:(safeStd s)^2=var β χ p h)
    (hc:∀y k,s • C (y,k)=β • ((R k).1+h • (R k).2))(y:X):
    let Z:=fun x=>∫k:K,g (x,k)
    let μ:=densityLaw (volume:Measure K) (fun k=>g (y,k)/Z y)
    let T:=(chart C s).symm
    let m:=fun z:X×X=>∫k:K,pairDensity g (T (z,k))
    let L:=fun z:X×X=>log (m z)+J z.1+‖z.2‖^2/2+c
    let U:=fun i k=>fderiv ℝ (log ∘ g) (y,k) (i,0)
    IsProbabilityMeasure μ → (∀z,0<m z) → Differentiable ℝ L →
    (∀i,Integrable (U i) μ) →
    ∀i o,post μ R β χ p h o (fun k=>U i k+fderiv ℝ J y i)=⟪posScore L (y,o),i⟫_ℝ ∧
      ⟪i,o⟫_ℝ+normal μ R β χ p h i o=⟪momScore L (y,o),i⟫_ℝ:=by
  intro Z μ T m L U prob hm hL iU i o
  let _:IsProbabilityMeasure μ:=prob
  obtain ⟨_,hPost,_,hDensity⟩:=VisitTerminalPhysicalWindowMass.actual g ht hg C R y hv hs (hc y)
  let a:=prefactor X 1
  let v:=var β χ p h
  have a0:0<a:=by unfold a prefactor;positivity
  have v0:0<prefactor X v:=by unfold prefactor;positivity
  let W:=fun k=>w β χ p h (R k) o
  have Wm:Measurable W:=by dsimp [W,w,VisitTerminalRowLikelihood.residual];fun_prop
  have W1:∀k,|W k|≤1:=fun k=>by
    rw [abs_of_pos (VisitTerminalRowLikelihood.pos _ _ _ _ _ _)]
    exact VisitTerminalRowLikelihood.le_one hv _ _
  have hz:0<Z y:=(slice g ht y).2
  have wEq(x:X):m (x,o)=a*VisitTerminalPositionCovariance.num volume g x W:=by
    have H:=(VisitTerminalPhysicalWindowMass.actual g ht hg C R x hv hs (hc x)).2.2.1 o
    simpa only [VisitTerminalPositionCovariance.num,W,m,T,a,mul_one] using H
  have wm(x:X):0<VisitTerminalPositionCovariance.num volume g x W:=by
    exact pos_of_mul_pos_right ((wEq x) ▸ hm (x,o)) a0.le
  let T₁:=fun t:ℝ=>y+t • i
  let T₂:=fun t:ℝ=>o+t • i
  have t₁:HasDerivAt T₁ i 0:=by
    simpa only [T₁,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const i).const_add y)
  have t₂:HasDerivAt T₂ i 0:=by
    simpa only [T₂,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const i).const_add o)
  constructor
  · have I:Measurable (U i):=by
      have d0:Continuous (fderiv ℝ (log ∘ g)):=((ht.1.log fun x=>(hg x).ne').continuous_fderiv (by norm_num))
      exact ((ContinuousLinearMap.apply ℝ ℝ (i,0)).continuous.measurable.comp d0.measurable).comp
        (measurable_const.prodMk measurable_id)
    have A:=VisitTerminalPositionLogFromNativeQuotient.actual g ht hg W Wm W1 y i (wm y) J (hJ y)
      (log a+‖o‖^2/2+c)
    have eq:(fun t=>L (T₁ t,o))=(fun t=>
        log (VisitTerminalPositionCovariance.num volume g (T₁ t) W)+J (T₁ t)+(log a+‖o‖^2/2+c)):=by
      funext t
      change log (m (T₁ t,o))+J (T₁ t)+‖o‖^2/2+c=_
      rw [wEq,log_mul a0.ne' (wm _).ne']
      ring
    have hOne:post μ R β χ p h o (fun _=>1)=1:=div_self (VisitTerminalRowLikelihood.denom R hR hv o).ne'
    have Epost:post μ R β χ p h o (fun k=>U i k+fderiv ℝ J y i)=
        post μ R β χ p h o (U i)+fderiv ℝ J y i:=by
      simpa only [one_mul,mul_one,hOne] using (VisitTerminalPaidField.lin μ R hR hv o (U i) (fun _=>1)
        I measurable_const (iU i) (integrable_const _) 1 (fderiv ℝ J y i))
    have hActual:HasDerivAt (fun t=>L (T₁ t,o)) (post μ R β χ p h o (fun k=>U i k+fderiv ℝ J y i)) 0:=by
      rw [eq,Epost,hPost]
      simpa only [T₁,U,W,VisitTerminalPositionCovariance.num,mul_one] using A
    have hS:DifferentiableAt ℝ (fun x:X=>L (x,o)) (T₁ 0):=
      (hL _).comp (T₁ 0) ((hasFDerivAt_id (T₁ 0)).prodMk (hasFDerivAt_const o (T₁ 0))).differentiableAt
    have hD:= (hS.hasFDerivAt.comp_hasDerivAt (0:ℝ) t₁).unique hActual
    rw [posScore_eq_gradient L (y,o) (hL _)]
    change _=⟪(toDual ℝ X).symm (fderiv ℝ (fun x=>L (x,o)) y),i⟫_ℝ
    rw [toDual_symm_apply]
    exact (by simpa only [T₁,zero_smul,add_zero] using hD.symm)
  · let Q:=((a*Z y)/prefactor X v)
    have q0:0<Q:=div_pos (mul_pos a0 hz) v0
    have hDens(o':X):m (y,o')=Q*dens μ R β χ p h o':=hDensity o'
    have eq:(fun t=>L (y,T₂ t))=(fun t=>log (dens μ R β χ p h (T₂ t))+‖T₂ t‖^2/2+(log Q+J y+c)):=by
      funext t
      have hp:0<dens μ R β χ p h (T₂ t):=(density μ R hR hv 1).2.1 _
      change log (m (y,T₂ t))+J y+‖T₂ t‖^2/2+c=_
      rw [hDens,log_mul q0.ne' hp.ne']
      ring
    have hD0:HasFDerivAt (log ∘ dens μ R β χ p h)
       (fderiv ℝ (log ∘ dens μ R β χ p h) o) (T₂ 0):=by
      rw [show T₂ 0=o by simp [T₂]]
      obtain ⟨a,b,_⟩:=density μ R hR hv 1
      exact ((a.log (fun x=>(b x).ne')).differentiable_one o).hasFDerivAt
    have H:=((hD0.comp_hasDerivAt (0:ℝ) t₂).add (t₂.norm_sq.div_const 2)).add_const (log Q+J y+c)
    have H' : HasDerivAt (fun t=>log (dens μ R β χ p h (T₂ t))+‖T₂ t‖^2/2+(log Q+J y+c))
        ((fderiv ℝ (log ∘ dens μ R β χ p h) o) i+(2*⟪T₂ 0,i⟫_ℝ)/2) 0:=by
      simpa only [Function.comp_def,Pi.add_apply] using H
    have hr:d (log ∘ dens μ R β χ p h) i o=normal μ R β χ p h i o:=
      VisitTerminalIntegratedPhysicalBracket.true_normal μ R hR hv i o
    have hActual:HasDerivAt (fun t=>L (y,T₂ t)) (⟪i,o⟫_ℝ+normal μ R β χ p h i o) 0:=by
      rw [eq,←hr]
      apply H'.congr_deriv
      dsimp only [T₂,d]
      rw [zero_smul,add_zero,real_inner_comm i o]
      ring
    have hS:DifferentiableAt ℝ (fun x:X=>L (y,x)) (T₂ 0):=
      (hL _).comp (T₂ 0) ((hasFDerivAt_const y (T₂ 0)).prodMk (hasFDerivAt_id (T₂ 0))).differentiableAt
    have hD:=(hS.hasFDerivAt.comp_hasDerivAt (0:ℝ) t₂).unique hActual
    rw [momScore_eq_gradient L (y,o) (hL _)]
    change _=⟪(toDual ℝ X).symm (fderiv ℝ (fun x=>L (y,x)) o),i⟫_ℝ
    rw [toDual_symm_apply]
    exact (by simpa only [T₂,zero_smul,add_zero] using hD.symm)
end
end ColdStartV13.VisitTerminalPhysicalWindowScores
#print axioms ColdStartV13.VisitTerminalPhysicalWindowScores.actual
