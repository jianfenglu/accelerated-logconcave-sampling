import ColdStartV13.V0903QuantitativeMarginalEnvelope
import ColdStartV13.VisitTerminalBetaOriginalObservedPhysicalData
import ColdStartV13.VisitTerminalNativeUpperReadFields

/-! A C∞ Gaussian upper envelope in all three variables for the genuine
(Y,N,O₀) observation. The existing fixed-N analytic likelihood is used
unchanged. No envelope on a quotient or an arbitrary marginal is assumed. -/
namespace ColdStartV13.V0903QuantitativeSecondDensity
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open VisitTerminalImpulseFiber (rank physical)
open VisitTerminalNativeLikelihood (bc)
open VisitTerminalFrozenSide (Z side pair)
open VisitComplementDensity (pairDensity)
open VisitFiniteGaussianProjection (TameRatio)
open RelativeDeBruijn (densityLaw)
open VisitTerminalRankLift (gain)
open VisitTerminalRowLikelihood (var)
open VisitTerminalMarkedBayes (center)
open VisitTerminalCalibratedDirect (lo)
open VisitNativeTraceRead (peek)
open scoped ContDiff
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "γ" => stdGaussian X

theorem actual (μ:Measure S)[IsProbabilityMeasure μ] (f:S→ℝ)(l:μ=densityLaw (vol d (m+1)) f)
    (cf:ContDiff ℝ ω f)(pf:∀x,0<f x)(tf:TameRatio f 1)
    (k:ℕ→ℕ)(jf:∀j,∃D≥0,∀x,‖iteratedFDeriv ℝ j f x‖≤D*(1+‖x‖)^(k j)*f x)
    (η:Fin m→ℝ)(i:Fin m)(hm:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p):
    let P:=(μ.prod γ).prod γ
    let T:=lo (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m)) η i 0 p
    let M:=((volume:Measure X).prod volume).prod (volume:Measure X)
    ∃F:(X×X)×X→ℝ,P.map T=densityLaw M F ∧ ContDiff ℝ ∞ F ∧ (∀w,0<F w) ∧
      (∃A≥0,∃u>0,∀w,F w≤A*exp (-u*‖w‖^2)) ∧
      ∃K≥0,∃r:ℕ,∀w,‖fderiv ℝ (log ∘ F) w‖≤K*(1+‖w‖)^r:=by
  intro P T M
  let n:=ncol η i
  let hn:inner ℝ n n=1:=(dirs η i hm).2.2.2.2.2.1
  let V:=Space (rank d n)
  let A:=(bc m d).trans (physical n hn)
  let e:=act η
  let l' :=ldir η
  let χ:=(rho η)⁻¹^2
  let b:=gain p
  let σ:=sqrt (var b χ p 0)
  let R:=(pair (d:=d) e l').comp A.symm.toContinuousLinearMap
  let D:=b • ((fst ℝ X X).comp R+(0:ℝ) • (snd ℝ X X).comp R)
  let H:=fun z:Z m d×X=>(side n z.1,center b 0 (pair e l' z.1)+σ • z.2)
  obtain ⟨c,_,_,_,tg,pg,_,a,ha,law,reg,pos,jets⟩:=
    VisitTerminalBetaOriginalObservedPhysicalData.actual μ f l cf pf tf k jf η i hm
      (h:=0) le_rfl (by norm_num) hp (by norm_num)
  let g:=fun z:(X×X)×V=>pairDensity f (A.symm z)*c
  let F:=fun w:(X×X)×X=>a*(∫y:V,g (w.1,y)*exp (-‖w.2-D (w.1,y)‖^2/(2*σ^2)))
  have same:H=T:=funext (VisitTerminalOriginalReadSameLo.actual η i 0 p)
  have hp₀ : 0<p := by linarith
  have hb : 0<b := VisitTerminalJointFactor.gain_pos hp₀
  have hs : 0<σ := by
    apply sqrt_pos.mpr
    simpa only [var,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using
      mul_pos (sq_pos_of_pos hb) (one_div_pos.mpr hp₀)
  obtain ⟨_,U,_,u,_,_,hU,_,hu,_,_,upper,_,_⟩:=tg
  have env:=V0903QuantitativeMarginalEnvelope.actual g (fun y=>(pg y).le) D hu hU.le hs ha.le upper
  obtain ⟨K,hK,r,hj⟩:=jets 0
  refine ⟨F,same ▸ law,reg,pos,env,K,hK,r,?_⟩
  intro w
  have h : ‖iteratedFDeriv ℝ 1 (log ∘ F) w‖ ≤ K*(1+‖w‖)^r := hj w
  simpa only [norm_iteratedFDeriv_one] using h

end
end ColdStartV13.V0903QuantitativeSecondDensity
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondDensity.actual
