import ColdStartV13.V0903QuantitativeSignedRead
import ColdStartV13.V0903QuantitativeZeroPosition
import ColdStartV13.VisitTerminalNativeUpperReadFields

/-! Match the actual h=0 noisy-row CEs in the manuscript's interpolation
with the two Riesz marks in the clock entropy derivative. No coupling
between independently observed histories is introduced. -/
namespace ColdStartV13.V0903QuantitativeZeroPair
open MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalOriginalPhaseVectors (momentum position momentum_test)
open VisitTerminalOriginalMarks (raw dirB)
open VisitTerminalPaddedFrame (C act ldir rho)
open VisitTerminalCalibratedDirect (lo)
open VisitTerminalRankLift (gain)
open VisitTerminalGaussianScore (source)
open VisitTerminalFrozenSide (Z side slot)
open VisitTerminalRowLikelihood (var)
open VisitNativeTraceRead (peek)
open VisitFiniteGaussianProjection (TameRatio)
open VisitComplementDensity (pairDensity pairDensity_contDiff stdDensity_pos)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeScoreCoordinates (mark Domain)
open V0903TimeProjectedSign (yinj oinj)
open V0903TimePhysicalKL (fullRead fullRead_apply)
open scoped MeasureTheory Gradient
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Tape" => (S×X)×X
local notation "A" => (X×X)×X
local notation "γ" => stdGaussian X

theorem split (f:S→ℝ)(a l:C m)(z:S):momentum f a z=momentum f l z+momentum f (a-l) z:=by
  apply ext_inner_right ℝ
  intro q
  rw [inner_add_left,momentum_test,momentum_test,momentum_test]
  have dir:dirB (a-l) q=dirB a q-dirB l q:=by
    apply Prod.ext (by simp [dirB])
    ext r
    simp [dirB,sub_smul]
  unfold raw
  rw [dir,map_sub,Prod.fst_sub,map_sub,map_sub,inner_sub_right]
  ring

theorem read_zero (η:Fin m→ℝ)(i:Fin m){p:ℝ}(hp:0<p):
    lo (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m)) η i 0 p=
      (fullRead (d:=d) η i (gain p):Tape→A):=by
  let χ:=(rho η)⁻¹^2
  have hv:var (gain p) χ p 0=1-(gain p)^2:=by
    dsimp only [var]
    rw [zero_pow (by decide),mul_zero,sub_zero,VisitTerminalJointFactor.gain_sq hp]
    field_simp [hp.ne',show 1+p≠0 by linarith];ring
  change var (gain p) ((rho η)⁻¹^2) p 0=1-(gain p)^2 at hv
  funext y
  rw [←VisitTerminalOriginalReadSameLo.actual η i 0 p y,fullRead_apply]
  simp only [VisitTerminalMarkedBayes.center,zero_smul,add_zero,hv,V0903OUFibre.observe]
  rfl

theorem actual (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)
    (df:ContDiff ℝ 2 f)(pf:∀z,0<f z)(tf:TameRatio f 1)(η:Fin m→ℝ)(i:Fin m)
    (mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)
    (F:A→ℝ)(J r:X→ℝ)(dj:Differentiable ℝ J)(cr:ContDiff ℝ 2 r)
    {K:NNReal}(lj:LipschitzWith K (gradient J))(er:∀x,r x=exp (-J x))
    (iU:MemLp (position f J) 2 μ)(iZ:∀e:C m,MemLp (momentum f e) 2 μ):
    let a:=act η
    let l:=ldir η
    let b:=gain p
    let T:=fullRead (d:=d) η i b
    let P:=(μ.prod γ).prod γ
    let L:=lo (fun v:S=>v.1) (fun v j=>peek j.castSucc v) (peek (Fin.last m)) η i 0 p
    let V:=((volume:Measure X).prod volume).prod (volume:Measure X)
    let g:=pairDensity (E:=X) (pairDensity (E:=X) r)
    let u:=mark (logRatio F g) yinj
    let w:=mark (logRatio F g) oinj
    let U:=fun z:Tape=>position f J z.1.1
    let Z₀:=fun z:Tape=>momentum f l z.1.1
    let F₀:=fun z:Tape=>momentum f (a-l) z.1.1
    P.map T=densityLaw V F→Domain («X»:=X) V F g →
    (∫z,inner ℝ (u (T z)) (w (T z)) ∂P)/b=
      V0903QuantitativeSignedRead.signed P L U (Z₀+F₀):=by
  intro a l b T P L V g u w U Z₀ F₀ law dom
  have hlo:L=T:=read_zero η i (by linarith)
  have hm:MeasurableSpace.comap L inferInstance=MeasurableSpace.comap T inferInstance:=congrArg (fun j:Tape→A=>MeasurableSpace.comap j inferInstance) hlo
  let Y:=fun z:Tape=>momentum f a z.1.1
  have hb:0<b:=sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hsq:b^2<1:=by rw [VisitTerminalJointFactor.gain_sq (by linarith)];exact (div_lt_one₀ (by linarith)).2 (by linarith)
  have : V.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  have pr(z:X):0<r z:=er z ▸ exp_pos _
  let k:=pairDensity (E:=X) r
  have ck:ContDiff ℝ 2 k:=pairDensity_contDiff r cr
  have pk(z):0<k z:=mul_pos (pr _) (stdDensity_pos _)
  have uu:=V0903QuantitativeZeroPosition.actual μ f lf df pf η i b F J r dj lj er iU law dom
  obtain ⟨pF,cF,_,lp,co⟩:=dom
  have ww:=V0903TimeLeadingNative.actual μ f lf df pf tf η i mass hsq (ContinuousLinearMap.id ℝ A) (snd ℝ (X×X) X) oinj
    (fun _=>rfl) (fun _=>rfl) V F g cF pF ((ck.comp contDiff_fst).mul (VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)) (fun y=>mul_pos (pk _) (stdDensity_pos y.2))
    (fun y q=>V0903TimeScoreCoordinates.gaussian k (ck.differentiable (by norm_num)) pk y q)
    (lp oinj) (co _) (iZ a) (by simpa only [id_comp] using law)
  have raw:Y=Z₀+F₀:=funext (fun t=>split f a l t.1.1)
  have eq:(fun z=>inner ℝ (u (T z)) (w (T z)))=ᵐ[P]
      (fun z=>b*inner ℝ (P[U|MeasurableSpace.comap L inferInstance] z) (P[Z₀+F₀|MeasurableSpace.comap L inferInstance] z)):=by
    change P[U|MeasurableSpace.comap T inferInstance]=ᵐ[P] (fun z=>u (T z)) at uu
    rw [←hm] at uu
    change (fun z=>w (T z))=ᵐ[P] (fun z=>b • P[Y|MeasurableSpace.comap T inferInstance] z) at ww
    rw [←hm,raw] at ww
    filter_upwards [uu,ww] with z us ws
    rw [←us,ws,real_inner_smul_right]
  rw [integral_congr_ae eq,integral_const_mul,mul_div_cancel_left₀ _ hb.ne']
  rfl
end
end ColdStartV13.V0903QuantitativeZeroPair
#assert_standard_axioms ColdStartV13.V0903QuantitativeZeroPair.split
#assert_standard_axioms ColdStartV13.V0903QuantitativeZeroPair.read_zero
#assert_standard_axioms ColdStartV13.V0903QuantitativeZeroPair.actual
