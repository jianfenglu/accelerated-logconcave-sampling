import ColdStartV13.V0903ClockShearNativePosition
import ColdStartV13.V0903ClockShearOmega

/-! The joint precision bill for both actual row differences paired
with the physical clock remainder, as well as the retained position
Fisher. The finite-precision smooth upper likelihood is selected
pointwise only. All averaging witnesses are original old marks on the
fixed unit source, with the exact same precision and length. -/
namespace ColdStartV13.V0903ClockShearNativeBracket
open Set Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (peek atom)
open VisitTerminalPaddedFrame (ncol)
open VisitTerminalCalibratedDirect (hi)
open VisitTerminalProjectedLaw (cost)
open VisitTerminalOriginalPhaseVectors (position momentum)
open VisitTerminalRankLift (gain)
open VisitTerminalBetaPhysicalKeepRead (after)
open V0903TimePhysicalKL (fullRead)
open V0903TimeScoreCoordinates (mark Domain)
open V0903TimeProjectedSign (yinj ninj)
open VisitFiniteGaussianProjection (TameRatio)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitStackAuxiliaryFullLabels (M)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSubarrayCoordinates (spareCompletion)
open VisitComplementDensity (pairDensity)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open HeatEquation (density)
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open GibbsCurvature (gibbs scaledPotential)
open ExponentialSquareMoment (HasMoment)
open RelativeDeBruijn (densityLaw logRatio)
open VisitPrecisionAverage (endPoint)
open OuterTableColumns (bracketMeasure)
open scoped ContDiff ENNReal Gradient
noncomputable section
variable {h d:ℕ}
local notation "X" => Space d
local notation "B" => (X×X)×X
local notation "Q" => X×X
local notation "γ" => stdGaussian X

set_option maxHeartbeats 850000 in
theorem actual (D:Data d)(hd:0<d)(eq:D.H=h+1)(Λ:Measure Q)[IsProbabilityMeasure Λ](ζ:Reduction D.p D.H)
    {s:ℝ}(hs:s∈Icc (0:ℝ) (1/16))
    (C₀ C:State d (M D.p h)≃State d (M D.p h))(cc:ContDiff ℝ 3 C)(ic:ContDiff ℝ 3 C.symm)
    (ps:∀x,peek (Fin.last _) (C x)=peek (Fin.last _) x)
    (pt:∀x w,C (x+atom (Fin.last _) w)=C x+atom (Fin.last _) w)
    (sh:⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀)
    (k:ℝ→Joint X→ℝ)(hk:∀p,10≤p→ContDiff ℝ 2 (k p))(pk:∀p,10≤p→∀z,0<k p z)
    (lk:∀p,10≤p→(momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
      densityLaw (stdGaussian (Joint X)) (k p))
    (f:State d (M D.p h)→ℝ)(cf:ContDiff ℝ ω f)(pf:∀z,0<f z)(tf:TameRatio f 1)
    (jf:∀j,∃K≥1,∀z,‖iteratedFDeriv ℝ j f z‖≤K*(1+‖z‖)^((j+1)*j)*f z)
    (i:Fin (VisitActualTraceSlots.physicalCount D.p h+VisitStackAuxiliaryFullLabels.size D.p h))
    (v:Fin (M D.p h)→ℝ)(F:ℝ→B→ℝ)(F':ℝ→Q→ℝ)
    {L S₀:ℝ}(hL:1≤L)(hS:0≤S₀):
    let _S:=State d (M D.p h)
    let η:=physicalCoeffs (eq ▸ ζ:Reduction D.p (h+1)) s
    let μ:=(V0903TimeOriginalFamily.fill Λ (spareCompletion η)).map C
    let P:=(μ.prod γ).prod γ
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential prior r
    let g:=pairDensity (E:=X) (pairDensity (E:=X) (density prior (r^2)))
    let q:=pairDensity (E:=X) (density prior 1)
    let ν:=(volume:Measure X).prod (volume:Measure X)
    let vol₀:=ν.prod (volume:Measure X)
    let T:=fun p=>fullRead (d:=d) η i (gain p)
    let A:=after (E:=X) (1/2)
    let N:=fun p=>(P.map (T p)).map A
    let u:=fun p=>mark (logRatio (F p) g) yinj
    let n:=fun p=>mark (logRatio (F p) g) ninj
    let x:=fun p=>mark (logRatio (F' p) q) (inl ℝ X X)
    let Ω:=fun p=>V0903QuantitativeOmega.native D eq Λ ζ C₀ C J (k p) s p v
    let Jₛ:=(∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S₀)
    let t:=4*(D.a*(1/2:ℝ))^2
    let lossReal:=fun p=>(klDiv (P.map (T p)) (((heatLaw prior (r^2)).prod γ).prod γ)).toReal-
      (klDiv (N p) ((heatLaw prior 1).prod γ)).toReal
    IsProbabilityMeasure μ → μ=densityLaw (vol d (M D.p h)) f →
    (∀p,10≤p→(P.map (T p)=densityLaw vol₀ (F p) ∧ Domain («X»:=X) vol₀ (F p) g) ∧
      (N p=densityLaw ν (F' p) ∧ Domain («X»:=X) ν (F' p) q)) →
    (∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S₀)) →
    (∫⁻p,∫⁻y,ENNReal.ofReal (‖x p y‖^2) ∂N p ∂bracketMeasure L)≤ENNReal.ofReal ((2+t)*exp 2)*Jₛ ∧
    (∫⁻p,∫⁻z,ENNReal.ofReal (‖u p z-x p (A z)‖^2+‖n p z-(1/2:ℝ) • x p (A z)‖^2) ∂P.map (T p)
      ∂bracketMeasure L)≤ENNReal.ofReal ((13+3*t)*exp 2)*Jₛ ∧
    (∫⁻p,ENNReal.ofReal |lossReal p| ∂bracketMeasure L)≤ENNReal.ofReal (exp 2)*Jₛ ∧
    (∀p∈Ioc 10 (endPoint L),
      (∫⁻y,ENNReal.ofReal (‖x p y‖^2) ∂N p)≤ENNReal.ofReal ((13+3*t)*((2:ℝ)^(20*L)*S₀)) ∧
      (∫⁻z,ENNReal.ofReal (‖u p z-x p (A z)‖^2+‖n p z-(1/2:ℝ) • x p (A z)‖^2) ∂P.map (T p))≤
        ENNReal.ofReal ((13+3*t)*((2:ℝ)^(20*L)*S₀))):=by
  intro S η μ P prior r J g q ν vol₀ T A N u n x Ω Jₛ t lossReal pr lf reads cap
  let :IsProbabilityMeasure μ:=pr
  let m:=VisitActualTraceSlots.physicalCount D.p h+VisitStackAuxiliaryFullLabels.size D.p h
  let vr:=vol d (m+1)
  let :vr.IsAddHaarMeasure:=by dsimp only [vr,vol];infer_instance
  have cf₂ : ContDiff ℝ 2 f := cf.of_le (by simp)
  have tm : HasMoment μ ∧ VisitPostChartFourthTransport.fourth μ f≠⊤ := by
    have law : μ=densityLaw vr f := lf
    rw [law]
    exact V0903ClockTameMoments.actual vr f cf₂ tf
  have rh:0<r:=sqrt_pos.mpr (by norm_num)
  have rl:r≤1:=sqrt_le_one.mpr (by norm_num)
  obtain ⟨dj,_,_,_,_,lj,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip
    D.x₀ D.hmode rh rl
  have j₂ : ContDiff ℝ 2 J := dj.of_le (by norm_num)
  have jLip : LipschitzWith (⟨D.a,D.pars.1.le⟩ : NNReal) (gradient J) := lj
  have ma:VisitCoefficientPhysicalPath.mass η≤1/128:=by
    change VisitCoefficientPhysicalPath.mass (physicalCoeffs (eq ▸ ζ : Reduction D.p (h+1)) s)≤_
    rw [VisitStackAuxiliaryColumnIdentity.physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass D.p1 _ s).trans
      (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  let U:=position f J
  let M₀:=fun z:S=>momentum f (ncol η i) z-(1/2:ℝ) • U z
  let B₁:=fun p=>hi (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last _)) η p
  let c:=fun p=>cost (μ.prod γ) (B₁ p) (U ∘ Prod.fst)
  let v':=fun p=>(1/2:ℝ)*cost (μ.prod γ) (B₁ p) (M₀ ∘ Prod.fst)
  let loss:=fun p=>ENNReal.ofReal (lossReal p)
  let Z:=fun p=>∫⁻y,ENNReal.ofReal (‖x p y‖^2) ∂N p
  let G:=fun p=>∫⁻z,ENNReal.ofReal (‖u p z-x p (A z)‖^2+‖n p z-(1/2:ℝ) • x p (A z)‖^2) ∂P.map (T p)
  have bv(p:ℝ):ENNReal.ofReal (v' p)=ENNReal.ofReal (1/2)*ENNReal.ofReal (cost (μ.prod γ) (B₁ p) (M₀ ∘ Prod.fst)):=
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)
  have bu(p:ℝ)(hp:p∈Icc 10 (endPoint L+2)):ENNReal.ofReal (c p)≤Ω p ∧ ENNReal.ofReal (v' p)≤Ω p:=by
    rw [bv]
    exact V0903ClockShearOmega.upper D eq Λ ζ hs hp.1 C₀ C cc ic ps pt sh (k p) (hk p hp.1) (pk p hp.1)
      (lk p hp.1) J j₂ jLip f cf₂ pf i v pr tm.1 lf tm.2
  have fixed(p:ℝ)(hp:10≤p):Z p≤2*ENNReal.ofReal (c (p+2))+ENNReal.ofReal t*loss p ∧
      loss p≤ENNReal.ofReal (v' (p+2)) ∧ G p≤3*ENNReal.ofReal (c (p+2))+
      3*(2*ENNReal.ofReal (c (p+2))+ENNReal.ofReal t*loss p)+4*ENNReal.ofReal (v' (p+2)) ∧ 0≤lossReal p:=by
    obtain ⟨⟨l0,d0⟩,⟨l1,d1⟩⟩:=reads p hp
    obtain ⟨b',d',e',n'⟩:=V0903ClockShearNativePosition.actual D hd μ tm.1 f lf cf pf tf tm.2 jf η i ma hp
      (F p) (F' p) l0 d0 l1 d1
    have hhalf : (4:ℝ≥0∞)*ENNReal.ofReal (1/2)=2 := by
      rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    have hmark :
        (2:ℝ≥0∞)*ENNReal.ofReal (cost (μ.prod γ) (B₁ (p+2)) (M₀ ∘ Prod.fst)) =
          4*ENNReal.ofReal (v' (p+2)) := by
      rw [bv,←mul_assoc,hhalf]
    exact ⟨b',d'.trans_eq (bv (p+2)).symm,
      e'.trans_eq (congrArg (fun a : ℝ≥0∞=>3*ENNReal.ofReal (c (p+2))+
        3*(2*ENNReal.ofReal (c (p+2))+ENNReal.ofReal t*loss p)+a) hmark),n'⟩
  have mb:Measurable (fun z:ℝ×(S×X)=>B₁ z.1 z.2):=VisitTerminalCalibratedDirect.measurable_hi _ measurable_fst _
    (Measurable.of_eval (fun j:Fin m=>(peek j.castSucc).continuous.measurable)) _ (peek (Fin.last m)).continuous.measurable η
  have mm:=VisitTerminalOriginalPhaseVectors.actual μ tm.1 f cf₂ pf tm.2 J jLip
  have cu:Continuous U:=mm.2.2.2.1
  have cm:Continuous M₀:=by
    change Continuous (momentum f (ncol η i)-(1/2:ℝ) • U)
    exact (mm.1 (ncol η i)).1.sub (cu.const_smul (1/2:ℝ))
  have iu:Integrable U μ:=mm.2.2.2.2.integrable (by norm_num)
  have im:Integrable M₀ μ:=((mm.1 (ncol η i)).2.sub (mm.2.2.2.2.const_smul (1/2:ℝ))).integrable (by norm_num)
  have mc:Measurable c:=VisitTerminalPricedMeasurable.squared (μ.prod γ) _ mb _ (cu.measurable.comp measurable_fst) (iu.comp_fst γ)
  have mv:Measurable v':=measurable_const.mul (VisitTerminalPricedMeasurable.squared (μ.prod γ) _ mb _
    (cm.measurable.comp measurable_fst) (im.comp_fst γ))
  have nc(p):0≤c p:=integral_nonneg (fun _=>sq_nonneg _)
  have nv(p:ℝ):0≤v' p:=mul_nonneg (by norm_num) (integral_nonneg (fun _=>sq_nonneg _))
  have tl:0≤t:=by dsimp only [t];positivity
  exact ⟨V0903ClockShearBracket.shift hL hS tl c v' mc mv nc Ω Z loss bu cap
    (fun p hp=>(fixed p hp.1.le).1) (fun p hp=>(fixed p hp.1.le).2.1),
    V0903ClockShearBracket.differences hL hS tl c v' mc mv nc Ω loss G bu cap
    (fun p hp=>(fixed p hp.1.le).2.1) (fun p hp=>(fixed p hp.1.le).2.2.1),
    V0903ClockShearBracket.loss hL hS v' mv nv Ω (fun p=>ENNReal.ofReal |lossReal p|)
      (fun p hp=>(bu p hp).2) cap (fun p hp=>by
        have h:=fixed p hp.1.le
        rw [abs_of_nonneg h.2.2.2]
        exact h.2.1),
    fun p hp=>by
      have hp':p+2∈Icc 10 (endPoint L+2):=⟨by linarith only [hp.1],by linarith only [hp.2]⟩
      have b:=bu (p+2) hp'
      have c':=cap (p+2) hp'
      have j:=fixed p hp.1.le
      exact V0903ClockShearBracket.uniform tl (b.1.trans c') (b.2.trans c') j.2.1 j.1 j.2.2.1⟩
end
end ColdStartV13.V0903ClockShearNativeBracket
#assert_standard_axioms ColdStartV13.V0903ClockShearNativeBracket.actual
