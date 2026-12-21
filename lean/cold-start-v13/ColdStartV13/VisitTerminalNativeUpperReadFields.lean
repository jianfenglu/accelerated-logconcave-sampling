import ColdStartV13.VisitTerminalWindowFieldMeasurable
import ColdStartV13.VisitTerminalLiteralMixedTrace
import ColdStartV13.VisitTerminalActualPrecisionPrice
import ColdStartV13.VisitTerminalProjectionStrict
import ColdStartV13.VisitTerminalWindowAnalyticPredecessors
namespace ColdStartV13.VisitTerminalTaggedWindowJointMeasurable
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalActualCompactGain (chart safeStd)
open ColdStartV13.VisitComplementDensity (stdDensity_contDiff)
open ColdStartV13.VisitTerminalWindowFieldMeasurable (safeStd_measurable)
noncomputable section
set_option maxHeartbeats 650000
variable {A X K M:Type*}[MeasurableSpace A]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup M][NormedSpace ℝ M][MeasurableSpace M][BorelSpace M][SecondCountableTopology M]
local notation "S" => X×X
local notation "Q" => A×ℝ

/-- The same literal inverse shear when the normalized physical row C
also varies measurably with the interpolation parameter. -/
theorem inverse_family (C:Q→(X×K→L[ℝ]X))(mC:Measurable C)(g:Q→ℝ)(mg:Measurable g):
    Measurable (fun w:(Q×S)×K=>(chart (C w.1.1) (g w.1.1)).symm (w.1.2,w.2)):=by
  let D:=fun w:(Q×S)×K=>(w.1.2.1,w.2)
  have mD:Measurable D:=(measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have mQ:Measurable (fun w:(Q×S)×K=>w.1.1):=measurable_fst.comp measurable_fst
  have mo:Measurable (fun w:(Q×S)×K=>w.1.2.2):=measurable_snd.comp (measurable_snd.comp measurable_fst)
  have clm:Continuous (fun z:(X×K→L[ℝ]X)×(X×K)=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  have mRow:Measurable (fun w:(Q×S)×K=>C w.1.1 (D w)):=clm.measurable.comp ((mC.comp mQ).prodMk mD)
  change Measurable (fun w:(Q×S)×K=>(D w,
    (safeStd (g w.1.1))⁻¹ • (w.1.2.2-g w.1.1 • C w.1.1 (D w))))
  exact mD.prodMk ((safeStd_measurable.comp (mg.comp mQ)).inv.smul (mo.sub ((mg.comp mQ).smul mRow)))

/-- Measurability jointly in the original noise side N and precision, for
the explicitly normalized original tagged Haar mass and its signed mark.
No joint choice of per-side conditional versions is needed. -/
theorem actual (p:A×(X×K)→ℝ)(mp:Measurable p)
    (F:A×(X×K)→M)(mF:Measurable F)
    (C:Q→(X×K→L[ℝ]X))(mC:Measurable C)(g:Q→ℝ)(hg:Measurable g):
    let W:=fun a=>∫x:X×K,p (a,x) ∂((volume:Measure X).prod (volume:Measure K))
    let T:=fun q:Q=>(chart (C q) (g q)).symm
    let den:=fun q z k=>(p (q.1,(T q (z,k)).1)/W q.1)*
      ColdStartV13.VisitComplementDensity.stdDensity (T q (z,k)).2
    let mass:=fun q z=>∫k:K,den q z k
    let num:=fun q z=>∫k:K,den q z k • F (q.1,(T q (z,k)).1)
    Measurable W ∧ Measurable (Function.uncurry mass) ∧ Measurable (Function.uncurry num) ∧
      Measurable (fun w:Q×S=>(mass w.1 w.2)⁻¹ • num w.1 w.2):=by
  intro W T den mass num
  have mW:Measurable W:=mp.stronglyMeasurable.integral_prod_right'.measurable
  have mT:Measurable (fun w:(Q×S)×K=>T w.1.1 (w.1.2,w.2)):=
    inverse_family C mC g hg
  let a:=fun w:(Q×S)×K=>w.1.1.1
  have ma:Measurable a:=measurable_fst.comp (measurable_fst.comp measurable_fst)
  have mr:Measurable (fun w:(Q×S)×K=>(a w,(T w.1.1 (w.1.2,w.2)).1)):=
    ma.prodMk (measurable_fst.comp mT)
  have mG:Measurable (fun w:(Q×S)×K=>ColdStartV13.VisitComplementDensity.stdDensity (T w.1.1 (w.1.2,w.2)).2):=
    stdDensity_contDiff.continuous.measurable.comp (measurable_snd.comp mT)
  have dm:Measurable (fun w:(Q×S)×K=>den w.1.1 w.1.2 w.2):=
    ((mp.comp mr).div (mW.comp ma)).mul mG
  have dn:Measurable (fun w:(Q×S)×K=>den w.1.1 w.1.2 w.2 • F (a w,(T w.1.1 (w.1.2,w.2)).1)):=
    dm.smul (mF.comp mr)
  have fm:Measurable (Function.uncurry mass):=dm.stronglyMeasurable.integral_prod_right'.measurable
  have fn:Measurable (Function.uncurry num):=dn.stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨mW,fm,fn,fm.inv.smul fn⟩
end
end ColdStartV13.VisitTerminalTaggedWindowJointMeasurable
#print axioms ColdStartV13.VisitTerminalTaggedWindowJointMeasurable.actual
namespace ColdStartV13.VisitTerminalIdentityFrameCosts
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitPositionMixedScore (posScore posScore_eq_gradient momScore)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNPos)
open ColdStartV13.VisitClockCurvatureInput (weighted_momScore_eq)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open scoped ContDiff Gradient
noncomputable section
set_option maxHeartbeats 500000
variable {I:Type*}[Fintype I]
local notation "X" => V I
local notation "S" => X×X

/-- The exact upper fields consumed by #89 use the manuscript's same
relative position and momentum. For its identity multiplier the extra
matrix-derivative term of the augmented curvature vanishes literally. -/
theorem actual (D:Frame I I)(hN:D.N=(fun _=>ContinuousLinearMap.id ℝ X))
    (v:ℝ)(z:S)
    (hL:DifferentiableAt ℝ (Function.uncurry (D.upper v)) z):
    D.pos v z=posScore (Function.uncurry (D.upper v)) z ∧
    D.weighted v z=
      hessianRoot D.J D.J2 z.1 (momScore (Function.uncurry (D.upper v)) z):=by
  constructor
  · rw [posScore_eq_gradient _ _ hL]
    rfl
  · have h:=weighted_momScore_eq D.κ D.A (D.gain v) (hNRoot D.J D.J2 D.N) z hL
    have eqRoot:hNRoot D.J D.J2 D.N z.1=hessianRoot D.J D.J2 z.1:=by
      unfold hNRoot hessianRoot
      congr 1
      rw [hNPos,hN]
      simp
    change ColdStartV13.VisitMomentumCurvatureContraction.weightedScore (D.κ z.1)
      (hNRoot D.J D.J2 D.N z.1) (D.gain v) z.2=_
    rw [←h,eqRoot]
    simp only [Frame.upper]
end
end ColdStartV13.VisitTerminalIdentityFrameCosts
#print axioms ColdStartV13.VisitTerminalIdentityFrameCosts.actual
namespace ColdStartV13.VisitTerminalOriginalReadSameLo
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalOriginalRead ColdStartV13.VisitTerminalNativeProjected
open ColdStartV13.VisitTerminalCalibratedDirect (lo)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalNoisyRow (obs)
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalFreeAxes (inflate)
open ColdStartV13.VisitTerminalNativeRows (rows)
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 670000

/-- The frozen physical reading and the p+2 projection theorem's lo
read are literally equal on the original full entry and both Gaussian
draws, including the original retained N row and unchanged Y. -/
theorem actual {m d:ℕ}(η:Fin m→ℝ)(i:Fin m)(h p:ℝ):
    let E:=Space d
    let X:=State d (m+1)
    let χ:=(rho η)⁻¹^2
    let b:=gain p
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let S:=side (d:=d) (ncol η i)
    let T:=fun x:X=>fun j:Fin m=>peek j.castSucc x
    let S₁:=fun x:X=>peek (Fin.last m) x
    ∀z:Z m d×E,
      (S z.1,VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2)=
        lo (fun x:X=>x.1) T S₁ η i h p z:=by
  intro E X χ b e l R S T S₁ z
  let B:=inflate (rows (T z.1.1)) (sp m) (gs m) (S₁ z.1.1) z.1.2
  have eB:bank m d z=B:=bank_inflate z
  have hN:slot (ncol η i) z.1=B (ncol η i):=by rw [←eB,erase]
  have hS:S z.1=(z.1.1.1,B (ncol η i)):=Prod.ext rfl hN
  have hW:B e=(R z.1).1:=by
    rw [←eB,erase]
    rfl
  have hD:B (e-l)=(R z.1).2:=by
    rw [←eB,erase]
    rfl
  have hσ:sqrt (var b χ p h)=b*sqrt (1/p-χ*h^2):=by
    unfold var
    have b₀:0≤b:=show 0≤gain p from sqrt_nonneg _
    rw [sqrt_mul (sq_nonneg _),sqrt_sq b₀]
  have hO:obs B l e h p χ z.2=VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2:=by
    unfold obs
    rw [map_add,map_smul,hW,hD,hσ,smul_add,smul_smul]
    rfl
  exact congrArg₂ Prod.mk hS hO.symm
end
end ColdStartV13.VisitTerminalOriginalReadSameLo
#print axioms ColdStartV13.VisitTerminalOriginalReadSameLo.actual
namespace ColdStartV13.VisitTerminalOriginalMeasuredHighFields
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitTerminalActualCompactGain (chart)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_continuous)
open scoped ContDiff Gradient
noncomputable section
set_option maxHeartbeats 850000
variable {I K:Type*}[Fintype I]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
local notation "X" => V I
local notation "S" => X×X

/-- High measure's actual marked, relative and absolute spatial covectors
are measurable across the original N; no measurability of the selected
per-fibre #89 regularity proof, or arbitrary frames as data, is assumed. -/
theorem actual (g:X×(X×K)→ℝ)(mg:Measurable g)(F:X×(X×K)→X)(mF:Measurable F)
    (C:X×K→L[ℝ]X)(s:ℝ)(J:X→ℝ)(hJ:ContDiff ℝ 4 J)
    (jPSD:∀x q,0≤fderiv ℝ (fderiv ℝ J) x q q):
    let W:=fun N:X=>∫u:X×K,g (N,u) ∂((volume:Measure X).prod (volume:Measure K))
    let pN:=fun N u=>g (N,u)/W N
    let T:=(chart C s).symm
    let G:=fun N (z:S)=>∫k:K,pairDensity (pN N) (T (z,k))
    let phi:=fun N (z:S)=>(G N z)⁻¹ • (∫k:K,pairDensity (pN N) (T (z,k)) • F (N,(T (z,k)).1))
    let L:=fun N (z:S)=>log (G N z)+J z.1+‖z.2‖^2/2+
      log (HeatEquation.prefactor X (1-s^2)/(HeatEquation.prefactor X 1)^2)
    (∀N,ContDiff ℝ 4 (L N)) →
    ∀(D:X→Frame I I)(v:ℝ), (∀N,(D N).J=J) →
      (∀N,(D N).N=(fun _=>ContinuousLinearMap.id ℝ X)) →
      (∀N,(D N).ψ=phi N) → (∀N,Function.uncurry ((D N).upper v)=L N) →
      Measurable (fun z:X×S=>(D z.1).ψ z.2) ∧
      Measurable (fun z:X×S=>(D z.1).pos v z.2) ∧
      Measurable (fun z:X×S=>(D z.1).weighted v z.2) ∧
      Measurable (fun z:X×S=>(D z.1).pos v z.2-gradient (D z.1).J z.2.1):=by
  classical
  intro W pN T G phi L hL D v dJ dN dφ dL
  let Q:=fun z:X×S=>((z.1,(0:ℝ)),z.2)
  have mQ:Measurable Q:=(measurable_fst.prodMk measurable_const).prodMk measurable_snd
  obtain ⟨_,mG₀,_,mφ₀⟩:=VisitTerminalTaggedWindowJointMeasurable.actual g mg F mF
    (fun _=>C) measurable_const (fun _=>s) measurable_const
  have mG:Measurable (Function.uncurry G):=mG₀.comp mQ
  have mφ:Measurable (Function.uncurry phi):=mφ₀.comp mQ
  have mL:Measurable (Function.uncurry L):=
    (((measurable_log.comp mG).add (hJ.continuous.measurable.comp (measurable_fst.comp measurable_snd))).add
      (((measurable_snd.comp measurable_snd).norm.pow_const 2).div_const 2)).add measurable_const
  obtain ⟨mW,_,_,_,mU,_⟩:=VisitTerminalWindowJetMeasurable.actual L mL hL
  have eqU(N:X)(z:S):(D N).pos v z=posScore (L N) z:=by
    have H:=VisitTerminalIdentityFrameCosts.actual (D N) (dN N) v z
      ((dL N).symm ▸ (hL N).differentiable (by norm_num) z)
    simpa only [dL] using H.1
  let Hess:=hessianRoot J (hJ.of_le (by norm_num))
  have eqW(N:X)(z:S):(D N).weighted v z=Hess z.1 (momScore (L N) z):=by
    have H:=VisitTerminalIdentityFrameCosts.actual (D N) (dN N) v z
      ((dL N).symm ▸ (hL N).differentiable (by norm_num) z)
    simpa only [Hess,dJ,dL] using H.2
  have mH:Measurable Hess:=(hessianRoot_continuous J (hJ.of_le (by norm_num)) jPSD).measurable
  have hφ:Measurable (fun z:X×S=>(D z.1).ψ z.2):=by
    simp_rw [dφ]
    change Measurable (Function.uncurry phi)
    exact mφ
  have hU:Measurable (fun z:X×S=>(D z.1).pos v z.2):=by
    simp_rw [eqU]
    exact mU
  have hW:Measurable (fun z:X×S=>(D z.1).weighted v z.2):=by
    simp_rw [eqW]
    have ev:Continuous (fun z:(X→L[ℝ]X)×X=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
    exact ev.measurable.comp ((mH.comp (measurable_fst.comp measurable_snd)).prodMk mW)
  have mdJ:Continuous (gradient J):=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hJ.continuous_fderiv (by norm_num))
  refine ⟨hφ,hU,hW,?_⟩
  simp_rw [dJ]
  exact hU.sub (mdJ.measurable.comp (measurable_fst.comp measurable_snd))
end
end ColdStartV13.VisitTerminalOriginalMeasuredHighFields
#print axioms ColdStartV13.VisitTerminalOriginalMeasuredHighFields.actual
