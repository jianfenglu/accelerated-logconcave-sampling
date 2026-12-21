import ColdStartV13.VisitTerminalActualFixedHIntegrable
import ColdStartV13.VisitTerminalLiteralMassDerivative
import ColdStartV13.VisitTerminalOriginalPhaseVectors
namespace ColdStartV13.VisitTerminalOriginalFixedHCarrier
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalOriginalMarks (pos raw)
open ColdStartV13.VisitTerminalOriginalPhaseVectors
open ColdStartV13.VisitTerminalRowMarkMoments (idFour)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.ComparisonMomentStep
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory Gradient RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1250000

/-- The genuine raw signed derivative at fixed h and p consists of
integrable scalar carriers on the original joint side and Haar O.
The single global fourth is on the original physical law. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    (J:Space d→ℝ){K:NNReal}(hJK:LipschitzWith K (gradient J))
    {p h:ℝ}(hp:10≤p)(hh:h∈Ioo 0 (1/p))(q:Space d):
    let X:=Space d
    let τ:=μ.prod (stdGaussian X)
    let R:=pair (d:=d) (act η) (ldir η)
    let S:=side (d:=d) (ncol η i)
    let κ:=condDistrib id S τ
    let b:=gain p
    let χ:=(rho η)⁻¹^2
    let U:=fun z:Z m d=>pos f q (fun y=>fderiv ℝ J y q) z.1
    let B:=fun z:Z m d=>raw f (ldir η) q z.1
    let F:=fun z:Z m d=>raw f (act η-ldir η) q z.1
    let V:=(τ.map S).prod (volume:Measure X)
    let D:=fun z:(X×X)×X=>dens (κ z.1) R b χ p h z.2*
      VisitTerminalPairVariation.price (κ z.1) R b χ p h z.2 U B F
    let C:=fun z:(X×X)×X=>b⁻¹*deriv (fun t=>mass (κ z.1) R U b χ p t z.2*
      (inner ℝ q z.2+normal (κ z.1) R b χ p t q z.2)) h
    Integrable D V ∧ Integrable C V ∧ C=ᵐ[V] D:=by
  intro X τ R S κ b χ U B F V D C
  let L:=innerSL ℝ q
  have gTest(y:X):⟪gradient J y,q⟫_ℝ=fderiv ℝ J y q:=toDual_symm_apply
  have Jtest:(L:X→ℝ) ∘ gradient J=(fun y=>fderiv ℝ J y q):=by
    funext y
    change ⟪q,gradient J y⟫_ℝ=fderiv ℝ J y q
    exact (real_inner_comm _ _).trans (gTest y)
  have jLip:LipschitzWith (‖L‖₊*K) (fun y=>fderiv ℝ J y q):=Jtest ▸ L.lipschitzWith.comp hJK
  obtain ⟨mh,_,_,uC,u4⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  have hU:U=(fun z:Z m d=>⟪position f J z.1,q⟫_ℝ):=by
    funext z
    unfold U
    simp only [←gTest,position_test]
  have hB:B=(fun z:Z m d=>⟪momentum f (ldir η) z.1,q⟫_ℝ):=
    funext fun z=>(momentum_test f (ldir η) z.1 q).symm
  have hF:F=(fun z:Z m d=>⟪momentum f (act η-ldir η) z.1,q⟫_ℝ):=
    funext fun z=>(momentum_test f (act η-ldir η) z.1 q).symm
  have iU:MemLp U 4 τ:=hU.symm ▸ (u4.inner_const q).comp_fst _
  have iB:MemLp B 4 τ:=hB.symm ▸ ((mh (ldir η)).2.inner_const q).comp_fst _
  have iF:MemLp F 4 τ:=hF.symm ▸ ((mh (act η-ldir η)).2.inner_const q).comp_fst _
  have mU:Measurable U:=hU.symm ▸ ((uC.comp continuous_fst).inner continuous_const).measurable
  have mB:Measurable B:=hB.symm ▸ (((mh (ldir η)).1.comp continuous_fst).inner continuous_const).measurable
  have mF:Measurable F:=hF.symm ▸ (((mh (act η-ldir η)).1.comp continuous_fst).inner continuous_const).measurable
  have r4:MemLp R 4 τ:=(idFour (prod_hasMoment hm (std_hasMoment (E:=X)))).continuousLinearMap_comp R
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have iD:Integrable D V:=VisitTerminalActualFixedHIntegrable.actual τ S S.continuous.measurable
    R R.continuous.measurable r4 hp (VisitTerminalJointFactor.gain_pos (by linarith))
    hχ hχ' ⟨hh.1.le,hh.2.le⟩ U B F mU mB mF iU iB iF
  have e':C=ᵐ[V] D:=
    (VisitTerminalLiteralMassDerivative.actual μ hm f hμ hf hf₀ h4 η i hη hp q (fun y=>fderiv ℝ J y q) jLip).mono
      (fun _ hz=>hz h hh)
  exact ⟨iD,iD.congr e'.symm,e'⟩
end
end ColdStartV13.VisitTerminalOriginalFixedHCarrier
#print axioms ColdStartV13.VisitTerminalOriginalFixedHCarrier.actual
