import ColdStartV13.VisitTerminalOriginalMassDerivative
import ColdStartV13.VisitTerminalLowerCappedScalarMatch
namespace ColdStartV13.VisitTerminalLiteralMassDerivative
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalFrozenSide ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitTerminalOriginalMarks (pos raw)
open ColdStartV13.VisitTerminalRowMarkMoments (idFour posFour rawFour)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitPostChartFourthTransport
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonMomentStep
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 970000

/-- The literal physical noisy momentum row satisfies the exact derivative
matching on its native source. In particular no input equality between
arbitrary conditional versions is left in this specialization. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hpos:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {p:ℝ}(hp:10≤p)(q:Space d)(J:Space d→ℝ){k:NNReal}(hJ:LipschitzWith k J):
    let A:=VisitTerminalFrozenSide.Z m d
    let ν:=μ.prod (stdGaussian (Space d))
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let S:=side (d:=d) (ncol η i)
    let κ:=condDistrib id S ν
    let U:=fun a:A=>pos f q J a.1
    let Z:=fun a:A=>raw f l q a.1
    let F:=fun a:A=>raw f (e-l) q a.1
    let b:=gain p
    let χ:=(rho η)⁻¹^2
    ∀ᵐ z ∂(ν.map S).prod (volume:Measure (Space d)),∀h∈Ioo 0 (1/p),
      b⁻¹*deriv (fun t=>mass (κ z.1) R U b χ p t z.2*(inner ℝ q z.2+normal (κ z.1) R b χ p t q z.2)) h=
      dens (κ z.1) R b χ p h z.2*VisitTerminalPairVariation.price (κ z.1) R b χ p h z.2 U Z F:=by
  intro A ν e l R S κ U Z F b χ
  have hp₀:0<p:=by linarith
  obtain ⟨_,_,_,_,_,_,hχ,hχ₁⟩:=dirs η i hη
  have hb:0<b:=VisitTerminalJointFactor.gain_pos hp₀
  have hν:HasMoment ν:=prod_hasMoment hm (std_hasMoment (E:=Space d))
  have r4:MemLp R 4 ν:=(idFour hν).continuousLinearMap_comp R
  have iU:MemLp U 4 ν:=(posFour μ hm f hf hpos h4 q J hJ).comp_fst _
  have iZ:MemLp Z 4 ν:=(rawFour μ hm f hf hpos h4 l q).comp_fst _
  have iF:MemLp F 4 ν:=(rawFour μ hm f hf hpos h4 (e-l) q).comp_fst _
  have hD:Continuous (absScore f):=(hf.log (fun x=>(hpos x).ne')).continuous_fderiv (by norm_num)
  have hmJ:=hJ.continuous
  have uC:Continuous U:=by dsimp [U,A,VisitTerminalOriginalMarks.pos];fun_prop
  have rC(a:C m):Continuous (fun z:VisitTerminalFrozenSide.Z m d=>raw f a q z.1):=by dsimp [raw];fun_prop
  apply VisitTerminalOriginalMassDerivative.actual (I:=Fin d) ν S S.continuous.measurable R R.continuous.measurable r4
    hp hb hχ hχ₁ U Z F uC.measurable (rC l).measurable (rC (e-l)).measurable iU iZ iF q
  intro h hh
  have h10:h≤1/10:=hh.2.trans ((div_le_div_iff₀ hp₀ (by norm_num:0<(10:ℝ))).2 (by linarith))
  have hp1:h*p≤1:=(le_div_iff₀ hp₀).1 hh.2
  have hw:h*(p+2)≤3/2:=by nlinarith only [hp1,h10]
  exact VisitTerminalLowerCappedScalarMatch.actual μ hm f hμ hf hpos h4 η i hη hh.1 h10 hp hw q
end
end ColdStartV13.VisitTerminalLiteralMassDerivative
#print axioms ColdStartV13.VisitTerminalLiteralMassDerivative.actual
