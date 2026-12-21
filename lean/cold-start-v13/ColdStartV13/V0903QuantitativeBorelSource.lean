import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.V0903TimeBorelPair
import ColdStartV13.StandardAxiomAudit

/-! Joint measurability of the two genuine old vector marks. In particular
the velocity row may depend on the clock and precision. The differentiable
density is required to be jointly Borel, not jointly differentiable. -/
namespace ColdStartV13.V0903QuantitativeBorelSource
open MeasureTheory Real Filter ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitTerminalPaddedFrame (C)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalNativeLikelihood (bc)
open VisitTerminalOriginalRead (bank)
open VisitTerminalOriginalMarks (dirB)
open private timeStep_to_zero from ColdStartV13.OUIntegratedMark
open scoped Topology
noncomputable section
variable {P E:Type*}[MeasurableSpace P][NormedAddCommGroup E][NormedSpace ℝ E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
  {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)

/-- Directional derivative with Borel varying direction. -/
theorem direction (F:P→E→ℝ)(mF:Measurable F.uncurry)(dF:∀p,Differentiable ℝ (F p))
    (a:P→E)(ma:Measurable a):
    Measurable fun w:P×E=>fderiv ℝ (F w.1) w.2 (a w.1):=by
  let h:=fun n:ℕ=>((n:ℝ)+1)⁻¹
  let D:=fun n (w:P×E)=>(h n)⁻¹ • (F w.1 (w.2+(h n) • a w.1)-F w.1 w.2)
  have md(n:ℕ):Measurable (D n):=
    (measurable_const (a:=(h n)⁻¹)).smul ((mF.comp (measurable_fst.prodMk
      (measurable_snd.add ((ma.comp measurable_fst).const_smul (h n))))).sub mF)
  have tend(w:P×E):Tendsto (fun n=>D n w) atTop (𝓝 (fderiv ℝ (F w.1) w.2 (a w.1))):=by
    have t:Tendsto h atTop (𝓝[≠] (0:ℝ)):=timeStep_to_zero
    simpa only [D,Function.comp_def] using
      (((dF w.1 w.2).hasFDerivAt.hasLineDerivAt (v:=a w.1)).tendsto_slope_zero.comp t)
  exact measurable_of_tendsto_metrizable md (tendsto_pi_nhds.mpr tend)

theorem actual (f:P→S→ℝ)(mf:Measurable f.uncurry)
    (df:∀p,Differentiable ℝ (Real.log ∘ f p))
    (r:P→C m)(mr:Measurable r)(J:X→ℝ)(mJ:Measurable (gradient J)):
    Measurable (fun w:P×S=>momentum (f w.1) (r w.1) w.2) ∧
    Measurable (fun w:P×S=>position (f w.1) J w.2):=by
  let k:=fun p=>Real.log ∘ f p
  have mk:Measurable k.uncurry:=mf.log
  let b:=stdOrthonormalBasis ℝ X
  have vector (G:P×S→X)(mg:∀q:X,Measurable fun w:P×S=>inner ℝ (G w) q):Measurable G:=by
    have R(w:P×S): G w=∑i,inner ℝ (G w) (b i) • b i:=by
      calc
        G w=∑i,inner ℝ (b i) (G w) • b i:=(b.sum_repr' (G w)).symm
        _=_:=Finset.sum_congr rfl (fun i _=>by rw [real_inner_comm])
    have e:G=fun w=>∑i,inner ℝ (G w) (b i) • b i:=funext R
    rw [e];exact Finset.measurable_sum _ (fun i _=>(mg (b i)).smul measurable_const)
  constructor
  · apply vector
    intro q
    simp only [VisitTerminalOriginalPhaseVectors.momentum_test,VisitTerminalOriginalMarks.raw]
    let B:=VisitTerminalNativeLikelihood.B m d
    have md:Continuous (fun x:C m=>(dirB x q:B)):=by
      have v:Continuous (fun x:C m=>(innerSL ℝ x).smulRight q):=
        ((ContinuousLinearMap.smulRightL ℝ (C m) X).continuous.comp (innerSL ℝ).continuous).clm_apply continuous_const
      exact continuous_const.prodMk v
    have mA:Measurable (fun p:P=>((bc m d).symm (dirB (r p) q)).1):=
      measurable_fst.comp ((bc m d).symm.continuous.measurable.comp (md.measurable.comp mr))
    have U:=direction k mk df _ mA
    let z:P×S→(S×X)×X:=fun w=>((w.2,0),0)
    have mz:Measurable z:=(measurable_snd.prodMk measurable_const).prodMk measurable_const
    have mb:=((bank m d).continuous.measurable.comp mz).prodMk (mr.comp measurable_fst)
    have ev:Continuous (fun a:(C m→L[ℝ]X)×C m=>a.1 a.2):=continuous_fst.clm_apply continuous_snd
    exact U.add ((continuous_const.inner continuous_id : Continuous (fun x:X=>inner ℝ q x)).measurable.comp (ev.measurable.comp mb))
  · apply vector
    intro q
    simp only [VisitTerminalOriginalPhaseVectors.position_test,VisitTerminalOriginalMarks.pos]
    exact (direction k mk df _ (measurable_const (a:=((bc m d).symm (q,0)).1))).add
      ((continuous_id.inner continuous_const : Continuous (fun x:X=>inner ℝ x q)).measurable.comp
        (mJ.comp (measurable_fst.comp measurable_snd)))
end
end ColdStartV13.V0903QuantitativeBorelSource
#assert_standard_axioms ColdStartV13.V0903QuantitativeBorelSource.direction
#assert_standard_axioms ColdStartV13.V0903QuantitativeBorelSource.actual
