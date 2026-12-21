import ColdStartV13.VisitGaussianChartTransport
import ColdStartV13.RelativeDeBruijn
import ColdStartV13.Reuse.Samplinglib.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace ColdStartV13.VisitTerminalFirstProjectionLinearTame
open MeasureTheory MeasureTheory.Measure
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitGaussianChartTransport
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open scoped ENNReal
noncomputable section

/-- Push the original absolute density through the exact two-spectator
linear change, retaining its tails and polynomial score ratio. The
single Haar factor includes the native packed→padded coordinates. -/
theorem linear {S T:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasurableSpace T] [BorelSpace T] [FiniteDimensional ℝ T]
    (m:Measure S) [m.IsAddHaarMeasure] (m':Measure T) [m'.IsAddHaarMeasure]
    (J:S≃L[ℝ]T) (p:S→ℝ) {k:ℕ} (hp:TameRatio p k) :
    ∃c>0, let g:=fun x:T=>p (J.symm x)*c
          (densityLaw m p).map J=densityLaw m' g ∧ TameRatio g k := by
  let q:=m.map J
  let :q.IsAddHaarMeasure:=J.isAddHaarMeasure_map m
  let c:=addHaarScalarFactor q m'
  have hc:0<(c:ℝ):=by exact_mod_cast (addHaarScalarFactor_pos_of_isAddHaarMeasure q m')
  have hq:q=(c:ℝ≥0∞) • m':=isAddLeftInvariant_eq_smul _ _
  refine ⟨(c:ℝ),hc,?_,?_⟩
  · let g:=p ∘ J.symm
    have hg:Measurable g := hp.1.continuous.measurable.comp J.symm.continuous.measurable
    unfold densityLaw
    have he:(m.withDensity (ENNReal.ofReal ∘ p)).map J=q.withDensity (ENNReal.ofReal ∘ g):=by
      ext A hA
      rw [Measure.map_apply J.continuous.measurable hA,withDensity_apply _ (J.continuous.measurable hA),withDensity_apply _ hA]
      change _=∫⁻x in A,ENNReal.ofReal (g x) ∂m.map J
      rw [setLIntegral_map hA hg.ennreal_ofReal J.continuous.measurable]
      apply setLIntegral_congr_fun (J.continuous.measurable hA)
      intro x _
      change ENNReal.ofReal (p x)=ENNReal.ofReal (p (J.symm (J x)))
      rw [J.symm_apply_apply]
    change (m.withDensity (ENNReal.ofReal ∘ p)).map J = _
    rw [he]
    rw [hq,withDensity_smul_measure]
    refine (withDensity_smul (μ:=m') (c:ℝ≥0∞) (show Measurable (ENNReal.ofReal ∘ g) from hg.ennreal_ofReal)).symm.trans ?_
    apply congrArg m'.withDensity
    funext x
    change (c:ℝ≥0∞)*ENNReal.ofReal (p (J.symm x))=ENNReal.ofReal (p (J.symm x)*(c:ℝ))
    rw [show (c:ℝ≥0∞)=ENNReal.ofReal (c:ℝ) by simp,←ENNReal.ofReal_mul hc.le,mul_comm]
  · let A:=1+‖J.toContinuousLinearMap‖
    let E:=1+‖J.symm.toContinuousLinearMap‖
    apply tame_chart_pullback hp J.symm (fun _=>(c:ℝ)) J.symm.contDiff contDiff_const
      (A:=A) (B:=0) (E:=E) (M:=‖J.symm.toContinuousLinearMap‖) (G:=0)
      (by dsimp [A];positivity) (by dsimp [E];positivity) (norm_nonneg _) hc hc le_rfl
    · intro x;rw [add_zero]
      calc
        _ = ‖J (J.symm x)‖:=by rw [J.apply_symm_apply]
        _ ≤_:= (J.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    · intro x;apply (J.symm.toContinuousLinearMap.le_opNorm _).trans
      dsimp [E];nlinarith only [norm_nonneg x,norm_nonneg J.symm.toContinuousLinearMap]
    · intro x;change ‖fderiv ℝ (J.symm.toContinuousLinearMap : T→S) x‖≤_;rw [J.symm.toContinuousLinearMap.hasFDerivAt.fderiv]
    · exact fun _=>⟨le_rfl,le_rfl⟩
    · simp

end
end ColdStartV13.VisitTerminalFirstProjectionLinearTame
#print axioms ColdStartV13.VisitTerminalFirstProjectionLinearTame.linear
