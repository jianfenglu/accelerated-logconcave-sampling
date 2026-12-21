import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitSparePhysical

/-! Typed Borel bookkeeping for the literal observed raw density.
The dimension, column, source law and chart are opaque generic inputs
here, so no scheduled table, retained mass or likelihood unfolds. -/
namespace ColdStartV13.V0808MixedT4NativeDensityBorelCore
open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning (Space lift adjoint_apply_coord)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn scaledSpare spareGain)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity pairDensity_contDiff stdDensity_contDiff)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
noncomputable section

theorem column_coord {n : ℕ} (e : Fin n→ℝ) (j i : Fin n) :
    Measurable (fun p : ℝ=>observedColumn e j (precisionGain p) i) := by
  let b : ℝ→ℝ := precisionGain
  let u : ℝ→ℝ := fun p=>spareGain e j (b p)
  have hp : Measurable (fun p : ℝ=>p/(1+p)) :=
    measurable_id.div (measurable_const.add measurable_id)
  have hb : Measurable b := Real.continuous_sqrt.measurable.comp hp
  have hu : Measurable u := by
    change Measurable (fun p : ℝ=>Real.sqrt (b p^2-(1-(e j)^2))/e j)
    exact (Real.continuous_sqrt.measurable.comp
      ((hb.pow_const 2).sub measurable_const)).div_const _
  by_cases hij : i=j
  · have h : Measurable (fun p : ℝ=>u p*e i/b p) := (hu.mul_const _).div hb
    exact (show (fun p : ℝ=>u p*e i/b p) =
      (fun p : ℝ=>observedColumn e j (precisionGain p) i) by
        funext p
        simp only [u,b,observedColumn,scaledSpare,ite_eq_left hij]) ▸ h
  · have h : Measurable (fun p : ℝ=>e i/b p) := measurable_const.div hb
    exact (show (fun p : ℝ=>e i/b p) =
      (fun p : ℝ=>observedColumn e j (precisionGain p) i) by
        funext p
        simp only [b,observedColumn,scaledSpare,ite_eq_right hij]) ▸ h

variable {T : Type*} [MeasurableSpace T] {d n : ℕ}

theorem read_meas (B : T→Fin n→ℝ) (hB : ∀ i,Measurable (fun z=>B z i))
    (Y : T→State d n) (hY : Measurable Y) :
    Measurable (fun z=>readL (B z) (Y z)) := by
  let I := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d=>ℝ)).symm
  let V : T→(Fin d→ℝ) := fun z i=>∑ j : Fin n,B z j*(Y z).2 (j,i)
  have hPr (j : Fin n) (i : Fin d) : Measurable (fun z : T=>(Y z).2 (j,i)) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (j,i)).continuous.measurable.comp hY.snd
  have hV : Measurable V :=
    Measurable.of_eval (fun i=>Finset.measurable_sum _ (fun j _=>(hB j).mul (hPr j i)))
  have hVec : (fun z : T=>(lift (B z)).adjoint (Y z).2)=fun z=>I (V z) := by
    funext z
    ext i
    exact adjoint_apply_coord _ _ _
  have hU : Measurable (fun z : T=>(lift (B z)).adjoint (Y z).2) :=
    hVec.symm ▸ I.continuous.measurable.comp hV
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)
  change Measurable (fun z : T=>L.symm ((Y z).1,(lift (B z)).adjoint (Y z).2))
  exact L.symm.continuous.measurable.comp (hY.fst.prodMk hU)

theorem obs_raw_meas (E : State d n≃State d n) (hE : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint (Space d)→ℝ) (hK : Measurable (Function.uncurry k))
    (B : T→Fin n→ℝ) (hB : ∀ i,Measurable (fun z=>B z i))
    (p : T→ℝ) (hp : Measurable p) (Z : T→State d n) (hZ : Measurable Z) :
    Measurable (fun z=>obs E (raw (k (p z)) (B z)) (Z z)) := by
  let Y : T→State d n := fun z=>E.symm (Z z)
  have hY : Measurable Y := hE.continuous.measurable.comp hZ
  have hR : Measurable (fun z=>readL (B z) (Y z)) := read_meas B hB Y hY
  have hEval : Measurable (fun z=>k (p z) (readL (B z) (Y z))) :=
    hK.comp (hp.prodMk hR)
  have hG : ContDiff ℝ 2 (stdDensity : Space d→ℝ) := stdDensity_contDiff
  have hPair : Measurable (fun z=>pairDensity stdDensity (Y z)) :=
    (pairDensity_contDiff stdDensity hG).continuous.measurable.comp hY
  have hDer : Continuous (fun y : State d n=>fderiv ℝ E.symm y) :=
    hE.continuous_fderiv (by norm_num)
  have hJac : Continuous (fun y : State d n=>|(fderiv ℝ E.symm y).det|) :=
    (ContinuousLinearMap.continuous_det.comp hDer).abs
  have hDet : Measurable (fun z=>|(fderiv ℝ E.symm (Z z)).det|) :=
    hJac.measurable.comp hZ
  change Measurable (fun z=>|(fderiv ℝ E.symm (Z z)).det| *
    (pairDensity stdDensity (Y z) * k (p z) (readL (B z) (Y z))))
  exact hDet.mul (hPair.mul hEval)

end
end ColdStartV13.V0808MixedT4NativeDensityBorelCore
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeDensityBorelCore.column_coord
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeDensityBorelCore.read_meas
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeDensityBorelCore.obs_raw_meas
