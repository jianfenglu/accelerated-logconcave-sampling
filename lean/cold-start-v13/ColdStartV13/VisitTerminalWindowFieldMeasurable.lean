import ColdStartV13.VisitTerminalNativeWindowFields
namespace ColdStartV13.VisitTerminalWindowFieldMeasurable
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalActualCompactGain (chart safeStd)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_contDiff)
noncomputable section
set_option maxHeartbeats 600000
variable {Q X K M:Type*}[MeasurableSpace Q]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup M][NormedSpace ℝ M][MeasurableSpace M][BorelSpace M][SecondCountableTopology M]

theorem safeStd_measurable:Measurable safeStd:=by
  unfold safeStd
  exact Measurable.ite (measurableSet_lt (measurable_id.pow_const 2) measurable_const)
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))) measurable_const

/-- The literal same-array affine inverse is jointly measurable with any
measurable precision or side index. No stochastic version is selected here. -/
theorem inverse_chart (C:X×K→L[ℝ]X)(g:Q→ℝ)(hg:Measurable g):
    Measurable (fun w:(Q×(X×X))×K=>(chart C (g w.1.1)).symm (w.1.2,w.2)):=by
  let D:=fun w:(Q×(X×X))×K=>(w.1.2.1,w.2)
  have mD:Measurable D:=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have mg:Measurable (fun w:(Q×(X×X))×K=>g w.1.1):=hg.comp (measurable_fst.comp measurable_fst)
  have mo:Measurable (fun w:(Q×(X×X))×K=>w.1.2.2):=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  change Measurable (fun w:(Q×(X×X))×K=>(D w,
    (safeStd (g w.1.1))⁻¹ • (w.1.2.2-g w.1.1 • C (D w))))
  exact mD.prodMk ((safeStd_measurable.comp mg).inv.smul (mo.sub (mg.smul (C.continuous.measurable.comp mD))))

/-- Both Haar marginal and signed quotient use and preserve the exact
jointly measurable native representatives, for all precision parameters. -/
theorem actual (p:X×K→ℝ)(hp:Continuous p)(F:X×K→M)(hF:Continuous F)
    (C:X×K→L[ℝ]X)(g:Q→ℝ)(hg:Measurable g):
    let S:=fun q=>(chart C (g q)).symm
    let m:=fun q (z:X×X)=>∫k:K,pairDensity p (S q (z,k))
    let n:=fun q (z:X×X)=>∫k:K,pairDensity p (S q (z,k)) • F (S q (z,k)).1
    Measurable (Function.uncurry m) ∧ Measurable (Function.uncurry n) ∧
      Measurable (fun w:Q×(X×X)=>(m w.1 w.2)⁻¹ • n w.1 w.2):=by
  intro S m n
  have hP:Continuous (pairDensity (E:=X) p):=by
    unfold pairDensity
    exact (hp.comp continuous_fst).mul (stdDensity_contDiff.continuous.comp continuous_snd)
  have mu:Measurable (fun w:(Q×(X×X))×K=>pairDensity p (S w.1.1 (w.1.2,w.2))):=
    hP.measurable.comp (inverse_chart C g hg)
  have nu:Measurable (fun w:(Q×(X×X))×K=>pairDensity p (S w.1.1 (w.1.2,w.2)) •
      F (S w.1.1 (w.1.2,w.2)).1):=
    mu.smul (hF.measurable.comp (measurable_fst.comp (inverse_chart C g hg)))
  have mm:Measurable (Function.uncurry m):=mu.stronglyMeasurable.integral_prod_right'.measurable
  have mn:Measurable (Function.uncurry n):=nu.stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨mm,mn,mm.inv.smul mn⟩
end
end ColdStartV13.VisitTerminalWindowFieldMeasurable
#print axioms ColdStartV13.VisitTerminalWindowFieldMeasurable.actual
