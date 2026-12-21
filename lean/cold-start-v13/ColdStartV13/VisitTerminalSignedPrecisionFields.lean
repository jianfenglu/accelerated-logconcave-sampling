import ColdStartV13.VisitTerminalDerivativeJointPrecision
namespace ColdStartV13.VisitTerminalSignedPrecisionFields
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalRowLikelihood (w post num)
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 780000
variable {A Θ X I:Type*}[MeasurableSpace A][MeasurableSpace Θ][Fintype I]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
local notation "Q" => (Θ×(ℝ×ℝ))×X

/-- Exact raw signed fields jointly measurable in h and p, without
selecting a #89 frame measurably across windows. Keep the absolute
value outside the original side integral and the finite physical sum. -/
theorem actual (P:Measure Θ)[SFinite P](κ:Kernel Θ A)[IsMarkovKernel κ]
    (R:A→X×X)(mR:Measurable R)(b:ℝ→ℝ)(mb:Measurable b)(χ:ℝ)
    (U Z F:I→A→ℝ)(mU:∀i,Measurable (U i))(mZ:∀i,Measurable (Z i))(mF:∀i,Measurable (F i)):
    let ν:=P.prod (volume:Measure X)
    let D:=fun x:Q=>dens (κ x.1.1) R (b x.1.2.2) χ x.1.2.2 x.1.2.1 x.2
    let S:=fun (i:I) (x:Q)=>VisitTerminalPairVariation.price (κ x.1.1) R (b x.1.2.2) χ x.1.2.2
      x.1.2.1 x.2 (U i) (Z i) (F i)
    let B:=fun (G:A→ℝ) (x:Q)=>post (κ x.1.1) R (b x.1.2.2) χ x.1.2.2 x.1.2.1 x.2 G
    let src:=fun hp:ℝ×ℝ=>∫z:(Θ×X),∑i:I,D ((z.1,hp),z.2)*S i ((z.1,hp),z.2) ∂ν
    let dir:=fun hp:ℝ×ℝ=>∫z:(Θ×X),∑i:I,D ((z.1,hp),z.2)*(B (U i) ((z.1,hp),z.2)*
      B (F i) ((z.1,hp),z.2)) ∂ν
    Measurable src ∧ Measurable dir ∧
      Measurable (fun hp:ℝ×ℝ=>if hp.1<1/hp.2 then |src hp-dir hp| else 0):=by
  intro ν D S B src dir
  let K:=κ.comap (fun z:Q=>z.1.1) (by fun_prop)
  let W:=fun z:Q×A=>w (b z.1.1.2.2) χ z.1.1.2.2 z.1.1.2.1 (R z.2) z.1.2
  have wM:Measurable W:=by
    unfold W w VisitTerminalRowLikelihood.residual VisitTerminalRowLikelihood.var
    fun_prop
  have nM (G:A→ℝ)(hG:Measurable G):Measurable
      (fun x:Q=>num (κ x.1.1) R (b x.1.2.2) χ x.1.2.2 x.1.2.1 x.2 G):=by
    have H:=(wM.mul (hG.comp measurable_snd)).stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
    exact H.measurable
  have bM(G:A→ℝ)(hG:Measurable G):Measurable (B G):=(nM G hG).div (nM _ measurable_const)
  have dM:Measurable D:=by
    unfold D dens
    exact Measurable.mul (by unfold ColdStartV13.HeatEquation.prefactor VisitTerminalRowLikelihood.var;fun_prop)
      (nM _ measurable_const)
  have sM(i:I):Measurable (S i):=
    (VisitTerminalDerivativeJointPrecision.actual κ R mR b mb χ (U i) (Z i) (F i) (mU i) (mZ i) (mF i)).2
  let A₀:=fun z:(ℝ×ℝ)×(Θ×X)=>((z.2.1,z.1),z.2.2)
  have mA:Measurable A₀:=by dsimp [A₀];fun_prop
  have mSrc:Measurable src:=
    ((Finset.measurable_sum Finset.univ (fun i _=>(dM.comp mA).mul ((sM i).comp mA))).stronglyMeasurable.integral_prod_right').measurable
  have mDir:Measurable dir:=
    ((Finset.measurable_sum Finset.univ (fun i _=>(dM.comp mA).mul
      (((bM (U i) (mU i)).comp mA).mul ((bM (F i) (mF i)).comp mA)))).stronglyMeasurable.integral_prod_right').measurable
  have hMeas:MeasurableSet {hp:ℝ×ℝ|hp.1<1/hp.2}:=
    measurableSet_lt measurable_fst (measurable_const.div measurable_snd)
  have mAbs:Measurable (fun hp:ℝ×ℝ=>|src hp-dir hp|):=
    continuous_abs.measurable.comp (mSrc.sub mDir)
  exact ⟨mSrc,mDir,mAbs.piecewise hMeas measurable_const⟩
end
end ColdStartV13.VisitTerminalSignedPrecisionFields
#print axioms ColdStartV13.VisitTerminalSignedPrecisionFields.actual
