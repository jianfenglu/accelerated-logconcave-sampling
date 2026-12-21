import ColdStartV13.VisitCoefficientFixedOrbitPrice
import ColdStartV13.VisitCoefficientOrbitMatrix
namespace ColdStartV13.VisitCoefficientScheduledOrbit
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitLocalAugmentedClockRows
open scoped ContDiff
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockActualIdealJointBanks
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.GainAxisInverseOperator
open ColdStartV13.ClockPhysicalFittedSkewTable ColdStartV13.ClockSkewScalarCap
open ColdStartV13.GainSkewRegularity ColdStartV13.GainSkewScalar
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.VisitCoefficientMatrixTests ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitLiteralSkewMark
open ColdStartV13.VisitCoefficientMarkScaling ColdStartV13.VisitCoefficientMixedCosts
open scoped Classical
open ColdStartV13.VisitCoefficientPhysicalMatrixPrice
open ColdStartV13.VisitCoefficientOrbitMatrix ColdStartV13.ClockActualAxisReadout
noncomputable section

theorem actual  {B K depth d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^depth) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) :
    let p := depth*B
    let a := Precision.a B K
    let q := Precision.q B K
    let gain := endpoint (q^2)
    let δ := (1/2:ℝ)
    let L := (Precision.bits B K depth:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ S : (V (Fin d)×V (Fin d))→ℝ→V (Fin d),
      (∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 gain, HasDerivWithinAt (S p)
        (-r • meanForce μ (scaledPotential U a) (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 gain) t) ∧
      ContDiff ℝ ω (fun z=>S z gain) ∧
      ContDiff ℝ ω (mat (fun z=>S z gain)) ∧
      ∀ (terminal : Bool) (x : V (Fin d)) {u : ℝ}, u∈Icc (0:ℝ) 1 →
        let P := fittedCorrection terminal F hr hr1 x u
        let A := fun z=>S z gain
        ContDiff ℝ ω (corrected δ P (nativeSkew A r)) ∧
        ∀ Z : Joint (Fin d),
          let X := x+r • projectBlock none Z
          let w := projectBlock (some false) Z
          let R := physicalClockRadius p q L r
          let Y := physicalClockRows terminal F hr hr1 x u
          let D := fun v => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
              (WithLp.toLp 2 v) (WithLp.toLp 2 v)
          let I := actualAxisQuadratic (U:=U) a r gain S X w
          let H := fun v : Option Bool×Fin d→ℝ => Real.sqrt (blockReference (fun t=>D t/a) v+
            (I (fun k=>v (some false,k))+I (fun k=>v (some true,k))))
          let N := corrected δ P (jointSkew (fun v=>mat A (X,v)))
          ContDiff ℝ ω N ∧ Tested (some true) N Z H (VisitSkewMarkPolynomial.P q*a) := by
  intro p a q gain δ L F μ
  obtain ⟨hp,hq,hq1,hL,hα,hM,hcon⟩ := scheduled_row_inputs hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have ha8 : a≤1/8 := by
    change q^B≤1/8
    calc
      _ ≤ q^3 := pow_le_pow_of_le_one hq.le (hq1.trans (by norm_num)) (by omega)
      _ ≤ ((1/2):ℝ)^3 := pow_le_pow_left₀ hq.le hq1 _
      _ = _ := by norm_num
  have ha1 : a≤1 := ha8.trans (by norm_num)
  have hqs : q^2≤1/2 := F.q_ceil
  have hq0 : 0<q^2 := sq_pos_of_pos hq
  have hdiff : 0<1-(q^2)^2 := by nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hqs)]
  have hg : 0<gain := Real.sqrt_pos.mpr hdiff
  have hg1 : gain<1 := by
    have hsq : gain^2=1-(q^2)^2 := Real.sq_sqrt hdiff.le
    nlinarith [sq_pos_of_pos hq0]
  have hSmall : a*(r*gain)^2≤1/8 :=
    (mul_le_of_le_one_right ha.le (pow_le_one₀ (mul_nonneg hr.le hg.le)
      ((mul_le_of_le_one_right hr.le hg1.le).trans hr1))).trans ha8
  obtain ⟨S,hS,_,_,hΦ⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hg hg1
  have hA := actual_axis_solution_endpoint_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hg hg1 hSmall S hS
  let A := fun z=> S z gain
  have equivs (x : V (Fin d)) : ∃ φ : V (Fin d)≃V (Fin d), (∀ w,φ w=A (x,w)) ∧
      Differentiable ℝ φ ∧ Differentiable ℝ φ.symm := by
    obtain ⟨φ,he,hd,hs,_⟩ := hΦ gain ⟨hg.le,le_rfl⟩ x
    exact ⟨φ,he,hd.differentiable (by norm_num),hs.differentiable (by norm_num)⟩
  have hM := mat_smooth A hA equivs
  refine ⟨S,hS,hA,hM,?_⟩
  intro terminal x u hu P A'
  have hP : ContDiff ℝ ω P :=
    (VisitLiteralCorrectionMarks.scheduled_literal_correction_first_three hB hK hdy hCut hk hr hr1 hU hsc hLip
      x₀ hmode terminal x hu 0 (n:=0) (by omega)).1
  refine ⟨corrected_smooth δ P _ hP (skew_smooth A hM r),?_⟩
  intro Z X w R Y D I H N
  obtain ⟨φ,he,hs,hsi⟩ := equivs X
  have hmat : (fun y=>mat A (X,y)) = (fun y=>-((fderiv ℝ φ.symm (φ y)).comp (centerJac A X y))) :=
    funext (fun y=>mat_formula A hA X y φ he hs hsi)
  have hJ : ContDiff ℝ ω (jointSkew (fun v=>mat A (X,v))) := by
    let J := fun z : Joint (Fin d)=>mat A (X,projectBlock (some false) z)
    have h₁ : ContDiff ℝ ω J := hM.comp (contDiff_const.prodMk (projectBlock (ι:=Fin d) (some false)).contDiff)
    exact ((blockCLM (I:=Fin d) (some false) (some true)).contDiff.comp h₁).sub
      ((blockCLM (I:=Fin d) (some true) (some false)).contDiff.comp (realAdj.contDiff.comp h₁))
  refine ⟨corrected_smooth δ P _ hP hJ,?_⟩
  dsimp only [N,A']
  change Tested _ (corrected δ P (jointSkew (fun v=>mat A (X,v)))) Z H _
  rw [hmat]
  exact VisitCoefficientFixedOrbitPrice.fixed_test hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z S φ he hS
end
end ColdStartV13.VisitCoefficientScheduledOrbit
#print axioms ColdStartV13.VisitCoefficientScheduledOrbit.actual
