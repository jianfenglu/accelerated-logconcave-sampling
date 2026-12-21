import ColdStartV13.VisitCoefficientPhysicalMatrixPrice
/-! Uniform version of the certified skew bank at any single genuine orbit
fixed beforehand, not a pointwise existential choice of scalar paths. -/
namespace ColdStartV13.VisitCoefficientFixedOrbitPrice
open ColdStartV13.VisitCoefficientPhysicalMatrixPrice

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
noncomputable section

private theorem bound_grow {I U : Type} [Fintype I] [Fintype U] {H : (I→ℝ)→ℝ} (hH : ∀ v,0≤H v)
    {M : (U→I)→I→I→ℝ} {p t z : ℝ}
    (hb : Bound M H p t) (hp : p≤z) (ht : t≤z) :
    Bound M H z z := by
  refine ⟨?_,?_⟩
  · intro d hd hn v w
    exact (hb.1 d hd hn v w).trans (by gcongr)
  · intro i v
    exact (hb.2 i v).trans (mul_le_mul_of_nonneg_right ht (hH v))

theorem fixed_cap {B K depth d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^depth) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) :
    let p := depth*B
    let a := Precision.a B K
    let q := Precision.q B K
    let gain := endpoint (q^2)
    let δ := (1/2:ℝ)
    let L := (Precision.bits B K depth:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let D := fun v => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    let _s₀ := r*(q^2/2)
    let X := x+r • projectBlock none Z
    let w := projectBlock (some false) Z
    ∀ S : (V (Fin d)×V (Fin d))→ℝ→V (Fin d), ∀ φ : V (Fin d)≃V (Fin d),
    (∀ w,φ w=S (X,w) gain) →
    (∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 gain, HasDerivWithinAt (S p)
      (-r • meanForce μ (scaledPotential U a) (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 gain) t) →
    let I := actualAxisQuadratic (U:=U) a r gain S X w
    let H := fun v : Option Bool×Fin d→ℝ =>
      Real.sqrt (blockReference (fun t=>D t/a) v+
        (I (fun k=>v (some false,k))+I (fun k=>v (some true,k))))
    let P := fittedCorrection terminal F hr hr1 x u
    let A := fun p : V (Fin d)×V (Fin d)=>S p gain
    let M := fun y=>-((fderiv ℝ φ.symm (φ y)).comp (centerJac A X y))
    let J := jointSkew M
    let Θ := fun y : Joint (Fin d)=>y+P y
    let N := fun y=>δ • ((fderiv ℝ Θ y).comp (J y))
    let ρ := Real.sqrt (1-gain^2)/2
    let Ac := 6144*(ρ^2)⁻¹
    let Fc := 49152*rowBound p q*((q^2/2)^2)⁻¹
    let E := Real.exp 1
    let Bc := 1+(E+1)+(1+E)*Ac+Fc
    let b := Bc+Bc*Bc
    let ub := b+b*Bc
    let v := (ub*b+ub*b)+ub
    let w₀ := b
    let w₁ := b+ub*Bc
    let w₂ := (b+ub*Bc)+(ub*Bc+v*Bc)
    let wc := max w₀ (max w₁ w₂)
    let R₀ := (wc+wc)+(Bc*(wc+wc)+Bc*(wc+wc)+Bc*(wc+wc)+Bc*(wc+wc))
    Bound (b0 N Z) H (R₀*a) (R₀*a) ∧
    Bound (b1 N Z) H (R₀*a) (R₀*a) ∧
    Bound (b2 N Z) H (R₀*a) (R₀*a) := by
  intro p a q gain δ L F μ R Y D _ X w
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
  intro S φ hφ hS I H P A M J Θ N ρ Ac Fc E Bc b ub v w₀ w₁ w₂ wc R₀
  have hRow : 0≤rowBound p q := by unfold rowBound; positivity
  have hδ : |δ| * r≤1 := by dsimp only [δ]; rw [abs_of_nonneg (by norm_num)]; nlinarith
  have hRaw := scheduled_fitted_skew_table_banks hB hK hdy hCut hk hr hr1 hU hsc hLip
    x₀ hmode terminal x hu Z δ hg hg1 hSmall S hS φ hφ
  have hCap := actual_table_caps_linear ha.le ha1 hr hr1 hq
    (by linarith) hRow hg hg1 hδ
  simp only [speedPrice,mul_one] at hCap
  exact ⟨bound_grow (fun _ => Real.sqrt_nonneg _) hRaw.1 hCap.1.2.2.1 hCap.1.2.2.2,
    bound_grow (fun _ => Real.sqrt_nonneg _) hRaw.2.1 hCap.2.1.2.2.1 hCap.2.1.2.2.2,
    bound_grow (fun _ => Real.sqrt_nonneg _) hRaw.2.2 hCap.2.2.2.2.1 hCap.2.2.2.2.2⟩

theorem fixed_test  {B K depth d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^depth) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) :
    let p := depth*B
    let a := Precision.a B K
    let q := Precision.q B K
    let gain := endpoint (q^2)
    let δ := (1/2:ℝ)
    let L := (Precision.bits B K depth:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let D := fun v => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    let _s₀ := r*(q^2/2)
    let X := x+r • projectBlock none Z
    let w := projectBlock (some false) Z
    ∀ S : (V (Fin d)×V (Fin d))→ℝ→V (Fin d), ∀ φ : V (Fin d)≃V (Fin d),
    (∀ w,φ w=S (X,w) gain) →
    (∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 gain, HasDerivWithinAt (S p)
      (-r • meanForce μ (scaledPotential U a) (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 gain) t) →
    let I := actualAxisQuadratic (U:=U) a r gain S X w
    let H := fun v : Option Bool×Fin d→ℝ =>
      Real.sqrt (blockReference (fun t=>D t/a) v+
        (I (fun k=>v (some false,k))+I (fun k=>v (some true,k))))
    let P := fittedCorrection terminal F hr hr1 x u
    let A := fun p : V (Fin d)×V (Fin d)=>S p gain
    let M := fun y=>-((fderiv ℝ φ.symm (φ y)).comp (centerJac A X y))
    let J := jointSkew M
    let Θ := fun y : Joint (Fin d)=>y+P y
    let N := fun y=>δ • ((fderiv ℝ Θ y).comp (J y))

    let c := VisitSkewMarkPolynomial.P q*a
    Tested (some true) N Z H c := by
  intro p a q gain δ L F μ R Y D _ X w S φ hφ hS
  obtain ⟨h0',h1',h2'⟩ := fixed_cap hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z S φ hφ hS
  have hg := VisitSkewMarkPolynomial.scheduled_skew_price hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have h := mul_le_mul_of_nonneg_right hg ha.le
  have h0 := bound_grow (fun _=>Real.sqrt_nonneg _) h0' h h
  have h1 := bound_grow (fun _=>Real.sqrt_nonneg _) h1' h h
  have h2 := bound_grow (fun _=>Real.sqrt_nonneg _) h2' h h
  intro I H P A M J Θ N c
  exact native _ N Z _ (homogeneous_ideal _ I (heat_family μ a (fun j : Cube p=>R (.inl j))
    (fun j=>Y Z (.inl j))) (axis_hom (U:=U) a r gain S X w)) c h0 h1 h2

end
end ColdStartV13.VisitCoefficientFixedOrbitPrice
#print axioms ColdStartV13.VisitCoefficientFixedOrbitPrice.fixed_test
