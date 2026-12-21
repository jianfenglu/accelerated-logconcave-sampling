import ColdStartV13.VisitCoefficientMarkScaling
/-! Native inverse-score and ODE skew files now feed both corrected Bochner
costs on the actual projected active G column, at once. -/
namespace ColdStartV13.VisitCoefficientPhysicalMatrixPrice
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
theorem include_norm {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] (b : T) :
    ‖includeBlock (ι:=I) b‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,includeBlock_apply,ite_pow,
    Finset.sum_ite_irrel]

theorem heat_family {T I : Type} [Fintype T] [Fintype I] (μ : Measure (V I)) (a : ℝ)
    (R : T→ℝ) (Y : T→V I) :
    homogeneous (fun v => (∑ j,smoothHessian μ (R j) (Y j) (WithLp.toLp 2 v) (WithLp.toLp 2 v))/a) := by
  simpa only [sum_div] using sum_hom _ (fun j=>heat_hom μ a (R j) (Y j))

theorem homogeneous_ideal {I : Type} [Fintype I] (D I₀ : (I→ℝ)→ℝ)
    (hD : homogeneous D) (hI : homogeneous I₀) :
    homogeneous (fun v : Option Bool×I →ℝ=>blockReference D v+
      (I₀ (fun j=>v (some false,j))+I₀ (fun j=>v (some true,j)))) := by
  intro c v
  dsimp only
  rw [(block_hom D hD) c v,hI c (fun j=>v (some false,j)),hI c (fun j=>v (some true,j))]
  ring

def Tested {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    (b : T) (F : V (T×I)→V (T×I)→L[ℝ]V (T×I)) (x : V (T×I))
    (G : (T×I→ℝ)→ℝ) (c : ℝ) : Prop :=
  ∀ (z : V I) (Q : V I→L[ℝ]V I) (L χ u v : ℝ),0≤L → u^2≤χ^2 → v^2≤1 →
    let A := includeBlock (ι:=I) b
    evaluate F x (u • A) (v • A) z Q L χ ≤
      4*c^2*(L+3)*χ^2*((G (A z))^2+∑ k : Fin (Module.finrank ℝ (V I)),(G (A (Q (stdOrthonormalBasis ℝ (V I) k))))^2)

theorem native {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    (b : T) (F : V (T×I)→V (T×I)→L[ℝ]V (T×I)) (x : V (T×I))
    (H : (T×I→ℝ)→ℝ) (hH : homogeneous H) (c : ℝ)
    (h0 : Bound (b0 F x) (fun w=>Real.sqrt (H w)) c c)
    (h1 : Bound (b1 F x) (fun w=>Real.sqrt (H w)) c c)
    (h2 : Bound (b2 F x) (fun w=>Real.sqrt (H w)) c c) :
    Tested b F x (fun w=>Real.sqrt (H w)) c := by
  intro z Q L χ u v hL hu hv A
  exact scaled_price F x A z Q L χ u v hL (include_norm b) hu hv _ (fun r w=>sqrt_hom H hH r w) c c h0 h1 h2

theorem local_score  {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun (z : Joint (Fin d)) w => ∑ j : Cube p,smoothHessian μ (R (.inl j)) (Y z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := fittedCorrection terminal F hr hr1 x u
    let N := physicalN none r P
    let c := 12*priceC q*a
    Tested (some true) N Z (Wt Z) c := by
  intro p a q L F μ R Y H Wt P N c
  obtain ⟨_,_,_,h0,h1,h2⟩ := scheduled_local_physical_score hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z
  exact native _ N Z _ (block_hom _ (heat_family μ a (fun j : Cube p=>R (.inl j)) (fun j=>Y Z (.inl j)))) c h0 h1 h2

theorem initial_score  {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Z : VisitInitialMarkedClock.Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun (z : VisitInitialMarkedClock.Joint (Fin d)) w=>∑ j : Clock p,
      smoothHessian μ (rootRadius p j) (F.rootSolve (projectBlock false z) (projectBlock true z) j)
        (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := includeBlock true ∘ VisitInitialPhysicalMarks.read F t false
    let N := physicalN false 1 P
    let c := 12*priceC q*a
    Tested true N Z (Wt Z) c := by
  intro p a q F μ H Wt P N c
  obtain ⟨_,_,_,h0,h1,h2⟩ := scheduled_initial_physical_score hB hK hdy hCut hk hU hsc hLip x₀ hmode ht Z
  exact native _ N Z _ (block_hom _ (heat_family μ a (rootRadius p) (F.rootSolve (projectBlock false Z) (projectBlock true Z)))) c h0 h1 h2

theorem local_skew  {B K depth d : ℕ}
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
    ∃ S : (V (Fin d)×V (Fin d))→ℝ→V (Fin d), ∃ φ : V (Fin d)≃V (Fin d),
    (∀ w,φ w=S (X,w) gain) ∧
    (∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 gain, HasDerivWithinAt (S p)
      (-r • meanForce μ (scaledPotential U a) (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 gain) t) ∧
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
  intro p a q gain δ L F μ R Y D _ X w
  obtain ⟨S,φ,hφ,hS,h0,h1,h2⟩ := scheduled_polynomial_skew_mark hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z
  refine ⟨S,φ,hφ,hS,?_⟩
  intro I H P A M J Θ N c
  exact native _ N Z _ (homogeneous_ideal _ I (heat_family μ a (fun j : Cube p=>R (.inl j))
    (fun j=>Y Z (.inl j))) (axis_hom (U:=U) a r gain S X w)) c h0 h1 h2

end
end ColdStartV13.VisitCoefficientPhysicalMatrixPrice
#print axioms ColdStartV13.VisitCoefficientPhysicalMatrixPrice.local_score
#print axioms ColdStartV13.VisitCoefficientPhysicalMatrixPrice.initial_score
#print axioms ColdStartV13.VisitCoefficientPhysicalMatrixPrice.local_skew
