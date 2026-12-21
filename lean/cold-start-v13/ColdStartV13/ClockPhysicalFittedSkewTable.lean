import ColdStartV13.ClockActualIdealJointBanks
import ColdStartV13.ClockActualFittedWeightedBanks
import ColdStartV13.ClockAxisInverseSmooth
import ColdStartV13.GainAxisInverseOperator

namespace ColdStartV13.ClockPhysicalFittedSkewTable

open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GainSkewScalar ColdStartV13.ClockAxisInverseSmooth ColdStartV13.GainAxisInverseOperator
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualAxisReadout
open ColdStartV13.ClockActualIdealJointBanks ColdStartV13.ClockActualJointSkew
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockFittedPhysicalProduct
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ClockFittedAllSlots
open scoped ContDiff

noncomputable section

def fittedPrice (a r s₀ row : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial (n+1):ℝ)*(a*row*(16*r)^(n+1)*s₀/s₀^(n+1)) +
  (Nat.factorial (n+1):ℝ)*(a*row*(16*r)^(n+1)*s₀/s₀^(n+1))

set_option maxHeartbeats 1700000 in
theorem scheduled_fitted_skew_table_banks {B K depth d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^depth) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r gain : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) (δ : ℝ) (hg : 0<gain) (hg1 : gain<1)
    (hSmall : (Precision.a B K)*(r*gain)^2≤1/8)
    (S : (V (Fin d)×V (Fin d))→ℝ→V (Fin d))
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 gain, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U (Precision.a B K))) (scaledPotential U (Precision.a B K))
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 gain) t)
    (φ : V (Fin d)≃V (Fin d)) (hφ : ∀ w,φ w=S (x+r • projectBlock none Z,w) gain) :
    let p := depth*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K depth:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let D := fun v => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    let s₀ := r*(q^2/2)
    let X := x+r • projectBlock none Z
    let w := projectBlock (some false) Z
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
    let j := Real.exp (a*r^2*gain)
    let aP := axisPrice a r gain (some ())
    let cP := axisPrice a r gain none
    let e : Price := (j+1,j*(aP 0).2)
    let P₀ := sv0 e (cP 0)
    let P₁ := sv1 e (aP 1) (cP 0) (cP 1)
    let P₂ := sv2 e (aP 1) (aP 2) (cP 0) (cP 1) (cP 2)
    let double := fun a : Price=>(a.1+a.1,a.2+a.2)
    let C := fun n : ℕ=>let b:=fittedPrice a r s₀ (rowBound p q) n; (b,b)
    let Q₀ := pa (double P₀) (pc (C 0) (double P₀))
    let Q₁ := pa (double P₁) (pa (pc (C 0) (double P₁)) (pc (C 1) (double P₀)))
    let Q₂ := pa (double P₂) (pa (pa (pc (C 0) (double P₂)) (pc (C 1) (double P₁)))
      (pa (pc (C 1) (double P₁)) (pc (C 2) (double P₀))))
    Bound (b0 N Z) H (|δ| * Q₀.1) (|δ| * Q₀.2) ∧
    Bound (b1 N Z) H (|δ| * Q₁.1) (|δ| * Q₁.2) ∧
    Bound (b2 N Z) H (|δ| * Q₂.1) (|δ| * Q₂.2) := by
  intro p a q L F μ R Y D s₀ X w I H P A M J Θ N j aP cP e P₀ P₁ P₂ double C Q₀ Q₁ Q₂
  have ha : 0<a := Precision.a_pos (by omega)
  have hA := actual_axis_solution_endpoint_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hg hg1 hSmall S hS
  have hFlow : ContDiff ℝ ω φ := by
    rw [show (⇑φ : V (Fin d)→V (Fin d))=fun y=>S (X,y) gain from funext hφ]
    exact hA.comp (contDiff_const.prodMk contDiff_id)
  have hψ := actual_axis_inverse_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hg hg1 S hS
    X φ hφ (hFlow.of_le (by simp))
  have hj := actual_axis_inverse_operator hk ha hr hr1 hU hsc hLip x₀ hmode hg hg1
    X S hS φ hφ w
  obtain ⟨hI,hJ,hJ0,hJ1,hJ2⟩ := actual_ideal_joint_banks hk ha hr hr1 hU hsc hLip x₀ hmode
    hg hg1 hSmall S hS X Z φ hφ (hψ.of_le (by simp)) hj
  have hF (n : ℕ) := actual_fitted_correction_banks hB hK hdy hCut hk hr hr1 hU hsc hLip
    x₀ hmode terminal x hu Z n
  have hP : ContDiff ℝ 3 P := (hF 0).1.of_le (by simp)
  have hs₀ : 0<s₀ := mul_pos hr (div_pos (sq_pos_of_pos F.q_pos) two_pos)
  have hf (k : Cube p) (v : Fin d→ℝ) :
      0≤smoothHessian μ (R (.inl k)) (Y Z (.inl k))
        (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
    have hlo : 0<R (.inl k) := hs₀.trans_le (physicalClockRadius_lower F hr (.inl k))
    have hup : R (.inl k)≤1 :=
      (mul_le_of_le_one_right hr.le (scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor k).2).trans hr1
    have h₁ := ((v13_normalized_posterior_curvature hk ha hlo hup hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (Y Z (.inl k)) (WithLp.toLp 2 v)).1
    exact (by positivity : 0≤a/(κ+a)*‖(WithLp.toLp 2 v : V (Fin d))‖^2).trans h₁
  have hDF (v : Option Bool×Fin d→ℝ) : 0≤blockReference (fun t=>D t/a) v :=
    blockReference_nonneg _ (fun t=>div_nonneg (sum_nonneg (fun k _=>hf k t)) ha.le) _
  have hC (n : ℕ) : 0≤(C n).1 := by
    have hb : 0≤rowBound p q := by unfold rowBound; positivity
    dsimp [C,fittedPrice]
    positivity
  let Good := fun P : Price=>0≤P.1 ∧ 0≤P.2
  have goodPa {p q : Price} (hp : Good p) (hq : Good q) : Good (pa p q) :=
    ⟨add_nonneg hp.1 hq.1,add_nonneg hp.2 hq.2⟩
  have goodPc {p q : Price} (hp : Good p) (hq : Good q) : Good (pc p q) :=
    ⟨mul_nonneg hp.1 hq.1,(mul_nonneg hp.2 hq.1).trans (le_max_left _ _)⟩
  have hA' (n : ℕ) : Good (aP n) := by
    dsimp [Good,aP,axisPrice,units]
    constructor <;> positivity
  have hC' (n : ℕ) : Good (cP n) := by
    dsimp [Good,cP,axisPrice,units]
    constructor <;> positivity
  have he : Good e := by
    have hh := (hA' 0).2
    change 0≤j+1 ∧ 0≤j*(aP 0).2
    dsimp only [j]
    constructor <;> positivity
  have goodL {p : Price} (hp : Good p) : Good (jl e p) := goodPa hp (goodPc he hp)
  have goodR {p : Price} (hp : Good p) : Good (jr e p) := goodPa hp (goodPc hp he)
  have goodS {p : Price} (hp : Good p) : Good (js e p) := goodR (goodL hp)
  have hv := goodPc (goodS (hA' 1)) (goodR (hA' 1))
  have hJ₂ : Good (j2 e (aP 1) (aP 2)) := goodPa (goodPa hv hv) (goodS (hA' 2))
  have hp0 : Good P₀ := goodL (hC' 0)
  have hp1 : Good P₁ := goodPa (goodL (hC' 1)) (goodPc (goodS (hA' 1)) (hC' 0))
  have hx := goodPc (goodS (hA' 1)) (hC' 1)
  have hp2 : Good P₂ := goodPa (goodPa (goodL (hC' 2)) hx)
    (goodPa hx (goodPc hJ₂ (hC' 0)))
  have out := physical_chart_product_from_raw P J Z hP hJ _ _ hDF hI δ
    (hC 0) (hC 1) (hC 2) (add_nonneg hp0.1 hp0.1) (add_nonneg hp1.1 hp1.1) (add_nonneg hp2.1 hp2.1)
    (hC 0) (hC 1) (hC 2) (add_nonneg hp0.2 hp0.2) (add_nonneg hp1.2 hp1.2) (add_nonneg hp2.2 hp2.2)
    (hF 0).2 (hF 1).2 (hF 2).2 hJ0 hJ1 hJ2
  simpa only [Θ,N,H,Q₀,Q₁,Q₂,double,pa,pc,mul_add] using out

end
end ColdStartV13.ClockPhysicalFittedSkewTable
#print axioms ColdStartV13.ClockPhysicalFittedSkewTable.scheduled_fitted_skew_table_banks
