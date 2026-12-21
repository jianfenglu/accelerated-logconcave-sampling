import ColdStartV13.VisitCoefficientMarkReadback
import ColdStartV13.VisitCoefficientScheduledMaterial
import ColdStartV13.VisitCoefficientChartAddresses
/-! Actual local cube energies, inverse-score and common ODE-skew matrices:
both the globally smooth physical matrices and their chartwise restrictions
are paired with the true scalar Hessian costs. -/
namespace ColdStartV13.VisitCoefficientConcreteMatrices
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientMarkScaling ColdStartV13.VisitCoefficientPhysicalMatrixPrice
open ColdStartV13.VisitCoefficientMarkReadback ColdStartV13.VisitCoefficientOrbitMatrix
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockActualAxisWeightedWitness
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockActualJointSkew
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitInverseScoreBanks ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockActualIdealJointBanks ColdStartV13.ClockActualAxisReadout
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitCoefficients
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

def cube (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (Z : W) (v : X) :=
  let P := gibbs (scaledPotential C.U C.a)
  ∑ k : Cube C.p,smoothHessian P (r*scale C.p (C.q^2) C.L k)
    (C.frame.localSolve r hr hr1 (r • projectBlock none Z) (projectBlock (some false) Z) (projectBlock (some true) Z) k) v v

def cubeBase (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (Z : W) (w : Fin d→ℝ) :=
  cube C hr hr1 Z (WithLp.toLp 2 w)/C.a

theorem cube_nonneg (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (Z : W) (v : X) :
    0≤cube C hr hr1 Z v := by
  apply sum_nonneg;intro k _
  have hk := scale_bounds (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor k
  exact hessian C (mul_pos hr hk.1) ((mul_le_of_le_one_right hr.le hk.2).trans hr1) _ _

theorem cube_hom (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (Z : W) :
    homogeneous (cubeBase C hr hr1 Z) := by
  apply heat_family

def scoreG (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (Z : W) (w : Option Bool×Fin d→ℝ) :=
  Real.sqrt (blockReference (cubeBase C hr hr1 Z) w)

theorem score_read (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (Z : W) (v : X) :
    (scoreG C hr hr1 Z (includeBlock (some true) v))^2=cube C hr hr1 Z v/C.a :=
  plain _ (cube_hom C hr hr1 Z) (fun w=>div_nonneg (cube_nonneg C hr hr1 Z (WithLp.toLp 2 w)) C.pars.1.le) _ _

theorem score (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (terminal : Bool)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    let P := fittedCorrection terminal C.frame hr hr1 0 u
    let N := physicalN none r P
    ContDiff ℝ ω N ∧ ∀ Z, Tested (some true) N Z (scoreG C hr hr1 Z) (12*priceC C.q*C.a) := by
  intro P N
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨e,he,hd,hsi⟩ := (scheduled_local_physical_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip
    C.x₀ C.hmode terminal (0:X) hu 0).1
  refine ⟨VisitCoefficientScoreSmooth.physical none r P e he hd hsi,?_⟩
  intro Z
  have h := local_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode terminal (0:X) hu Z
  change Tested _ N Z (fun w=>scoreG C hr hr1 Z w) _
  unfold scoreG cubeBase cube
  dsimp only [N,P,Data.frame,Data.a,Data.q,Data.L,Data.p]
  simp only [physicalClockRows,physicalClockRadius,zero_add] at h
  convert! h using 3

def axisRef (C : Data d) (r : ℝ) (S : X×X→ℝ→X) (Z : W) :=
  actualAxisQuadratic (U:=C.U) C.a r (endpoint (C.q^2)) S (r • projectBlock none Z) (projectBlock (some false) Z)
def skewG (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (S : X×X→ℝ→X) (Z : W) (w : Option Bool×Fin d→ℝ) :=
  Real.sqrt (blockReference (cubeBase C hr hr1 Z) w+
    (axisRef C r S Z (fun k=>w (some false,k))+axisRef C r S Z (fun k=>w (some true,k))))

theorem gain_range (C : Data d) : (1/2:ℝ)≤endpoint (C.q^2) ∧ endpoint (C.q^2)<1 := by
  have hq := C.frame.q_ceil
  have hpos := sq_pos_of_pos C.frame.q_pos
  have h0 : 0<1-(C.q^2)^2 := by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hq)]
  have hsq : (endpoint (C.q^2))^2=1-(C.q^2)^2 := Real.sq_sqrt h0.le
  have hp : 0≤endpoint (C.q^2) := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq_pos_of_pos hpos,mul_nonneg hpos.le (sub_nonneg.mpr hq)]

theorem skew_read (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (S : X×X→ℝ→X) (Z : W) (v : X) :
    (skewG C hr hr1 S Z (includeBlock (some true) v))^2=cube C hr hr1 Z v/C.a+axisRef C r S Z v := by
  apply skew (cubeBase C hr hr1 Z) (axisRef C r S Z) (cube_hom C hr hr1 Z) (axis_hom (U:=C.U) C.a r (endpoint (C.q^2)) S (r • projectBlock none Z) (projectBlock (some false) Z))
  · exact fun w=>div_nonneg (cube_nonneg C hr hr1 Z (WithLp.toLp 2 w)) C.pars.1.le
  · exact actualAxisQuadratic_nonneg C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (gain_range C).1) (gain_range C).2 _ _ _

theorem orbit (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    let g := endpoint (C.q^2)
    let μ := gibbs (scaledPotential C.U C.a)
    ∃ S : X×X→ℝ→X, (∀ z,S z 0=z.2 ∧ ∀ t∈Icc 0 g, HasDerivWithinAt (S z)
        (-r • meanForce μ (scaledPotential C.U C.a) (r*Real.sqrt (1-t^2)) (z.1+(r*t) • S z t)) (Icc 0 g) t) ∧
      ∀ (terminal : Bool) {u : ℝ},u∈Icc (0:ℝ) 1 →
        let P := fittedCorrection terminal C.frame hr hr1 0 u
        let A := fun z=>S z g
        let N := corrected (1/2) P (nativeSkew A r)
        let N₀ := fun Z : W=>corrected (1/2) P (jointSkew (fun w=>mat A (r • projectBlock none Z,w)))
        ContDiff ℝ ω N ∧ (∀ Z,ContDiff ℝ ω (N₀ Z)) ∧
        (∀ Z v,projectBlock none v=projectBlock none Z → N v=N₀ Z v) ∧
        (∀ Z, Tested (some true) (N₀ Z) Z (skewG C hr hr1 S Z) (VisitSkewMarkPolynomial.P C.q*C.a)) := by
  intro g μ
  obtain ⟨S,hS,_,_,hs⟩ := VisitCoefficientScheduledOrbit.actual (by have := C.hA;omega) C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode
  refine ⟨S,hS,?_⟩
  intro terminal u hu P A N N₀
  obtain ⟨hg,hf⟩ := hs terminal (0:X) hu
  refine ⟨hg,?_,?_,?_⟩
  · intro Z
    dsimp only [N₀,P,A,g,Data.q,Data.frame]
    have hx := (hf Z).1
    simp only [zero_add] at hx
    convert! hx using 3
  · intro Z v he
    exact frozen (1/2) r P A _ v (congrArg (fun w : X=>r • w) he)
  · intro Z
    change Tested _ (N₀ Z) Z (fun w=>skewG C hr hr1 S Z w) _
    unfold skewG cubeBase cube axisRef
    dsimp only [N₀,P,A,g,Data.frame,Data.a,Data.q,Data.L,Data.p]
    have hx := (hf Z).2
    simp only [physicalClockRows,physicalClockRadius,zero_add] at hx
    convert! hx using 3
end
end ColdStartV13.VisitCoefficientConcreteMatrices
#print axioms ColdStartV13.VisitCoefficientConcreteMatrices.score
#print axioms ColdStartV13.VisitCoefficientConcreteMatrices.orbit
