import ColdStartV13.VisitImpulseLocalInputSquareTransfer
/-! The actual full array law sees the input tested operator and center
unchanged on an independent W refresh. The active G remains native. -/
namespace ColdStartV13.VisitImpulseLocalInputSquareFixture
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientNativeLawCost ColdStartV13.VisitCoefficientPricedTests
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalOriginJoint
open ColdStartV13.VisitShift ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

open ColdStartV13.VisitImpulseLocalInputSquareTransfer
variable {m:ℕ}
local notation "A"=>ArraySpace m d

def test (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (μ:Measure E) (β:ℝ) (e:Fin m→ℝ) (j:Fin m) (xₐ:A→E) (g:ℝ) (y:A) :=
  ENNReal.ofReal (‖g^2 • Q μ β (normalizedRead β e y)
    ((1/2:ℝ) • driftV C (xₐ y) hr hr1 (readBlock j y))‖^2)

theorem test_meas (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1)
    (e:Fin m→ℝ) (j:Fin m) (xₐ:A→E) (hxₐ:Continuous xₐ) (g:ℝ) :
    Measurable (test C hr hr1 μ β e j xₐ g) := by
  let R:A→L[ℝ]E:=normalizedRead (d:=d) β e
  let W:A→L[ℝ]E:=readBlock (d:=d) j
  let P:A→E×E:=fun y=>(xₐ y,W y)
  let V₀:E×E→E:=fun p=>(1/2:ℝ) • driftV C p.1 hr hr1 p.2
  let S₀:E→(E→L[ℝ]E):=Q μ β
  let V:A→E:=V₀ ∘ P
  let S:A→(E→L[ℝ]E):=S₀ ∘ R
  have hP:Continuous P:=hxₐ.prodMk W.continuous
  have hV₀:Continuous V₀:=vg_cont C hr hr1
  have hS₀:Continuous S₀:=(Q_two μ hβ).continuous
  have hV:Continuous V:=hV₀.comp hP
  have hS:Continuous S:=hS₀.comp R.continuous
  have hF:Continuous (fun y:A=>S y (V y)):=Continuous.clm_apply hS hV
  have hN:Continuous (fun y:A=>‖g^2 • S y (V y)‖^2):=(hF.const_smul (g^2)).norm.pow 2
  have hM:Measurable (fun y:A=>ENNReal.ofReal (‖g^2 • S y (V y)‖^2)):=hN.measurable.ennreal_ofReal
  have eq:test C hr hr1 μ β e j xₐ g=(fun y:A=>ENNReal.ofReal (‖g^2 • S y (V y)‖^2)):=rfl
  rw [eq]
  exact hM

theorem test_refresh (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (μ:Measure E) (β:ℝ) (e:Fin m→ℝ) (j:Fin m) (hj:e j=0)
    (xₐ:A→E) (hxR:∀ (w:E) (y:A),xₐ (refresh j w y)=xₐ y) (g:ℝ) (y:A) (w:E) :
    test C hr hr1 μ β e j xₐ g (refresh j w y)=ENNReal.ofReal (‖g^2 •
      Q μ β (normalizedRead β e y) ((1/2:ℝ) • driftV C (xₐ y) hr hr1 w)‖^2) := by
  simp only [test,refresh_score j hj β w y,refresh_read j w y,hxR w y]

/-- Specialize the functional test to the same G and normalized Q
while replacing exactly the designated W block. -/
theorem use_fixture {m:ℕ} (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hb:0<β) (hβ:β^2<1)
    (e:Fin m→ℝ) (he:(∑ k,e k^2)=β^2) (j:Fin m) (hj:e j=0)
    (xₐ:ArraySpace m d→E) (hxₐ:Continuous xₐ)
    (hxR:∀ (w:E) (y:ArraySpace m d),xₐ (refresh j w y)=xₐ y) (g:ℝ) :
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let W:=readBlock (d:=d) j
    let S:=fun y=>Q μ β (normalizedRead β e y)
    let M:=gibbs (scaledPotential C.U C.a)
    let b:=stdOrthonormalBasis ℝ E
    (∫⁻y,ENNReal.ofReal (‖g^2 • S y ((1/2:ℝ) • driftV C (xₐ y) hr hr1 (W y))‖^2) ∂law)≤
      ENNReal.ofReal ((g^4/4)*(C.a*r^2))*
        (∫⁻ y,ENNReal.ofReal (∑k,smoothHessian M r (xₐ y) (S y (b k)) (S y (b k))) ∂law):=by
  intro law W S M b
  exact use_refresh C hr hr1 μ hb hβ e he j hj (test C hr hr1 μ β e j xₐ g)
    (test_meas C hr hr1 μ hβ e j xₐ hxₐ g) xₐ S g
    (fun y k=>q_adjoint μ hβ (normalizedRead β e y) k)
    (test_refresh C hr hr1 μ β e j hj xₐ hxR g)

end
end ColdStartV13.VisitImpulseLocalInputSquareFixture
#print axioms ColdStartV13.VisitImpulseLocalInputSquareFixture.test_meas
#print axioms ColdStartV13.VisitImpulseLocalInputSquareFixture.test_refresh
#print axioms ColdStartV13.VisitImpulseLocalInputSquareFixture.use_fixture
