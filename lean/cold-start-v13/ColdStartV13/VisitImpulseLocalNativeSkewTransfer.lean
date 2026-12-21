import ColdStartV13.VisitImpulseFullArrayCurrent
import ColdStartV13.VisitImpulseLocalSkewTest
import ColdStartV13.VisitCoefficientSourceBochner

/-! Exact signed whole-array skew transfer on the unchanged original
theta=1 law. The two displayed pairings are precisely those separately
bounded in the manuscript. This file does not assume fresh active G. -/
namespace ColdStartV13.VisitImpulseLocalNativeSkewTransfer
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseFullArrayCurrent
open ColdStartV13.VisitImpulseLocalSkewTest ColdStartV13.VisitImpulseClockWeightedSkew
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

set_option maxHeartbeats 450000 in
theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) {t:ℝ} (ht:t∈Icc (0:ℝ) 1)
    (x:E) (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (hj:((physicalWeights C.p C.H).get j).1=nodePath i l)
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hb:0<β) (hβ:β^2<1)
    (ζ:Reduction C.p C.H) (s:ℝ)
    (he:(∑k, (full β (localRetained ζ j s 1) k)^2)=β^2) :
    let e:=full β (localRetained ζ j s 1)
    let g:=s*reduced C.p C.H ζ j
    let F:=test C hr hr1 t x i l j μ β ζ s
    let _U:=arrayV μ β e
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let K:=field C hr hr1 x i l j
    let xₐ:=center C.frame x i l
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j
    let Zβ:=fun y=>g • z μ β (normalizedRead β e y)
    let V:=fun y=>VisitCoefficientZeroSkewOrbit.velocity C (xₐ y) hr hr1 (w y)-
      skewScore C hr hr1 (xₐ y) (w y) (Zβ y)
    let R:=fun y (q:Z)=>localResidual C.frame hr hr1 t (xₐ y,q)
    let P:=fun y=>inner ℝ (Zβ y) (fderiv ℝ (R y) (w y) (V y))
    let S:=fun y=>inner ℝ (g^2 • Q μ β (normalizedRead β e y) (V y).2) (R y (w y))
    Integrable P law → Integrable S law →
      (∀ a b,Integrable (fun y=>fderiv ℝ F y (basis C j a)*K a b y) law) →
      (∫ y,P y ∂law)= -(∫ y,S y ∂law):=by
  intro e g F U law K xₐ w Zβ V R P S hP hS hM
  obtain ⟨hG,hZ⟩:=source_gibbs μ hb hβ e he
  have hLaw:law=ClockWeightedDivergence.law volume U:=hG
  have hU:ContDiff ℝ 1 U:=(actual_C2 μ hβ e).of_le (by norm_num)
  have hF:ContDiff ℝ 2 F:=test_two C hr hr1 t x i l j μ hβ ζ s
  have hK(a b):ContDiff ℝ 1 (K a b):=VisitImpulseFullArrayCurrent.smooth C hr hr1 x i l j a b
  have hA(a b)(y:VisitImpulseLocalSkewTest.Tape C):K a b y= -K b a y:=antisym C hr hr1 x i l j a b y
  have hEq(y:VisitImpulseLocalSkewTest.Tape C):fderiv ℝ F y (VisitImpulseClockWeightedSkew.velocity (basis C j) U K y)=P y+S y:=by
    rw [VisitImpulseFullArrayCurrent.weighted C hr hr1 x i l j hj μ hβ ζ s y]
    exact directional C hr hr1 ht x i l j hj μ hβ ζ s y (V y)
  have hI:Integrable (fun y=>fderiv ℝ F y (VisitImpulseClockWeightedSkew.velocity (basis C j) U K y)) law :=
    (hP.add hS).congr (ae_of_all _ (fun y=>(hEq y).symm))
  have hZero: (∫y,fderiv ℝ F y (VisitImpulseClockWeightedSkew.velocity (basis C j) U K y) ∂law)=0 :=by
    rw [hLaw] at hI hM ⊢
    exact cancels volume (basis C j) U F K hU hF hK hA hZ hI hM
  simp_rw [hEq] at hZero
  rw [integral_add hP hS] at hZero
  linarith only [hZero]

end
end ColdStartV13.VisitImpulseLocalNativeSkewTransfer
#print axioms ColdStartV13.VisitImpulseLocalNativeSkewTransfer.actual
