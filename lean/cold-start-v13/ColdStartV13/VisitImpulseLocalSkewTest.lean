import ColdStartV13.VisitImpulseFullArrayPair
import ColdStartV13.VisitImpulseLocalResidualRegularity
import ColdStartV13.VisitCoefficientPhysicalChart

/-! Literal scalar test for whole-array weighted skew, with the selected
local two-block directions. Ancestor coordinates remain frozen under
those directions even though they are random in the full source law. -/
namespace ColdStartV13.VisitImpulseLocalSkewTest
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientPhysicalChart ColdStartV13.LocalResidualNodes
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitImpulseSkewPhysicalRead ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitImpulseLocalResidualRegularity
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def pairLin {p H:ℕ} (j:Fin (size p H)) : ArraySpace (Total p H+1) d→L[ℝ]Z :=
  (readBlock (noise j).castSucc).prod (readBlock (active j).castSucc)

abbrev Tape (C:Data d) := ArraySpace (Total C.p C.H+1) d

def test (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) (x:E)
    (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (μ:Measure E) (β:ℝ) (ζ:Reduction C.p C.H) (s:ℝ) (y:Tape C) : ℝ :=
  let e:=full β (localRetained ζ j s 1)
  let g:=s*reduced C.p C.H ζ j
  inner ℝ (g • z μ β (normalizedRead β e y))
    (localResidual C.frame hr hr1 t (center C.frame x i l y,pair j y))

theorem test_two (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) (x:E)
    (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1)
    (ζ:Reduction C.p C.H) (s:ℝ) :
    ContDiff ℝ 2 (test C hr hr1 t x i l j μ β ζ s) := by
  let e:=full β (localRetained ζ j s 1)
  let g:=s*reduced C.p C.H ζ j
  let P:Tape C→L[ℝ]Z:=pairLin j
  let D:Tape C→E×Z:=fun y=>(center C.frame x i l y,P y)
  have hD:ContDiff ℝ 2 D:=((center_smooth C x i l).of_le (by simp)).prodMk P.contDiff
  have hR:ContDiff ℝ 2 (localResidual C.frame hr hr1 t ∘ D):=(joint C hr hr1 t).comp hD
  have hZ:ContDiff ℝ 2 (fun y:Tape C=>g • z μ β (normalizedRead β e y)):=
    ((z_C2 μ hβ).comp (normalizedRead β e).contDiff).const_smul g
  exact ContDiff.inner ℝ hZ hR

theorem directional (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1) (x:E)
    (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (hj:((physicalWeights C.p C.H).get j).1=nodePath i l)
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1)
    (ζ:Reduction C.p C.H) (s:ℝ) (y:Tape C) (v:Z) :
    let e:=full β (localRetained ζ j s 1)
    let g:=s*reduced C.p C.H ζ j
    let h:=normalizedRead β e y
    let xₐ:=center C.frame x i l y
    let w:=pair j y
    let R:=fun q:Z=>localResidual C.frame hr hr1 t (xₐ,q)
    fderiv ℝ (test C hr hr1 t x i l j μ β ζ s) y (put j v)=
      inner ℝ (g • z μ β h) (fderiv ℝ R w v)+inner ℝ (g^2 • Q μ β h v.2) (R w) := by
  intro e g h xₐ w R
  let F:=test C hr hr1 t x i l j μ β ζ s
  let base:=y-put j w
  have hBase(q:Z):fibre j y q=base+put j q:=by
    simp only [base,fibre,w,map_sub]
    abel
  have hBaseW:base+put j w=y:=by rw [←hBase];exact fibre_self j y
  have hEq:F ∘ fibre j y=(fun q=>inner ℝ (rawMomentum μ β ζ j s base q) (R q)):=by
    funext q
    change inner ℝ (g • z μ β (normalizedRead β e (fibre j y q)))
      (localResidual C.frame hr hr1 t
        (center C.frame x i l (fibre j y q),pair j (fibre j y q)))=_
    rw [show center C.frame x i l (fibre j y q)=xₐ from center_const C.frame x i l j hj y _,
      fibre_pair,hBase]
    rfl
  have hF:DifferentiableAt ℝ F y:=
    ((test_two C hr hr1 t x i l j μ hβ ζ s).differentiable (by norm_num)) y
  change fderiv ℝ F y (put j v)=_
  rw [←fibre_fderiv hF v,hEq]
  simpa only [rawMomentum,hBaseW] using tested_leibniz C hr hr1 xₐ ht μ hβ ζ j s base w v

end
end ColdStartV13.VisitImpulseLocalSkewTest
#print axioms ColdStartV13.VisitImpulseLocalSkewTest.test_two
#print axioms ColdStartV13.VisitImpulseLocalSkewTest.directional
