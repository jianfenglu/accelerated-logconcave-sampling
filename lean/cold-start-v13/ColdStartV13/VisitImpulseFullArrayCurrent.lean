import ColdStartV13.VisitImpulseNativeDeltaCurrent
import ColdStartV13.VisitImpulseFullArrayPair
import ColdStartV13.VisitImpulseJointMatrix
import ColdStartV13.VisitCoefficientPhysicalChart

/-! Lift the tested physical pair current to the original full array.
Only its two original physical coordinate banks are differentiated,
on the actual array potential, keeping the ancestor center frozen. -/
namespace ColdStartV13.VisitImpulseFullArrayCurrent
open Set MeasureTheory ProbabilityTheory Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientPhysicalChart
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitCoefficientActualAngular
open ColdStartV13.VisitImpulseNativeDeltaColumn ColdStartV13.VisitImpulseNativeDeltaCurrent
open ColdStartV13.VisitImpulseClockWeightedSkew ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitImpulseSkewPhysicalRead ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ComparisonTableTree.Frame
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "I"=>Bool×Fin d

abbrev Tape (C:Data d) := ArraySpace (Total C.p C.H+1) d

def basis (C:Data d) (j:Fin (size C.p C.H)) (b:I) : Tape C:=put j (pairBasis b)

def field (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (i:Clock C.p)
    (l:List (Clock C.p)) (j:Fin (size C.p C.H)) (a b:I) (y:Tape C) : ℝ :=
  K C hr hr1 (center C.frame x i l y) a b (VisitImpulseFullArrayPair.pair j y)

theorem antisym (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (i:Clock C.p)
    (l:List (Clock C.p)) (j:Fin (size C.p C.H)) (a b:I) (y:Tape C) :
    field C hr hr1 x i l j a b y= -field C hr hr1 x i l j b a y := by
  simpa only [field,K,one_mul] using antiskew
    (fun w:E=>(1/2:ℝ) • matV C (center C.frame x i l y) hr hr1 w)
    1 a b (join (VisitImpulseFullArrayPair.pair j y))

theorem smooth (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (i:Clock C.p)
    (l:List (Clock C.p)) (j:Fin (size C.p C.H)) (a b:I) :
    ContDiff ℝ 1 (field C hr hr1 x i l j a b) := by
  let H:=fun y:Tape C=>(center C.frame x i l y,(VisitImpulseFullArrayPair.pair j y).1)
  have hH:ContDiff ℝ ω H:=
    (center_smooth C x i l).prodMk (readBlock (VisitCoefficientEarlierCenters.noise j).castSucc).contDiff
  let M:=fun y:Tape C=>(1/2:ℝ) • matV C (H y).1 hr hr1 (H y).2
  have hM:ContDiff ℝ 1 M:=(((VisitImpulseJointMatrix.smooth C hr hr1).comp hH).const_smul (1/2:ℝ)).of_le (by simp)
  have hEntry(k l:Fin d):ContDiff ℝ 1 (fun y:Tape C=>ClockFittedAllSlots.entry (M y) k l):=
    (EuclideanSpace.proj k : E→L[ℝ]ℝ).contDiff.comp (hM.clm_apply contDiff_const)
  have hW(y:Tape C):projectBlock false (join (VisitImpulseFullArrayPair.pair j y))=(H y).2:=
    congrArg Prod.fst (cut_join (VisitImpulseFullArrayPair.pair j y))
  rcases a with ⟨a,k⟩; rcases b with ⟨b,l'⟩
  cases a <;> cases b
  · change ContDiff ℝ 1 (fun _ : Tape C=>(0:ℝ))
    exact contDiff_const
  · have he:field C hr hr1 x i l j (false,k) (true,l')=
        (fun y=>ClockFittedAllSlots.entry (M y) k l'):=by
      funext y
      change ClockFittedAllSlots.entry ((1/2:ℝ) • matV C (center C.frame x i l y) hr hr1
        (projectBlock false (join (VisitImpulseFullArrayPair.pair j y)))) k l' = _
      rw [hW]
    rw [he]
    exact hEntry k l'
  · have he:field C hr hr1 x i l j (true,k) (false,l')=
        (fun y=>-ClockFittedAllSlots.entry (M y) l' k):=by
      funext y
      change -ClockFittedAllSlots.entry ((1/2:ℝ) • matV C (center C.frame x i l y) hr hr1
        (projectBlock false (join (VisitImpulseFullArrayPair.pair j y)))) l' k = _
      rw [hW]
    rw [he]
    exact (hEntry l' k).neg
  · change ContDiff ℝ 1 (fun _ : Tape C=>(0:ℝ))
    exact contDiff_const

set_option maxHeartbeats 350000 in
theorem weighted (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (hj:((physicalWeights C.p C.H).get j).1=nodePath i l)
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1)
    (ζ:Reduction C.p C.H) (s:ℝ) (y:Tape C) :
    let e:=full β (localRetained ζ j s 1)
    let U:=arrayV μ β e
    let xₐ:=center C.frame x i l y
    let w:=VisitImpulseFullArrayPair.pair j y
    let v:=(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
    VisitImpulseClockWeightedSkew.velocity (basis C j) U (field C hr hr1 x i l j) y =
      put j (VisitCoefficientZeroSkewOrbit.velocity C xₐ hr hr1 w-skewScore C hr hr1 xₐ w v) := by
  intro e U xₐ w v
  let P:=fibre j y
  let UF:=U ∘ P
  let KF:=K C hr hr1 xₐ
  have hU:DifferentiableAt ℝ U y:=((actual_C2 μ hβ e).differentiable (by norm_num)) y
  have hUF:fderiv ℝ UF w=referenceCovector w-(innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ E E):=by
    apply ContinuousLinearMap.ext
    intro q
    rw [show fderiv ℝ UF w q=fderiv ℝ U y (put j q) from fibre_fderiv hU q]
    rw [show fderiv ℝ U y (put j q)=inner ℝ w.1 q.1+inner ℝ w.2 q.2-inner ℝ v q.2 from potential μ hβ ζ j s y q]
    all_goals rfl
  have hK (a b:I):field C hr hr1 x i l j a b ∘ P=KF a b:=by
    funext q
    change K C hr hr1 (center C.frame x i l (fibre j y q)) a b
      (VisitImpulseFullArrayPair.pair j (fibre j y q))=KF a b q
    rw [show center C.frame x i l (fibre j y q)=xₐ from center_const C.frame x i l j hj y _,
      fibre_pair]
  have hK₀(a b:I):field C hr hr1 x i l j a b y=KF a b w:=rfl
  have hK₁(a b:I):fderiv ℝ (field C hr hr1 x i l j a b) y (basis C j b)=
      fderiv ℝ (KF a b) w (pairBasis b):=by
    have hD:DifferentiableAt ℝ (field C hr hr1 x i l j a b) y:=
      ((smooth C hr hr1 x i l j a b).differentiable one_ne_zero) y
    rw [show fderiv ℝ (field C hr hr1 x i l j a b) y (basis C j b)=
      fderiv ℝ (field C hr hr1 x i l j a b ∘ P) w (pairBasis b)
      from (fibre_fderiv hD (pairBasis b)).symm,hK]
  have hU₁(b:I):fderiv ℝ U y (basis C j b)=fderiv ℝ UF w (pairBasis b):=
    (fibre_fderiv hU (pairBasis b)).symm
  have hStep:VisitImpulseClockWeightedSkew.velocity (basis C j) U (field C hr hr1 x i l j) y=
      put j (VisitImpulseClockWeightedSkew.velocity pairBasis UF KF w):=by
    simp only [VisitImpulseClockWeightedSkew.velocity,map_sum,map_smul]
    simp_rw [hK₀,hK₁,hU₁]
    all_goals rfl
  rw [hStep,VisitImpulseNativeDeltaCurrent.weighted C hr hr1 xₐ w v UF hUF]

end
end ColdStartV13.VisitImpulseFullArrayCurrent
#print axioms ColdStartV13.VisitImpulseFullArrayCurrent.antisym
#print axioms ColdStartV13.VisitImpulseFullArrayCurrent.smooth
#print axioms ColdStartV13.VisitImpulseFullArrayCurrent.weighted
