import ColdStartV13.VisitCoefficientInitialZeroFibre
import ColdStartV13.VisitCoefficientInitialNativeLagRow
import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitCoefficientZeroAdjoint
import ColdStartV13.StandardAxiomAudit

/-! Algebra of the original initial residual at arbitrary physical gain and retained clock. Both initial ports are the literal position/lag vectors. This isolates the nonzero-score adjoint calculation from the impulse and entropy estimates. -/
namespace ColdStartV13.V0806NativeRootResidual
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientInitialPiola
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientResidualMotion
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.ClockWeightedDivergence
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitProjectionWeights
open scoped RealInnerProductSpace
noncomputable section
variable {d m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "W" => V ι

/-- Compression of the real source adjoint, retaining its nonzero
momentum score contribution. The zero-coefficient identity is only
the special case in which the last contraction vanishes. -/
theorem compressed (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e : Fin m→ℝ) (B : Y→ℝ) (T : Y→W) (P : Y→L[ℝ]W) (F : W→W→L[ℝ]W)
    (k : ι) (y : Y) (hT : DifferentiableAt ℝ T y) (hF : ContDiff ℝ 2 F)
    (hclosed : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint) :
    residual μ β e B (Nrow T P F k) y=B y-gauss F P k (T y) (P y)+
      inner ℝ (lift e (z μ β (normalizedRead β e y))) (Nrow T P F k y) := by
  let g := phi F k
  let D := fderiv ℝ g (T y)
  let A := fderiv ℝ T y
  have hg := ((phi_smooth F hF k).differentiable (by decide) (T y)).hasFDerivAt
  have hd : fderiv ℝ (Nrow T P F k) y=P.adjoint.comp (D.comp A) :=
    (P.adjoint.hasFDerivAt.comp y (hg.comp y hT.hasFDerivAt)).fderiv
  have hi : inner ℝ y (Nrow T P F k y)=inner ℝ (P y) (g (T y)) := by
    change inner ℝ y (P.adjoint (g (T y)))=_
    exact P.adjoint_inner_right _ _
  have ht : divergence (Nrow T P F k) y=LinearMap.trace ℝ W ((D.comp (P.comp P.adjoint)).toLinearMap) := by
    unfold divergence
    rw [hd]
    change LinearMap.trace ℝ Y (P.adjoint.toLinearMap.comp (D.comp A).toLinearMap)=_
    rw [LinearMap.trace_comp_comm']
    change LinearMap.trace ℝ W ((D.comp (A.comp P.adjoint)).toLinearMap)=_
    rw [show A.comp P.adjoint=P.comp P.adjoint from hclosed]
  rw [VisitCoefficientResidualMotion.raw μ hβ,hi,ht,(lift e).adjoint_inner_right]
  unfold gauss
  change B y-(_-_-_)=B y-(inner ℝ (P y) (g (T y))-
    LinearMap.trace ℝ W ((D.comp (P.comp P.adjoint)).toLinearMap))+_
  ring

open ColdStartV13.VisitCoefficientInitialZeroFibre (gaussianScore)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientActiveBudget (physical_gain)
open ColdStartV13.VisitCoefficientInitialMaterial (initialT)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.VisitCoefficientInitialPiola (tape)

/-- The two choices are precisely the initial position port and the initial
array lag, respectively.  The gain and the actual normalized mark are not
set to zero. -/
def side (C : Data d) (t : ℝ) (x : X) (s : ℝ) (z₀ zβ : X) (b : Bool) : X :=
  WithLp.toLp 2 (fun i : Fin d=> gaussianScore C t x z₀ (b,i)+
    s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (b,i) x z₀))

theorem row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    (s : ℝ) {p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d) (b : Bool) (i : Fin d) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let j := (0:Fin (Total C.p C.H)).castSucc
    let z₀ := readBlock j y
    let v := z μ β (normalizedRead β e y)
    residual μ β e (bareScore C t x (b,i)) (scoreN C t x (b,i)) y=side C t x s z₀ v b i := by
  intro β e j z₀ v
  let k := (b,i)
  let P := initialP C.p C.H d
  let T := initialT C.p C.H d x
  let F := VisitCoefficientConcreteInitial.matrix C t
  let B₀ := bareScore C t x k
  have hT : T y=twoBlock (x,z₀) := rfl
  have hP : P y=includeBlock true z₀ := rfl
  have hD : HasFDerivAt T P y := P.hasFDerivAt.const_add (includeBlock false x)
  have hCl : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint := by rw [hD.fderiv]
  have hF : ContDiff ℝ 2 F := (VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)
  have hC := compressed μ (physical_gain hp).2.2 e B₀ T P F k y hD.differentiableAt hF hCl
  have hPx : P.adjoint=(port j).comp (projectBlock true) := by
    change ((includeBlock true).comp (readBlock j)).adjoint=_
    rw [ContinuousLinearMap.adjoint_comp,←port_adj,ContinuousLinearMap.adjoint_adjoint,inc_adj]
  have hpA : Nrow T P F k y=port j (tape F k x z₀) := by
    change P.adjoint (phi F k (T y))=_
    rw [hPx,hT]
    rfl
  have hRead : readBlock j (lift e v)=e j • v := by ext a; rfl
  have he : e j=s := by
    simp only [e,j,full,Fin.lastCases_castSucc]
    change s*1=s
    exact mul_one s
  have hPair : inner ℝ (lift e v) (Nrow T P F k y)=s*inner ℝ v (tape F k x z₀) := by
    rw [hpA,←(port (d:=d) j).adjoint_inner_left,port_adj,hRead,real_inner_smul_left,he]
  change residual μ β e B₀ (Nrow T P F k) y=_
  rw [hC,hT,hP,hPair]
  rfl

#print axioms row
end
end ColdStartV13.V0806NativeRootResidual

#assert_standard_axioms ColdStartV13.V0806NativeRootResidual.row
