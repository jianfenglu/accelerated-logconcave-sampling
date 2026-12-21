import ColdStartV13.VisitCoefficientZeroAdjoint
import ColdStartV13.VisitCoefficientPairPiola

namespace ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientInitialPiola
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientResidualMotion
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.ClockWeightedDivergence ColdStartV13.VisitCoefficientPairPiola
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

variable {p H : ℕ}
local notation "A" => ArraySpace (Total p H+1) d
local notation "J" => V (Option Bool×Fin d)

def putPair (j : Fin (size p H)) : (X×X)→L[ℝ]A :=
  (port (VisitCoefficientEarlierCenters.noise j).castSucc).comp (ContinuousLinearMap.fst ℝ X X)+
    (port (active j).castSucc).comp (ContinuousLinearMap.snd ℝ X X)

/-- The transpose of the true native local slot reading only inserts
its W and G components. This is the original adjoint on the actual
labels, with no center term. -/
theorem physical_adjoint (j : Fin (size p H)) (v : J) :
    (localP (d:=d) j).adjoint v=putPair j (VisitCoefficientPairPiola.R d v) := by
  let a := (VisitCoefficientEarlierCenters.noise j).castSucc
  let b := (active j).castSucc
  have ha : (readBlock (d:=d) a).adjoint=port a := by rw [←port_adj,ContinuousLinearMap.adjoint_adjoint]
  have hb : (readBlock (d:=d) b).adjoint=port b := by rw [←port_adj,ContinuousLinearMap.adjoint_adjoint]
  change (((includeBlock (some false)).comp (readBlock a))+
    ((includeBlock (some true)).comp (readBlock b))).adjoint v=_
  rw [map_add,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,VisitCoefficientInitialPiola.inc_adj,VisitCoefficientInitialPiola.inc_adj,ha,hb]
  rfl

/-- The native relative momentum covector on the two selected
local blocks, with the exact projected coefficient and read. -/
def pA (μ : Measure X) (β : ℝ) (e : Fin (Total p H+1)→ℝ) (j : Fin (size p H)) (y : A) :
    (X×X)→L[ℝ]ℝ :=
  (innerSL ℝ (lift e (z μ β (normalizedRead β e y)))).comp (putPair j)

theorem pair_contraction (μ : Measure X) (β : ℝ) (e : Fin (Total p H+1)→ℝ)
    (j : Fin (size p H)) (T : A→J) (F : J→J→L[ℝ]J) (k : Option Bool×Fin d) (y : A) :
    inner ℝ (lift e (z μ β (normalizedRead β e y))) (Nrow T (localP j) F k y)=
      pA μ β e j y (VisitCoefficientPairPiola.R d (phi F k (T y))) := by
  change inner ℝ (lift e (z μ β (normalizedRead β e y)))
      ((localP j).adjoint (phi F k (T y)))=_
  rw [physical_adjoint]
  rfl

end
end ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint
#print axioms ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint.compressed
#print axioms ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint.physical_adjoint
#print axioms ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint.pair_contraction
