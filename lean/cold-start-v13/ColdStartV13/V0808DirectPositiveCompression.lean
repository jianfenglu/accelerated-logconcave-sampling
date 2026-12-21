import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientInitialEndpoint
namespace ColdStartV13.V0808DirectPositiveCompression
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientResidualMotion ColdStartV13.ClockWeightedDivergence
noncomputable section
variable {d m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "W" => V I

def phi (F : W→W→L[ℝ]W) (i : I) : W→W := fun z=>(F z).adjoint (basisDir i)
def gauss (F : W→W→L[ℝ]W) (P : Y→L[ℝ]W) (k : I) (t v : W) :=
  inner ℝ v (phi F k t) - LinearMap.trace ℝ W (((fderiv ℝ (phi F k) t).comp (P.comp P.adjoint)).toLinearMap)

theorem phi_smooth (F : W→W→L[ℝ]W) (hF : ContDiff ℝ 2 F) (k : I) : ContDiff ℝ 2 (phi F k) := by
  let J := (ContinuousLinearMap.apply ℝ W (basisDir k)).comp
    (ContinuousLinearMap.adjoint : (W→L[ℝ]W)≃ₗᵢ[ℝ](W→L[ℝ]W)).toContinuousLinearEquiv.toContinuousLinearMap
  exact J.contDiff.comp hF

theorem actual (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1) (e : Fin m→ℝ)
    (B : Y→ℝ) (T : Y→W) (P : Y→L[ℝ]W) (F : W→W→L[ℝ]W) (k : I) (y : Y)
    (hT : DifferentiableAt ℝ T y) (hF : ContDiff ℝ 2 F) (hclosed : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint) :
    residual μ β e B (Nrow T P F k) y=B y-gauss F P k (T y) (P y)+
      inner ℝ (P (lift e (z μ β (normalizedRead β e y)))) (phi F k (T y)) := by
  let g := phi F k
  let D := fderiv ℝ g (T y)
  let A := fderiv ℝ T y
  have hg := ((phi_smooth F hF k).differentiable (by decide) (T y)).hasFDerivAt
  have hd : fderiv ℝ (Nrow T P F k) y=P.adjoint.comp (D.comp A) :=
    (P.adjoint.hasFDerivAt.comp y (hg.comp y hT.hasFDerivAt)).fderiv
  have ha : inner ℝ (z μ β (normalizedRead β e y)) ((lift e).adjoint (Nrow T P F k y))=
      inner ℝ (P (lift e (z μ β (normalizedRead β e y)))) (g (T y)) :=
    ((lift e).adjoint_inner_right _ _).trans (P.adjoint_inner_right _ _)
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
  rw [raw μ hβ,ha,hi,ht]
  dsimp only [gauss,g,D]
  ring
end
end ColdStartV13.V0808DirectPositiveCompression
#assert_standard_axioms ColdStartV13.V0808DirectPositiveCompression.actual
#print axioms ColdStartV13.V0808DirectPositiveCompression.actual
