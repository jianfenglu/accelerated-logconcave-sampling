import ColdStartV13.V13SignedAngularCalibratedIntegral
import ColdStartV13.V13SignedAngularMaterialSkewIdentity
import ColdStartV13.V13SignedAngularSkewNorm
open Set Filter Finset InnerProductSpace
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularSkewNorm ColdStartV13.SignedAngularSkewReinsert
open ColdStartV13.SignedAngularCalibratedIntegral ColdStartV13.SignedAngularMaterialSkewIdentity
namespace ColdStartV13.SignedAngularFlatLaw
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "W" => V ι
local notation "E" => V κ
local notation "R" => W→L[ℝ]W

omit [DecidableEq ι] in
theorem skewBank_differentiable (J:W→R) (H:W→E→L[ℝ]E) (h d:E→L[ℝ]W)
    (hJ:Differentiable ℝ J) (hH:Differentiable ℝ H):
    Differentiable ℝ (fun w=>skewBank (J w) (H w) h d) :=by
  let Ad:R→L[ℝ]R:=(ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hA:Differentiable ℝ (fun p=>(J p).adjoint):=Ad.differentiable.comp hJ
  exact hJ.clm_comp (((((differentiable_const h).clm_comp hH).clm_comp (differentiable_const d.adjoint)).sub
      (((differentiable_const d).clm_comp hH).clm_comp (differentiable_const h.adjoint))).clm_comp hA)

/-- Reinsert the literal crossed material derivatives into the same
canonical Gaussian skew field at a single calibrated prefix. -/
theorem literal_cross (P:W→W) (J:W→R) (H:W→E→L[ℝ]E) (h d:E→L[ℝ]W)
    (hP:ContDiff ℝ 2 P) (hJ:Differentiable ℝ J) (hH:Differentiable ℝ H)
    (hLeft:∀p,(J p).comp (fderiv ℝ P p)=ContinuousLinearMap.id ℝ W)
    (hRight:∀p,(fderiv ℝ P p).comp (J p)=ContinuousLinearMap.id ℝ W)
    (hSym:∀p,(H p).adjoint=H p)
    (M₁ M₂:W→E) (r:ℝ) (w:W)
    (h₁:∀v:E,inner ℝ (M₁ w) v=r*noiseDiv univ
      (fun i p=>J p (d (H p v)) i) w)
    (h₂:∀v:E,inner ℝ (M₂ w) v=r*noiseDiv univ
      (fun i p=>J p (h (H p v)) i) w) :
    r • J w (h (M₁ w)-d (M₂ w)) =
      r^2 • skewD (fun p=>skewBank (J p) (H p) h d) w:=by
  let K:=fun p=>skewBank (J p) (H p) h d
  have hK:=skewBank_differentiable J H h d hJ hH w
  have hEq:column (fun p=>(cross (H p) h d).comp (J p).adjoint)
      =(fun i p=>fderiv ℝ P p (K p (basisDir i))):=by
    funext i p
    have hx:=congrArg (fun A : R => A (((cross (H p) h d).comp (J p).adjoint) (basisDir i))) (hRight p)
    exact hx.symm
  have hx:=crossed_material_as_div J H h d hJ hH hSym M₁ M₂ r w h₁ h₂
  rw [hx,hEq,map_smul,smul_smul,←pow_two]
  exact congrArg (fun q:W=>r^2 • q)
    (inverse_skew_reinsert P J K w hP.contDiffAt hK (skewBank_skew (J w) (hSym w) h d) (hLeft w))
end
end ColdStartV13.SignedAngularFlatLaw
#print axioms ColdStartV13.SignedAngularFlatLaw.skewBank_differentiable
#print axioms ColdStartV13.SignedAngularFlatLaw.literal_cross

