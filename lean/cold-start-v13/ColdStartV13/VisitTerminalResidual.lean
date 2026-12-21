import ColdStartV13.VisitTerminalAffine
import ColdStartV13.VisitCoefficientSplitArray
import ColdStartV13.VisitCoefficientResidualMotion

/-! Source identity behind the projection of the actual coefficient residual.
B and N take retained inputs only, and every adjoint column of N is retained,
exactly as in the manuscript. No equality of final residuals is assumed. -/
namespace ColdStartV13.VisitTerminalResidual
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.VisitSourceSpareScoreProjection ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitSparePhysical
open ColdStartV13.ClockWeightedDivergence
open ColdStartV13.RetainedWarmLikelihood
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d

def row (N : Y→Y) (y : Z) : Z := ins (N (keep y))
def base (B : Y→ℝ) (N : Y→Y) (x : Y) := B x-inner ℝ x (N x)+divergence (row N) (ins x)
def direction (v : Fin m→ℝ) (b : ℝ) (N : Y→Y) (x : Y) := b • (lift v).adjoint (N x)
def prior (μ : Measure X) (v : Fin m→ℝ) (b : ℝ) (x : Y) : Measure X :=
  let A := (lift v).adjoint x
  fixedRetainedPrior (retainedPrior μ b A) (b^2) (b • A)

theorem keep_ins (x : Y) : keep (ins x) = x := by
  ext i
  rcases i with ⟨j,k⟩
  exact ins_read _ _ _

theorem spare_ins (x : Y) : spare (ins x) = 0 := by
  ext i
  exact ins_last x i

theorem row_div (N : Y→Y) (hN : Differentiable ℝ N) (y : Z) :
    divergence (row N) y = divergence (row N) (ins (keep y)) := by
  have hd (x : Z) : fderiv ℝ (row N) x=ins.comp ((fderiv ℝ N (keep x)).comp keep) :=
    (ins.hasFDerivAt.comp x ((hN (keep x)).hasFDerivAt.comp x keep.hasFDerivAt)).fderiv
  change LinearMap.trace ℝ Z (fderiv ℝ (row N) y).toLinearMap =
    LinearMap.trace ℝ Z (fderiv ℝ (row N) (ins (keep y))).toLinearMap
  rw [hd,hd,keep_ins]

theorem exact_direction (v : Fin m→ℝ) (b r : ℝ) (x : Y) :
    (lift (coeff v b r)).adjoint (ins x) = b • (lift v).adjoint x := by
  have h := exact_read v 1 b r (ins x)
  simpa [normalizedRead,spareRead,keep_ins,spare_ins] using h

theorem actual_affine (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ)
    {b p : ℝ} (hb : b^2≤1/128) (hp : 10≤p)
    (B : Y→ℝ) (N : Y→Y) (hN : Differentiable ℝ N) (y : Z) :
    let r := √(spareVariance (b^2) p)
    let β := precisionGain p
    residual μ β (coeff v b r) (fun z=>B (keep z)) (row N) y =
      base B N (keep y) + spareCovector (prior μ v b (keep y)) (b^2) p (spare y)
        (direction v b N (keep y)) := by
  intro r β
  have hp0 : 0<p := by linarith
  have hb1 : b^2<1 := by linarith
  have hβ0 : 0<β := Real.sqrt_pos.mpr (by positivity)
  have hβ2 : β^2=p/(1+p) := Real.sq_sqrt (by positivity)
  have hβ1 : β^2<1 := by rw [hβ2]; exact (div_lt_one₀ (by positivity)).mpr (by linarith)
  have hr0 : 0<spareVariance (b^2) p :=
    (show (0:ℝ)<9/10 by norm_num).trans_le (spare_variance_bounds (sq_nonneg b) hb hp).1
  have hr : 0<r := Real.sqrt_pos.mpr hr0
  have hbr : β^2=b^2+r^2 := by
    rw [hβ2,show r^2=spareVariance (b^2) p from Real.sq_sqrt hr0.le]
    unfold spareVariance
    ring
  let A := (lift v).adjoint (keep y)
  let U := direction v b N (keep y)
  have hz : spareCovector (prior μ v b (keep y)) (b^2) p (spare y) U =
      fderiv ℝ (ell μ β) (spareRead b r β A (spare y)) U / β :=
    (actual_spare_gain_Dz_eq hb1 hr hβ0 hβ1 hbr μ A (spare y) U U).1
  have hread : (lift (coeff v b r)).adjoint (row N y) = U := exact_direction v b r (N (keep y))
  have hi : inner ℝ y (row N y) = inner ℝ (keep y) (N (keep y)) := by
    change inner ℝ y (ins (N (keep y))) = _
    rw [←ins_adj,ContinuousLinearMap.adjoint_inner_left]
  rw [VisitCoefficientResidualMotion.raw μ hβ1,hi,hread,z_test,exact_read,row_div N hN]
  change B (keep y)-(_-fderiv ℝ (ell μ β) (spareRead b r β A (spare y)) U / β-_)=_+_
  rw [←hz]
  unfold base
  ring
end
end ColdStartV13.VisitTerminalResidual
#print axioms ColdStartV13.VisitTerminalResidual.actual_affine
