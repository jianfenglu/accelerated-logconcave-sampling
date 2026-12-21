import ColdStartV13.VisitSpectralContinuity
import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Continuous PSD Hessian square roots for the source position adjoint.
The auxiliary dimension factor lives only in this continuity proof. -/
namespace ColdStartV13.VisitPositionHessianRoot

open Finset Real InnerProductSpace ContinuousLinearMap Filter Set
open ColdStartV13.VisitSpectralContinuity ColdStartV13.VisitMatrixKlein
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

variable {E X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [PseudoMetricSpace X]
local notation "Mat" => (E →L[ℝ] E)

omit [FiniteDimensional ℝ E] in
private theorem ridgeSym (L : Mat) (hL : L.IsSymmetric) (r : ℝ) :
    (L+r • (1:Mat)).IsSymmetric := by
  intro x y
  change ⟪(L+r • (1:Mat)) x,y⟫_ℝ = ⟪x,(L+r • (1:Mat)) y⟫_ℝ
  simp only [add_apply,smul_apply,show (1:Mat) x=x from rfl,show (1:Mat) y=y from rfl,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  exact congrArg (fun z : ℝ => z+r*⟪x,y⟫_ℝ) (hL x y)

omit [FiniteDimensional ℝ E] in
private theorem ridgePos (L : Mat) (hL : ∀ v, 0≤⟪v,L v⟫_ℝ) (r : ℝ) (v : E) :
    r*‖v‖^2 ≤ ⟪v, (L+r • (1:Mat)) v⟫_ℝ := by
  simp only [add_apply,smul_apply,show (1:Mat) v=v from rfl,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith [hL v]

private theorem ridge_gap_op (L : Mat) (hSym : L.IsSymmetric)
    (hPSD : ∀ v, 0≤⟪v,L v⟫_ℝ) {r : ℝ} (hr : 0<r) :
    ‖spectralRoot L hSym-spectralRoot (L+r • (1:Mat)) (ridgeSym L hSym r)‖ ≤
      √r*√(Module.finrank ℝ E:ℝ) := by
  have h := op_spectral_root_gap L (L+r • (1:Mat)) hSym (ridgeSym L hSym r) hr
    hPSD (ridgePos L hPSD r)
  have he : L-(L+r • (1:Mat))=-(r • (1:Mat)) := by abel
  rw [he,norm_neg,norm_smul,Real.norm_of_nonneg hr.le] at h
  refine h.trans ?_
  have h1 : ‖(1:Mat)‖≤1 := ContinuousLinearMap.norm_id_le
  have heq : (√r)⁻¹*r = √r := calc
    _ = (√r)⁻¹*((√r)*(√r)) := by rw [←pow_two,sq_sqrt hr.le]
    _ = _ := by field_simp [ne_of_gt (sqrt_pos.2 hr)]
  have h2 : (√r)⁻¹*√(Module.finrank ℝ E:ℝ)*(r*1) = √r*√(Module.finrank ℝ E:ℝ) := calc
    _ = ((√r)⁻¹*r)*√(Module.finrank ℝ E:ℝ) := by ring
    _ = _ := by rw [heq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hr.le) (by positivity)).trans_eq h2

/-- No lower eigenvalue assumption: continuity follows by a uniformly
vanishing positive ridge, not by choosing eigenvectors continuously. -/
theorem continuous_spectralRoot_psd (A : X → Mat) (hA : Continuous A)
    (hS : ∀ x, (A x).IsSymmetric) (hP : ∀ x v, 0≤⟪v,A x v⟫_ℝ) :
    Continuous (fun x => spectralRoot (A x) (hS x)) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply Metric.continuousAt_iff.2
  intro ε hε
  let d := √(Module.finrank ℝ E:ℝ)
  let s := ε/(4*(1+d))
  let r := s^2
  have hd : 0≤d := sqrt_nonneg _
  have hs : 0<s := div_pos hε (by linarith)
  have hr : 0<r := sq_pos_of_pos hs
  let B := fun y => A y+r • (1:Mat)
  let S := fun y => spectralRoot (A y) (hS y)
  let T := fun y => spectralRoot (B y) (ridgeSym (A y) (hS y) r)
  have hST y : ‖S y-T y‖ ≤ ε/4 := by
    have h := ridge_gap_op (A y) (hS y) (hP y) hr
    change ‖S y-T y‖ ≤ √(s^2)*d at h
    rw [sqrt_sq hs.le] at h
    refine h.trans ?_
    unfold s
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  have hB : Continuous B := hA.add continuous_const
  obtain ⟨δ,hδ,hLoc⟩ := (Metric.continuousAt_iff.1 hB.continuousAt) (ε/(2*((√r)⁻¹*d+1)))
    (div_pos hε (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro y hy'
  have hy : ‖B y-B x‖< ε/(2*((√r)⁻¹*d+1)) := by simpa only [dist_eq_norm] using hLoc hy'
  have hG y v := ridgePos (A y) (hP y) r v
  have hBPSD y v : 0≤⟪v,B y v⟫_ℝ := (by positivity : 0≤r*‖v‖^2).trans (hG y v)
  have hTY : ‖T y-T x‖ ≤ (√r)⁻¹*d*‖B y-B x‖ :=
    op_spectral_root_gap (B y) (B x) _ _ hr (hBPSD y) (hG x)
  have hc : 0≤(√r)⁻¹*d := by positivity
  have hTbound : ‖T y-T x‖ < ε/2 := by
    refine lt_of_le_of_lt hTY ?_
    have hq : ((√r)⁻¹*d+1)*‖B y-B x‖<ε/2 := by
      rw [lt_div_iff₀ (by positivity : 0<2*((√r)⁻¹*d+1))] at hy
      nlinarith only [hy]
    exact (mul_le_mul_of_nonneg_right (by linarith : (√r)⁻¹*d≤(√r)⁻¹*d+1)
      (norm_nonneg _)).trans_lt hq
  rw [dist_eq_norm]
  change ‖S y-S x‖<ε
  calc
    _ ≤ ‖S y-T y‖+‖T y-T x‖+‖S x-T x‖ := by
      rw [show S y-S x=(S y-T y)+(T y-T x)-(S x-T x) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < _ := by linarith [hST y,hST x]

/-- Source Hessian as the real bilinear second Fréchet derivative in
the Euclidean inner-product coordinates. -/
def hessianOp (W : E → ℝ) (x : E) : Mat :=
  (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ W) x)

theorem hessianOp_inner (W : E → ℝ) (x u v : E) :
    ⟪hessianOp W x u,v⟫_ℝ = fderiv ℝ (fderiv ℝ W) x u v := by
  change ⟪(toDual ℝ E).symm (fderiv ℝ (fderiv ℝ W) x u),v⟫_ℝ = _
  exact toDual_symm_apply

theorem hessianOp_continuous (W : E → ℝ) (hW : ContDiff ℝ 2 W) : Continuous (hessianOp W) :=
  continuous_const.clm_comp ((hW.fderiv_right (m:=1) (by norm_num)).continuous_fderiv one_ne_zero)

theorem hessianOp_symmetric (W : E → ℝ) (hW : ContDiff ℝ 2 W) (x : E) :
    (hessianOp W x).IsSymmetric := by
  intro u v
  change ⟪hessianOp W x u,v⟫_ℝ = ⟪u,hessianOp W x v⟫_ℝ
  rw [real_inner_comm (hessianOp W x v) u,hessianOp_inner,hessianOp_inner]
  exact hW.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) u v

def hessianRoot (W : E → ℝ) (hW : ContDiff ℝ 2 W) (x : E) : Mat :=
  spectralRoot (hessianOp W x) (hessianOp_symmetric W hW x)

theorem hessianRoot_adjoint (W : E → ℝ) (hW : ContDiff ℝ 2 W) (x : E) :
    (hessianRoot W hW x).adjoint = hessianRoot W hW x := spectralRoot_adjoint _ _

theorem hessianRoot_continuous (W : E → ℝ) (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x v, 0≤fderiv ℝ (fderiv ℝ W) x v v) : Continuous (hessianRoot W hW) := by
  refine continuous_spectralRoot_psd (hessianOp W) (hessianOp_continuous W hW) _ ?_
  intro x v
  rw [real_inner_comm (hessianOp W x v) v,hessianOp_inner]
  exact hPSD x v

theorem hessianRoot_inner (W : E → ℝ) (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x v, 0≤fderiv ℝ (fderiv ℝ W) x v v) (x u v : E) :
    ⟪(hessianRoot W hW x).adjoint u,(hessianRoot W hW x).adjoint v⟫_ℝ =
      fderiv ℝ (fderiv ℝ W) x u v := by
  rw [hessianRoot_adjoint]
  have hSq : (hessianRoot W hW x).comp (hessianRoot W hW x) = hessianOp W x := by
    apply spectralRoot_square
    intro z
    rw [real_inner_comm (hessianOp W x z) z,hessianOp_inner]
    exact hPSD x z
  rw [←adjoint_inner_left, hessianRoot_adjoint,
    show hessianRoot W hW x (hessianRoot W hW x u)=hessianOp W x u from DFunLike.congr_fun hSq u,
    hessianOp_inner]

open ColdStartV13.GaussianSobolev (V partialD basisDir)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- This is the exact square-root compatibility premise of the rectangular
position adjoint, in the fixed manuscript Euclidean coordinates. -/
theorem hessianRoot_partialD (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x v, 0≤fderiv ℝ (fderiv ℝ W) x v v) (x : V I) (i j : I) :
    ⟪(hessianRoot W hW x).adjoint (basisDir i),(hessianRoot W hW x).adjoint (basisDir j)⟫_ℝ =
      partialD i (partialD j W) x := by
  rw [hessianRoot_inner W hW hPSD]
  let D := ContinuousLinearMap.apply ℝ ℝ (basisDir j)
  unfold partialD
  have hdiff := (hW.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hh := D.hasFDerivAt.comp x (hdiff x).hasFDerivAt
  change _ = fderiv ℝ (D ∘ fderiv ℝ W) x (basisDir i)
  rw [hh.fderiv]
  rfl

end
end ColdStartV13.VisitPositionHessianRoot
