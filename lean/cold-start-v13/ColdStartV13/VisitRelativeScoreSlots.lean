import ColdStartV13.GainAxesJacobian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ColdStartV13.GaussianSobolev

/-! Identify the two physical mixed score slots as the same bilinear
Hessian entry. The log density is genuinely joint in position/momentum;
only the chosen read differentiation freezes one coordinate. -/
namespace ColdStartV13.VisitRelativeScoreSlots
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.GainAxesJacobian
open scoped ContDiff

noncomputable section
variable {P M F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def left : P →L[ℝ] (P×M) := (ContinuousLinearMap.id ℝ P).prod 0
def right : M →L[ℝ] (P×M) := (0 : M →L[ℝ] P).prod (ContinuousLinearMap.id ℝ M)

@[simp] theorem left_apply (x : P) : left (M:=M) x = (x,0) := rfl
@[simp] theorem right_apply (o : M) : right (P:=P) o = (0,o) := rfl

theorem mixed_joint_sections (K : P×M → F) (hK : ContDiff ℝ 2 K)
    (x : P) (o : M) (u : P) (v : M) :
    fderiv ℝ (fun x' => fderiv ℝ (fun o' => K (x',o')) o v) x u =
      fderiv ℝ (fun o' => fderiv ℝ (fun x' => K (x',o')) x u) o v := by
  let L : P →L[ℝ] (P×M) := left
  let R : M →L[ℝ] (P×M) := right
  have hl (y : P) : HasFDerivAt (fun q : P => (q,o)) L y := by
    simpa [L,Prod.add_def] using L.hasFDerivAt.const_add ((0:P),o) (x:=y)
  have hr (y : M) : HasFDerivAt (fun q : M => (x,q)) R y := by
    simpa [R,Prod.add_def] using R.hasFDerivAt.const_add (x,(0:M)) (x:=y)
  have hA (x' : P) : fderiv ℝ (fun q : M => K (x',q)) o v = fderiv ℝ K (x',o) (0,v) := by
    have hR : HasFDerivAt (fun q : M => (x',q)) R o := by
      simpa [R,Prod.add_def] using R.hasFDerivAt.const_add (x',(0:M)) (x:=o)
    have h := ((hK.differentiable (by decide) (x',o)).hasFDerivAt.comp o hR).fderiv
    change fderiv ℝ (fun q : M => K (x',q)) o = _ at h
    rw [h]
    simp [R]
  have hB (o' : M) : fderiv ℝ (fun q : P => K (q,o')) x u = fderiv ℝ K (x,o') (u,0) := by
    have hL : HasFDerivAt (fun q : P => (q,o')) L x := by
      simpa [L,Prod.add_def] using L.hasFDerivAt.const_add ((0:P),o') (x:=x)
    have h := ((hK.differentiable (by decide) (x,o')).hasFDerivAt.comp x hL).fderiv
    change fderiv ℝ (fun q : P => K (q,o')) x = _ at h
    rw [h]
    simp [L]
  simp_rw [hA,hB]
  have hD : DifferentiableAt ℝ (fderiv ℝ K) (x,o) :=
    ((hK.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero) (x,o)
  let Bv := ContinuousLinearMap.apply ℝ F ((0:P),v)
  let Bu := ContinuousLinearMap.apply ℝ F (u,(0:M))
  have hDx := (Bv.hasFDerivAt.comp x (hD.hasFDerivAt.comp x (hl x))).fderiv
  have hDo := (Bu.hasFDerivAt.comp o (hD.hasFDerivAt.comp o (hr o))).fderiv
  change fderiv ℝ (fun x' => fderiv ℝ K (x',o) (0,v)) x = _ at hDx
  change fderiv ℝ (fun o' => fderiv ℝ K (x,o') (u,0)) o = _ at hDo
  rw [hDx,hDo]
  have hs := (hK.contDiffAt (x := (x,o))).isSymmSndFDerivAt (by simp)
  simpa [L,R,Bv,Bu] using hs.eq (u,0) (0,v)


omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The position-dependent curvature factor is constant along the
genuine momentum read, so it multiplies the Hessian after differentiation. -/
theorem curvature_read_commute (W : P×M → M) (B : P → M →L[ℝ] F)
    (x : P) (o z : M) (hW : DifferentiableAt ℝ (fun q => W (x,q)) o) :
    fderiv ℝ (fun q => B x (W (x,q))) o z =
      B x (fderiv ℝ (fun q => W (x,q)) o z) := by
  have h := ((B x).hasFDerivAt.comp o hW.hasFDerivAt).fderiv
  change fderiv ℝ (fun q => B x (W (x,q))) o = _ at h
  rw [h]
  rfl

/-- The momentum derivative of the position read of the relative score
is exactly the position derivative of the momentum Hessian read. -/
theorem position_read_commute (W : P×M → F) (hW : ContDiff ℝ 2 W)
    (x : P) (o : M) (u : P) (z : M) :
    fderiv ℝ (fun q => fderiv ℝ (fun p => W (p,q)) x u) o z =
      fderiv ℝ (fun p => fderiv ℝ (fun q => W (p,q)) o z) x u :=
  (mixed_joint_sections W hW x o u z).symm

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem relative_score_commute (K : V I×V I → ℝ) (hK : ContDiff ℝ 2 K)
    (x o : V I) (i j : I) :
    partialD i (fun x' => partialD j (fun o' => K (x',o')) o) x =
      partialD j (fun o' => partialD i (fun x' => K (x',o')) x) o :=
  mixed_joint_sections K hK x o (basisDir i) (basisDir j)

end
end ColdStartV13.VisitRelativeScoreSlots

open ColdStartV13.VisitRelativeScoreSlots
#print axioms relative_score_commute

#print axioms curvature_read_commute
#print axioms position_read_commute
