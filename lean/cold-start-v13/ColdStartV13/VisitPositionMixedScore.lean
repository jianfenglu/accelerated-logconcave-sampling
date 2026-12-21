import ColdStartV13.VisitPositionBesselMark
import ColdStartV13.VisitActualMatrixAdjoint
import ColdStartV13.VisitRelativeScoreSlots
import ColdStartV13.GaussianHilbertSchmidt

/-! Native relative position and momentum score derivatives are the
transpose mixed Hessian blocks. Their HS costs are exactly equal. -/
namespace ColdStartV13.VisitPositionMixedScore
open Finset MeasureTheory InnerProductSpace ContinuousLinearMap Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitRelativeScoreSlots
open ColdStartV13.VisitPositionBesselMark (posDir momDir posDeriv)
open scoped RealInnerProductSpace ContDiff Gradient
noncomputable section

variable {I : Type*} [Fintype I]
local notation "S" => (V I×V I)

def siteGradient (A : V I →L[ℝ] S) :
    (S →L[ℝ] ℝ) →L[ℝ] V I :=
  (toDual ℝ (V I)).symm.toContinuousLinearMap.comp
    ((compL ℝ (V I) S ℝ).flip A)

def posScore (K : S → ℝ) (q : S) : V I :=
  siteGradient left (fderiv ℝ K q)

def momScore (K : S → ℝ) (q : S) : V I :=
  siteGradient right (fderiv ℝ K q)

theorem posScore_smooth (K : S → ℝ) (hK : ContDiff ℝ 2 K) : ContDiff ℝ 1 (posScore K) :=
  ((siteGradient left : (S →L[ℝ] ℝ) →L[ℝ] V I)).contDiff.comp (hK.fderiv_right (m:=1) (by norm_num))

theorem momScore_smooth (K : S → ℝ) (hK : ContDiff ℝ 2 K) : ContDiff ℝ 1 (momScore K) :=
  ((siteGradient right : (S →L[ℝ] ℝ) →L[ℝ] V I)).contDiff.comp (hK.fderiv_right (m:=1) (by norm_num))

theorem posScore_eq_gradient (K : S → ℝ) (q : S) (hK : DifferentiableAt ℝ K q) :
    posScore K q = gradient (fun x => K (x,q.2)) q.1 := by
  have hL : HasFDerivAt (fun x : V I => (x,q.2)) (left (M:=V I)) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  unfold gradient posScore
  have hD := (hK.hasFDerivAt.comp q.1 hL).fderiv
  change fderiv ℝ (fun x => K (x,q.2)) q.1 = _ at hD
  rw [hD]
  rfl

theorem momScore_eq_gradient (K : S → ℝ) (q : S) (hK : DifferentiableAt ℝ K q) :
    momScore K q = gradient (fun o => K (q.1,o)) q.2 := by
  have hR : HasFDerivAt (fun x : V I => (q.1,x)) (right (P:=V I)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  unfold gradient momScore
  have hD := (hK.hasFDerivAt.comp q.2 hR).fderiv
  change fderiv ℝ (fun o => K (q.1,o)) q.2 = _ at hD
  rw [hD]
  rfl

private theorem siteGradient_test (A : V I →L[ℝ] S) (L : S →L[ℝ] ℝ) (u : V I) :
    ⟪siteGradient A L,u⟫_ℝ = L (A u) := by
  change ⟪(toDual ℝ (V I)).symm (L.comp A),u⟫_ℝ = _
  exact toDual_symm_apply

theorem mixed_score_transpose (K : S → ℝ) (hK : ContDiff ℝ 2 K) (q : S) (i j : I) :
    ⟪posDeriv (momScore K) q i,std j⟫_ℝ =
      ⟪fderiv ℝ (fun o => posScore K (q.1,o)) q.2 (std j),std i⟫_ℝ := by
  have hD := ((hK.fderiv_right (m:=1) (by norm_num)).differentiable_one q).hasFDerivAt
  have hR : HasFDerivAt (fun x : V I => (q.1,x)) (right (P:=V I)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hM := ((siteGradient right : (S →L[ℝ] ℝ) →L[ℝ] V I).hasFDerivAt.comp q hD).fderiv
  have hP := ((siteGradient left : (S →L[ℝ] ℝ) →L[ℝ] V I).hasFDerivAt.comp q.2
    (hD.comp q.2 hR)).fderiv
  change fderiv ℝ (momScore K) q = _ at hM
  change fderiv ℝ (fun o => posScore K (q.1,o)) q.2 = _ at hP
  rw [posDeriv,hM,hP,comp_apply,comp_apply,comp_apply,siteGradient_test,siteGradient_test]
  change fderiv ℝ (fderiv ℝ K) q (posDir i) (momDir j) =
    fderiv ℝ (fderiv ℝ K) q (momDir j) (posDir i)
  exact (hK.contDiffAt (x:=q)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) _ _

private theorem vector_hs_basis {J : Type*} [Fintype J] (b : OrthonormalBasis J ℝ (V I))
    (L : V I →L[ℝ] V I) :
    (∑ j, ‖L (b j)‖^2) =
      ∑ i, ‖(toDual ℝ (V I)).symm ((EuclideanSpace.proj i).comp L)‖^2 := by
  let w (i : I) := (toDual ℝ (V I)).symm ((EuclideanSpace.proj i).comp L)
  have hw (i : I) (x : V I) : ⟪w i,x⟫_ℝ = (L x) i := toDual_symm_apply
  calc
    _ = ∑ j, ∑ i : I, ⟪b j,w i⟫_ℝ^2 := by
      apply sum_congr rfl
      intro j _
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_congr rfl (fun i _ => congrArg (fun z : ℝ => z^2)
        ((hw i (b j)).symm.trans (real_inner_comm (b j) (w i))))
    _ = _ := by
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun i _ => b.sum_sq_inner_right (w i))

private theorem hs_vector_any_basis {J : Type*} [Fintype J] (b : OrthonormalBasis J ℝ (V I))
    (L : V I →L[ℝ] V I) :
    (∑ j, ‖L (b j)‖^2) = GaussianHilbertSchmidt.hsSq L :=
  (vector_hs_basis b L).trans (vector_hs_basis (stdOrthonormalBasis ℝ (V I)) L).symm

theorem mixed_score_hs_exact (K : S → ℝ) (hK : ContDiff ℝ 2 K) (q : S) :
    (∑ i, ‖posDeriv (momScore K) q i‖^2) =
      GaussianHilbertSchmidt.hsSq (fderiv ℝ (fun o => posScore K (q.1,o)) q.2) := by
  rw [←hs_vector_any_basis (std (I:=I))]
  simp_rw [←(std (I:=I)).sum_sq_inner_left]
  simp_rw [mixed_score_transpose K hK q]
  exact sum_comm

end
end ColdStartV13.VisitPositionMixedScore
