import ColdStartV13.VisitCoefficientInitialPiola
import ColdStartV13.VisitCoefficientInitialPiolaLift
namespace ColdStartV13.VisitCoefficientPackedCovector
open Set Finset
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.VisitCoefficientInitialPiolaLift
open InnerProductSpace
noncomputable section
theorem norm_covector {ι F : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : V ι→L[ℝ]F) (L : F→L[ℝ]ℝ) {c : ℝ} (hS : ‖S‖≤c) :
    (∑ i,(L (S (basisDir i)))^2) ≤ (‖L‖*c)^2 := by
  let g := L.comp S
  let v := (toDual ℝ (V ι)).symm g
  have hv : toDual ℝ (V ι) v=g := (toDual ℝ (V ι)).apply_symm_apply g
  have hc (i : ι) : L (S (basisDir i))=v i := by
    change g (basisDir i)=_
    rw [←hv,toDual_apply_apply,basisDir,EuclideanSpace.inner_single_right]
    simp
  calc
    _ = ∑ i,(v i)^2 := Finset.sum_congr rfl (fun i _=>congrArg (fun z:ℝ=>z^2) (hc i))
    _ = ‖v‖^2 := (EuclideanSpace.real_norm_sq_eq v).symm
    _ = ‖g‖^2 := congrArg (fun z:ℝ=>z^2) ((toDual ℝ (V ι)).symm.norm_map g)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg g) ((L.opNorm_comp_le S).trans (mul_le_mul_of_nonneg_left hS (norm_nonneg L))) 2

theorem proj_cap {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] (b : B) :
    ‖projectBlock (ι:=ι) b‖≤1 := by
  rw [←inc_adj,ContinuousLinearMap.adjoint.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z=>by rw [includeBlock_norm,one_mul])

theorem binary {d : ℕ} (L : (V (Fin d)×V (Fin d))→L[ℝ]ℝ) :
    (∑ k,(L (split (basisDir k)))^2)≤‖L‖^2 := by
  let S := (projectBlock (ι:=Fin d) false).prod (projectBlock true)
  have hS : ‖S‖≤1 := by
    change ‖(projectBlock (ι:=Fin d) false).prod (projectBlock true)‖≤1
    rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    exact max_le (proj_cap false) (proj_cap true)
  simpa only [mul_one, S, ContinuousLinearMap.prod_apply, VisitCoefficientInitialPiolaLift.split] using norm_covector S L hS

theorem triple {d : ℕ} {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (L : (V (Fin d)×(V (Fin d)×V (Fin d)))→L[ℝ]ℝ) :
    let M := (projectBlock (ι:=Fin d) (some false)).prod (projectBlock (some true))
    let S := (projectBlock (ι:=Fin d) (none : Option Bool)).prod (r⁻¹ • M)
    (∑ k,(L (S (basisDir k)))^2)≤(‖L‖*r⁻¹)^2 := by
  intro M S
  have hM : ‖M‖≤1 := by
    unfold M
    rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    exact max_le (proj_cap (some false)) (proj_cap (some true))
  have hS : ‖S‖≤r⁻¹ := by
    unfold S
    rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact max_le ((proj_cap none).trans ((one_le_inv₀ hr).2 hr1))
      (mul_le_of_le_one_right (inv_nonneg.mpr hr.le) hM)
  exact norm_covector S L hS
end
end ColdStartV13.VisitCoefficientPackedCovector
#print axioms ColdStartV13.VisitCoefficientPackedCovector.binary
#print axioms ColdStartV13.VisitCoefficientPackedCovector.triple
