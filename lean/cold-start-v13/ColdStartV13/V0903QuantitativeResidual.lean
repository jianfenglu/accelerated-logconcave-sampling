import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ColdStartV13.StandardAxiomAudit

/-! Pointwise removal of the terminal root shear from the full weighted
covector, simultaneously in every array direction. There is no projection
to a single ancestry, nor any division by a spare-read coefficient. -/
namespace ColdStartV13.V0903QuantitativeResidual
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]

def spatial (F : X×A→L[ℝ]ℝ) : X := (toDual ℝ X).symm (F.comp (inl ℝ X A))
def array (F : X×A→L[ℝ]ℝ) : A := (toDual ℝ A).symm (F.comp (inr ℝ X A))
def rootShear (R : A→L[ℝ]X) : X×A→L[ℝ]X×A :=
  ((fst ℝ X A)+(1/2:ℝ) • R.comp (snd ℝ X A)).prod (snd ℝ X A)

theorem split (F : X×A→L[ℝ]ℝ) (x : X) (a : A) :
    F (x,a)=⟪spatial F,x⟫_ℝ+⟪array F,a⟫_ℝ := by
  rw [spatial,array,toDual_symm_apply,toDual_symm_apply]
  change F (x,a)=F (x,0)+F (0,a)
  rw [←map_add]
  simp

/-- Exact unscaled physical U and array difference E from the single
preshear covector at the actual observation, before any norm losses. -/
theorem exact_rows (old new : X×A→L[ℝ]ℝ) (R : A→L[ℝ]X) :
    let K := new.comp (rootShear R)-old
    spatial new=spatial old+spatial K ∧
    array new-array old=array K-(1/2:ℝ) • R.adjoint (spatial new) := by
  intro K
  constructor
  · apply ext_inner_right ℝ
    intro v
    rw [inner_add_left]
    simp only [spatial,toDual_symm_apply]
    change new (v,0)=old (v,0)+(new (rootShear R (v,0))-old (v,0))
    have e : rootShear R (v,0)=(v,0) := by
      change (v+(1/2:ℝ) • R 0,0)=(v,0)
      rw [map_zero,smul_zero,add_zero]
    rw [e]
    ring
  · apply ext_inner_right ℝ
    intro v
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,R.adjoint_inner_left]
    simp only [array,toDual_symm_apply]
    change new (0,v)-old (0,v)=new (rootShear R (0,v))-old (0,v)-(1/2:ℝ)*⟪spatial new,R v⟫_ℝ
    have e : rootShear R (0,v)=((1/2:ℝ) • R v,v) := by
      change (0+(1/2:ℝ) • R v,v)=((1/2:ℝ) • R v,v)
      rw [zero_add]
    rw [e,split new ((1/2:ℝ) • R v) v,real_inner_smul_right,array,toDual_symm_apply]
    change new (0,v)-old (0,v)=1/2*⟪spatial new,R v⟫_ℝ+new (0,v)-old (0,v)-1/2*⟪spatial new,R v⟫_ℝ
    ring

/-- The full array residual and U cost no dimension factor. Only the
already weighted score and the true old spatial Fisher remain. -/
theorem cost (old new : X×A→L[ℝ]ℝ) (R : A→L[ℝ]X) (hR : ‖R‖≤1)
    (S : A≃L[ℝ]A) (hS : ∀v,‖S v‖≤‖v‖) :
    let K := new.comp (rootShear R)-old
    ‖spatial new‖^2+‖array new-array old‖^2 ≤
      4*(‖spatial old‖^2+(‖spatial K‖^2+‖S.symm (array K)‖^2)) := by
  intro K
  obtain ⟨hX,hA⟩ := exact_rows old new R
  have h₁ : ‖spatial new‖≤‖spatial old‖+‖spatial K‖ := hX ▸ norm_add_le _ _
  have h₂ : ‖array K‖≤‖S.symm (array K)‖ := by simpa only [S.apply_symm_apply] using hS (S.symm (array K))
  have h₃ : ‖R.adjoint (spatial new)‖≤‖spatial new‖ := by
    calc
      _ ≤ ‖R.adjoint‖*‖spatial new‖ := R.adjoint.le_opNorm _
      _ ≤ 1*‖spatial new‖ := mul_le_mul_of_nonneg_right (by rwa [ContinuousLinearMap.adjoint.norm_map]) (norm_nonneg _)
      _ = _ := one_mul _
  have h₄ : ‖array new-array old‖≤‖S.symm (array K)‖+1/2*‖spatial new‖ := by
    calc
      _ = ‖array K-(1/2:ℝ) • R.adjoint (spatial new)‖ := congrArg norm hA
      _ ≤ ‖array K‖+‖(1/2:ℝ) • R.adjoint (spatial new)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith
  have hx := sq_le_sq' (by linarith [norm_nonneg (spatial new),norm_nonneg (spatial old),norm_nonneg (spatial K)] :
    -(‖spatial old‖+‖spatial K‖)≤‖spatial new‖) h₁
  have ha := sq_le_sq' (by linarith [norm_nonneg (array new-array old),norm_nonneg (spatial new),norm_nonneg (S.symm (array K))] :
    -(‖S.symm (array K)‖+1/2*‖spatial new‖)≤‖array new-array old‖) h₄
  nlinarith only [hx,ha,sq_nonneg (‖spatial old‖-‖spatial K‖),
    sq_nonneg (‖S.symm (array K)‖-1/2*‖spatial new‖),sq_nonneg ‖S.symm (array K)‖,
    sq_nonneg ‖spatial old‖,sq_nonneg ‖spatial K‖]
end
end ColdStartV13.V0903QuantitativeResidual
#assert_standard_axioms ColdStartV13.V0903QuantitativeResidual.exact_rows
#assert_standard_axioms ColdStartV13.V0903QuantitativeResidual.cost
