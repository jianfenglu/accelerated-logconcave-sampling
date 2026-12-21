import ColdStartV13.VisitAdjointAlgebra
import ColdStartV13.VisitGramGeometry

/-!
# A dimension-dependent initial bound for the position adjoint

The finite constant in Appendix B is derived from the raw weighted
Bochner inequality, not assumed in the subsequent optimal-constant
argument. The operator-norm certificate is used on each coordinate
unit vector and once on the score.
-/

namespace ColdStartV13.VisitDimensionAdjoint

open Finset MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitAdjointAlgebra
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A]

def rawScore (R : Rows I A) (v : I → ℝ) (a : A) :=
  ∑ i, R a i*v i

def sqRows (R : Rows I A) : ℝ := ∑ a, ∑ i, (R a i)^2
def sqJet (D : Jet I A) : ℝ := ∑ a, ∑ i, ∑ j, (D j a i)^2
def sqNorm (v : I → ℝ) : ℝ := ∑ i, (v i)^2
def scoreCost (ρ : ℝ) (u : I → ℝ) : ℝ := ρ^2*sqNorm u

def RawOpBound (R : Rows I A) (ρ : ℝ) : Prop :=
  ∀ v : I → ℝ, (∑ a, (rawScore R v a)^2) ≤ scoreCost ρ v

theorem actual_operator_bound {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : OrthonormalBasis I ℝ E) (f : OrthonormalBasis A ℝ F)
    (L : E →L[ℝ] F) :
    RawOpBound (fun a i => ⟪f a,L (e i)⟫) ‖L‖ := by
  intro v
  let x : E := e.repr.symm (WithLp.toLp 2 v)
  have hx (i : I) : e.repr x i = v i := by simp [x]
  have hR (a : A) : rawScore (fun a i => ⟪f a,L (e i)⟫) v a = ⟪f a,L x⟫ := by
    unfold rawScore
    conv_rhs => rw [←e.sum_repr x]
    simp [map_sum,hx,inner_sum,real_inner_smul_right,mul_comm]
  have hS : sqNorm v = ‖x‖^2 := by
    unfold sqNorm
    simp_rw [← hx, e.repr_apply_apply]
    exact e.sum_sq_inner_right x
  simp_rw [hR]
  unfold scoreCost
  rw [hS,f.sum_sq_inner_right,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2

theorem hs_le_dim_op (R : Rows I A) (ρ : ℝ) (h : RawOpBound R ρ) :
    sqRows R ≤ (Fintype.card I:ℝ)*ρ^2 := by
  classical
  have hcol (i : I) : ∑ a, (R a i)^2 ≤ ρ^2 := by
    have hv := h (fun j => if i=j then (1:ℝ) else 0)
    simpa [rawScore,scoreCost,sqNorm,mul_ite,apply_ite] using hv
  unfold sqRows
  rw [sum_comm]
  refine (sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => hcol i)).trans_eq ?_
  simp

theorem tensor_square (R : Rows I A) (u : I → ℝ) :
    (∑ a, ∑ i, ∑ j, (u i*R a j)^2) = sqNorm u * sqRows R := by
  unfold sqNorm sqRows
  rw [sum_mul]
  rw [sum_comm (f := fun a i => ∑ j, (u i*R a j)^2)]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_pow,←mul_sum]

theorem pointwise_error_le (J u : I → ℝ) (R : Rows I A) (D : Jet I A)
    (ρ : ℝ) (hOp : RawOpBound R ρ) :
    error J u R D ≤ ((∑ a, (divergence J R D a)^2) + sqJet D +
      ((Fintype.card I:ℝ)+1)*scoreCost ρ u)/2 := by
  rw [error_split]
  have hFirst : (∑ a, divergence J R D a * rawScore R u a) ≤
      ((∑ a, (divergence J R D a)^2)+scoreCost ρ u)/2 := by
    have h1 : (∑ a, divergence J R D a * rawScore R u a) ≤
        ∑ a, ((divergence J R D a)^2+(rawScore R u a)^2)/2 := by
      apply sum_le_sum fun a _ => ?_
      nlinarith [sq_nonneg (divergence J R D a-rawScore R u a)]
    simp only [←sum_div,sum_add_distrib] at h1
    exact h1.trans (by linarith [hOp u])
  have hSecond : (∑ a, ∑ i, ∑ j, D j a i*(u i*R a j)) ≤
      (sqJet D+(Fintype.card I:ℝ)*scoreCost ρ u)/2 := by
    have hS : (∑ a, ∑ i, ∑ j, D j a i*(u i*R a j)) ≤
        ∑ a, ∑ i, ∑ j, ((D j a i)^2+(u i*R a j)^2)/2 := by
      apply sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (D j a i-u i*R a j)]
    simp_rw [←sum_div,sum_add_distrib] at hS
    rw [tensor_square] at hS
    unfold sqJet scoreCost
    have hM := mul_le_mul_of_nonneg_left (hs_le_dim_op R ρ hOp)
      (show 0 ≤ sqNorm u from sum_nonneg (fun _ _ => sq_nonneg _))
    exact hS.trans (by nlinarith)
  change (∑ a, divergence J R D a * rawScore R u a) +
    (∑ a, ∑ i, ∑ j, D j a i*(u i*R a j)) ≤ _
  linarith

section Integrated

variable {X : Type*} [MeasurableSpace X]

theorem initial_dimension_bound (μ : Measure X)
    (J u : X → I → ℝ) (R : X → Rows I A) (D : X → Jet I A) (ρ C : X → ℝ)
    (hOp : ∀ᵐ x ∂μ, RawOpBound (R x) (ρ x))
    (hC : 0 ≤ᵐ[μ] C)
    (hA : Integrable (fun x => ∑ a, (divergence (J x) (R x) (D x) a)^2) μ)
    (hD : Integrable (fun x => sqJet (D x)) μ)
    (hU : Integrable (fun x => scoreCost (ρ x) (u x)) μ)
    (hErr : Integrable (fun x => error (J x) (u x) (R x) (D x)) μ)
    (hBochner :
      (∫ x, ∑ a, (divergence (J x) (R x) (D x) a)^2 ∂μ) ≤
        (∫ x, C x ∂μ)+(∫ x, sqJet (D x) ∂μ)+
          (∫ x, error (J x) (u x) (R x) (D x) ∂μ)) :
    (∫ x, ∑ a, (divergence (J x) (R x) (D x) a)^2 ∂μ) ≤
      ((Fintype.card I:ℝ)+3)*((∫ x, C x ∂μ)+(∫ x, sqJet (D x) ∂μ)+
        ∫ x, scoreCost (ρ x) (u x) ∂μ) := by
  let AD := fun x => ∑ a, (divergence (J x) (R x) (D x) a)^2
  let DD := fun x => sqJet (D x)
  let SS := fun x => scoreCost (ρ x) (u x)
  let d : ℝ := Fintype.card I
  have hi : Integrable (fun x => (AD x+DD x+(d+1)*SS x)/2) μ :=
    ((hA.add hD).add (hU.const_mul (d+1))).div_const 2
  have h1 : (∫ x, error (J x) (u x) (R x) (D x) ∂μ) ≤
      (∫ x, (AD x+DD x+(d+1)*SS x)/2 ∂μ) := by
    apply integral_mono_ae hErr hi
    filter_upwards [hOp] with x hx
    exact pointwise_error_le (J x) (u x) (R x) (D x) (ρ x) hx
  have hI1 : (∫ x, AD x + DD x ∂μ) = (∫ x, AD x ∂μ)+(∫ x, DD x ∂μ) :=
    integral_add hA hD
  have hI2 : (∫ x, AD x+DD x+(d+1)*SS x ∂μ) =
      (∫ x, AD x+DD x ∂μ)+∫ x, (d+1)*SS x ∂μ :=
    integral_add (hA.add hD) (hU.const_mul (d+1))
  rw [integral_div,hI2,hI1,integral_const_mul] at h1
  have hC₀ : 0 ≤ ∫ x, C x ∂μ := integral_nonneg_of_ae hC
  have hD₀ : 0 ≤ ∫ x, DD x ∂μ := integral_nonneg (fun x => sum_nonneg (fun _ _ =>
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))))
  have hS₀ : 0 ≤ ∫ x, SS x ∂μ := integral_nonneg (fun x =>
    mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _)))
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  change (∫ x, AD x ∂μ) ≤ (d+3)*((∫ x, C x ∂μ)+(∫ x, DD x ∂μ)+∫ x, SS x ∂μ)
  change (∫ x, AD x ∂μ) ≤ (∫ x, C x ∂μ)+(∫ x, DD x ∂μ)+
    ∫ x, error (J x) (u x) (R x) (D x) ∂μ at hBochner
  nlinarith [mul_nonneg hd₀ hC₀, mul_nonneg hd₀ hD₀]

end Integrated
end
end ColdStartV13.VisitDimensionAdjoint
