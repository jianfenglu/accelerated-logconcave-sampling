import ColdStartV13.ClockGaussianSupport
import ColdStartV13.GainClockSecondEnergy

/-! Exact Gaussian divergence of the actual skew symbol in joined
W,G coordinates. The horizontal row uses spare multiplication only;
the vertical row is the negative source column divergence. -/
namespace ColdStartV13.ClockJoinedDivergence
open Finset ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockGaussianSupport
open ColdStartV13.ClockSkewCoefficient ColdStartV13.GainClockSecondEnergy
open private ColdStartV13.ClockGaussianSupport.projectLeft_apply
  ColdStartV13.ClockGaussianSupport.projectLeft_inl ColdStartV13.ClockGaussianSupport.projectLeft_inr
  from ColdStartV13.ClockGaussianSupport
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)

private theorem partial_left_chain (f : W→ℝ) (z : X) (i : ι⊕ι)
    (h : DifferentiableAt ℝ f (projectLeft z)) :
    partialD i (f ∘ projectLeft) z =
      fderiv ℝ f (projectLeft z) (projectLeft (basisDir i)) := by
  unfold partialD
  rw [(h.hasFDerivAt.comp z (projectLeft (ι:=ι)).hasFDerivAt).fderiv]
  rfl

/-- No derivative in the spare block appears in a horizontal
skew row. Only the true matrix action M(W)G remains. -/
theorem lifted_horizontal_divergence (F : Mat ι) (hF : Smooth F) (z : X) (i : ι) :
    divergence (liftSkew F (.inl i)) z =
      ∑ j,F i j (projectLeft z)*z (.inr j) := by
  unfold divergence
  rw [Fintype.sum_sum_type]
  have h₀ (j : ι) : adjoint (Sum.inl j) (liftSkew F (.inl i) (.inl j)) z=0 := by
    change adjoint (Sum.inl j) (fun _ : X=>0) z=0
    simp [adjoint,partialD]
  simp only [h₀,sum_const_zero,zero_add]
  apply sum_congr rfl
  intro j _
  change adjoint (Sum.inr j) (F i j ∘ projectLeft) z=_
  have hD := partial_left_chain (F i j) z (Sum.inr j) ((hF i j).differentiable (by simp) _)
  rw [ColdStartV13.ClockGaussianSupport.projectLeft_inr,map_zero] at hD
  simp only [adjoint,hD,Function.comp_apply,sub_zero]
  exact mul_comm _ _

/-- The vertical joined row is exactly the negative native column
Gaussian divergence. There is no hidden term from zero entries. -/
theorem lifted_vertical_divergence (F : Mat ι) (hF : Smooth F) (z : X) (j : ι) :
    divergence (liftSkew F (.inr j)) z =
      -skewColDivergence F j (projectLeft z) := by
  unfold divergence skewColDivergence
  rw [Fintype.sum_sum_type]
  have h₀ (i : ι) : adjoint (Sum.inr i) (liftSkew F (.inr j) (.inr i)) z=0 := by
    change adjoint (Sum.inr i) (fun _ : X=>0) z=0
    simp [adjoint,partialD]
  simp only [h₀,sum_const_zero,add_zero]
  unfold divergence
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  let f := F i j ∘ projectLeft
  change adjoint (Sum.inl i) (fun x=>-f x) z=_
  have hf : DifferentiableAt ℝ f z :=
    ((hF i j).differentiable (by simp) _).comp z (projectLeft (ι:=ι)).differentiableAt
  have hD : partialD (.inl i) f z=partialD i (F i j) (projectLeft z) := by
    rw [partial_left_chain (F i j) z (.inl i) ((hF i j).differentiable (by simp) _),ColdStartV13.ClockGaussianSupport.projectLeft_inl]
    rfl
  unfold adjoint
  have hneg : partialD (.inl i) (fun x=>-f x) z= -partialD (.inl i) f z := by
    simp only [partialD,fderiv_fun_neg,neg_apply]
  rw [hneg,hD,ColdStartV13.ClockGaussianSupport.projectLeft_apply]
  simp only [Function.comp_apply,f]
  ring

theorem divergence_smul_row (F : ι→W→ℝ) (hF : ∀ i,Differentiable ℝ (F i)) (c : ℝ) (w : W) :
    divergence (fun i z=>c*F i z) w=c*divergence F w := by
  unfold divergence
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold adjoint partialD
  change w i*(c*F i w)- fderiv ℝ (c • F i) w (basisDir i) = _
  rw [fderiv_const_smul (hF i w),smul_apply,smul_eq_mul]
  ring

/-- The exact geometric normalisation in the Appendix A pure
clock recurrence cancels out of the physical divergence. -/
theorem normalized_horizontal_divergence {ρ δ : ℝ} (hρ : ρ≠0)
    (F : Mat ι) (hF : Smooth F) (z : X) (i : ι) :
    ρ^2*divergence (fun j y=>(δ/ρ^2)*liftSkew F (.inl i) j y) z =
      δ*∑ j,F i j (projectLeft z)*z (.inr j) := by
  rw [divergence_smul_row _ (fun j=>(liftSkew_smooth hF (.inl i) j).differentiable (by simp)),
    lifted_horizontal_divergence _ hF]
  have h : ρ^2*(δ/ρ^2)=δ := by field_simp
  rw [← mul_assoc,h]

theorem normalized_vertical_divergence {ρ δ : ℝ} (hρ : ρ≠0)
    (F : Mat ι) (hF : Smooth F) (z : X) (j : ι) :
    ρ^2*divergence (fun i y=>(δ/ρ^2)*liftSkew F (.inr j) i y) z =
      -δ*skewColDivergence F j (projectLeft z) := by
  rw [divergence_smul_row _ (fun i=>(liftSkew_smooth hF (.inr j) i).differentiable (by simp)),
    lifted_vertical_divergence _ hF]
  have h : ρ^2*(δ/ρ^2)=δ := by field_simp
  rw [← mul_assoc,h,mul_neg,neg_mul]

end
end ColdStartV13.ClockJoinedDivergence
#print axioms ColdStartV13.ClockJoinedDivergence.normalized_horizontal_divergence
#print axioms ColdStartV13.ClockJoinedDivergence.normalized_vertical_divergence
