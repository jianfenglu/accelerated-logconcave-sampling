import ColdStartV13.VisitStackAuxiliaryBareGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ColdStartV13.VisitStackAuxiliaryBareEuclidean
open Set Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitStackAuxiliaryBareGeometry
open scoped BigOperators ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => X×X
local notation "Y" => X×A

def coordinate (k : Option Bool×Fin d) : Y→L[ℝ]ℝ :=
  let J := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d=>ℝ) k.2
  match k.1 with
  | none => J.comp (ContinuousLinearMap.fst ℝ X A)
  | some false => J.comp ((ContinuousLinearMap.fst ℝ X X).comp
      (ContinuousLinearMap.snd ℝ X A))
  | some true => J.comp ((ContinuousLinearMap.snd ℝ X X).comp
      (ContinuousLinearMap.snd ℝ X A))

theorem coordinate_apply (k : Option Bool×Fin d) (y : Y) :
    coordinate k y=pick k y := by
  rcases k with ⟨_|b,k⟩
  · rfl
  · cases b <;> rfl

theorem derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E→Y) (x v : E) (hF : DifferentiableAt ℝ F x) (k : Option Bool×Fin d) :
    fderiv ℝ (fun y=>pick k (F y)) x v=pick k (fderiv ℝ F x v) := by
  simp only [←coordinate_apply]
  exact congrArg (fun D : E→L[ℝ]ℝ=>D v) (((coordinate k).hasFDerivAt.comp x hF.hasFDerivAt).fderiv)

theorem sq_sum (y : Y) :
    (∑ k : Option Bool×Fin d,(pick k y)^2) =
      ‖y.1‖^2+‖y.2.1‖^2+‖y.2.2‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  simp only [pick,EuclideanSpace.real_norm_sq_eq]
  ring

theorem price (y : Y) : (∑ k : Option Bool×Fin d,(pick k y)^2)≤3*‖y‖^2 := by
  rw [sq_sum]
  have h (x : X) (hx : ‖x‖≤‖y‖) : ‖x‖^2≤‖y‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h₀ := h _ (norm_fst_le y)
  have h₁ := h _ ((norm_fst_le y.2).trans (norm_snd_le y))
  have h₂ := h _ ((norm_snd_le y.2).trans (norm_snd_le y))
  linarith only [h₀,h₁,h₂]
end
end ColdStartV13.VisitStackAuxiliaryBareEuclidean
#print axioms ColdStartV13.VisitStackAuxiliaryBareEuclidean.derivative
#print axioms ColdStartV13.VisitStackAuxiliaryBareEuclidean.price
