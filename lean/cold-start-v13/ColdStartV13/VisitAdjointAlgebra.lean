import ColdStartV13.SpectralEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-row product/adjoint algebra for Appendix B

The arrays here are the pointwise values and first position derivatives
of a matrix field. The sign of adjoint is the manuscript sign.
The polarizable Bochner identity is not assumed silently.
-/

namespace ColdStartV13.VisitAdjointAlgebra

open Finset MeasureTheory

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

abbrev Rows (I A : Type*) := A → I → ℝ
abbrev Jet (I A : Type*) := I → A → I → ℝ

def divergence (J : I → ℝ) (R : Rows I A) (D : Jet I A) (a : A) : ℝ :=
  ∑ i, (J i*R a i - D i a i)

def gram (R : Rows I A) : Rows I I :=
  fun i j => ∑ a, R a i*R a j

def gramJet (R : Rows I A) (D : Jet I A) : Jet I I :=
  fun k i j => ∑ a, (D k a i*R a j+R a i*D k a j)

def productRows (h : ℝ) (R : Rows I A) : Rows I A := fun a i => h*R a i

def productJet (h : ℝ) (u : I → ℝ) (R : Rows I A) (D : Jet I A) : Jet I A :=
  fun i a j => h*(D i a j+u i*R a j)

def transposeDivergence (R : Rows I A) (Q : A → ℝ) (i : I) : ℝ :=
  ∑ a, R a i*Q a

def crossJet (D E : Jet I A) : ℝ := ∑ a, ∑ i, ∑ j, D j a i*E i a j

def error (J u : I → ℝ) (R : Rows I A) (D : Jet I A) : ℝ :=
  ∑ i, u i*(2*transposeDivergence R (divergence J R D) i-
    divergence J (gram R) (gramJet R D) i)

omit [Fintype A] in
theorem divergence_product (J u : I → ℝ) (R : Rows I A) (D : Jet I A) (h : ℝ) (a : A) :
    divergence J (productRows h R) (productJet h u R D) a =
      h*(divergence J R D a - ∑ i, R a i*u i) := by
  unfold divergence productRows productJet
  rw [← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem divergence_gram (J : I → ℝ) (R : Rows I A) (D : Jet I A) (i : I) :
    divergence J (gram R) (gramJet R D) i =
      transposeDivergence R (divergence J R D) i - ∑ a, ∑ j, D j a i*R a j := by
  unfold divergence gram gramJet transposeDivergence
  simp_rw [mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  ring

theorem error_split (J u : I → ℝ) (R : Rows I A) (D : Jet I A) :
    error J u R D =
      (∑ a, divergence J R D a * ∑ i, R a i*u i) +
      (∑ a, ∑ i, ∑ j, D j a i*(u i*R a j)) := by
  unfold error
  simp_rw [divergence_gram,transposeDivergence]
  have he (u v : ℝ) : 2*u-(u-v) = u+v := by ring
  simp_rw [he,mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i a => u i * (R a i * divergence J R D a))]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i a => ∑ j, u i * (D j a i * R a j))]
  congr 1
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    ring
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

theorem crossJet_product (u : I → ℝ) (R : Rows I A) (D : Jet I A) (h : ℝ) :
    crossJet D (productJet h u R D) =
      h*crossJet D D + h*(∑ a, ∑ i, ∑ j, D j a i*(u i*R a j)) := by
  unfold crossJet productJet
  simp_rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem polarized_divergence (J u : I → ℝ) (R : Rows I A) (D : Jet I A) (h : ℝ) :
    h*(∑ a, divergence J R D a^2) =
      (∑ a, divergence J R D a * divergence J (productRows h R) (productJet h u R D) a) +
        h*(∑ a, divergence J R D a * ∑ i, R a i*u i) := by
  conv_lhs => rw [mul_sum]
  conv_rhs => rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [divergence_product]
  ring

theorem crossJet_le_square (D : Jet I A) :
    crossJet D D ≤ ∑ a, ∑ i, ∑ j, (D j a i)^2 := by
  unfold crossJet
  apply sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ i, ∑ j, ((D j a i)^2 + (D i a j)^2)/2 := by
      apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (D j a i-D i a j)]
    _ = _ := by
      simp_rw [div_eq_mul_inv,← sum_mul,sum_add_distrib]
      rw [show (∑ i, ∑ j, D i a j^2) = ∑ i, ∑ j, D j a i^2 from sum_comm]
      ring


theorem polarized_identity (J u : I → ℝ) (R : Rows I A) (D : Jet I A) (h : ℝ) :
    h*(∑ a, divergence J R D a^2) =
      ((∑ a, divergence J R D a * divergence J (productRows h R) (productJet h u R D) a)
        - crossJet D (productJet h u R D)) + h*(crossJet D D)+h*(error J u R D) := by
  have hv := polarized_divergence J u R D h
  rw [crossJet_product,error_split]
  linear_combination hv

section Integral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable (J u : X → I → ℝ) (R : X → Rows I A) (D : X → Jet I A) (h C : X → ℝ)

def paired (x : X) : ℝ :=
  (∑ a, divergence (J x) (R x) (D x) a *
    divergence (J x) (productRows (h x) (R x)) (productJet (h x) (u x) (R x) (D x)) a) -
      crossJet (D x) (productJet (h x) (u x) (R x) (D x))

def weightedCurvature (x : X) : ℝ := h x*C x

def weightedJet (x : X) : ℝ := h x*crossJet (D x) (D x)

def weightedSquaredJet (x : X) : ℝ := h x*(∑ a, ∑ i, ∑ j, (D x j a i)^2)

def weightedError (x : X) : ℝ := h x*error (J x) (u x) (R x) (D x)

def weightedDivergenceSquare (x : X) : ℝ := h x*(∑ a, divergence (J x) (R x) (D x) a^2)

/-- The polarized Bochner formula is used exactly once, as the equality
of the paired adjoint and Hessian integrals under the reference measure.
The remaining row algebra is pointwise and independent of μ. -/
theorem weighted_position_adjoint_bound
    (h₀ : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hp : Integrable (paired J u R D h) μ)
    (hj : Integrable (weightedJet D h) μ)
    (hs : Integrable (weightedSquaredJet D h) μ)
    (he : Integrable (weightedError J u R D h) μ)
    (hBochner : (∫ x, paired J u R D h x ∂μ) = ∫ x, weightedCurvature h C x ∂μ) :
    (∫ x, weightedDivergenceSquare J R D h x ∂μ) ≤
      (∫ x, weightedCurvature h C x ∂μ) +
      (∫ x, weightedSquaredJet D h x ∂μ) + ∫ x, weightedError J u R D h x ∂μ := by
  have heq : weightedDivergenceSquare J R D h =
      paired J u R D h+weightedJet D h+weightedError J u R D h :=
    funext fun x => polarized_identity (J x) (u x) (R x) (D x) (h x)
  rw [heq]
  simp only [Pi.add_apply]
  have hA :
      (∫ x, paired J u R D h x+weightedJet D h x+weightedError J u R D h x ∂μ) =
      (∫ x, paired J u R D h x+weightedJet D h x ∂μ)+
        ∫ x, weightedError J u R D h x ∂μ := integral_add (hp.add hj) he
  have hB :
      (∫ x, paired J u R D h x+weightedJet D h x ∂μ) =
      (∫ x, paired J u R D h x ∂μ)+∫ x, weightedJet D h x ∂μ := integral_add hp hj
  rw [hA,hB,hBochner]
  have hJ : (∫ x, weightedJet D h x ∂μ) ≤ ∫ x, weightedSquaredJet D h x ∂μ := by
    apply integral_mono_ae hj hs
    filter_upwards [h₀] with x hx
    exact mul_le_mul_of_nonneg_left (crossJet_le_square (D x)) hx
  linarith

end Integral

end
end ColdStartV13.VisitAdjointAlgebra
