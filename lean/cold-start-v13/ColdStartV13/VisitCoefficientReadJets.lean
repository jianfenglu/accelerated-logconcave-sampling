import ColdStartV13.VisitFullArraySpareDerivative
import ColdStartV13.VisitArrayConditioning
/-! §6.2 one-coefficient calculation. The actual normalized read of the full
array determines z and Q at fixed X; moving orthogonally to that read leaves
every Q column unchanged, not merely bounded. -/
namespace ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitArrayConditioning ColdStartV13.RetainedWarmLikelihood
open MeasureTheory Finset Filter
open scoped Topology ContDiff
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

def normalizedRead (β : ℝ) (e : Fin m→ℝ) : Y→L[ℝ]X :=
  β⁻¹ • (lift e).adjoint

def z (μ : Measure X) (β : ℝ) (x : X) : X :=
  β⁻¹ • ((InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (ell μ β) x))

def Q (μ : Measure X) (β : ℝ) (x : X) : X→L[ℝ]X :=
  β⁻¹ • fderiv ℝ (z μ β) x

theorem z_test (μ : Measure X) (β : ℝ) (x u : X) :
    inner ℝ (z μ β x) u = fderiv ℝ (ell μ β) x u/β := by
  rw [z,real_inner_smul_left,InnerProductSpace.toDual_symm_apply]
  ring

theorem z_C1 (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1) :
    ContDiff ℝ 1 (z μ β) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (ell μ β)) :=
    (ell_contDiff μ hβ).fderiv_right (by norm_num)
  exact ((InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp h).const_smul _

theorem array_z_derivative (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β^2<1) (e : Fin m→ℝ) (y v : Y) :
    fderiv ℝ (fun a => z μ β (normalizedRead β e a)) y v =
      Q μ β (normalizedRead β e y) ((lift e).adjoint v) := by
  have h := ((z_C1 μ hβ).differentiable one_ne_zero (normalizedRead β e y)).hasFDerivAt.comp
    y (normalizedRead β e).hasFDerivAt
  rw [show fderiv ℝ (fun a => z μ β (normalizedRead β e a)) y = _ from h.fderiv]
  simp [Q,normalizedRead]

theorem velocity_spatial_derivative (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β^2<1) (e h : Fin m→ℝ) (y v : Y) :
    fderiv ℝ (fun a => lift h (z μ β (normalizedRead β e a))) y v =
      lift h (Q μ β (normalizedRead β e y) ((lift e).adjoint v)) := by
  have hinner : DifferentiableAt ℝ (fun a => z μ β (normalizedRead β e a)) y :=
    ((z_C1 μ hβ).differentiable one_ne_zero _).comp y (normalizedRead β e).differentiableAt
  have hh := (lift (d:=d) h).hasFDerivAt.comp y hinner.hasFDerivAt
  rw [show fderiv ℝ (fun a => lift h (z μ β (normalizedRead β e a))) y = _ from hh.fderiv,
    ContinuousLinearMap.comp_apply,array_z_derivative μ hβ e]

theorem m_perp_dot {g : ℝ→Fin m→ℝ} (h : Fin m→ℝ) {t β : ℝ}
    (hg : ∀ i, HasDerivAt (fun s => g s i) (h i) t)
    (hn : ∀ᶠ s in 𝓝 t, (∑ i, g s i^2) = β^2) : (∑ i, g t i*h i)=0 := by
  have hsum := HasDerivAt.fun_sum (u:=univ) (fun i _ => (hg i).pow 2)
  have he : HasDerivAt (fun s => ∑ i, g s i^2) 0 t :=
    (hasDerivAt_const t (β^2)).congr_of_eventuallyEq hn
  have hzero := hsum.unique he
  simp only [pow_one, Nat.cast_ofNat, Nat.reduceSub, mul_assoc, ← mul_sum] at hzero
  linarith

theorem orthogonal_lift (e h : Fin m→ℝ) (hh : (∑ i, e i*h i)=0) (v : X) :
    (lift e).adjoint (lift h v) = 0 := by
  ext i
  rw [adjoint_apply_coord]
  simp only [lift_apply]
  calc
    _ = (∑ j, e j*h j)*v i := by rw [sum_mul]; exact sum_congr rfl (fun j _ => (mul_assoc ..).symm)
    _ = _ := by rw [hh,zero_mul]; rfl

theorem orthogonal_Q_constant (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ)
    (hh : (∑ i, e i*h i)=0) (y : Y) (v : X) (t : ℝ) :
    Q μ β (normalizedRead β e (y+t • lift h v)) = Q μ β (normalizedRead β e y) := by
  have he : normalizedRead β e (lift h v) = 0 := by
    simp [normalizedRead,orthogonal_lift e h hh v]
  rw [map_add,map_smul,he,smul_zero,add_zero]

/-- Exact zero directional variation of the full Hessian operator, at any
precision and at every point along a C¹ path of constant coefficient norm. -/
theorem actual_orthogonal_Q_derivative (μ : Measure X) {β t : ℝ} (e : ℝ→Fin m→ℝ)
    (h : Fin m→ℝ) (hg : ∀ i, HasDerivAt (fun s => e s i) (h i) t)
    (hn : ∀ᶠ s in 𝓝 t, (∑ i, e s i^2) = β^2) (y : Y) (v : X) :
    HasDerivAt (fun r : ℝ => Q μ β (normalizedRead β (e t) (y+r • lift h v))) 0 0 := by
  have he : (fun r : ℝ => Q μ β (normalizedRead β (e t) (y+r • lift h v))) =
      fun _ : ℝ => Q μ β (normalizedRead β (e t) y) :=
    funext (orthogonal_Q_constant μ β (e t) h (m_perp_dot h hg hn) y v)
  rw [he]
  exact hasDerivAt_const _ _
end
end ColdStartV13.VisitCoefficientReadJets
#print axioms ColdStartV13.VisitCoefficientReadJets.z_test
#print axioms ColdStartV13.VisitCoefficientReadJets.array_z_derivative
#print axioms ColdStartV13.VisitCoefficientReadJets.velocity_spatial_derivative
#print axioms ColdStartV13.VisitCoefficientReadJets.actual_orthogonal_Q_derivative
