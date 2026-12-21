import ColdStartV13.VisitCoefficientMixedCosts
import ColdStartV13.VisitCoefficientActualMatrixCharges
/-! Homogeneity of every term in a scheduled mark Hessian and the scalar
speed factor in the two mixed Bochner costs. -/
namespace ColdStartV13.VisitCoefficientMarkScaling
open Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ForceMixing ColdStartV13.V13PosteriorForce ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ClockActualAxisWeightedWitness
open ColdStartV13.VisitCoefficientMatrixTests ColdStartV13.VisitCoefficientMixedCosts
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "W" => V I
local notation "X" => V J
local notation "Op" => W→L[ℝ]W
local notation "N" => Fin (Module.finrank ℝ X)

def homogeneous {ι : Type*} (H : (ι→ℝ)→ℝ) := ∀ c w,H (fun i=>c*w i)=c^2*H w

omit [DecidableEq I] in
theorem heat_hom (μ : Measure W) (a r : ℝ) (x : W) :
    homogeneous (fun v => smoothHessian μ r x (WithLp.toLp 2 v) (WithLp.toLp 2 v)/a) := by
  intro c w
  have he : (WithLp.toLp 2 (fun i=>c*w i) : W)=c • WithLp.toLp 2 w := rfl
  dsimp only
  rw [he]
  simp [smoothHessian,map_smul,smul_apply,smul_eq_mul,pow_two,mul_div_assoc,mul_assoc]

omit [DecidableEq I] in
theorem axis_hom {U : W→ℝ} (a r s : ℝ) (S : (W×W)→ℝ→W) (x w : W) :
    homogeneous (actualAxisQuadratic (U:=U) a r s S x w) := by
  intro c v
  have he : (WithLp.toLp 2 (fun i=>c*v i) : W)=c • WithLp.toLp 2 v := rfl
  unfold actualAxisQuadratic
  simp only [he,observationHessian,map_smul,smul_apply,smul_eq_mul]
  simp_rw [mul_div_assoc,←mul_assoc c c,←pow_two]
  rw [integral_const_mul]

theorem sum_hom {A I : Type*} [Fintype A] (G : A→(I→ℝ)→ℝ) (hG : ∀ j,homogeneous (G j)) :
    homogeneous (fun v => ∑ j,G j v) := by
  intro c w
  dsimp only
  rw [mul_sum];exact sum_congr rfl (fun j _ => hG j c w)

theorem block_hom {B I : Type} [Fintype B] (G : (I→ℝ)→ℝ) (hG : homogeneous G) :
    homogeneous (blockReference (B:=B) G) := by
  intro c w
  unfold blockReference
  rw [mul_sum];apply sum_congr rfl;intro i _
  exact hG c (fun j=>w (i,j))

theorem sqrt_hom {I : Type*} (G : (I→ℝ)→ℝ) (hG : homogeneous G) (c : ℝ) (v : I→ℝ) :
    Real.sqrt (G (fun i=>c*v i)) = |c| *Real.sqrt (G v) := by
  rw [hG,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem scaled_price (F : W→Op) (x : W) (A : X→L[ℝ]W) (z : X) (Q : X→L[ℝ]X)
    (L χ u v : ℝ) (hL : 0≤L) (hA : ‖A‖≤1) (hu : u^2≤χ^2) (hv : v^2≤1)
    (G : (I→ℝ)→ℝ) (hG : ∀ c (w : W), G (c • w)=|c| *G w) (p t : ℝ)
    (h0 : Bound (b0 F x) G p t) (h1 : Bound (b1 F x) G p t) (h2 : Bound (b2 F x) G p t) :
    evaluate F x (u • A) (v • A) z Q L χ ≤
      4*t^2*(L+3)*χ^2* ((G (A z))^2+∑ k : N,(G (A (Q (stdOrthonormalBasis ℝ X k))))^2) := by
  let c := stdOrthonormalBasis ℝ X
  let S := ∑ k : N,(G (A (Q (c k))))^2
  have hS : 0≤S := sum_nonneg (fun _ _ => sq_nonneg _)
  have hAc : ‖A‖^2≤1 := by nlinarith [norm_nonneg A, mul_nonneg (sub_nonneg.mpr hA) (add_nonneg (norm_nonneg A) zero_le_one)]
  have hU (r : ℝ) : ‖r • A‖^2≤r^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) hAc
  have h := pointwise_price F x (u • A) (v • A) z Q L χ hL G p t h0 h1 h2
  have hsc (r : ℝ) (w : X) : G ((r • A) w)^2 = r^2*(G (A w))^2 := by
    rw [smul_apply]
    change G (r • (A w).ofLp)^2 = _
    rw [hG r (A w),mul_pow,sq_abs]
  have hs (r : ℝ) : (∑ k : N,4*t^2*(G ((r • A) (Q (c k))))^2)=4*t^2*r^2*S := by
    simp only [hsc,S,mul_assoc,←mul_sum]
  change _ ≤ (L+2)*(4*t^2*(G ((u • A) z))^2)+
    2*‖v • A‖^2*(∑ k : N,4*t^2*(G ((u • A) (Q (c k))))^2)+
    (L*χ^2+‖u • A‖^2)*(∑ k : N,4*t^2*(G ((v • A) (Q (c k))))^2) at h
  rw [hsc,hs,hs] at h
  have a1 : (L+2)*(4*t^2*(u^2*(G (A z))^2)) ≤ (L+2)*(4*t^2*(χ^2*(G (A z))^2)) := by gcongr
  have a2 : 2*‖v • A‖^2*(4*t^2*u^2*S) ≤ 2*1*(4*t^2*χ^2*S) := by
    gcongr
    exact (hU v).trans hv
  have a3 : (L*χ^2+‖u • A‖^2)*(4*t^2*v^2*S) ≤ (L*χ^2+χ^2)*(4*t^2*1*S) := by
    exact mul_le_mul (add_le_add le_rfl ((hU u).trans hu))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hS)
      (by positivity) (by positivity)
  change _ ≤ 4*t^2*(L+3)*χ^2*((G (A z))^2+S)
  have h4 := (add_le_add (add_le_add a1 a2) a3)
  nlinarith only [h,h4,mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg χ)) (sq_nonneg (G (A z)))]
end
end ColdStartV13.VisitCoefficientMarkScaling
#print axioms ColdStartV13.VisitCoefficientMarkScaling.axis_hom
#print axioms ColdStartV13.VisitCoefficientMarkScaling.scaled_price
