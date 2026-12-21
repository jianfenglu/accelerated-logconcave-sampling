import ColdStartV13.VisitInitialArrayMarkPrices
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.ClockScheduledHstarPrice

/-! The quantitative Hessian of the actual initial chart on the full
raw array. Replacing only one isometric root does not multiply
the spatial derivative cost by the number of array entries. -/
namespace ColdStartV13.VisitGainTimeInitialFullHessianPrice
open Set ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitInitialArrayMarkPrices (inj proj mark chart_displacement)
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z) (z : S) :
    ‖fderiv ℝ (fderiv ℝ (rowEquiv R hR D)) z‖≤8*(14680064*C.q⁻¹^5*C.a) := by
  let P := proj R
  let I := inj R
  let M := mark C.frame C.p1 R t false
  have hRw := (R.norm_map_iff_adjoint_comp_self).2 hR
  have hRn : ‖R‖≤1 := opNorm_le_bound _ zero_le_one (fun x=>by rw [hRw,one_mul])
  have hRa : ‖R.adjoint‖≤1 := by rwa [adjoint.norm_map]
  have hIn : ‖I‖≤1 := by
    change ‖(inr ℝ X A).comp R‖≤1
    exact (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left hRn (norm_nonneg _)).trans
      (by simpa only [mul_one] using (norm_inr_le_one ℝ X A)))
  have hPn : ‖P‖≤1 := by
    change ‖(fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))‖≤1
    rw [opNorm_prod,Prod.norm_def]
    exact max_le (ContinuousLinearMap.norm_fst_le ℝ X A)
      ((opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ X A) (norm_nonneg _)).trans
          (by simpa only [mul_one] using hRa)))
  have hA : 90≤C.A := by have := C.hA; omega
  have hM := VisitInitialArrayMarkPrices.uniform hA C.k16 (show C.k=2^C.s from rfl) C.cut
    C.hk C.hU C.hsc C.hlip C.x₀ C.hmode R t ht false 2 (by norm_num) (by norm_num) z
  have hMk : ContDiff ℝ ω M ∧
      ‖iteratedFDeriv ℝ 2 M z‖≤‖I‖*((Nat.factorial 2 : ℝ)*(14680064*C.q⁻¹^5*C.a)*2^2*‖P‖^2) := hM
  have he : (rowEquiv R hR D : S→S) = fun y=>y+M y := by
    funext y
    have hy : rowEquiv R hR D y=chartT C.frame C.p1 R (t,y) := by
      change replaceRow R (fun x a=>D x a) y=
        replaceRow R (fun x a=>VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((2*t,x),a)) y
      have h : (fun x a=>D x a) =
          fun x a=>VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((2*t,x),a) := by
        funext x a
        exact (hD x a).trans (initial_is_b C.frame C.p1 t x a).symm
      exact congrArg (fun e : X→X→X=>replaceRow R e y) h
    exact hy.trans (chart_displacement C.frame C.p1 R t y)
  have hd : fderiv ℝ (rowEquiv R hR D : S→S) =
      fun y=>ContinuousLinearMap.id ℝ S+fderiv ℝ M y := by
    rw [he]
    funext y
    exact ((hasFDerivAt_id y).add ((hMk.1.differentiable (by simp) y).hasFDerivAt)).fderiv
  rw [hd,fderiv_const_add,←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  refine hMk.2.trans ?_
  have hCa := C.pars.1.le
  have hC : 0≤14680064*C.q⁻¹^5*C.a := by
    have := C.frame.q_pos.le
    positivity
  have hP₂ : ‖P‖^2≤1 := pow_le_one₀ (norm_nonneg _) hPn
  have hp : 0≤(2:ℝ)*(14680064*C.q⁻¹^5*C.a)*4 :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (by norm_num)
  have hFct : ((Nat.factorial 2 : ℕ) : ℝ)=2 := by norm_num [Nat.factorial]
  have hSq : (2:ℝ)^2=4 := by norm_num
  rw [hFct,hSq]
  calc
    _ ≤ (2:ℝ)*(14680064*C.q⁻¹^5*C.a)*4*‖P‖^2 :=
      mul_le_of_le_one_left (mul_nonneg hp (sq_nonneg _)) hIn
    _ ≤ (2:ℝ)*(14680064*C.q⁻¹^5*C.a)*4 := mul_le_of_le_one_right hp hP₂
    _ = 8*(14680064*C.q⁻¹^5*C.a) := by ring

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialFullHessianPrice
