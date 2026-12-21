import ColdStartV13.VisitFejerSineSeries
namespace ColdStartV13.VisitFejerCosSeries
open Set MeasureTheory Real Topology Filter
open scoped Topology
open ColdStartV13.Quadrature ColdStartV13.VisitFejerSineSeries
noncomputable section
set_option maxHeartbeats 1000000
local instance : Fact (0<Real.pi) := ⟨Real.pi_pos⟩
theorem summable_amp : Summable amp := by
  apply summable_of_sum_range_le (c:=1) (fun n=>(amp_pos n).le)
  intro n; rw [sum_amp]; have h : (0:ℝ)<(order n:ℝ)-1 := by
    rw [cast_order]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact sub_le_self _ (one_div_nonneg.mpr h.le)
theorem norm_succ (j : ℕ) : ‖fourierCoeff f ((j+1:ℕ):ℤ)‖=amp j/2 := by
  rw [coeff,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_one]
  push_cast
  have h : (0:ℝ)≤4*((j:ℝ)+1)^2-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  rw [show 1-4*((j:ℝ)+1)^2=-(4*((j:ℝ)+1)^2-1) from by ring,abs_neg,abs_of_nonneg h,amp]
  ring
theorem summable_coeff : Summable (fourierCoeff f) := by
  apply Summable.of_norm
  apply Summable.of_nat_of_neg
  · apply (summable_nat_add_iff 1).mp
    exact (summable_amp.div_const 2).congr (fun j=>(norm_succ j).symm)
  · apply (summable_nat_add_iff 1).mp
    refine (summable_amp.div_const 2).congr (fun j=>?_ )
    have h : fourierCoeff f (-((j+1:ℕ):ℤ))=fourierCoeff f ((j+1:ℕ):ℤ) := by
      rw [coeff,coeff,Int.cast_neg]; push_cast; ring
    rw [h,norm_succ]
theorem identity (x : ℝ) (hx : x∈Ico (0:ℝ) π) :
    π/2*sin x = 1-∑'n : ℕ,amp n*cos (2*(n+1:ℝ)*x) := by
  let A := fun k : ℤ=>(fourierCoeff f k • fourier k (x:AddCircle π)).re
  have hs : HasSum A (π/2*sin x) := by
    have h := Complex.reCLM.hasSum (has_pointwise_sum_fourier_series_of_summable summable_coeff (x:AddCircle π))
    change HasSum A (f (x:AddCircle π)).re at h
    rwa [f_at x hx,Complex.ofReal_re] at h
  have he (k : ℤ) : A k= (1/(1-4*(k:ℝ)^2))*cos (2*(k:ℝ)*x) := by
    let c : ℝ := 1/(1-4*(k:ℝ)^2)
    let u : ℝ := 2*(k:ℝ)*x
    unfold A; rw [coeff,exponential]
    change ((c:ℂ)*((cos u:ℝ)+Complex.I*(sin u:ℝ))).re=c*cos u
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  classical
  have hEven : Function.Even A := by
    intro k; rw [he,he,Int.cast_neg,Even.neg_pow (by decide : Even 2),
      show 2 * -(k:ℝ)*x = -(2*(k:ℝ)*x) from by ring,cos_neg]
  have h0 : A 0=1 := by rw [he]; simp
  have hpos (j : ℕ) : A ((j+1:ℕ):ℤ)=-(1/2)* (amp j*cos (2*(j+1:ℝ)*x)) := by
    rw [he,amp]; push_cast
    have heq : (1:ℝ)-4*((j:ℝ)+1)^2=-(4*((j:ℝ)+1)^2-1) := by ring
    rw [heq,div_neg]
    ring
  rw [← hs.tsum_eq,tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hs.summable,h0]
  rw [tsum_pnat_eq_tsum_succ (f:=fun n : ℕ=>A (n:ℤ))]
  simp_rw [hpos]
  rw [tsum_mul_left]
  ring
end
end ColdStartV13.VisitFejerCosSeries
#print axioms ColdStartV13.VisitFejerCosSeries.identity
