import ColdStartV13.V0903TimeWindow
import Mathlib.Analysis.Calculus.MeanValue

namespace ColdStartV13.V0903TimeLocalTail
open Real Set Filter
open scoped Topology
noncomputable section
variable {A : Type*} [NormedAddCommGroup A]

/-- Local domination survives quadratic variation of the log likelihood.
This is used before integrating out both old Gaussian noise coordinates:
pointwise finiteness of entropy at each time alone cannot justify this step. -/
theorem actual (f : ℝ→A→ℝ) (s : ℝ) {B b K : ℝ} (hB : 0<B) (hb : 0<b) (hK : 0≤K)
    (hbase : ∀z,f s z≤B*exp (-b*‖z‖^2))
    (h : ∀ᶠ t in 𝓝 s, ∀z, 0<f t z ∧ DifferentiableAt ℝ (fun u=>log (f u z)) t ∧
      |deriv (fun u=>log (f u z)) t|≤K*(1+‖z‖)^2) :
    ∃ B'>0, ∀ᶠ t in 𝓝 s, ∀ z,
      f t z≤B'*exp (-(b/2)*‖z‖^2) ∧
      |deriv (fun u=>f u z) t|≤K*(1+‖z‖)^2*(B'*exp (-(b/2)*‖z‖^2)) := by
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhds_iff.mp h
  let ε := min δ ((b/4)/(K+1))
  have hε : 0<ε := lt_min hδ (div_pos (by positivity) (by linarith))
  have hε₁ : ε≤δ := min_le_left .. 
  have hε₂ : ε*(K+1)≤b/4 := (le_div_iff₀ (by linarith : 0<K+1)).mp (min_le_right ..)
  let U := Metric.ball s ε
  have hU : U∈𝓝 s := Metric.ball_mem_nhds _ hε
  have half (u : ℝ) (hu : u∈U) : ∀z,0<f u z ∧ DifferentiableAt ℝ (fun t=>log (f t z)) u ∧
      |deriv (fun t=>log (f t z)) u|≤K*(1+‖z‖)^2 :=
    hgood (Metric.ball_subset_ball hε₁ hu)
  refine ⟨B*exp (b/2),mul_pos hB (exp_pos _),?_⟩
  filter_upwards [hU] with t ht
  intro z
  let l := fun t=>log (f t z)
  have hs : s∈U := Metric.mem_ball_self hε
  have sl := (half s hs z).1
  have tl := (half t ht z).1
  have H := (convex_ball s ε).norm_image_sub_le_of_norm_deriv_le
    (f:=l) (fun u hu=>(half u hu z).2.1)
    (fun u hu=>by simpa only [Real.norm_eq_abs] using (half u hu z).2.2) hs ht
  have hdist : ‖t-s‖≤ε := (dist_eq_norm t s ▸ ht : ‖t-s‖<ε).le
  have hT : K*‖t-s‖≤b/4 :=
    (mul_le_mul_of_nonneg_left hdist hK).trans (by nlinarith [hε₂,mul_comm K ε])
  have hsq : (1+‖z‖)^2≤2+2*‖z‖^2 := by nlinarith [sq_nonneg (1-‖z‖)]
  have hlog : l t-l s≤b/2+(b/2)*‖z‖^2 := calc
    _ ≤ ‖l t-l s‖ := le_abs_self _
    _ ≤ _ := H
    _ = (K*‖t-s‖)*(1+‖z‖)^2 := by ring
    _ ≤ (b/4)*(2+2*‖z‖^2) := mul_le_mul hT hsq (sq_nonneg _) (by positivity)
    _ = _ := by ring
  have bound : f t z≤B*exp (b/2)*exp (-(b/2)*‖z‖^2) := calc
    f t z = f s z*exp (l t-l s) := by
      dsimp [l]; rw [exp_sub,exp_log tl,exp_log sl]; field_simp
    _ ≤ (B*exp (-b*‖z‖^2))*exp (b/2+(b/2)*‖z‖^2) :=
      mul_le_mul (hbase z) (exp_le_exp.mpr hlog) (exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc,←exp_add,mul_assoc,←exp_add]; congr 2; ring
  refine ⟨bound,?_⟩
  have heq : (fun u=>f u z) =ᶠ[𝓝 t] (fun u=>exp (l u)) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ht) (fun u hu=>(exp_log (half u hu z).1).symm)
  have dex := ((half t ht z).2.1.hasDerivAt.exp.congr_of_eventuallyEq heq).deriv
  rw [dex,show exp (log (f t z))=f t z from exp_log tl,abs_mul,abs_of_pos tl,mul_comm (f t z)]
  exact mul_le_mul (half t ht z).2.2 bound tl.le (mul_nonneg hK (sq_nonneg _))

/-- The matching lower Gaussian comparison needed by the logarithm of
the marginal. The denominator is never replaced by a pointwise constant. -/
theorem lower (f : ℝ→A→ℝ) (s : ℝ) {B b K : ℝ} (hB : 0<B) (hb : 0<b) (hK : 0≤K)
    (hbase : ∀z,B*exp (-b*‖z‖^2)≤f s z)
    (h : ∀ᶠ t in 𝓝 s,∀z,0<f t z ∧ DifferentiableAt ℝ (fun u=>log (f u z)) t ∧
      |deriv (fun u=>log (f u z)) t|≤K*(1+‖z‖)^2) :
    ∃ B'>0,∃ b'>0,∀ᶠ t in 𝓝 s,∀z,B'*exp (-b'*‖z‖^2)≤f t z := by
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhds_iff.mp h
  let ε := min δ 1
  have hε : 0<ε := lt_min hδ zero_lt_one
  let U := Metric.ball s ε
  have good (u : ℝ) (hu : u∈U) := hgood (Metric.ball_subset_ball (min_le_left δ 1) hu)
  refine ⟨B*exp (-2*K),mul_pos hB (exp_pos _),b+2*K,by linarith,?_⟩
  filter_upwards [Metric.ball_mem_nhds s hε] with t ht
  intro z
  have hs : s∈U := Metric.mem_ball_self hε
  let l := fun t=>log (f t z)
  have sl := (good s hs z).1
  have tl := (good t ht z).1
  have H := (convex_ball s ε).norm_image_sub_le_of_norm_deriv_le (f:=l)
    (fun u hu=>(good u hu z).2.1) (fun u hu=>by simpa only [Real.norm_eq_abs] using (good u hu z).2.2) ht hs
  have hdist : ‖s-t‖≤1 := by
    rw [norm_sub_rev]; exact (dist_eq_norm t s ▸ ht : ‖t-s‖<ε).le.trans (min_le_right ..)
  have hlog : -(2*K*(1+‖z‖^2))≤l t-l s := by
    have hu : K*(1+‖z‖)^2*‖s-t‖≤K*(1+‖z‖)^2 := mul_le_of_le_one_right (by positivity) hdist
    have sq : (1+‖z‖)^2≤2*(1+‖z‖^2) := by nlinarith [sq_nonneg (1-‖z‖)]
    linarith only [le_abs_self (l s-l t),Real.norm_eq_abs (l s-l t),H,hu,mul_le_mul_of_nonneg_left sq hK]
  calc
    B*exp (-2*K)*exp (-(b+2*K)*‖z‖^2) =
        (B*exp (-b*‖z‖^2))*exp (-(2*K*(1+‖z‖^2))) := by
      rw [mul_assoc,←exp_add,mul_assoc,←exp_add];congr 2;ring
    _ ≤ (f s z)*exp (l t-l s) := mul_le_mul (hbase z) (exp_le_exp.mpr hlog) (exp_pos _).le sl.le
    _ = f t z := by dsimp [l]; rw [exp_sub,exp_log tl,exp_log sl]; field_simp


end
end ColdStartV13.V0903TimeLocalTail
#print axioms ColdStartV13.V0903TimeLocalTail.actual
