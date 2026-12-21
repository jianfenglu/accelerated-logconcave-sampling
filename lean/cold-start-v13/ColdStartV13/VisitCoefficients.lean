import ColdStartV13.VisitValidity
import ColdStartV13.QuadratureTensor

/-!
# The actual local tensor rows, with their Euclidean coefficient bound

The three primitives are read out by integrating individual Chebyshev
modes. Their row bounds are Euclidean, not maximum-entry bounds.
-/

namespace ColdStartV13.VisitCoefficients

open Real Set MeasureTheory Finset
open Quadrature QuadratureTail QuadratureExact QuadratureReconstruct
open VisitShift VisitGrid VisitValidity Precision InitialRow QuadratureFit

noncomputable section

private theorem endpoint_range (n i : ℕ) : 0 ≤ endpointFactor n i ∧ endpointFactor n i ≤ 1 := by
  unfold endpointFactor
  split <;> norm_num

private theorem cont_mode (j : ℕ) : Continuous (mode j) :=
  (Polynomial.continuous _).comp (continuous_const.sub (continuous_const.mul continuous_id))

private theorem mode_of_angle (j : ℕ) (t : ℝ) :
    mode j (shiftedNode t) = Real.cos ((j:ℝ)*t) := by
  rw [mode, shiftedNode, show 1-2*((1-Real.cos t)/2) = Real.cos t by ring,
    Polynomial.Chebyshev.T_real_cos]
  norm_cast

theorem mid_slope (j : ℕ) : |modeSlope j (1/2)| ≤ 2*(j:ℝ) := by
  have hx : shiftedNode (π/2) = 1/2 := by simp [shiftedNode, cos_pi_div_two]
  have h := (mode_hasDerivAt j (shiftedNode (π/2))).comp _ (shiftedNode_hasDerivAt (π/2))
  have h' := ((hasDerivAt_id (π/2)).const_mul (j:ℝ)).cos
  simp only [Function.comp_def, mode_of_angle, hx, sin_pi_div_two] at h
  have he : modeSlope j (1/2)*(1/2) = -sin ((j:ℝ)*(π/2))*j := by
    exact h.unique (by simpa using h')
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 1/2)).mp
  rw [mul_comm (1/2 : ℝ) |modeSlope j (1/2)|,
    show |modeSlope j (1/2)| * (1/2) = |modeSlope j (1/2)*(1/2)| by rw [abs_mul]; norm_num,
    he, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
  calc
    _ ≤ 1*(j:ℝ) := mul_le_mul_of_nonneg_right (abs_sin_le_one _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Actual DCT-I readout coefficient before any data-dependent sampling. -/
def datumWeight (n : ℕ) (read : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), read j * ((2*endpointFactor n j/(n:ℝ)) *
    (endpointFactor n i * cos ((j:ℝ)*angle n i)))

theorem gridRead_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (read : ℕ → ℝ) (f : ℝ → E) :
    QuadratureTensor.gridRead n read f =
    ∑ i ∈ range (n+1), datumWeight n read i • f (node n i) := by
  simp only [QuadratureTensor.gridRead, datumWeight, smul_sum, smul_smul, sum_smul]
  exact sum_comm

private theorem discrete_gram (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
    trapezoid n (fun i => (∑ j ∈ range (n+1), a j * cos ((j:ℝ)*angle n i))^2) =
      ∑ j ∈ range (n+1), (a j)^2 * (if j=0 ∨ j=n then (n:ℝ) else (n:ℝ)/2) := by
  classical
  unfold trapezoid
  simp_rw [pow_two, sum_mul_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  rw [sum_eq_single j]
  · change ∑ i ∈ range (n+1),
      endpointFactor n i * (a j * cos ((j:ℝ)*angle n i) * (a j * cos ((j:ℝ)*angle n i))) = _
    simp_rw [show ∀ i : ℕ, endpointFactor n i *
      (a j * cos ((j:ℝ)*angle n i) * (a j * cos ((j:ℝ)*angle n i))) =
      (a j*a j)*(endpointFactor n i * cos ((j:ℝ)*angle n i)^2) from fun _ => by ring]
    rw [← mul_sum]
    exact congrArg (fun x : ℝ => a j*a j*x)
      (cos_mode_norm_sq hn (by have := mem_range.mp hj; omega))
  · intro k hk hkj
    simp_rw [show ∀ i : ℕ, endpointFactor n i *
      (a j * cos ((j:ℝ)*angle n i) * (a k * cos ((k:ℝ)*angle n i))) =
      (a j*a k)*(endpointFactor n i * (cos ((j:ℝ)*angle n i)*cos ((k:ℝ)*angle n i))) from fun _ => by ring]
    rw [← mul_sum]
    change a j*a k*trapezoid n (fun i => cos ((j:ℝ)*angle n i)*cos ((k:ℝ)*angle n i)) = 0
    rw [cos_mode_ortho (by have := mem_range.mp hj; omega)
      (by have := mem_range.mp hk; omega) hkj.symm, mul_zero]
  · simp [hj]

theorem datum_sqSum (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
    ∑ i ∈ range (n+1), (datumWeight n a i)^2 ≤
      (2/(n:ℝ)) * ∑ j ∈ range (n+1), (a j)^2 := by
  let b := fun (j : ℕ) => a j * (2*endpointFactor n j/(n:ℝ))
  have he (i : ℕ) : datumWeight n a i =
      endpointFactor n i * ∑ j ∈ range (n+1), b j * cos ((j:ℝ)*angle n i) := by
    rw [datumWeight, mul_sum]
    apply sum_congr rfl fun _ _ => by unfold b; ring
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ trapezoid n (fun i => (∑ j ∈ range (n+1), b j * cos ((j:ℝ)*angle n i))^2) := by
      unfold trapezoid
      apply sum_le_sum fun i _ => ?_
      rw [he, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(endpoint_range n i).1,
        (endpoint_range n i).2]) (sq_nonneg _)
    _ ≤ _ := by
      rw [discrete_gram n hn, mul_sum]
      apply sum_le_sum fun j _ => ?_
      unfold b endpointFactor
      split <;> field_simp [hnR.ne'] <;> nlinarith [sq_nonneg (a j)]

private theorem continuous_gram (n : ℕ) (a : ℕ → ℝ) :
    (∫ t in (0:ℝ)..π, (∑ j ∈ range (n+1), a j * cos ((j:ℝ)*t))^2) =
      ∑ j ∈ range (n+1), (a j)^2 * (if j=0 then π else π/2) := by
  have hc (j : ℕ) : Continuous (fun t : ℝ => a j*cos ((j:ℝ)*t)) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _
  simp_rw [pow_two, sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j t => ∑ k ∈ range (n+1), a j*cos ((j:ℝ)*t)*(a k*cos ((k:ℝ)*t)))
    (fun j _ => (continuous_finsetSum _ (fun k _ => (hc j).mul (hc k))).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_finsetSum
    (f := fun k t => a j*cos ((j:ℝ)*t)*(a k*cos ((k:ℝ)*t)))
    (fun k _ => ((hc j).mul (hc k)).intervalIntegrable _ _)]
  rw [sum_eq_single j]
  · simp_rw [show ∀ t : ℝ, a j*cos ((j:ℝ)*t)*(a j*cos ((j:ℝ)*t)) =
      (a j*a j)*(cos ((j:ℝ)*t)*cos ((j:ℝ)*t)) from fun _ => by ring]
    rw [intervalIntegral.integral_const_mul, cosine_gram, ite_eq_left rfl]
  · intro k _ hne
    simp_rw [show ∀ t : ℝ, a j*cos ((j:ℝ)*t)*(a k*cos ((k:ℝ)*t)) =
      (a j*a k)*(cos ((j:ℝ)*t)*cos ((k:ℝ)*t)) from fun _ => by ring]
    rw [intervalIntegral.integral_const_mul, cosine_gram, ite_eq_right hne.symm, mul_zero]
  · simp [hj]

private theorem modes_integral_sq_le (n : ℕ) (a : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, (∑ j ∈ range (n+1), a j * mode j x)^2) ≤
      2*∑ j ∈ range (n+1), (a j)^2 := by
  let P := fun x : ℝ => ∑ j ∈ range (n+1), a j * mode j x
  have hc : Continuous (P ^ 2) :=
    (continuous_finsetSum _ fun j _ => (cont_mode j).const_mul (a j)).pow 2
  have ho (t : ℝ) : P (shiftedNode t) = ∑ j ∈ range (n+1), a j * cos ((j:ℝ)*t) := by
    simp only [P, mode_of_angle]
  change (∫ x in (0:ℝ)..1, P x ^ 2) ≤ _
  have ht := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π) (g:= P^2)
    (fun t _ => shiftedNode_hasDerivAt t) (continuous_sin.div_const 2).continuousOn hc
  simp only [shiftedNode, cos_zero, cos_pi, sub_self, zero_div] at ht
  rw [show (1 - -1)/2 = (1:ℝ) by norm_num] at ht
  change (∫ t in (0:ℝ)..π, P (shiftedNode t)^2 * (sin t/2)) = (∫ x in (0:ℝ)..1, P x^2) at ht
  rw [← ht]
  calc
    _ ≤ ∫ t in (0:ℝ)..π, P (shiftedNode t)^2 * (1/2) := by
      have hh := (hc.comp continuous_shiftedNode)
      refine intervalIntegral.integral_mono_on pi_pos.le
        ((hh.mul (continuous_sin.div_const 2)).intervalIntegrable _ _)
        ((hh.mul continuous_const).intervalIntegrable _ _) (fun t _ => ?_)
      exact mul_le_mul_of_nonneg_left (by linarith [sin_le_one t]) (sq_nonneg _)
    _ ≤ _ := by
      simp_rw [ho]
      rw [intervalIntegral.integral_mul_const, continuous_gram]
      rw [sum_mul, mul_sum]
      apply sum_le_sum fun j _ => ?_
      split <;> nlinarith [Real.pi_le_four, Real.pi_pos, sq_nonneg (a j)]


def moments (w : ℝ → ℝ) (v : ℝ) (j : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..v, w x * mode j x

theorem moments_sqSum (n : ℕ) {v B : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    {w : ℝ → ℝ} (hw : Continuous w) (hbound : ∀ x ∈ Icc (0:ℝ) 1, |w x| ≤ B) :
    ∑ j ∈ range (n+1), (moments w v j)^2 ≤ 2*B^2 := by
  let a := moments w v
  let P := fun x : ℝ => ∑ j ∈ range (n+1), a j * mode j x
  have hP : Continuous P := continuous_finsetSum _ fun j _ => (cont_mode j).const_mul (a j)
  have h1 : (∫ x in (0:ℝ)..v, w x * P x) = ∑ j ∈ range (n+1), (a j)^2 := by
    simp only [P, mul_sum]
    simp_rw [show ∀ (x : ℝ) (j : ℕ), w x * (a j * mode j x) = a j * (w x*mode j x)
      from fun _ _ => by ring]
    rw [intervalIntegral.integral_finsetSum (f := fun j x => a j * (w x*mode j x))
      (fun j _ => ((hw.mul (cont_mode j)).const_mul (a j)).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul]
    change (∑ j ∈ range (n+1), a j*a j) = _
    simp_rw [← pow_two]
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbound 0 (by constructor <;> norm_num))
  have h2 : (∫ x in (0:ℝ)..v, w x * P x) ≤ ∫ x in (0:ℝ)..v, B^2 + P x^2*(1/4) := by
    refine intervalIntegral.integral_mono_on hv.1 ((hw.mul hP).intervalIntegrable _ _)
      ((continuous_const.add ((hP.pow 2).mul continuous_const)).intervalIntegrable _ _) ?_
    intro x hx
    have h := (sq_le_sq₀ (abs_nonneg (w x)) hB).mpr (hbound x ⟨hx.1, hx.2.trans hv.2⟩)
    rw [sq_abs] at h
    nlinarith [sq_nonneg (w x - P x/2)]
  have h3 : (∫ x in (0:ℝ)..v, P x^2) ≤ 2*∑ j ∈ range (n+1), (a j)^2 :=
    (intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
      (Filter.Eventually.of_forall (fun x => sq_nonneg (P x)))
      ((hP.pow 2).intervalIntegrable _ _)).trans (modes_integral_sq_le n a)
  rw [intervalIntegral.integral_add (f:=fun _ => B^2) (g:=fun x => P x^2*(1/4))
    (continuous_const.intervalIntegrable _ _)
    (((hP.pow 2).mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const] at h2
  simp only [sub_zero, smul_eq_mul] at h2
  rw [h1] at h2
  nlinarith [mul_le_of_le_one_left (sq_nonneg B) hv.2]

abbrev Index (n : ℕ) := Fin (n+1)

def readRow (n : ℕ) (read : ℕ → ℝ) (i : Index n) : ℝ := datumWeight n read i

theorem readRow_sq (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
    normRow (readRow n a)^2 ≤ (2/(n:ℝ))*∑ j ∈ range (n+1), (a j)^2 := by
  rw [normRow_sq]
  exact (Fin.sum_univ_eq_sum_range (fun i => (datumWeight n a i)^2) _).le.trans
    (datum_sqSum n hn a)

def value (n : ℕ) (v : ℝ) := readRow n (fun j => mode j v)
def slopeMid (n : ℕ) := readRow n (fun j => modeSlope j (1/2))
def integ (n : ℕ) (w : ℝ → ℝ) (v : ℝ) := readRow n (moments w v)

theorem value_bound (n : ℕ) (hn : 0 < n) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    normRow (value n v) ≤ 2 := by
  apply (sq_le_sq₀ (normRow_nn _) (by norm_num)).mp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (readRow_sq _ hn _).trans
  have hs : (∑ j ∈ range (n+1), (mode j v)^2) ≤ (n:ℝ)+1 := by
    calc
      _ ≤ ∑ _j ∈ range (n+1), (1:ℝ) := sum_le_sum fun j _ => by
        rw [← sq_abs]
        simpa using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (abs_mode_le_one j hv)
      _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2/(n:ℝ))).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem slopeMid_bound (n : ℕ) (hn : 0 < n) :
    normRow (slopeMid n) ≤ 4*(n:ℝ) := by
  apply (sq_le_sq₀ (normRow_nn _) (by positivity)).mp
  apply (readRow_sq _ hn _).trans
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (∑ j ∈ range (n+1), (modeSlope j (1/2))^2) ≤ ((n:ℝ)+1)*(2*n)^2 := by
    calc
      _ ≤ ∑ _j ∈ range (n+1), (2*(n:ℝ))^2 := sum_le_sum fun j hj => by
        rw [← sq_abs]
        have hj' : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
          ((mid_slope j).trans (by linarith))
      _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2/(n:ℝ))).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (n:ℝ), mul_nonneg (sq_nonneg (n:ℝ)) (by linarith : 0 ≤ (n:ℝ)-1)]

theorem integ_bound (n : ℕ) (hn : 0 < n) {v B : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    {w : ℝ → ℝ} (hw : Continuous w) (hbound : ∀ x ∈ Icc (0:ℝ) 1, |w x| ≤ B)
    (hB : 0 ≤ B) : normRow (integ n w v) ≤ 2*B/√(n:ℝ) := by
  apply (sq_le_sq₀ (normRow_nn _) (by positivity)).mp
  apply (readRow_sq _ hn _).trans
  apply (mul_le_mul_of_nonneg_left (moments_sqSum n hv hw hbound) (by positivity : 0 ≤ 2/(n:ℝ))).trans
  rw [div_pow, sq_sqrt (by positivity : (0:ℝ) ≤ n)]
  ring_nf
  rfl

def gradeWeight (p : ℕ) (R x : ℝ) : ℝ :=
  (2^p:ℕ) * alpha p R * (1 - alpha p R * x)^(2^p-1)

theorem grade_deriv (p : ℕ) (R x : ℝ) : HasDerivAt (time p R) (gradeWeight p R x) x := by
  have h := (((hasDerivAt_id x).const_mul (alpha p R)).const_sub 1).pow (2^p)
  convert h.const_sub 1 using 1
  · rfl
  · simp only [gradeWeight, id_eq]
    ring

theorem grade_cont (p : ℕ) (R : ℝ) : Continuous (gradeWeight p R) :=
  continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow _)

theorem grade_bound {p : ℕ} {R x L : ℝ} (hα : (2^p:ℕ) * alpha p R ≤ L)
    (hx : x ∈ Icc (0:ℝ) 1) : |gradeWeight p R x| ≤ L := by
  have h := alpha_bounds p R
  have hh : 0 ≤ 1-alpha p R*x ∧ 1-alpha p R*x ≤ 1 := by
    constructor
    · linarith [mul_le_of_le_one_right h.1 hx.2, h.2]
    · linarith [mul_nonneg h.1 hx.1]
  have hb : 0 ≤ (2^p : ℕ) * alpha p R := mul_nonneg (by positivity) h.1
  rw [gradeWeight, abs_of_nonneg (mul_nonneg hb (pow_nonneg hh.1 _))]
  exact (mul_le_of_le_one_right hb (pow_le_one₀ hh.1 hh.2)).trans hα

theorem alpha_budget {p l : ℕ} {R : ℝ} (h : ((2:ℝ)^l)⁻¹ ≤ 1-endpoint R) :
    (2^p:ℕ) * alpha p R ≤ (l:ℝ) := by
  let M := 2^p
  have hm : (0:ℝ) < M := by positivity
  have hnonneg : 0 ≤ 1-endpoint R := sub_nonneg.mpr (endpoint_le_one R)
  change (M:ℝ) * alpha p R ≤ _
  by_cases hMl : M ≤ l
  · exact (mul_le_of_le_one_right hm.le (alpha_bounds p R).2).trans (by exact_mod_cast hMl)
  have hMl' : (l:ℝ) ≤ M := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hMl))
  have hq : 0 ≤ 1-(l:ℝ)/M := sub_nonneg.mpr ((div_le_one hm).mpr hMl')
  have hpow : (1-(l:ℝ)/M)^M ≤ 1-endpoint R := by
    calc
      _ ≤ (Real.exp (-(l:ℝ)/M))^M := pow_le_pow_left₀ hq
        (by convert Real.add_one_le_exp (-(l:ℝ)/M) using 1; ring) _
      _ = Real.exp (-(l:ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      _ ≤ ((2:ℝ)^l)⁻¹ := by
        rw [Real.exp_neg, ← mul_one (l:ℝ), Real.exp_nat_mul]
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := h
  have hs : 1-(l:ℝ)/M ≤ root p (1-endpoint R) := by
    apply (pow_le_pow_iff_left₀ hq (root_nn p hnonneg) (by positivity : M ≠ 0)).mp
    rw [root_pow p hnonneg]
    exact hpow
  unfold alpha
  have hs' : 1-root p (1-endpoint R) ≤ (l:ℝ)/M := by linarith
  exact (mul_le_mul_of_nonneg_left hs' hm.le).trans_eq (mul_div_cancel₀ _ hm.ne')

def tensor (p : ℕ) (a : Clock p → ℝ) (b c : Axis p → ℝ) (j : Cube p) : ℝ :=
  a j.1 * b j.2.1 * c j.2.2

theorem normRow_tensor (p : ℕ) (a : Clock p → ℝ) (b c : Axis p → ℝ) :
    normRow (tensor p a b c) = normRow a * normRow b * normRow c := by
  apply (sq_eq_sq₀ (normRow_nn _) (by unfold normRow; positivity)).mp
  rw [mul_pow, mul_pow, normRow_sq, normRow_sq, normRow_sq, normRow_sq]
  simp only [tensor, Cube, Fintype.sum_prod_type, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_assoc]

private theorem normRow_euclidean {I : Type*} [Fintype I] (w : I → ℝ) :
    normRow w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ I)‖ := by
  rw [EuclideanSpace.norm_eq, normRow]
  simp only [Real.norm_eq_abs, sq_abs]

theorem normRow_add {I : Type*} [Fintype I] (a b : I → ℝ) :
    normRow (a+b) ≤ normRow a + normRow b := by
  rw [normRow_euclidean (a+b), normRow_euclidean a, normRow_euclidean b, WithLp.toLp_add]
  exact norm_add_le _ _

theorem normRow_sub {I : Type*} [Fintype I] (a b : I → ℝ) :
    normRow (a-b) ≤ normRow a + normRow b := by
  rw [normRow_euclidean (a-b), normRow_euclidean a, normRow_euclidean b, WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem normRow_smul {I : Type*} [Fintype I] (a : I → ℝ) (s : ℝ) :
    normRow (s • a) = |s| * normRow a := by
  rw [normRow_euclidean, WithLp.toLp_smul, norm_smul, ← normRow_euclidean, Real.norm_eq_abs]

private abbrev psize (p : ℕ) := (2^p : ℕ)

private def ones : ℝ → ℝ := fun _ => 1

private def prim (n : ℕ) (x : ℝ) := integ n ones x

theorem prim_bound (n : ℕ) (hn : 0 < n) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    normRow (prim n v) ≤ 2/√(n:ℝ) := by
  simpa [prim] using integ_bound n hn hv (w:=ones) (B:=1)
    (by unfold ones; continuity) (by simp [ones]) (by norm_num)

/-- The row of `D(u,z)` with the upper gain integration endpoint v.
All tensor coefficients refer to the same force array. -/
def dRow (p : ℕ) (R u v z : ℝ) : Cube p → ℝ :=
  tensor p (value ((psize p)^2) u) (integ (psize p) (gradeWeight p R) v) (value (psize p) z)

def zdRow (p : ℕ) (R u : ℝ) : Cube p → ℝ :=
  tensor p (prim ((psize p)^2) u) (integ (psize p) (gradeWeight p R) 1) (slopeMid (psize p))

def gRow (p : ℕ) (u : ℝ) : Cube p → ℝ :=
  tensor p (prim ((psize p)^2) u) (value (psize p) 0) (value (psize p) (1/2)) -
  tensor p (prim ((psize p)^2) u) (value (psize p) 1) (value (psize p) (1/2))

def zRow (p : ℕ) (u z : ℝ) : Cube p → ℝ :=
  tensor p (value ((psize p)^2) u) (value (psize p) 0) (prim (psize p) z) -
  tensor p (value ((psize p)^2) u) (value (psize p) 0) (prim (psize p) (1/2))

/-- The coefficients of `Θ₁-W` and `Θ₂-G` in the local table.
The old formal center is deliberately not included here. -/
def thetaW (p : ℕ) (r δ R L u v z : ℝ) : Cube p → ℝ :=
  r • (dRow p R u 1 (1/2) - dRow p R 0 1 (1/2) - dRow p R u v z) -
    (δ/(R^2/L)) • zdRow p R u

def thetaG (p : ℕ) (r δ R L u z : ℝ) : Cube p → ℝ :=
  δ • gRow p u + (r*(R^2/L)) • zRow p u z

/-- Row of the manuscript's local affine table (eq. impl-centers). -/
def coefficient (p : ℕ) (r δ R L : ℝ) (j : Cube p) : Cube p → ℝ :=
  let u := node ((psize p)^2) j.1
  let v := node (psize p) j.2.1
  let z := node (psize p) j.2.2
  (r*tAt p R j) • thetaW p r δ R L u v z +
    (r*θAt p R L j) • thetaG p r δ R L u z

private theorem unit_zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
private theorem unit_mid : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
private theorem unit_one : (1:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num

private theorem unit_node (n i : ℕ) : node n i ∈ Icc (0:ℝ) 1 :=
  QuadratureError.node_mem_unitInterval n i


private theorem tensor_le (p : ℕ) {a : Clock p → ℝ} {b c : Axis p → ℝ} {A B C : ℝ}
    (ha : normRow a ≤ A) (hb : normRow b ≤ B) (hc : normRow c ≤ C) :
    normRow (tensor p a b c) ≤ A*B*C := by
  rw [normRow_tensor]
  exact mul_le_mul (mul_le_mul ha hb (normRow_nn _) ((normRow_nn _).trans ha))
    hc (normRow_nn _) (mul_nonneg ((normRow_nn _).trans ha) ((normRow_nn _).trans hb))

private theorem sqrt_order_sq (p : ℕ) : √(((psize p)^2 : ℕ):ℝ) = (psize p:ℝ) := by
  push_cast
  exact Real.sqrt_sq (by positivity)

private theorem d_bound {p : ℕ} {R L u v z : ℝ} (hL : 0 ≤ L)
    (hα : (psize p:ℝ)*alpha p R ≤ L)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    normRow (dRow p R u v z) ≤ 8*L/√(psize p:ℝ) := by
  dsimp [dRow]
  exact (tensor_le p (value_bound _ (by positivity) hu)
    (integ_bound _ (by positivity) hv (grade_cont p R) (fun _ h => grade_bound hα h) hL)
    (value_bound _ (by positivity) hz)).trans_eq (by ring)

private theorem zd_bound {p : ℕ} {R L u : ℝ} (hL : 0 ≤ L)
    (hα : (psize p:ℝ)*alpha p R ≤ L) (hu : u ∈ Icc (0:ℝ) 1) :
    normRow (zdRow p R u) ≤ 16*L/√(psize p:ℝ) := by
  dsimp [zdRow]
  have hg := prim_bound ((psize p)^2) (by unfold psize; positivity) hu
  rw [sqrt_order_sq] at hg
  exact (tensor_le p hg
    (integ_bound _ (by positivity) unit_one (grade_cont p R) (fun _ h => grade_bound hα h) hL)
    (slopeMid_bound _ (by positivity))).trans_eq (by unfold psize; field_simp; ring)

private theorem g_bound {p : ℕ} {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    normRow (gRow p u) ≤ 16/(psize p:ℝ) := by
  apply (normRow_sub _ _).trans
  have hg := prim_bound ((psize p)^2) (by unfold psize; positivity) hu
  rw [sqrt_order_sq] at hg
  exact (add_le_add (tensor_le p hg (value_bound _ (by positivity) unit_zero)
    (value_bound _ (by positivity) unit_mid))
    (tensor_le p hg (value_bound _ (by positivity) unit_one)
      (value_bound _ (by positivity) unit_mid))).trans_eq (by ring)

private theorem z_bound {p : ℕ} {u z : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    normRow (zRow p u z) ≤ 16/√(psize p:ℝ) := by
  apply (normRow_sub _ _).trans
  have hg := value_bound ((psize p)^2) (by unfold psize; positivity) hu
  have h0 := value_bound (psize p) (by unfold psize; positivity) unit_zero
  exact (add_le_add (tensor_le p hg h0 (prim_bound _ (by positivity) hz))
    (tensor_le p hg h0 (prim_bound _ (by positivity) unit_mid))).trans_eq (by ring)

private theorem thetaW_bound {p : ℕ} {r δ R L u v z : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hR : 0 < R) (hL : 0 < L) (hα : (psize p:ℝ)*alpha p R ≤ L)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    normRow (thetaW p r δ R L u v z) ≤
      r*(24*L/√(psize p:ℝ)) + (δ/(R^2/L))*(16*L/√(psize p:ℝ)) := by
  let wa : Cube p → ℝ := dRow p R u 1 (1/2)
  let wb : Cube p → ℝ := dRow p R 0 1 (1/2)
  let wc : Cube p → ℝ := dRow p R u v z
  let wd : Cube p → ℝ := zdRow p R u
  let c : ℝ := δ/(R^2/L)
  have hc : 0 ≤ c := by dsimp [c]; exact div_nonneg hδ (by positivity)
  have ha : normRow wa ≤ 8*L/√(psize p:ℝ) := d_bound hL.le hα hu unit_one unit_mid
  have hb : normRow wb ≤ 8*L/√(psize p:ℝ) := d_bound hL.le hα unit_zero unit_one unit_mid
  have hcc : normRow wc ≤ 8*L/√(psize p:ℝ) := d_bound hL.le hα hu hv hz
  have hd : normRow wd ≤ 16*L/√(psize p:ℝ) := zd_bound hL.le hα hu
  have hW : normRow (wa-wb-wc) ≤ 24*L/√(psize p:ℝ) := by
    calc
      _ ≤ normRow (wa-wb) + normRow wc := normRow_sub (wa-wb) wc
      _ ≤ (normRow wa + normRow wb) + normRow wc := add_le_add (normRow_sub wa wb) le_rfl
      _ ≤ (8*L/√(psize p:ℝ)+8*L/√(psize p:ℝ))+8*L/√(psize p:ℝ) :=
        add_le_add (add_le_add ha hb) hcc
      _ = _ := by ring
  change normRow (r • (wa-wb-wc) - c • wd) ≤ _ + c * _
  calc
    _ ≤ normRow (r • (wa-wb-wc)) + normRow (c • wd) := normRow_sub (r • (wa-wb-wc)) (c • wd)
    _ = r * normRow (wa-wb-wc) + c*normRow wd := by
      rw [normRow_smul (wa-wb-wc) r, normRow_smul wd c, abs_of_nonneg hr, abs_of_nonneg hc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hW hr) (mul_le_mul_of_nonneg_left hd hc)

private theorem thetaG_bound {p : ℕ} {r δ R L u z : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hL : 0 < L) (hu : u ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    normRow (thetaG p r δ R L u z) ≤
      δ*(16/(psize p:ℝ)) + r*(R^2/L)*(16/√(psize p:ℝ)) := by
  unfold thetaG
  refine (normRow_add _ _).trans ?_
  rw [normRow_smul, normRow_smul, abs_of_nonneg hδ, abs_of_nonneg (by positivity : 0 ≤ r*(R^2/L))]
  exact add_le_add (mul_le_mul_of_nonneg_left (g_bound hu) hδ)
    (mul_le_mul_of_nonneg_left (z_bound hu hz) (by positivity))

private theorem sizes_le {p : ℕ} {R L : ℝ}
    (hR : 0 < R) (hRhi : R ≤ 1/2) (hL : 2 ≤ L) (hM : L^3 ≤ √(psize p:ℝ)) :
    L / √(psize p:ℝ) ≤ 1 / (R^2*L) ∧
    L / ((R^2/L)*√(psize p:ℝ)) ≤ 1 / (R^2*L) ∧
    (1:ℝ)/(psize p:ℝ) ≤ 1/(R^2*L) ∧
    (R^2/L)/√(psize p:ℝ) ≤ 1/(R^2*L) := by
  have hp : 0 < (psize p:ℝ) := by unfold psize; positivity
  have hs : (√(psize p:ℝ))^2 = (psize p:ℝ) := sq_sqrt hp.le
  have hs0 : 0 < √(psize p:ℝ) := by positivity
  have hLL : L^2 ≤ L^3 := by nlinarith [mul_nonneg (sq_nonneg L) (by linarith : 0 ≤ L-1)]
  have hL3 : L ≤ L^3 := by nlinarith [mul_nonneg (sq_nonneg L) (by linarith : 0 ≤ L-1)]
  have hR2 : R^2 ≤ 1 := by nlinarith
  have hR4 : R^4 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hR2 (sq_nonneg R)]
  have hS1 : 0 ≤ √(psize p:ℝ)-1 := by linarith [hL3.trans hM]
  have hLm : L ≤ (psize p:ℝ) := by nlinarith [mul_nonneg hs0.le hS1, hL3.trans hM]
  constructor
  · apply (div_le_div_iff₀ hs0 (by positivity)).mpr
    rw [one_mul]
    exact (show L*(R^2*L) ≤ L^2 by
      calc _ = (L^2)*R^2 := by ring
           _ ≤ _ := mul_le_of_le_one_right (sq_nonneg L) hR2).trans (hLL.trans hM)
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ (show 0 < L by linarith)]
    calc
      _ = R^2 * L^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (sq_nonneg R)
  constructor
  · apply (div_le_div_iff₀ hp (by positivity)).mpr
    simpa using (mul_le_of_le_one_left (by linarith : 0 ≤ L) hR2).trans hLm
  · apply (div_le_div_iff₀ hs0 (by positivity)).mpr
    have he : R^2/L*(R^2*L) = R^4 := by field_simp
    rw [he, one_mul]
    exact hR4.trans (by linarith [hL3.trans hM])

/-- The Big-O constant in §4 can be chosen to be 112. -/
theorem coefficient_bound {p : ℕ} {r δ R L : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 1/2 ≤ δ)
    (hR : 0 < R) (hRhi : R ≤ 1/2) (hL : 2 ≤ L) (hα : (psize p:ℝ)*alpha p R ≤ L)
    (hM : L^3 ≤ √(psize p:ℝ)) (j : Cube p) :
    normRow (coefficient p r δ R L j) ≤ 112*(r*δ)/(R^2*L) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hL0 : 0 < L := by linarith
  have hgeom := geometry hR hRhi hL j
  have ht := hgeom.time_hi.trans (endpoint_le_one R)
  have hθ := hgeom.angle.trans (by rw [div_le_one hL0]; nlinarith)
  obtain ⟨s1,s2,s3,s4⟩ := sizes_le hR hRhi hL hM
  let u := node ((psize p)^2) j.1
  let v := node (psize p) j.2.1
  let z := node (psize p) j.2.2
  have A := thetaW_bound hr hδ0 hR hL0 hα (unit_node _ _) (unit_node _ _) (unit_node _ _)
    (u:=u) (v:=v) (z:=z)
  have B := thetaG_bound (p:=p) (R:=R) hr hδ0 hL0 (unit_node _ _) (unit_node _ _) (u:=u) (z:=z)
  change normRow ((r*tAt p R j) • thetaW p r δ R L u v z +
    (r*θAt p R L j) • thetaG p r δ R L u z) ≤ _
  apply (normRow_add _ _).trans
  rw [normRow_smul, normRow_smul, abs_mul r, abs_mul r, abs_of_nonneg hr, abs_of_nonneg hgeom.time_lo]
  have ha := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr ht)
    (normRow_nn (thetaW p r δ R L u v z))
  have hb := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr hθ)
    (normRow_nn (thetaG p r δ R L u z))
  apply (add_le_add ha hb).trans
  have hh := mul_le_mul_of_nonneg_left (add_le_add A B) hr
  rw [mul_add] at hh
  apply hh.trans
  let E := 1/(R^2*L)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have h1 : r*(24*L/√(psize p:ℝ)) ≤ (2*δ)*(24*E) := by
    rw [show 24*L/√(psize p:ℝ) = 24*(L/√(psize p:ℝ)) by ring]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left s1 (by norm_num)) (by positivity) (by positivity)
  have h2 : δ/(R^2/L)*(16*L/√(psize p:ℝ)) ≤ δ*(16*E) := by
    rw [show δ/(R^2/L)*(16*L/√(psize p:ℝ)) =
      δ*(16*(L/((R^2/L)*√(psize p:ℝ)))) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 (by norm_num)) hδ0
  have h3 : δ*(16/(psize p:ℝ)) ≤ δ*(16*E) := by
    rw [show 16/(psize p:ℝ) = 16*((1:ℝ)/(psize p:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s3 (by norm_num)) hδ0
  have h4 : r*(R^2/L)*(16/√(psize p:ℝ)) ≤ (2*δ)*(16*E) := by
    rw [show r*(R^2/L)*(16/√(psize p:ℝ)) = r*(16*((R^2/L)/√(psize p:ℝ))) by ring]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left s4 (by norm_num)) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)) hr).trans_eq
    (by unfold E; ring)

theorem scheduled_precision {A K s : ℕ} {R : ℝ} (P : Parameters A K s 112)
    (hA : 18 ≤ A) (hR : (q A K)^2 ≤ R) (hRhi : R ≤ 1/2) :
    (psize (s*A):ℝ)*alpha (s*A) R ≤ bits A K s ∧
    (bits A K s : ℝ)^3 ≤ √(psize (s*A):ℝ) := by
  have hk : 32 ≤ K := by
    have hk' : (32:ℝ) ≤ K := by linarith [P.upper]
    exact_mod_cast hk'
  have hq := P.q_range
  have hr : 0 < R := lt_of_lt_of_le (pow_pos hq.1 2) hR
  have he : (endpoint R)^2 = 1-R^2 := sq_sqrt (by nlinarith)
  have he' := endpoint_le_one R
  have hr2 : (q A K)^4 ≤ R^2 := by
    rw [show (q A K)^4 = ((q A K)^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) hR _
  have hc : (q A K)^4 / 2 ≤ 1-endpoint R := by
    calc
      _ ≤ R^2 /2 := by linarith
      _ = (1-endpoint R)*(1+endpoint R)/2 := by nlinarith
      _ ≤ _ := by nlinarith [sq_nonneg (1-endpoint R)]
  have hq5 : ε₀ A K ≤ (q A K)^4/2 := by
    unfold ε₀
    exact (pow_le_pow_of_le_one hq.1.le (by linarith [hq.2]) (show 5 ≤ K/4 by omega)).trans
      (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left hq.2 (pow_nonneg hq.1.le 4)])
  refine ⟨alpha_budget (by rw [← ε₀_dyadic P.large P.dyadic]; exact hq5.trans hc), ?_⟩
  apply le_sqrt_of_sq_le
  have hl : (bits A K s : ℝ) ≤ (K:ℝ)^3 := by exact_mod_cast bits_le P.large P.dyadic P.cutoff
  have heq : (psize (s*A):ℝ) = (K:ℝ)^A := by
    exact_mod_cast (M₀_dyadic (A:=A) P.dyadic).symm
  rw [heq]
  calc
    _ ≤ (((K:ℝ)^3)^3)^2 := pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) hl 3) 2
    _ = (K:ℝ)^18 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K by omega)) hA

theorem fixed_parameters {A K s : ℕ} (hA : 90 ≤ A) (hk : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) : Parameters A K s 112 := by
  refine ⟨hk, hdy, by omega, hcut, by norm_num, ?_⟩
  have hh : 8100 ≤ K := (show 8100 ≤ A^2 by nlinarith).trans hcut
  have hh' : (8100:ℝ) ≤ K := by exact_mod_cast hh
  linarith

/-- The actual table row discharges the only local-size input of the
generic validity interface. -/
theorem scheduled_localSize {A K s k : ℕ} {z : Row}
    (P : Parameters A K s 112) (hA : 18 ≤ A) (row : Made A K s 112 k z)
    (hk : k < K/2) (j : Cube (s*A)) :
    z.localSize (q A K) (bits A K s) 112
      (coefficient (s*A) z.r z.δ (z.ρ (q A K)) (bits A K s) j) := by
  obtain ⟨hr,hr1,hδ,_,hR,hR1⟩ := row.sizes P hk
  have hRpos : 0 < z.ρ (q A K) := lt_of_lt_of_le (by have := P.q_range.1; positivity) hR
  have hL : (2:ℝ) ≤ bits A K s := by
    have hk' : (16:ℝ) ≤ K := by exact_mod_cast P.large
    nlinarith [P.bits_sq]
  obtain ⟨ha,hm⟩ := scheduled_precision P hA hR hR1
  exact coefficient_bound (le_trans (by have := P.q_range.1; positivity) hr) hr1 hδ
    hRpos hR1 hL ha hm j

/-- Reachable rows of the actual affine local tables, without a local
norm hypothesis or an arbitrary choice of coefficients in the transitions. -/
inductive Actual (A K s : ℕ) : ℕ → Row → Prop
  | initial (i : Grid (gridIndex A K)) : Actual A K s 0 (VisitValidity.initial A K i)
  | older {k z} (prev : Actual A K s k z) : Actual A K s (k+1) z
  | grid {k z} (prev : Actual A K s k z) (j : Cube (s*A)) :
      Actual A K s (k+1) (z.append (q A K) (bits A K s) j
        (coefficient (s*A) z.r z.δ (z.ρ (q A K)) (bits A K s) j) false)
  | output {k z} (prev : Actual A K s k z) (i : Clock (s*A)) :
      Actual A K s (k+1) (z.append (q A K) (bits A K s) (outIndex i)
        (coefficient (s*A) z.r z.δ (z.ρ (q A K)) (bits A K s) (outIndex i)) true)

theorem Actual.made {A K s k : ℕ} {z : Row} (row : Actual A K s k z)
    (P : Parameters A K s 112) (hA : 18 ≤ A) (hk : k < K/2) : Made A K s 112 k z := by
  induction row with
  | initial i => exact Made.initial i
  | older _ ih => exact (ih (by omega)).older
  | @grid k z _ j ih =>
    have old := ih (by omega)
    exact old.grid j _ (scheduled_localSize P hA old (by omega) j)
  | @output k z _ i ih =>
    have old := ih (by omega)
    exact old.output i _ (scheduled_localSize P hA old (by omega) (outIndex i))

theorem Actual.shift {A K s k : ℕ} {z : Row} (row : Actual A K s k z)
    (hA : 90 ≤ A) (hk : 16 ≤ K) (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : k+1 < K/2) :
    D z.r z.w z.speed ≤ 1/4 ∧
    5/8 ≤ endpoint (z.ρ (q A K))^2 -
      ForceTree.noiseVariance (weights A K) (K/2-(k+2)) * D z.r z.w z.speed ^ 2 := by
  have P := fixed_parameters hA hk hdy hcut
  exact (row.made P (by omega) (by omega)).shift P hd

end

end ColdStartV13.VisitCoefficients
