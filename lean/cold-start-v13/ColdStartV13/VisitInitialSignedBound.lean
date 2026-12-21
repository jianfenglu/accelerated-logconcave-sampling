import ColdStartV13.VisitInitialSignedPairFTC

namespace ColdStartV13.VisitInitialSignedBound
open MeasureTheory Set Finset Polynomial
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitController
open ColdStartV13.VisitGrid ColdStartV13.Quadrature
open scoped BigOperators
noncomputable section

theorem weight_sum {m : ℕ} (hm : 1≤m) :
    ∑ i∈range ((2^m)^2+1), ((1/2:ℝ)*fejer (gridN m) i)=1/2 := by
  have h := signed_eval_double hm (1:ℝ[X]) (by
    simpa only [Polynomial.natDegree_one] using (show 0<((2:ℕ)^m)^2 by positivity))
  have hh : (1/2:ℝ)-(∑ i∈range ((2^m)^2+1), ((1/2:ℝ)*fejer (gridN m) i))=0 := by
    simpa [signedFejer] using h
  linarith

theorem weight_nonneg {m : ℕ} (hm : 1≤m) {i : ℕ} (hi : i∈range ((2^m)^2+1)) :
    0≤(1/2:ℝ)*fejer (gridN m) i := by
  apply mul_nonneg (by norm_num)
  have hord := order_gridN m hm
  have hM : 2≤2^m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hm
  have hN : 4≤((2:ℕ)^m)^2 := by
    simpa only [show (2:ℕ)^2=4 by decide] using Nat.pow_le_pow_left hM 2
  have hg : 0<gridN m := by
    by_contra! hn
    have hzero : gridN m=0 := by omega
    rw [hzero] at hord
    norm_num [order] at hord
    omega
  by_cases hi0 : i=0
  · simp [hi0,(fejer_endpoint_zero (gridN m)).1]
  by_cases hie : i=(2^m)^2
  · simp [hie,←hord,(fejer_endpoint_zero (gridN m)).2]
  have hh := mem_range.mp hi
  exact (fejer_pos_interior hg (by omega) (by omega)).le

theorem original_nodes (m i : ℕ) : node ((2^m)^2) i/2 ∈ Icc (0:ℝ) (1/2) := by
  unfold node
  exact ⟨by linarith [Real.cos_le_one (angle ((2^m)^2) i)],
    by linarith [Real.neg_one_le_cos (angle ((2^m)^2) i)]⟩

/-- Total variation of the real signed Fejér error functional is at
most 1 on the half-clock. Positive endpoint mass is not inserted. -/
theorem uniform {m : ℕ} (hm : 1≤m) (f : ℝ→ℝ) (B : ℝ) (_hB : 0≤B)
    (hf : ∀ x∈Icc (0:ℝ) (1/2), |f x|≤B) :
    |signedFejer m f|≤B := by
  let w := fun i=>((1/2:ℝ)*fejer (gridN m) i)
  have hI : |∫ x in (0:ℝ)..(1/2),f x|≤(1/2:ℝ)*B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1/2) (C:=B) (f:=f)
      (fun x hx=>by
        exact hf x (by
          have hx' : x ∈ Set.Ioc 0 (1/2 : ℝ) := by
            simpa only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] using hx
          exact ⟨hx'.1.le, hx'.2⟩))
    simpa [Real.norm_eq_abs,mul_comm B] using h
  have hQ : |∑ i∈range ((2^m)^2+1),w i*f (node ((2^m)^2) i/2)| ≤ (1/2:ℝ)*B := by
    calc
      _ ≤ ∑ i∈range ((2^m)^2+1), |w i*f (node ((2^m)^2) i/2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈range ((2^m)^2+1),w i*B := by
        apply Finset.sum_le_sum
        intro i hi
        have hw : 0≤w i := weight_nonneg hm hi
        rw [abs_mul,abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hf _ (original_nodes m i)) hw
      _ = _ := by rw [←Finset.sum_mul,weight_sum hm]
  unfold signedFejer
  exact (abs_sub _ _).trans ((add_le_add hI hQ).trans_eq (by ring))

theorem signed_sub (m : ℕ) (f g : ℝ→ℝ)
    (hf : IntervalIntegrable f volume 0 (1/2)) (hg : IntervalIntegrable g volume 0 (1/2)) :
    signedFejer m (fun x=>f x-g x)=signedFejer m f-signedFejer m g := by
  unfold signedFejer
  rw [intervalIntegral.integral_sub hf hg]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring


/-- Interior atom is genuinely interior; the other two atoms have
exactly zero physical mass. -/
theorem interior_node {n j : ℕ} (hj₀ : 0<j) (hj : j<n) :
    node n j/2∈Ioo (0:ℝ) (1/2) := by
  have hN : (0:ℝ)<n := by exact_mod_cast (hj₀.trans hj)
  have hJ : (0:ℝ)<j := by exact_mod_cast hj₀
  have hJ' : (j:ℝ)<n := by exact_mod_cast hj
  have h0 : 0<angle n j := div_pos (mul_pos hJ Real.pi_pos) hN
  have hπ : angle n j<Real.pi := by
    apply (div_lt_iff₀ hN).2
    exact (mul_lt_mul_of_pos_right hJ' Real.pi_pos).trans_eq (mul_comm _ _)
  have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤0) hπ.le h0
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (le_refl Real.pi) hπ
  rw [Real.cos_zero] at h1
  rw [Real.cos_pi] at h2
  unfold node
  exact ⟨by linarith,by linarith⟩

/-- The open-clock actual entropy/source identities suffice for either
side of the real signed functional. No arbitrary endpoint score is
silently identified. -/
theorem signed_open_congr {m : ℕ} (hm : 1≤m) (f g : ℝ→ℝ)
    (h : EqOn f g (Ioo (0:ℝ) (1/2))) : signedFejer m f=signedFejer m g := by
  have hI : (∫ t in (0:ℝ)..(1/2),f t)=(∫ t in (0:ℝ)..(1/2),g t) := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo h
  unfold signedFejer
  rw [hI]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hi₀ : i=0
  · simp [hi₀,(fejer_endpoint_zero (gridN m)).1]
  by_cases hi₁ : i=(2^m)^2
  · simp [hi₁,←order_gridN m hm,(fejer_endpoint_zero (gridN m)).2]
  have hik := mem_range.mp hi
  rw [h (interior_node (Nat.pos_of_ne_zero hi₀) (by omega : i<(2^m)^2))]

theorem signed_const {m : ℕ} (hm : 1≤m) (C : ℝ) :
    signedFejer m (fun _=>C)=0 := by
  simpa only [Polynomial.eval_C] using
    (signed_eval_double hm (Polynomial.C C) (by
      simpa only [Polynomial.natDegree_C] using (show 0<((2:ℕ)^m)^2 by positivity)))

#print axioms signed_open_congr
#print axioms signed_const
#print axioms weight_sum
#print axioms uniform
#print axioms signed_sub
end
end ColdStartV13.VisitInitialSignedBound
