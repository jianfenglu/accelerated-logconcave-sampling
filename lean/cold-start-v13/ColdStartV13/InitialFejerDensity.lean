import ColdStartV13.QuadratureReconstruct

/-! Quantitative sine-density expansion for the actual Fejér-II clock.
All angular weights are source weights, not comparison weights. -/
namespace ColdStartV13.InitialFejerDensity
open Finset Set Filter MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureExact
open ColdStartV13.QuadratureTail ColdStartV13.QuadratureReconstruct
open scoped Topology
noncomputable section

def angularMass (x : ℝ) : ℝ :=
  (Real.pi/2)*Real.sqrt (1-(1-2*x)^2)

theorem angularMass_continuous : Continuous angularMass := by
  unfold angularMass
  fun_prop

private theorem angularMass_angle (t : ℝ) (ht : t∈Icc (0:ℝ) Real.pi) :
    angularMass (shiftedNode t)=(Real.pi/2)*Real.sin t := by
  unfold angularMass shiftedNode
  rw [show 1-2*((1-Real.cos t)/2)=Real.cos t by ring,
    ← Real.abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]

private theorem cosineCoeff_mass (k : ℕ) :
    cosineCoeff angularMass k=Real.pi*angularMoment k := by
  unfold cosineCoeff angularMoment
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  intro t ht
  rw [uIcc_of_le Real.pi_pos.le] at ht
  dsimp only
  rw [angularMass_angle t ht,smul_eq_mul]
  ring

private theorem modeCoeff_zero : modeCoefficient angularMass 0=1 := by
  rw [modeCoefficient,ite_eq_left rfl,cosineCoeff_mass,angularMoment_zero,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem modeCoeff_odd (j : ℕ) : modeCoefficient angularMass (2*j+1)=0 := by
  rw [modeCoefficient,ite_eq_right (by omega),positiveModeCoefficient,cosineCoeff_mass,
    angularMoment_odd (by exact ⟨j,by omega⟩)]
  simp

private theorem modeCoeff_even_succ (j : ℕ) : modeCoefficient angularMass (2*(j+1))= -amp j := by
  rw [modeCoefficient,ite_eq_right (by omega),positiveModeCoefficient,cosineCoeff_mass,
    angularMoment_even (by exact ⟨j+1,by omega⟩) (by omega)]
  unfold amp
  simp only [smul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have hj := Nat.cast_nonneg (α:=ℝ) j
  have hd : (2*((j:ℝ)+1))^2-1≠0 := by
    nlinarith
  have hd' : 4*((j:ℝ)+1)^2-1≠0 := by
    convert hd using 1
    ring
  field_simp [Real.pi_ne_zero,hd,hd']
  ring

private theorem amp_hasSum : HasSum amp 1 := by
  refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).2 ?_
  · apply summable_of_sum_range_le (c:=1) (fun j => norm_nonneg (amp j))
    intro M
    simp_rw [Real.norm_of_nonneg (amp_pos _).le]
    rw [sum_amp]
    exact sub_le_self _ (div_nonneg (by norm_num)
      (by exact sub_nonneg.mpr (by exact_mod_cast (show 1≤order M from by unfold order; omega))))
  · simp_rw [sum_amp,cast_order,show ∀ n : ℕ, (2:ℝ)*((n:ℝ)+1)-1=2*n+1 from fun _ => by ring]
    have hd : Tendsto (fun n : ℕ => 1/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
      Tendsto.const_div_atTop
        (tendsto_atTop_add_const_right atTop 1
          ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
            (by norm_num : (0:ℝ)<2))) 1
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hd

private theorem amp_tail (n : ℕ) :
    (∑' j, amp (n+j))=1/((order n:ℝ)-1) := by
  have hi := amp_hasSum.summable.sum_add_tsum_nat_add n
  rw [amp_hasSum.tsum_eq,sum_amp] at hi
  simpa only [Nat.add_comm] using (show (∑' j,amp (j+n))=1/((order n:ℝ)-1) by linarith)

private theorem mass_coeff_summable : Summable (fun k : ℕ => ‖modeCoefficient angularMass k‖) := by
  apply Summable.even_add_odd
  · apply (summable_nat_add_iff 1).1
    simpa only [modeCoeff_even_succ, norm_neg,Real.norm_of_nonneg (amp_pos _).le] using
      amp_hasSum.summable
  · simp only [modeCoeff_odd,norm_zero,summable_zero]

private theorem angular_mass_series (t : ℝ) (ht : t∈Icc (0:ℝ) Real.pi) :
    (Real.pi/2)*Real.sin t =
      1-(∑' j, amp j * Real.cos (2*((j:ℝ)+1)*t)) := by
  let x := shiftedNode t
  have hx := shiftedNode_mem t
  let term := fun k => mode k x • modeCoefficient angularMass k
  have h := hasSum_modes_of_summable_coeff angularMass angularMass_continuous.continuousOn
    mass_coeff_summable hx
  change HasSum term (angularMass x) at h
  have ha : Summable (fun j => amp j * Real.cos (2*((j:ℝ)+1)*t)) := by
    refine amp_hasSum.summable.of_norm_bounded (fun j => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (amp_pos j)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2*((j:ℝ)+1)*t))
      (amp_pos j).le
  have hEven : HasSum (fun j => term (2*j)) (1-(∑' j, amp j * Real.cos (2*((j:ℝ)+1)*t))) := by
    have h0 : term 0=1 := by simp [term,mode,modeCoeff_zero]
    have he (j : ℕ) : term (2*(j+1)) = -(amp j * Real.cos (2*((j:ℝ)+1)*t)) := by
      change mode (2*(j+1)) (shiftedNode t) • modeCoefficient angularMass (2*(j+1))=_
      rw [modeCoeff_even_succ,mode,shiftedNode,
        show 1-2*((1-Real.cos t)/2)=Real.cos t by ring,
        Polynomial.Chebyshev.T_real_cos]
      rw [show (((2*(j+1) : ℕ):ℤ):ℝ)=2*((j:ℝ)+1) by norm_cast]
      simp only [smul_eq_mul]
      ring
    have he' : HasSum (fun j => term (2*(j+1))) (-(∑' j, amp j * Real.cos (2*((j:ℝ)+1)*t))) := by
      simpa only [he] using ha.hasSum.neg
    apply (hasSum_nat_add_iff' (f:=fun j => term (2*j)) 1).1
    simpa only [Finset.sum_range_one,mul_zero,h0,sub_sub_cancel_left] using he'
  have hOdd : HasSum (fun j => term (2*j+1)) 0 := by
    simp [term,modeCoeff_odd]
  have hh := (hEven.even_add_odd hOdd)
  have hh' : angularMass x = _ := h.unique (by simpa only [add_zero] using hh)
  simpa only [x,angularMass_angle t ht] using hh'

/-- Uniform pointwise clock-weight approximation with explicit finite
constant: Fejér interior weights differ from the local sine density by
at most 2/[N(N−1)], and both endpoints vanish exactly. -/
theorem fejer_sine_error (n i : ℕ) (hi : i≤order n) :
    |fejer n i-(Real.pi/2)*Real.sin (angle (order n) i)/(order n:ℝ)| ≤
      2/((order n:ℝ)*((order n:ℝ)-1)) := by
  let N := order n
  have hN : (0:ℝ)<N := by exact_mod_cast order_pos n
  have hN1 : 1<(N:ℝ) := by exact_mod_cast order_ge_two n
  have hπ := Real.pi_pos
  have ht : angle N i∈Icc (0:ℝ) Real.pi := by
    refine ⟨by unfold angle; positivity,?_⟩
    apply (div_le_iff₀ hN).2
    simpa only [mul_comm _ Real.pi] using
      mul_le_mul_of_nonneg_right (show (i:ℝ)≤(N:ℝ) by exact_mod_cast hi) hπ.le
  by_cases h0 : i=0
  · subst i
    simp only [(fejer_endpoint_zero n).1,angle,Nat.cast_zero,zero_mul,zero_div,Real.sin_zero,
      mul_zero,sub_zero,abs_zero]
    exact div_nonneg (by norm_num) (mul_nonneg hN.le (sub_nonneg.mpr hN1.le))
  by_cases he : i=N
  · have hI : i=order n := he
    subst i
    have hθ : angle (order n) (order n)=Real.pi := by
      unfold angle
      rw [mul_div_cancel_left₀ _ (show (order n:ℝ)≠0 from hN.ne')]
    rw [(fejer_endpoint_zero n).2,hθ,Real.sin_pi]
    simp only [mul_zero,zero_div,sub_zero,abs_zero]
    positivity
  let a := fun j : ℕ => amp j * Real.cos (2*((j:ℝ)+1)*angle N i)
  have hab (j : ℕ) : ‖a j‖≤amp j := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (amp_pos j)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_cos_le_one (2*((j:ℝ)+1)*angle N i)) (amp_pos j).le
  have hS := amp_hasSum.summable.of_norm_bounded hab
  let tail := ∑' j, a (n+j)
  have htail : |tail|≤1/((N:ℝ)-1) := by
    have hsm : Summable (fun j => amp (n+j)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff n).2 amp_hasSum.summable
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑' j, ‖a (n+j)‖ :=
        norm_tsum_le_tsum_norm (hsm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hab (n+j)))
      _ ≤ ∑' j, amp (n+j) :=
        (hsm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hab (n+j))).tsum_le_tsum
          (fun j => hab (n+j)) hsm
      _ = _ := amp_tail n
  have hA := angular_mass_series _ ht
  have hh := hS.sum_add_tsum_nat_add n
  have hTailEq : (∑' j, a j)=oscillation n N i+tail := by
    simpa only [oscillation,a,tail,Nat.add_comm] using hh.symm
  change (Real.pi/2)*Real.sin (angle N i) = 1-(∑' j, a j) at hA
  rw [hTailEq] at hA
  change |weight n ((N:ℝ)-1) i-(Real.pi/2)*Real.sin (angle N i)/(N:ℝ)|≤_
  unfold weight endpointFactor
  rw [hA,ite_eq_right (not_or.mpr ⟨h0,he⟩)]
  have hdiff : 1/(N:ℝ)*(1-oscillation n N i-(-1:ℝ)^i/((N:ℝ)-1))-
        (1-(oscillation n N i+tail))/(N:ℝ) =
      (tail-(-1:ℝ)^i/((N:ℝ)-1))/(N:ℝ) := by ring
  change |1/(N:ℝ)*(1-oscillation n N i-(-1:ℝ)^i/((N:ℝ)-1))-
    (1-(oscillation n N i+tail))/(N:ℝ)|≤_
  rw [hdiff,abs_div,abs_of_pos hN]
  have hsign : |(-1:ℝ)^i/((N:ℝ)-1)|=1/((N:ℝ)-1) := by
    rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (sub_pos.mpr hN1)]
  calc
    _ ≤ (|tail|+|(-1:ℝ)^i/((N:ℝ)-1)|)/(N:ℝ) := by
      gcongr
      exact abs_sub _ _
    _ ≤ (1/((N:ℝ)-1)+1/((N:ℝ)-1))/(N:ℝ) := by rw [hsign]; gcongr
    _ = _ := by
      change _=2/((N:ℝ)*((N:ℝ)-1))
      field_simp [hN.ne',ne_of_gt (sub_pos.mpr hN1)]
      ring

end
end ColdStartV13.InitialFejerDensity

#print axioms ColdStartV13.InitialFejerDensity.fejer_sine_error
