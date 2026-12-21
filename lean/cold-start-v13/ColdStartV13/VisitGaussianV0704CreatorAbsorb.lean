import ColdStartV13.VisitPosteriorGrowth
import ColdStartV13.VisitScheduledAccuracy
import ColdStartV13.ClockScheduledHstarPrice

namespace ColdStartV13.VisitGaussianV0704CreatorAbsorb
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitPosteriorGrowth
open ColdStartV13.VisitScheduledAccuracy ColdStartV13.VisitScales
noncomputable section

/-- Apply the original scheduled absorption directly to the two genuine
store maxima. The depth inequality was already proved on the native
tree, so no second artificial finite-depth list is needed. -/
theorem actual {d : ℕ} (C : Data d) {X Q M : ℝ} (hM : 0≤M)
    (hX : X≤(C.k:ℝ)*(2*M+(C.q^31)⁻¹*Q))
    (hQ : Q≤2*C.a*(X+M)) :
    X+2*M≤(C.q^4)⁻¹*M ∧ Q≤(C.q^5)⁻¹*M := by
  let q := C.q
  let a := C.a
  let K : ℝ := C.k
  let S := K*(q^31)⁻¹
  have hKn : 1≤C.k := by have := C.k16;omega
  have hK : 1≤K := by
    change (1:ℝ)≤(C.k:ℝ)
    exact_mod_cast hKn
  have hK₀ : 0≤K := (by norm_num : (0:ℝ)≤1).trans hK
  have hA : 90≤C.A := by have := C.hA;omega
  have hq : 0<q := C.frame.q_pos
  let P := ColdStartV13.VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
  have hq₂ : q≤1/2 := P.q_range.2
  have hq₁ : q≤1 := hq₂.trans (by norm_num)
  have ha₀ : 0≤a := C.pars.1.le
  have hS₀ : 0≤S := mul_nonneg hK₀ (by positivity)
  have hKq : K≤q⁻¹ := schedule_depth_le_inverse_q C.k16 (by omega)
  have hS : S≤(q^32)⁻¹ := by
    unfold S
    exact (mul_le_mul_of_nonneg_right hKq (by positivity)).trans_eq (by
      rw [←mul_inv,←pow_succ'])
  have ha : a≤q^34 := by
    change q^C.A≤q^34
    exact pow_le_pow_of_le_one hq.le hq₁ (by omega)
  have hSmall : 2*a*S≤1/2 := by
    have hqSq : q^2≤1/4 := by nlinarith
    calc
      _ ≤ 2*q^34*(q^32)⁻¹ := mul_le_mul
        (mul_le_mul_of_nonneg_left ha (by norm_num)) hS hS₀ (by positivity)
      _ = 2*q^2 := by
        rw [show (34:ℕ)=32+2 by decide,pow_add]
        field_simp [hq.ne']
      _ ≤ _ := by linarith
  have hXS : X≤(2*K)*M+S*Q := by
    calc
      _ ≤ K*(2*M+(q^31)⁻¹*Q) := hX
      _ = _ := by unfold S;ring
  have H := center_force_accumulation (B:=2*K) (S:=S) (a:=a)
    (mul_nonneg (by norm_num) hK₀) hS₀ ha₀ hM hSmall hXS hQ
  have hp3 : (7:ℝ)≤(q^3)⁻¹ := by
    have h := inv_anti₀ (pow_pos hq 3) (pow_le_pow_left₀ hq.le hq₂ 3)
    norm_num at h
    linarith
  have hp4 : (12:ℝ)≤(q^4)⁻¹ := by
    have h := inv_anti₀ (pow_pos hq 4) (pow_le_pow_left₀ hq.le hq₂ 4)
    norm_num at h
    linarith
  constructor
  · calc
      _ ≤ (7*K)*M := by
        have hk := mul_le_mul_of_nonneg_right hK hM
        nlinarith only [H.1,hk]
      _ ≤ ((q^3)⁻¹*q⁻¹)*M := mul_le_mul_of_nonneg_right
        (mul_le_mul hp3 hKq hK₀ (by positivity)) hM
      _ = _ := by rw [←mul_inv,←pow_succ]
  · calc
      _ ≤ 4*a*(2*K+1)*M := H.2
      _ ≤ (12*K)*M := by
        have ha1 : a≤1:=C.pars.2.1
        have hk := mul_le_mul_of_nonneg_right hK hM
        have h := mul_le_mul_of_nonneg_right ha1 (show 0≤(8*K+4)*M by positivity)
        nlinarith only [h,hk]
      _ ≤ ((q^4)⁻¹*q⁻¹)*M := mul_le_mul_of_nonneg_right
        (mul_le_mul hp4 hKq hK₀ (by positivity)) hM
      _ = _ := by rw [←mul_inv,←pow_succ]

end
end ColdStartV13.VisitGaussianV0704CreatorAbsorb
#print axioms ColdStartV13.VisitGaussianV0704CreatorAbsorb.actual
