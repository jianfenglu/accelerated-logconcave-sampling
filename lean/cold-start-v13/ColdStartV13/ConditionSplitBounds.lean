import ColdStartV13.ConditionSplitAbsorption
import ColdStartV13.FallbackScheduleExecution

namespace ColdStartV13.ConditionSplitBounds

open Real
open ColdStartV13.ConditionSplitAbsorption ColdStartV13.FallbackScheduleExecution

noncomputable section

def nCoefficient : ℝ :=
  scheduleC*(1+102400*scheduleK^3)^2*scheduleK^2/scheduleCstep+1

def jEnvelope (u κ : ℝ) : ℝ :=
  (log 32+2*log κ+(schedulePower+11:ℕ)*log u)/log 2+1

def roundEnvelope (D κ : ℝ) : ℝ := 2+8*D^2*(log (8*√κ)/log 2+1)

def capEnvelope (κ : ℝ) : ℝ := 3*(log (8*√κ)/log 2+1)+7

def queryEnvelope (D u κ : ℝ) : ℝ :=
  let N := nCoefficient*u^20
  let j := jEnvelope u κ
  let r := roundEnvelope D κ
  2*D*r+N*(2*(D+1)*D*(j+1)+1)

def scalarEnvelope (D u κ : ℝ) : ℝ :=
  let N := nCoefficient*u^20
  let j := jEnvelope u κ
  let r := roundEnvelope D κ
  let c := capEnvelope κ
  let f := 2*(D+1)*D*(j+1)
  2*N+3*j+c+190+D+4*D^2+r*(22*D^2+11*D+16) +
    N*(D^2+9*D+4+(f+1)*(12*D^2+11*D+13))

def jointCoefficient : ℝ := 200000*(nCoefficient+1)

theorem logTwo : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at h
  exact h

theorem envelope_nonneg {D u κ : ℝ} (_hd : 0 ≤ D) (hu : 1 ≤ u) (hk : 1 ≤ κ) :
    0 ≤ jEnvelope u κ ∧ 0 ≤ roundEnvelope D κ ∧ 0 ≤ capEnvelope κ := by
  have hu' := Real.log_nonneg hu
  have hk' := Real.log_nonneg hk
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 ≤ log 32 := Real.log_nonneg (by norm_num)
  have h₄ : 1 ≤ √κ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hk
  have h₅ : 0 ≤ log (8*√κ) := Real.log_nonneg (by linarith only [h₄])
  unfold jEnvelope roundEnvelope capEnvelope
  exact ⟨by positivity,by positivity,by positivity⟩

theorem envelope_simplify {D u κ : ℝ} (hd : 1 ≤ D) (hu : D ≤ u) (hk : u ≤ κ) :
    let t := 1+log κ
    jEnvelope u κ ≤ 350*t ∧ roundEnvelope D κ ≤ 200*u^2*t ∧ capEnvelope κ ≤ 100*t := by
  intro t
  have hu₁ : 1 ≤ u := hd.trans hu
  have hκ₁ : 1 ≤ κ := hu₁.trans hk
  have hu₀ : 0 < u := zero_lt_one.trans_le hu₁
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ₁
  have ht : 1 ≤ t := by unfold t; linarith [Real.log_nonneg hκ₁]
  have ht' : 0 ≤ t := by linarith
  have hm : log u ≤ log κ := Real.log_le_log hu₀ hk
  have h₂ := logTwo
  have h₂₀ : 0 < log 2 := by linarith
  have h32 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 32 by norm_num)
  have h8 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)
  have hj : (log 32+2*log κ+(schedulePower+11:ℕ)*log u)/log 2 ≤ 349*t := by
    apply (div_le_iff₀ h₂₀).2
    have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 349*t by positivity)
    norm_num [schedulePower]
    unfold t at h ⊢
    linarith only [h,hm,h32,Real.log_nonneg hκ₁]
  have hq : log (8*√κ)/log 2+1 ≤ 16*t := by
    rw [Real.log_mul (by norm_num) (Real.sqrt_ne_zero'.2 hκ₀),Real.log_sqrt hκ₀.le]
    have h : (log 8+log κ/2)/log 2 ≤ 15*t := by
      apply (div_le_iff₀ h₂₀).2
      have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 15*t by positivity)
      unfold t at h ⊢
      linarith only [h,h8,Real.log_nonneg hκ₁]
    linarith only [h,ht]
  have hd0 : 0 ≤ D := by linarith
  have hD2 := pow_le_pow_left₀ hd0 hu 2
  have hU2 : 1 ≤ u^2 := one_le_pow₀ hu₁
  have hUt : 1 ≤ u^2*t := by nlinarith [mul_nonneg (sub_nonneg.mpr hU2) (sub_nonneg.mpr ht)]
  refine ⟨by unfold jEnvelope; linarith only [hj,ht],?_,?_⟩
  · unfold roundEnvelope
    calc
      _ ≤ 2+8*D^2*(16*t) := by gcongr
      _ ≤ 2+8*u^2*(16*t) := by gcongr
      _ ≤ _ := by nlinarith only [hUt]
  · unfold capEnvelope
    linarith only [hq,ht]

theorem query_le_scalar {D u κ : ℝ} (hd : 1 ≤ D) (hu : 1 ≤ u) (hk : 1 ≤ κ) :
    queryEnvelope D u κ ≤ scalarEnvelope D u κ := by
  have hD : 0 ≤ D := by linarith
  obtain ⟨hj,hr,hc⟩ := envelope_nonneg hD hu hk
  let N := nCoefficient*u^20
  let j := jEnvelope u κ
  let r := roundEnvelope D κ
  let f := 2*(D+1)*D*(j+1)
  have hN : 0 ≤ N := by unfold N nCoefficient; norm_num [scheduleCstep,scheduleC,scheduleK]; positivity
  have hf : 0 ≤ f+1 := by unfold f j; positivity
  have hR : 2*D*r ≤ r*(22*D^2+11*D+16) := by
    rw [mul_comm (2*D) r]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg D]) hr
  have hF : f+1 ≤ D^2+9*D+4+(f+1)*(12*D^2+11*D+13) := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 12*D^2+11*D+13 by nlinarith [sq_nonneg D]) hf
    rw [mul_one] at h
    nlinarith only [h,hD,sq_nonneg D]
  have hP := mul_le_mul_of_nonneg_left hF hN
  change 2*D*r+N*(f+1) ≤ 2*N+3*j+capEnvelope κ+190+D+4*D^2+r*(22*D^2+11*D+16)+
    N*(D^2+9*D+4+(f+1)*(12*D^2+11*D+13))
  linarith only [hR,hP,hN,hj,hc,hD,sq_nonneg D]

theorem scalar_envelope_simple {D u κ : ℝ} (hd : 1 ≤ D) (hu : D ≤ u) (hk : u ≤ κ) :
    scalarEnvelope D u κ ≤ jointCoefficient*u^24*(1+log κ) := by
  let t := 1+log κ
  let C := nCoefficient
  let N := C*u^20
  let j := jEnvelope u κ
  let r := roundEnvelope D κ
  let f := 2*(D+1)*D*(j+1)
  have hu₁ : 1 ≤ u := hd.trans hu
  have hκ : 1 ≤ κ := hu₁.trans hk
  have hd0 : 0 ≤ D := by linarith
  have hu0 : 0 ≤ u := by linarith
  have ht : 1 ≤ t := by unfold t; linarith [Real.log_nonneg hκ]
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hj,hr,hc⟩ := envelope_simplify hd hu hk
  obtain ⟨hj0,hr0,_⟩ := envelope_nonneg hd0 hu₁ hκ
  have hC : 0 ≤ C := by unfold C nCoefficient; norm_num [scheduleCstep,scheduleC,scheduleK]
  have hN : 0 ≤ N := by positivity
  have hu2 : 1 ≤ u^2 := one_le_pow₀ hu₁
  have hu4 : 1 ≤ u^4 := one_le_pow₀ hu₁
  have hu24 : 1 ≤ u^24 := one_le_pow₀ hu₁
  have hDu : D ≤ u^2 := hu.trans (by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu₁)])
  have hD2 := pow_le_pow_left₀ hd0 hu 2
  have hu2t : u^2 ≤ u^2*t := by exact (le_mul_iff_one_le_right (by positivity : 0 < u^2)).2 ht
  have ht2 : t ≤ u^2*t := by exact (le_mul_iff_one_le_left (by linarith : 0 < t)).2 hu2
  have hfu : f ≤ 1404*u^2*t := by
    have hj' : j+1 ≤ 351*t := by change j ≤ 350*t at hj; linarith only [hj,ht]
    have h1 : D+1 ≤ 2*u := by linarith only [hu,hu₁]
    calc
      f ≤ 2*(2*u)*u*(351*t) := by unfold f; gcongr
      _ = _ := by ring
  have hf1 : f+1 ≤ 1405*u^2*t := by nlinarith only [hfu,hu2t,hu2]
  have hR : r*(22*D^2+11*D+16) ≤ 9800*u^4*t := by
    have hr1 : 22*D^2+11*D+16 ≤ 49*u^2 := by linarith only [hDu,hD2,hu2]
    calc
      _ ≤ (200*u^2*t)*(49*u^2) := by exact mul_le_mul hr hr1 (by positivity) (by positivity)
      _ = _ := by ring
  have hu4t : u^2 ≤ u^4*t := (pow_le_pow_right₀ hu₁ (by omega : 2 ≤ 4)).trans
    ((le_mul_iff_one_le_right (by positivity : 0 < u^4)).2 ht)
  have hP : D^2+9*D+4+(f+1)*(12*D^2+11*D+13) ≤ 50594*u^4*t := by
    have hcoef : 12*D^2+11*D+13 ≤ 36*u^2 := by linarith only [hDu,hD2,hu2]
    have hbase : D^2+9*D+4 ≤ 14*u^2 := by linarith only [hDu,hD2,hu2]
    have hrest := mul_le_mul hf1 hcoef (show 0 ≤ 12*D^2+11*D+13 by positivity) (by positivity)
    nlinarith only [hrest,hbase,hu4t]
  have hE := mul_le_mul_of_nonneg_left hP hN
  have hE' : N*(D^2+9*D+4+(f+1)*(12*D^2+11*D+13)) ≤ 50594*C*u^24*t := by
    exact hE.trans_eq (by unfold N; ring)
  have h20 : u^20 ≤ u^24*t := (pow_le_pow_right₀ hu₁ (by omega : 20 ≤ 24)).trans
    ((le_mul_iff_one_le_right (by positivity : 0 < u^24)).2 ht)
  have hNR : N ≤ C*u^24*t := (mul_le_mul_of_nonneg_left h20 hC).trans_eq (by ring)
  have hT : t ≤ u^24*t := by exact (le_mul_iff_one_le_left (by linarith : 0 < t)).2 hu24
  have hR' : u^4*t ≤ u^24*t := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu₁ (by omega)) ht0
  have hD' := hu4t.trans hR'
  have hR'' : r*(22*D^2+11*D+16) ≤ 9800*(u^24*t) := by
    calc
      _ ≤ 9800*u^4*t := hR
      _ = 9800*(u^4*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR' (by norm_num)
  have hj' : j ≤ 350*(u^24*t) := hj.trans
    (mul_le_mul_of_nonneg_left hT (by norm_num))
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 100))
  have hunit : 1 ≤ u^24*t := ht.trans hT
  have hC' : 0 ≤ C*u^24*t := by positivity
  change 2*N+3*j+capEnvelope κ+190+D+4*D^2+r*(22*D^2+11*D+16)+
    N*(D^2+9*D+4+(f+1)*(12*D^2+11*D+13)) ≤ 200000*(C+1)*u^24*t
  nlinarith only [hE',hNR,hR'',hj',hc',hunit,hD2.trans hD',hDu.trans hD',hC']

theorem large_branch_envelopes {D u κ : ℝ} (hd : 1 ≤ D) (hu : D ≤ u)
    (hk : κ > u^thresholdPower) :
    queryEnvelope D u κ ≤ 4*jointCoefficient*√κ ∧ scalarEnvelope D u κ ≤ 4*jointCoefficient*√κ := by
  have hu₁ : 1 ≤ u := hd.trans hu
  have h : 1 ≤ thresholdPower := by decide
  have huk : u ≤ κ := (by simpa only [pow_one] using pow_le_pow_right₀ hu₁ h : u ≤ u^thresholdPower).trans hk.le
  have hk₁ := hu₁.trans huk
  have hC : 0 ≤ jointCoefficient := by
    norm_num [jointCoefficient,nCoefficient,scheduleCstep,scheduleC,scheduleK]
  have hs := (scalar_envelope_simple hd hu huk).trans
    (polynomial_absorbed hu₁ hk₁ hC hk (by omega : 24 ≤ 32))
  exact ⟨(query_le_scalar hd hu₁ hk₁).trans hs,hs⟩

end
end ColdStartV13.ConditionSplitBounds
