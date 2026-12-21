import ColdStartV13.VisitTerminalRefreshPrecision
import ColdStartV13.VisitPrecisionAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace ColdStartV13.VisitTerminalRefreshBracket
open Set Real MeasureTheory
open ColdStartV13.VisitPrecisionAverage
noncomputable section

def driftWeight (p : ℝ) := exp (-p)*(2*p*(1+p))
def driftSlope (p : ℝ) := exp (-p)*(2+4*p-2*p*(1+p))

theorem drift_deriv (p : ℝ) : HasDerivAt driftWeight (driftSlope p) p := by
  have h := ((hasDerivAt_id p).neg.exp).mul
    (((hasDerivAt_id p).const_mul 2).mul ((hasDerivAt_id p).const_add 1))
  convert h using 1
  · funext q
    change exp (-q)*(2*q*(1+q)) = exp (-q)*((2*q)*(1+q))
    rfl
  · change exp (-p)*(2+4*p-2*p*(1+p)) =
      exp (-p)*(-1)*((2*p)*(1+p))+
        exp (-p)*(2*1*(1+p)+2*p*1)
    ring

def budget (L : ℝ) := 1+4*(1+endPoint L)^2*(1+exp 1)

/-- Original normalized precision bracket applied to the true OU
pairing transport. Both p-boundaries are kept: in contrast with the
projection-loss dissipation, neither signed pairing endpoint has a
favorable sign. -/
theorem rate_bound (b bp bt : ℝ→ℝ) {L S : ℝ}
    (hL : 1≤L) (hS : 0≤S)
    (hb : ContinuousOn b (Icc 10 (endPoint L)))
    (hbp : ContinuousOn bp (Icc 10 (endPoint L)))
    (hd : ∀ p∈Ioo 10 (endPoint L), HasDerivAt b (bp p) p)
    (htr : ∀ p∈Icc 10 (endPoint L), bt p = -b p - 2*p*(1+p)*bp p)
    (hB : ∀ p∈Icc 10 (endPoint L), |b p|≤S) :
    |average L bt| ≤ budget L*S := by
  let M := endPoint L
  let K := 2*(1+M)^2
  let N := normalization L
  let γ := fun p : ℝ => exp (-p)
  have hM : 10≤M := by dsimp [M,endPoint]; linarith
  have hK : 0≤K := by dsimp [K]; positivity
  have hN : 0<N := normalization_pos hL
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  have hW : Continuous driftWeight := by unfold driftWeight; fun_prop
  have hQ : Continuous driftSlope := by unfold driftSlope; fun_prop
  have hi₀ : IntervalIntegrable (fun p=>γ p*b p) volume 10 M :=
    (hγ.continuousOn.mul hb).intervalIntegrable_of_Icc hM
  have hi₁ : IntervalIntegrable (fun p=>driftWeight p*bp p) volume 10 M :=
    (hW.continuousOn.mul hbp).intervalIntegrable_of_Icc hM
  have hi₂ : IntervalIntegrable (fun p=>driftSlope p*b p) volume 10 M :=
    (hQ.continuousOn.mul hb).intervalIntegrable_of_Icc hM
  have hIbp : (∫ p in (10:ℝ)..M, driftWeight p*bp p) =
      driftWeight M*b M-driftWeight 10*b 10-∫ p in (10:ℝ)..M, driftSlope p*b p := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hW.continuousOn (by simpa only [uIcc_of_le hM] using hb)
      (fun p _=>drift_deriv p) _ (hQ.intervalIntegrable _ _) (hbp.intervalIntegrable_of_Icc hM)
    intro p hp
    exact hd p (by simpa only [min_eq_left hM,max_eq_right hM] using hp)
  have htr' : (∫ p in (10:ℝ)..M, γ p*bt p) =
      -(∫ p in (10:ℝ)..M, γ p*b p)-(∫ p in (10:ℝ)..M, driftWeight p*bp p) := by
    have hsplit :
        (∫ p in (10:ℝ)..M, -(γ p*b p)-driftWeight p*bp p) =
          (∫ p in (10:ℝ)..M, -(γ p*b p))-(∫ p in (10:ℝ)..M, driftWeight p*bp p) :=
      intervalIntegral.integral_sub
        (show IntervalIntegrable (fun p=> -(γ p*b p)) volume 10 M from hi₀.neg) hi₁
    calc
      _ = ∫ p in (10:ℝ)..M, -(γ p*b p)-driftWeight p*bp p := by
        apply intervalIntegral.integral_congr
        intro p hp
        change γ p*bt p= -(γ p*b p)-driftWeight p*bp p
        rw [htr p (by simpa only [uIcc_of_le hM] using hp)]
        unfold driftWeight γ
        ring
      _ = _ := hsplit.trans (by rw [intervalIntegral.integral_neg])
  have hpoly (p : ℝ) (hp : p∈Icc 10 M) :
      0≤2*p*(1+p) ∧ 2*p*(1+p)≤K ∧ 0≤2+4*p ∧ 2+4*p≤K := by
    have h0 : 0≤p := by linarith [hp.1]
    have hP : p≤M := hp.2
    have hpm : 0≤1+p := by linarith
    have hmp : 1+p≤1+M := by linarith
    have hpq : 2*p*(1+p)≤2*(1+M)^2 := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith : p≤1+M) hmp hpm (by linarith : 0≤1+M)) (by norm_num)
    have ht : 2+4*p≤2*(1+M)^2 := by
      nlinarith only [hP,sq_nonneg M]
    exact ⟨by positivity,hpq,by positivity,ht⟩
  have hwb (p : ℝ) (hp : p∈Icc 10 M) : |driftWeight p*b p| ≤ K*(exp 1*N)*S := by
    obtain ⟨hpos,hcap,_,_⟩ := hpoly p hp
    have he : γ p ≤ exp 1*N := by
      calc
        _ ≤ exp (-(10:ℝ)) := exp_le_exp.mpr (neg_le_neg hp.1)
        _ = exp 1*exp (-11) := by rw [←exp_add]; congr 1; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (normalization_lower hL) (exp_pos _).le
    rw [abs_mul,driftWeight,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg hpos]
    calc
      _ ≤ (γ p*K)*S := mul_le_mul
        (mul_le_mul_of_nonneg_left hcap (exp_pos _).le) (hB p hp) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_comm (γ p) K]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK) hS
  have hc₀ : |∫ p in (10:ℝ)..M, γ p*b p|≤N*S := by
    refine (intervalIntegral.abs_integral_le_integral_abs hM).trans ?_
    change (∫ p in (10:ℝ)..M, |γ p*b p|)≤(∫ p in (10:ℝ)..M,γ p)*S
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hM hi₀.abs ((hγ.intervalIntegrable _ _).mul_const S)
    intro p hp
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hB p hp) (exp_pos _).le
  have hc₂ : |∫ p in (10:ℝ)..M, driftSlope p*b p|≤N*(2*K*S) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hM).trans ?_
    change (∫ p in (10:ℝ)..M, |driftSlope p*b p|)≤(∫ p in (10:ℝ)..M,γ p)*(2*K*S)
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hM hi₂.abs ((hγ.intervalIntegrable _ _).mul_const _)
    intro p hp
    obtain ⟨hAp,hA,hBp,hB'⟩ := hpoly p hp
    have hcap : |2+4*p-2*p*(1+p)|≤2*K := by
      calc
        _ ≤ |2+4*p|+|2*p*(1+p)| := abs_sub _ _
        _ ≤ 2*K := by rw [abs_of_nonneg hAp,abs_of_nonneg hBp]; linarith
    rw [abs_mul,driftSlope,abs_mul,abs_of_pos (exp_pos _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hcap (hB p hp) (abs_nonneg _)
      (by positivity)) (exp_pos _).le
  have hraw : |∫ p in (10:ℝ)..M, γ p*bt p| ≤ N*S+2*(K*(exp 1*N)*S)+N*(2*K*S) := by
    rw [htr',hIbp]
    calc
      _ ≤ |-(∫ p in (10:ℝ)..M, γ p*b p)|+
          (|driftWeight M*b M-driftWeight 10*b 10|+|∫ p in (10:ℝ)..M, driftSlope p*b p|) :=
        (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
      _ ≤ _ := by
        rw [abs_neg]
        have he := (abs_sub (driftWeight M*b M) (driftWeight 10*b 10)).trans
          (add_le_add (hwb M ⟨hM,le_rfl⟩) (hwb 10 ⟨le_rfl,hM⟩))
        linarith
  change |(∫ p in (10:ℝ)..M, γ p*bt p)/N|≤budget L*S
  rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
  convert hraw using 1
  dsimp [budget,K,M]
  ring

end
end ColdStartV13.VisitTerminalRefreshBracket
#print axioms ColdStartV13.VisitTerminalRefreshBracket.drift_deriv
#print axioms ColdStartV13.VisitTerminalRefreshBracket.rate_bound
