import ColdStartV13.VisitScheduledAccuracy

/-! Scalar budget for the actual v13 decoder path and posterior radius.
The K-path sum of local ε₀⁸ fits costs at most ε₀⁴; the
q-polynomial center moment loss is paid by the small leaf radius. -/
namespace ColdStartV13.VisitDecoderSchedule

open scoped BigOperators
open ColdStartV13.VisitScheduledAccuracy

noncomputable section

theorem path_fit_budget {q e : ℝ} {H K : ℕ}
    (hq : 0<q) (hq₂ : q≤1/2) (hH : H≤K) (h4 : 4∣K)
    (he : e=q^(K/4)) (η : ℕ→ℝ) (hη : ∀ i<H, η i≤e^8) :
    (∑ i ∈ Finset.range H, η i) ≤ e^4 := by
  have hpow : 4*(K/4)=K := Nat.mul_div_cancel' h4
  have he4 : e^4=q^K := by rw [he,← pow_mul,mul_comm,hpow]
  calc
    _ ≤ (H:ℝ)*e^8 := by
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
        Finset.sum_le_sum (s:=Finset.range H) (fun i hi => hη i (Finset.mem_range.mp hi))
    _ = ((H:ℝ)*q^K)*q^K := by rw [show (8:ℕ)=4+4 by decide,pow_add,he4,mul_assoc]
    _ ≤ _ := by
      rw [he4]
      exact (mul_le_mul_of_nonneg_right (all_clock_residuals_le_one hq hq₂ hH) (by positivity)).trans_eq
        (one_mul _)

theorem leaf_radial_budget {q e a r B J M : ℝ} {p K : ℕ}
    (hq : 0<q) (hq₂ : q≤1/2) (h4 : 4∣K) (hK : 4*(p+4)≤K) (he : e=q^(K/4))
    (ha : 0≤a) (ha1 : a≤1) (hr : 0≤r) (hr1 : r≤q^(K-2))
    (hB : 0≤B) (hBM : √B≤M) (hJ : 0≤J) (hJbound : J≤((q^p)⁻¹*M)^2) :
    √(2*r^2*B+a^2*r^4*J) ≤ e^3*M := by
  let P := (q^p)⁻¹
  have hM : 0≤M := (Real.sqrt_nonneg B).trans hBM
  have hq₁ : q≤1 := hq₂.trans (by norm_num)
  have hP1 : 1≤P := by
    dsimp [P]
    simpa only [inv_one] using inv_anti₀ (by positivity : 0<q^p) (pow_le_one₀ hq.le hq₁ (n:=p))
  have hr2 : r≤1 := hr1.trans (pow_le_one₀ hq.le hq₁)
  have hB' : B≤(P*M)^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg B)
      (hBM.trans (by simpa using mul_le_mul_of_nonneg_right hP1 hM)) 2
    rwa [Real.sq_sqrt hB] at hh
  have hR₁ : 2*r^2*B≤2*r^2*(P*M)^2 := mul_le_mul_of_nonneg_left hB' (by positivity)
  have hR₂ : a^2*r^4*J≤r^2*(P*M)^2 := by
    have hA : a^2≤1 := pow_le_one₀ ha ha1
    have hR : r^4≤r^2 := pow_le_pow_of_le_one hr hr2 (by decide)
    have hAR : a^2*r^4≤r^2 := by
      exact (mul_le_mul hA hR (by positivity) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
    exact mul_le_mul hAR hJbound hJ (by positivity)
  have hRs : 2*r^2*B+a^2*r^4*J≤(r*(3*P)*M)^2 := by
    have hn : 0≤r^2*(P*M)^2 := by positivity
    calc
      _ ≤ 2*r^2*(P*M)^2+r^2*(P*M)^2 := add_le_add hR₁ hR₂
      _ ≤ 9*(r^2*(P*M)^2) := by linarith only [hn]
      _ = _ := by ring
  have hqpow : 3≤(q^2)⁻¹ := by
    have hh := inv_anti₀ (by positivity : 0<q^2) (pow_le_pow_left₀ hq.le hq₂ 2)
    norm_num at hh
    linarith only [hh]
  have hC : 3*P≤(q^(p+2))⁻¹ := by
    refine (mul_le_mul_of_nonneg_right hqpow (by unfold P; positivity)).trans_eq ?_
    simp only [P,← mul_inv,← pow_add,add_comm]
  have hBnd : r*(3*P)≤e^3 :=
    physical_weighted_error_e3 hq hq₁ h4 (p:=p+2) (by omega)
      he hr1 (by unfold P; positivity) hC
  refine (Real.sqrt_le_sqrt hRs).trans ?_
  rw [Real.sqrt_sq (by unfold P; positivity)]
  exact mul_le_mul_of_nonneg_right hBnd hM

theorem final_decoder_budget {q e D R B M : ℝ} {K : ℕ}
    (hq : 0<q) (hq₂ : q≤1/2) (hK : 16≤K) (he : e=q^(K/4)) (hM : 1≤M)
    (hD : D≤e^3*M) (hR : R≤e^3*M) (hB : B≤e^4) :
    D+R+B≤e^2*M := by
  have he0 : 0<e := by rw [he]; positivity
  have he' : e≤1/16 := by
    rw [he]
    refine (pow_le_pow_of_le_one hq.le (hq₂.trans (by norm_num)) (show 4≤K/4 by omega)).trans ?_
    exact (pow_le_pow_left₀ hq.le hq₂ 4).trans_eq (by norm_num)
  have hB' : B≤e^3*M := by
    calc
      _ ≤ e^4 := hB
      _ = e^3*e := by rw [pow_succ]
      _ ≤ e^3*M := mul_le_mul_of_nonneg_left (by linarith only [he',hM]) (by positivity)
  calc
    _ ≤ 3*(e^3*M) := by linarith only [hD,hR,hB']
    _ = (3*e)*(e^2*M) := by ring
    _ ≤ 1*(e^2*M) := mul_le_mul_of_nonneg_right (by linarith only [he']) (by positivity)
    _ = _ := one_mul _

end
end ColdStartV13.VisitDecoderSchedule

#print axioms ColdStartV13.VisitDecoderSchedule.path_fit_budget
#print axioms ColdStartV13.VisitDecoderSchedule.leaf_radial_budget
#print axioms ColdStartV13.VisitDecoderSchedule.final_decoder_budget
