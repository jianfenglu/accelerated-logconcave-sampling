import ColdStartV13.FreshClockPrecision

/-! Polynomial magnification of source clock primitives. The graded
angle, speed and observation radii never change the asymptotic fit
requirement: the exact source quantities cost at most ε₀⁻¹⁰. -/
namespace ColdStartV13.FreshReadoutLoss
open ColdStartV13.Precision ColdStartV13.FreshClockPrecision

noncomputable section

/-- Manuscript §4–5: R≥q², r≥q^K and rδ≤q⁻¹⁶ imply concrete
bounds for every inverse radius and differentiated clock factor. -/
theorem source_amplification {q e r δ R : ℝ} {K L : ℕ}
    (hq : 0<q) (hq1 : q≤1) (hK : 16≤K) (h4 : 4∣K) (he : e=q^(K/4))
    (hL : 0<L) (heL : e=((2:ℝ)^L)⁻¹)
    (hr : q^K≤r) (hτ : r*δ≤(q^16)⁻¹) (hR : q^2≤R) :
    r⁻¹≤(e^4)⁻¹ ∧ (R^2/(L:ℝ))⁻¹≤(e^2)⁻¹ ∧
    δ≤(e^8)⁻¹ ∧ δ/(R^2/(L:ℝ))≤(e^10)⁻¹ := by
  have he0 : 0<e := by rw [he]; positivity
  have hL0 : 0<(L:ℝ) := by exact_mod_cast hL
  have hr0 : 0<r := lt_of_lt_of_le (pow_pos hq _) hr
  have hR0 : 0<R := lt_of_lt_of_le (pow_pos hq _) hR
  have hpow : 4*(K/4)=K := Nat.mul_div_cancel' h4
  have he4 : e^4=q^K := by rw [he,← pow_mul,mul_comm,hpow]
  have hinv : r⁻¹≤(e^4)⁻¹ := by rw [he4]; exact inv_anti₀ (by positivity) hr
  have heq : e≤q^4 := by rw [he]; exact pow_le_pow_of_le_one hq.le hq1 (by omega)
  have heL' : (L:ℝ)≤e⁻¹ := by rw [heL,inv_inv]; exact_mod_cast (show L < 2^L from Nat.lt_two_pow_self).le
  have hR2 : e≤R^2 := heq.trans ((pow_le_pow_left₀ (by positivity) hR 2).trans_eq' (by ring))
  have hψ : (R^2/(L:ℝ))⁻¹ ≤ (e^2)⁻¹ := by
    rw [inv_div,div_eq_mul_inv]
    refine (mul_le_mul heL' (inv_anti₀ he0 hR2) (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_inv,pow_two]
  have h16 : (q^16)⁻¹≤(e^4)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact (pow_le_pow_left₀ he0.le heq 4).trans_eq (by rw [← pow_mul])
  have hδ' : δ≤(e^8)⁻¹ := by
    have ht := (le_div_iff₀ hr0).2 (by simpa only [mul_comm] using hτ)
    rw [div_eq_mul_inv] at ht
    refine ht.trans ((mul_le_mul h16 hinv (by positivity) (by positivity)).trans_eq ?_)
    rw [← mul_inv,← pow_add]
  refine ⟨hinv,hψ,hδ',?_⟩
  rw [div_eq_mul_inv]
  refine (mul_le_mul hδ' hψ (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_inv,← pow_add]

section Read
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The six primitive terms of source eq:cube evaluated at one read.
The three horizontal reads retain their signs. -/
def localRead (r t θ δ ψ : ℝ) (x W G : V) (D₀ D₁ Dv Du Gd Zv : V) : V :=
  x+(r*t) • (W+r • (D₁-D₀-Dv)-(δ/ψ) • Du)+(r*θ) • (G+δ • Gd+(r*ψ) • Zv)

theorem localRead_error {r t θ δ ψ e : ℝ}
    (hr : 0≤r) (hr1 : r≤1) (ht : |t|≤1) (hθ : |θ|≤1)
    (hδ : 0≤δ) (hψ : 0<ψ) (hψ1 : ψ≤1)
    (he : 0<e) (he4 : e≤1/4)
    (hδ8 : δ≤(e^8)⁻¹) (hδψ : δ/ψ≤(e^10)⁻¹)
    (x W G D₀ D₁ Dv Du Gd Zv E₀ E₁ Ev Eu Ge Ze : V)
    (h₀ : ‖D₀-E₀‖≤e^21) (h₁ : ‖D₁-E₁‖≤e^21) (hv : ‖Dv-Ev‖≤e^21)
    (hu : ‖Du-Eu‖≤e^21) (hg : ‖Gd-Ge‖≤e^21) (hz : ‖Zv-Ze‖≤e^21) :
    ‖localRead r t θ δ ψ x W G D₀ D₁ Dv Du Gd Zv-
      localRead r t θ δ ψ x W G E₀ E₁ Ev Eu Ge Ze‖≤e^9 := by
  let q := e^21
  have hq : 0≤q := by unfold q; positivity
  have hδ0 : 0≤δ/ψ := by positivity
  have he1 : e≤1 := by linarith only [he4]
  have iE : 1≤(e^10)⁻¹ := by
    simpa only [inv_one] using inv_anti₀ (by positivity : 0<e^10)
      (pow_le_one₀ he.le he1 (n:=10))
  have h98 : (e^8)⁻¹≤(e^10)⁻¹ := inv_anti₀ (by positivity)
    (pow_le_pow_of_le_one he.le he1 (by decide))
  have hdiff : localRead r t θ δ ψ x W G D₀ D₁ Dv Du Gd Zv-
      localRead r t θ δ ψ x W G E₀ E₁ Ev Eu Ge Ze =
      (r*t) • (r • ((D₁-E₁)-(D₀-E₀)-(Dv-Ev))-(δ/ψ) • (Du-Eu)) +
      (r*θ) • (δ • (Gd-Ge)+(r*ψ) • (Zv-Ze)) := by
    simp only [localRead,smul_add,smul_sub]
    abel
  have ht' : |r*t|≤1 := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left ht hr).trans (by simpa using hr1)
  have hθ' : |r*θ|≤1 := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hθ hr).trans (by simpa using hr1)
  have hL : ‖r • ((D₁-E₁)-(D₀-E₀)-(Dv-Ev))-(δ/ψ) • (Du-Eu)‖ ≤
      3*q+(e^10)⁻¹*q := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hδ0]
    apply add_le_add _ (mul_le_mul hδψ hu (norm_nonneg _) (by positivity))
    have h := (norm_sub_le ((D₁-E₁)-(D₀-E₀)) (Dv-Ev)).trans
      (add_le_add (norm_sub_le (D₁-E₁) (D₀-E₀)) le_rfl)
    have hh : ‖(D₁-E₁)-(D₀-E₀)-(Dv-Ev)‖ ≤ 3*q :=
      h.trans ((add_le_add (add_le_add h₁ h₀) hv).trans_eq (by unfold q; ring))
    exact (mul_le_mul_of_nonneg_left hh hr).trans (mul_le_of_le_one_left (by positivity) hr1)
  have hR : ‖δ • (Gd-Ge)+(r*ψ) • (Zv-Ze)‖ ≤ (e^10)⁻¹*q+q := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hδ,abs_of_nonneg (by positivity : 0≤r*ψ)]
    have hψ' : r*ψ≤1 := (mul_le_mul_of_nonneg_left hψ1 hr).trans (by simpa using hr1)
    exact add_le_add (mul_le_mul (hδ8.trans h98) hg (norm_nonneg _) (by positivity))
      ((mul_le_mul_of_nonneg_left hz (by positivity)).trans (mul_le_of_le_one_left hq hψ'))
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht')
    (mul_le_of_le_one_left (norm_nonneg _) hθ')).trans ((add_le_add hL hR).trans ?_)
  have hconst : 6≤(e^2)⁻¹ := by
    have hi := inv_anti₀ (by positivity : 0<e^2) (pow_le_pow_left₀ he.le he4 2)
    norm_num at hi
    linarith only [hi]
  calc
    _ ≤ (6*(e^10)⁻¹)*q := by
      have hi := mul_le_mul_of_nonneg_right iE hq
      simp only [one_mul] at hi
      nlinarith only [hi]
    _ ≤ (e^(12:ℕ))⁻¹*q := by
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hconst (by positivity)).trans_eq ?_) hq
      rw [← mul_inv,← pow_add]
    _ = e^9 := by unfold q; rw [show (21:ℕ)=12+9 by decide,pow_add,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 12 he.ne'),one_mul]

end Read
end
end ColdStartV13.FreshReadoutLoss

#print axioms ColdStartV13.FreshReadoutLoss.source_amplification
#print axioms ColdStartV13.FreshReadoutLoss.localRead_error
