import ColdStartV13.VisitScales

/-!
# Exact weights for the comparison/physical traversal error

The reference amplification is q⁻¹⁶ even when the referenced row was
created in an earlier table. Physical and off-tree depths are counted
from the initial row, i.e. source depth h is formal depth h−1.
-/
namespace ColdStartV13.VisitErrorWeights

open Real
open ColdStartV13.VisitScales ColdStartV13.Precision

noncomputable section

def outputs (q : ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | n+1, t => U q (outputs q n t)

@[simp] theorem outputs_zero (q t : ℝ) : outputs q 0 t = t := rfl
@[simp] theorem outputs_succ (q : ℝ) (n : ℕ) (t : ℝ) :
    outputs q (n+1) t = U q (outputs q n t) := rfl

theorem outputs_add (q : ℝ) (m n : ℕ) (t : ℝ) :
    outputs q (m+n) t = outputs q m (outputs q n t) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,outputs_succ,ih,outputs_succ]

theorem outputs_nonneg (q : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ outputs q n t := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [outputs_succ,U]
    exact mul_nonneg ih ((sq_nonneg q).trans (R_lower q _))

theorem outputs_mono (q : ℝ) (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    outputs q n x ≤ outputs q n y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [outputs_succ,outputs_succ]
    exact U_mono q (outputs_nonneg q n hx) ih

theorem outputs_lower (q : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (q^2)^n*t ≤ outputs q n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [outputs_succ,U,pow_succ]
    calc
      _ = ((q^2)^n*t)*q^2 := by ring
      _ ≤ outputs q n t*q^2 := mul_le_mul_of_nonneg_right ih (sq_nonneg q)
      _ ≤ _ := mul_le_mul_of_nonneg_left (R_lower q _) (outputs_nonneg q n ht)

theorem outputs_bounds {q t : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    (ht : 0 < t) (hCap : t ≤ cap q) (n : ℕ) :
    0 < outputs q n t ∧ outputs q n t ≤ t ∧
      outputs q n t ≤ t*(R q t)^n := by
  induction n with
  | zero => simp only [outputs_zero,pow_zero,mul_one]; exact ⟨ht,le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨hp,hLe,hGeom⟩ := ih
    have h := one_step hq hq₂ hp (hLe.trans hCap)
    refine ⟨h.2.2.1,h.2.2.2.1.trans hLe,?_⟩
    rw [outputs_succ,U,pow_succ,← mul_assoc]
    exact mul_le_mul hGeom (R_mono q hLe) (R_pos hq _).le (by positivity [R_pos hq t])

theorem outputs_below_one {q t : ℝ} (hq : q^2 ≤ 1) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (n : ℕ) : outputs q n t = (q^2)^n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : outputs q n t ≤ 1 := by
      rw [ih]
      exact (mul_le_of_le_one_left ht (pow_le_one₀ (sq_nonneg q) hq)).trans ht₁
    rw [outputs_succ,U,R_small q hh,ih,pow_succ]
    ring

theorem outputs_time_anti {q t : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    (ht : 0 < t) (hCap : t ≤ cap q) :
    Antitone (fun n => outputs q n t) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨hp,hLe,_⟩ := outputs_bounds hq hq₂ ht hCap n
  exact (one_step hq hq₂ hp (hLe.trans hCap)).2.2.2.1

/-- A reference child has (R(V(t))≤sqrt{R(t)}). This avoids using
any real-power oracle: the only exponent facts are integer powers
and the exact three-square-root implementation of the eighth root. -/
theorem reference_radius_sqrt {q t : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    (ht : 0 < t) (hCap : t ≤ cap q) : R q (V q t) ≤ √(R q t) := by
  let b := R q t
  let v := V q t
  have hb : 0 < b := R_pos hq t
  have h := one_step hq hq₂ ht hCap
  have hb₁ : b ≤ 1 := h.2.1.trans (by norm_num)
  have hv : 0 ≤ v := ht.le.trans h.2.2.2.2.1
  have h1 : q^2 ≤ √b := (R_lower q t).trans
    ((Real.le_sqrt hb.le hb.le).2 ((pow_le_pow_of_le_one hb.le hb₁ (show 1 ≤ 2 by decide)).trans_eq (pow_one _)))
  have h2 : q^2*eighth v ≤ √b := by
    apply (pow_le_pow_iff_left₀ (by unfold eighth; positivity : 0 ≤ q^2*eighth v)
      (Real.sqrt_nonneg b) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow,eighth_pow hv,show (√b)^8 = ((√b)^2)^4 by rw [← pow_mul],Real.sq_sqrt hb.le]
    have ht8 : (q^2)^8*t ≤ b^8 := by
      have hE : q^2*eighth t ≤ b := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
      have hh := pow_le_pow_left₀ (show 0 ≤ q^2*eighth t by unfold eighth; positivity) hE 8
      rwa [mul_pow,eighth_pow ht.le] at hh
    change (q^2)^8*(t/(2*b)^3) ≤ b^4
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    refine ht8.trans ?_
    have hh := mul_le_mul_of_nonneg_left hb₁ (show 0 ≤ b^7 by positivity)
    rw [← pow_succ,show (7:ℕ)+1=8 by decide,mul_one] at hh
    nlinarith only [hh,pow_nonneg hb.le 7]
  unfold R
  rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_one]
  exact max_le h1 h2

theorem six_outputs_undo_reference {q t : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    (ht : 0 < t) (hCap : t ≤ cap q) : outputs q 6 (V q t) ≤ t := by
  let b := R q t
  let v := V q t
  have h := one_step hq hq₂ ht hCap
  have hv : 0 < v := ht.trans_le h.2.2.2.2.1
  have hb : 0 < b := R_pos hq t
  have hp := outputs_bounds hq hq₂ hv h.2.2.2.2.2 6
  have hr := reference_radius_sqrt hq hq₂ ht hCap
  have h6 : (R q v)^6 ≤ b^3 := by
    have ht := pow_le_pow_left₀ (R_pos hq v).le hr 6
    rwa [show (6:ℕ)=2*3 by decide,pow_mul (√b),Real.sq_sqrt hb.le] at ht
  calc
    _ ≤ v*(R q v)^6 := hp.2.2
    _ ≤ v*b^3 := mul_le_mul_of_nonneg_left h6 hv.le
    _ = t/8 := by
      unfold v V
      change (t/(2*b)^3)*b^3 = t/8
      field_simp [hb.ne']
      norm_num
    _ ≤ _ := by linarith

/-- Every reference uses a scale no larger than the originating table's
reference scale, while its caller retains at least that table's output
scale. The loss in comparison weight is exactly bounded by q⁻¹⁶. -/
theorem reference_weight_upper {q t τ ρ : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    (ht : 0 < t) (hCap : t ≤ cap q) (hτ : U q t ≤ τ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ V q t) (k : ℕ) (hk : 1 ≤ k) :
    outputs q (k-1) ρ ≤ (q^16)⁻¹*outputs q k τ := by
  have h6 := (outputs_mono q 6 hρ0 hρ).trans (six_outputs_undo_reference hq hq₂ ht hCap)
  have h7 : outputs q 7 ρ ≤ τ := by
    change U q (outputs q 6 ρ) ≤ τ
    exact (U_mono q (outputs_nonneg q 6 hρ0) h6).trans hτ
  let b := outputs q (k-1) ρ
  have hb : 0 ≤ b := outputs_nonneg q _ hρ0
  have h8 : outputs q 8 b = outputs q k (outputs q 7 ρ) := by
    unfold b
    rw [← outputs_add,← outputs_add,show 8+(k-1) = k+7 by omega]
  have hL := (outputs_lower q 8 hb).trans_eq h8
  have hM := outputs_mono q k (outputs_nonneg q 7 hρ0) h7
  have hP : 0 < q^16 := pow_pos hq _
  have hmul : q^16*b ≤ outputs q k τ := by
    simpa only [← pow_mul,show (2:ℕ)*8=16 by decide] using hL.trans hM
  change b ≤ _
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hP).2 (by simpa only [mul_comm] using hmul)

/-- Any newly created row beyond the parent depth has weight at least
its parent's all-output terminal weight. References to older rows use
the complementary upper bound above. -/
theorem new_row_weight_lower {q t ρ : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    (ht : 0 < t) (hCap : t ≤ cap q) (hρ : U q t ≤ ρ)
    (k j : ℕ) (hkj : j+1 ≤ k) :
    outputs q k t ≤ outputs q j ρ := by
  have h := one_step hq hq₂ ht hCap
  have hp := h.2.2.1
  have hle := h.2.2.2.1
  have hm := outputs_time_anti hq hq₂ hp (hle.trans hCap) (show j ≤ k-1 by omega)
  calc
    _ = outputs q (k-1) (U q t) := by
      rw [← show outputs q 1 t=U q t from rfl,← outputs_add,Nat.sub_add_cancel (by omega)]
    _ ≤ outputs q j (U q t) := hm
    _ ≤ _ := outputs_mono q j hp.le hρ

theorem inScope_scale_lower {q : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    {h : ℕ} {r δ : ℝ} (row : InScope q h r δ) :
    (q^2)^h/4 ≤ r*δ := by
  have hq₁ : q^2 ≤ 1 := by nlinarith
  induction row with
  | initial hl hu => simpa only [pow_zero] using (show (1:ℝ)/4 ≤ _ by linarith)
  | older _ ih =>
    rw [pow_succ,← div_mul_eq_mul_div]
    exact (mul_le_of_le_one_right (by positivity) hq₁).trans ih
  | @output i rr s _ ih =>
    rw [pow_succ,← div_mul_eq_mul_div,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right ih (sq_nonneg q)).trans
      (mul_le_mul_of_nonneg_left (R_lower q _) ((by positivity : 0 ≤ (q^2)^i/4).trans ih))
  | @grid i rr s β prior hβ hβ₁ ih =>
    have ⟨hrr,_,hs,hc,_⟩ := prior.bounds hq hq₂
    have ht : 0 < rr*s := by nlinarith
    have hβp : 0 < β := by linarith only [hβ,R_pos hq (rr*s)]
    rw [mul_div_cancel₀ _ (show rr*β ≠ 0 by positivity),pow_succ,← div_mul_eq_mul_div]
    exact ((mul_le_of_le_one_right (by positivity) hq₁).trans ih).trans
      (one_step hq hq₂ ht hc).2.2.2.2.1

theorem visit_weight_floor {q : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    {K h : ℕ} (hK : 2 ∣ K) (hh : h < K/2)
    {r δ : ℝ} (row : InScope q h r δ) :
    q^(K-2)/4 ≤ outputs q (K/2-1-h) (r*δ) := by
  have hs := inScope_scale_lower hq hq₂ row
  have hn : 0 ≤ r*δ := (by positivity : 0 ≤ (q^2)^h/4).trans hs
  have hpower : 2*(K/2-1) = K-2 := by
    have hd := Nat.mul_div_cancel' hK
    omega
  refine le_trans ?_ (outputs_lower q _ hn)
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (q^2)^(K/2-1-h) by positivity)
  convert hm using 1
  rw [← mul_div_assoc,← pow_add,show K/2-1-h+h = K/2-1 by omega,← pow_mul,hpower]

/-- Exact physical leaf weight: source depth one contributes the
initial row and only K/2−1 output descents remain. -/
theorem physical_leaf_scale {q τ : ℝ} (hq : 0 < q) (hq₂ : q ≤ 1/2)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) {K : ℕ} (hK : 2 ∣ K) (hK2 : 2 ≤ K) :
    outputs q (K/2-1) τ = q^(K-2)*τ ∧ outputs q (K/2-1) τ ≤ q^(K-2) := by
  have hk : 2*(K/2-1) = K-2 := by have := Nat.mul_div_cancel' hK; omega
  have h := outputs_below_one (show q^2 ≤ 1 by nlinarith) hτ hτ₁ (K/2-1)
  rw [← pow_mul,hk] at h
  exact ⟨h,h.trans_le (mul_le_of_le_one_right (by positivity) hτ₁)⟩

end
end ColdStartV13.VisitErrorWeights
