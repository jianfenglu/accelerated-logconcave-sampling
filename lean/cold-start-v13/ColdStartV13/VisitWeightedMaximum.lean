import ColdStartV13.VisitScales

/-!
# Source weighted maximum: returns, creator-chain center drift, and absorption

All local quantities are nonnegative RMS norms supplied by the coupled
physical and comparison traversals. This module does not assume the
desired maximum bound. The explicit residual inputs are the fresh-clock
bound, the affine row drift, and the local posterior score discrepancy.
-/
namespace ColdStartV13.VisitWeightedMaximum

open scoped BigOperators

noncomputable section

/-- Each output child has the same all-output weight as its parent,
and each level spends one local residual budget. -/
theorem output_return_error {V : Type*} (rank : V → ℕ) (b err : V → ℝ)
    {D δ : ℝ}
    (children : V → Finset V) (ω : V → V → ℝ)
    (hw : ∀ v u, u ∈ children v → 0 ≤ ω v u)
    (hMass : ∀ v, 0 < rank v → (∑ u ∈ children v, ω v u) = 1)
    (hChild : ∀ v u, u ∈ children v → rank u+1 = rank v ∧ b u=b v)
    (hLeaf : ∀ v, rank v=0 → err v ≤ b v*D)
    (hStep : ∀ v, 0 < rank v →
      err v ≤ (∑ u ∈ children v, ω v u*err u)+b v*δ) :
    ∀ v, err v ≤ b v*(D+(rank v:ℝ)*δ) := by
  have h : ∀ k v, rank v=k → err v ≤ b v*(D+(rank v:ℝ)*δ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hz : rank v=0
      · simpa only [hz,Nat.cast_zero,zero_mul,add_zero] using hLeaf v hz
      have hk : 0 < rank v := Nat.pos_of_ne_zero hz
      have hsum :
          (∑ u ∈ children v, ω v u*err u) ≤
            ∑ u ∈ children v, ω v u*(b v*(D+((rank v:ℝ)-1)*δ)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨hr,he⟩ := hChild v u hu
        have hh := ih (rank u) (by omega) u rfl
        have hh' : (rank u:ℝ) = (rank v:ℝ)-1 := by
          have hc : (rank u:ℝ)+1 = (rank v:ℝ) := by exact_mod_cast hr
          linarith only [hc]
        rw [he,hh'] at hh
        exact mul_le_mul_of_nonneg_left hh (hw v u hu)
      have hE := hStep v hk
      rw [← Finset.sum_mul,hMass v hk,one_mul] at hsum
      nlinarith only [hsum,hE]
  exact fun v => h (rank v) v rfl

/-- The sum of absolute coefficients in a row loses only one q⁻¹⁶
factor for the scale cap and one for the reference weight. -/
theorem reference_shift_error {ι : Type*} [Fintype ι]
    {q b τ C E : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hτ : τ ≤ (q^16)⁻¹) (β err w : ι → ℝ)
    (hcoeff : (∑ l, |β l|) ≤ C*τ)
    (hRefWeight : ∀ l, β l ≠ 0 → w l ≤ (q^16)⁻¹*b)
    (hRefErr : ∀ l, β l ≠ 0 → err l ≤ w l*E) :
    (∑ l, |β l| *err l) ≤ (C*(q^32)⁻¹)*b*E := by
  let q16 := (q^16)⁻¹
  have hq16 : 0 ≤ q16 := by unfold q16; positivity
  have hPt (l : ι) : |β l| *err l ≤ |β l| *(q16*b*E) := by
    by_cases hz : β l=0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left
      ((hRefErr l hz).trans (mul_le_mul_of_nonneg_right (hRefWeight l hz) hE)) (abs_nonneg _)
  have hs : (∑ l, |β l| *err l) ≤ ∑ l, |β l| *(q16*b*E) :=
    Finset.sum_le_sum (fun l _ => hPt l)
  rw [← Finset.sum_mul] at hs
  have hd : (∑ l, |β l|) ≤ C*q16 :=
    hcoeff.trans (mul_le_mul_of_nonneg_left hτ hC)
  refine hs.trans ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_)
  have hqpow : q16*q16 = (q^32)⁻¹ := by
    unfold q16
    rw [← mul_inv,← pow_add,show (16:ℕ)+16=32 by decide]
  calc
    _ = (C*(q16*q16))*b*E := by ring
    _ = _ := by rw [hqpow]

/-- Telescoping the center discrepancy along actual *row creators*,
rather than along reference calls. The weight does not decrease on
each creation link. -/
theorem creator_chain_error {V : Type*} (depth : V → ℕ) (p : V → V)
    (w Δ : V → ℝ) {S E : ℝ} (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hRoot : ∀ v, depth v=0 → Δ v ≤ 0)
    (hParent : ∀ v, 0 < depth v → depth (p v)+1=depth v ∧ w (p v)≤w v)
    (hStep : ∀ v, 0 < depth v → Δ v ≤ Δ (p v)+S*w v*E) :
    ∀ v, Δ v ≤ (depth v:ℝ)*S*w v*E := by
  have h : ∀ k v, depth v=k → Δ v ≤ (depth v:ℝ)*S*w v*E := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hz : depth v=0
      · simpa only [hz,Nat.cast_zero,zero_mul] using hRoot v hz
      have hk : 0 < depth v := Nat.pos_of_ne_zero hz
      obtain ⟨hr,hw⟩ := hParent v hk
      have hprev := ih (depth (p v)) (by omega) (p v) rfl
      have hh : (depth (p v):ℝ)+1 = (depth v:ℝ) := by exact_mod_cast hr
      calc
        _ ≤ Δ (p v)+S*w v*E := hStep v hk
        _ ≤ (depth (p v):ℝ)*S*w (p v)*E+S*w v*E := add_le_add hprev le_rfl
        _ ≤ (depth (p v):ℝ)*S*w v*E+S*w v*E := by gcongr
        _ = _ := by rw [← hh]; ring
  exact fun v => h (depth v) v rfl

/-- Absolute row sum of a union of retained disjoint table blocks.
The number of accessible tables enters only linearly. -/
theorem retained_blocks_l1 {ι : Type*} [Fintype ι] {q τ C : ℝ} (hq : 0 < q)
    (hC : 0 ≤ C) (B scale : ι → ℝ)
    (hA : ∀ j, B j ≤ C*scale j) (hScale : ∀ j, q^2*scale j ≤ τ) :
    (∑ j, B j) ≤ ((Fintype.card ι:ℝ)*C*(q^2)⁻¹)*τ := by
  have hP : 0 < q^2 := sq_pos_of_pos hq
  have hh (j : ι) : scale j ≤ τ/(q^2) :=
    (le_div_iff₀ hP).2 (by simpa only [mul_comm] using hScale j)
  calc
    _ ≤ ∑ _j : ι, C*(τ/(q^2)) := Finset.sum_le_sum fun j _ =>
      (hA j).trans (mul_le_mul_of_nonneg_left (hh j) hC)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

def terminalMaximum {T : Type*} [Fintype T] [Nonempty T] (b F : T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v => F v/b v)

theorem terminalMaximum_ge {T : Type*} [Fintype T] [Nonempty T]
    (b F : T → ℝ) (v : T) : F v/b v ≤ terminalMaximum b F :=
  Finset.le_sup' (fun j => F j/b j) (Finset.mem_univ v)

theorem terminalMaximum_le {T : Type*} [Fintype T] [Nonempty T]
    (b F : T → ℝ) {M : ℝ} (h : ∀ v, F v/b v ≤ M) : terminalMaximum b F ≤ M :=
  Finset.sup'_le _ _ (fun j _ => h j)

/-- Close the weighted maximum with the exact absorption constant.
Here A is the creator-chain shift factor, B the formal correction,
and C the radius-to-score factor with the factor two already charged.
The rescaled terminal force and center errors have the same bound. -/
theorem weighted_terminal_absorption {T : Type*} [Fintype T] [Nonempty T]
    (b F Y : T → ℝ) {a A B C M σ : ℝ}
    (hb : ∀ v, 0 < b v) (hf : ∀ v, 0 ≤ F v)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hσ : σ ≤ M) (hSmall : a*A ≤ 1/2)
    (hY : ∀ v, Y v ≤ b v*(A*(terminalMaximum b F+σ)+B*M))
    (hF : ∀ v, F v ≤ a*Y v+a*b v*C*M) :
    terminalMaximum b F ≤ 2*a*(A+B+C)*M ∧
    (∀ v, Y v ≤ b v*(2*(A+B+C))*M) ∧
    (∀ v, F v ≤ b v*(2*(A+B+C))*M) := by
  let D := terminalMaximum b F
  have hDs : ∀ v, F v ≤ b v*D := by
    intro v
    exact (div_le_iff₀ (hb v)).1 (terminalMaximum_ge b F v) |>.trans_eq (mul_comm _ _)
  have hDn : 0 ≤ D := by
    obtain ⟨v⟩ : Nonempty T := inferInstance
    exact (div_nonneg (hf v) (hb v).le).trans (terminalMaximum_ge b F v)
  have hD : D ≤ a*(A*D+(A+B+C)*M) := by
    apply terminalMaximum_le b F
    intro v
    apply (div_le_iff₀ (hb v)).2
    have hv := hb v
    have hY' := mul_le_mul_of_nonneg_left (hY v) ha
    have hUse := mul_le_mul_of_nonneg_left hσ (show 0 ≤ a*(b v)*A by positivity)
    nlinarith only [hF v,hY',hUse]
  have hDr : D ≤ 2*a*(A+B+C)*M := by
    have hmid := mul_le_mul_of_nonneg_right hSmall hDn
    nlinarith only [hD,hmid]
  have hAD : A*D ≤ (A+B+C)*M := by
    have h₁ := mul_le_mul_of_nonneg_left hDr hA
    have h₂ := mul_le_mul_of_nonneg_right hSmall (show 0 ≤ (A+B+C)*M by positivity)
    nlinarith only [h₁,h₂]
  refine ⟨hDr,?_,?_⟩
  · intro v
    have hv := hb v
    have h₁ := mul_le_mul_of_nonneg_left hAD (hb v).le
    have h₂ := mul_le_mul_of_nonneg_left hσ (show 0 ≤ b v*A by positivity)
    nlinarith only [hY v,h₁,h₂,mul_nonneg (hb v).le (mul_nonneg hC hM)]
  · intro v
    have hv := hb v
    calc
      _ ≤ b v*D := hDs v
      _ ≤ b v*(2*a*(A+B+C)*M) := mul_le_mul_of_nonneg_left hDr (hb v).le
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right ha₁ (show 0 ≤ b v*(2*(A+B+C))*M by positivity)
        nlinarith only [hh]

end
end ColdStartV13.VisitWeightedMaximum
