import ColdStartV13.VisitErrorWeights
import ColdStartV13.VisitWeightedMaximum

/-!
# Error budgets on the exact source depth and dyadic precision

At terminal depth K/2 the physical weights are at most q^(K−2).
A fresh-clock error at most ε₀⁸ is a per-level weighted residual of
at most q^K; the sum of these residuals is at most one. Polynomial
q losses and the explicit factor 2 are absorbed without changing
the algorithm or the number of retained stages.
-/
namespace ColdStartV13.VisitScheduledAccuracy

open ColdStartV13.VisitScales ColdStartV13.VisitErrorWeights
open scoped BigOperators
open ColdStartV13.VisitWeightedMaximum ColdStartV13.Precision

noncomputable section

private theorem nat_le_two_pow (K : ℕ) : K ≤ 2^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ]
    have h : 0 < (2:ℕ)^K := Nat.pow_pos (by decide)
    omega

theorem schedule_depth_le_inverse_q {A K : ℕ} (hK : 16 ≤ K) (hA : 1 ≤ A) :
    (K:ℝ) ≤ (q A K)⁻¹ := by
  have hn : 2 ≤ n A K :=
    (show 2 ≤ K by omega).trans ((Nat.le_self_pow (by omega : A ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  rw [q,inv_inv]
  exact_mod_cast (nat_le_two_pow K).trans (Nat.pow_le_pow_left hn _)

theorem clock_residual_weighted {q e b : ℝ} {K : ℕ}
    (hq : 0 < q) (hq₂ : q ≤ 1/2) (hK : 4 ≤ K) (h4 : 4 ∣ K)
    (he : e=q^(K/4)) (hb : q^(K-2)/4 ≤ b) :
    e^8 ≤ b*q^K := by
  have hpow : 8*(K/4)=2*K := by
    have h := Nat.mul_div_cancel' h4
    omega
  have hprec : e^8 = q^(2*K) := by rw [he,← pow_mul,mul_comm,hpow]
  have hq4 : q^2 ≤ 1/4 := by nlinarith
  have hnon : 0 ≤ q^(K-2)*q^K := by positivity
  calc
    _ = (q^(K-2)*q^K)*q^2 := by
      rw [hprec,← pow_add,← pow_add,show K-2+K+2=2*K by omega]
    _ ≤ (q^(K-2)*q^K)*(1/4) := mul_le_mul_of_nonneg_left hq4 hnon
    _ = (q^(K-2)/4)*q^K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

theorem all_clock_residuals_le_one {q : ℝ} {H K : ℕ}
    (hq : 0 < q) (hq₂ : q ≤ 1/2) (hH : H ≤ K) :
    (H:ℝ)*q^K ≤ 1 := by
  have h := pow_le_pow_left₀ hq.le hq₂ K
  have hK : (K:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast nat_le_two_pow K
  have hH' : (H:ℝ) ≤ (K:ℝ) := by exact_mod_cast hH
  calc
    _ ≤ (2:ℝ)^K*(1/2)^K := mul_le_mul (hH'.trans hK) h (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow]

private theorem inv_power_mono {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) {i j : ℕ}
    (hij : i ≤ j) : (q^i)⁻¹ ≤ (q^j)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_of_le_one hq.le hq₁ hij)

theorem weighted_absorption_from_exponents {q a A : ℝ} {aExp p : ℕ}
    (hq : 0 < q) (hq₂ : q ≤ 1/2) (ha : a=q^aExp) (hExp : p+1 ≤ aExp) (hA : A ≤ (q^p)⁻¹) :
    a*A ≤ 1/2 := by
  have hap : 0 < a := by rw [ha]; positivity
  have hq₁ : q ≤ 1 := hq₂.trans (by norm_num)
  calc
    _ ≤ a*(q^p)⁻¹ := mul_le_mul_of_nonneg_left hA hap.le
    _ ≤ q^(p+1)*(q^p)⁻¹ := mul_le_mul_of_nonneg_right
      (ha ▸ pow_le_pow_of_le_one hq.le hq₁ hExp) (by positivity)
    _ = q := by rw [pow_succ,mul_right_comm,mul_inv_cancel₀ (by positivity : q^p ≠ 0),one_mul]
    _ ≤ _ := hq₂

theorem physical_weighted_error_e3 {q e b D : ℝ} {p K : ℕ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (h4 : 4 ∣ K) (hK : 4*(p+2) ≤ K)
    (he : e=q^(K/4)) (hb' : b ≤ q^(K-2))
    (hD : 0 ≤ D) (hD' : D ≤ (q^p)⁻¹) :
    b*D ≤ e^3 := by
  have hK' : K-2 = (K-2-p)+p := by omega
  have hKn : 3*(K/4) ≤ K-2-p := by
    have h := Nat.mul_div_cancel' h4
    omega
  calc
    _ ≤ q^(K-2)*(q^p)⁻¹ := mul_le_mul hb' hD' hD (by positivity)
    _ = q^(K-2-p) := by
      nth_rw 1 [hK']
      rw [pow_add,mul_assoc,mul_inv_cancel₀ (by positivity : q^p ≠ 0),mul_one]
    _ ≤ q^(3*(K/4)) := pow_le_pow_of_le_one hq.le hq₁ hKn
    _ = e^3 := by rw [he,← pow_mul,mul_comm]

/-- All coefficient losses, including numerical constants and the
number of creator links, are paid by the explicit q exponent. -/
theorem coefficient_budget {q CB CQ CF : ℝ} {bExp qExp fExp : ℕ}
    (hq : 0 < q) (hq₂ : q ≤ 1/2)
    (hBn : 0 ≤ CB) (hQn : 0 ≤ CQ) (hFn : 0 ≤ CF)
    (hB : CB ≤ (q^bExp)⁻¹) (hQ : CQ ≤ (q^qExp)⁻¹) (hF : CF ≤ (q^fExp)⁻¹)
    (H : ℕ) (hH : (H:ℝ) ≤ q⁻¹) :
    let A := (H:ℝ)*(CB*(q^32)⁻¹)
    let B := CB*CQ
    let C := 2*CF
    let p := max (bExp+33) (max (bExp+qExp) (fExp+1))+3
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A ≤ (q^p)⁻¹ ∧ 2*(A+B+C) ≤ (q^p)⁻¹ := by
  intro A B C p
  let u := max (bExp+33) (max (bExp+qExp) (fExp+1))
  have hq₁ : q ≤ 1 := hq₂.trans (by norm_num)
  have hA0 : 0 ≤ A := by unfold A; positivity
  have hB0 : 0 ≤ B := by unfold B; positivity
  have hC0 : 0 ≤ C := by unfold C; positivity
  have hAl : A ≤ (q^(bExp+33))⁻¹ := by
    unfold A
    calc
      _ ≤ q⁻¹*((q^bExp)⁻¹*(q^32)⁻¹) := mul_le_mul hH
        (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        rw [← mul_inv,← mul_inv,← pow_add,← pow_succ']
  have hBl : B ≤ (q^(bExp+qExp))⁻¹ := by
    unfold B
    exact (mul_le_mul hB hQ hQn (by positivity)).trans_eq
      (by rw [← mul_inv,← pow_add])
  have hCl : C ≤ (q^(fExp+1))⁻¹ := by
    unfold C
    have h2 : 2 ≤ q⁻¹ := by
      have hh := (inv_le_inv₀ (by norm_num : (0:ℝ)<1/2) hq).2 hq₂
      norm_num at hh
      exact hh
    exact (mul_le_mul h2 hF hFn (by positivity)).trans_eq
      (by rw [← mul_inv,← pow_succ'])
  have hAu := hAl.trans (inv_power_mono hq hq₁ (show bExp+33≤u from le_max_left _ _))
  have hBu := hBl.trans (inv_power_mono hq hq₁ (show bExp+qExp≤u from
    (le_max_left _ _).trans (le_max_right _ _)))
  have hCu := hCl.trans (inv_power_mono hq hq₁ (show fExp+1≤u from
    (le_max_right _ _).trans (le_max_right _ _)))
  have hq6 : 6 ≤ (q^3)⁻¹ := by
    have hh := pow_le_pow_left₀ hq.le hq₂ 3
    have hi := inv_anti₀ (by positivity : 0 < q^3) hh
    norm_num at hi
    linarith only [hi]
  refine ⟨hA0,hB0,hC0,hAu.trans (inv_power_mono hq hq₁ (show u≤p by dsimp [p,u]; omega)),?_⟩
  calc
    _ ≤ 6*(q^u)⁻¹ := by linarith only [hAu,hBu,hCu]
    _ ≤ (q^3)⁻¹*(q^u)⁻¹ := mul_le_mul_of_nonneg_right hq6 (by positivity)
    _ = _ := by rw [← mul_inv,← pow_add,add_comm]

/-- Source physical terminal accuracy after closing the local maxima.
The role of the unresolved local stochastic estimates is explicit in
hY and hF; neither conclusion is assumed. -/
theorem scheduled_physical_terminal_accuracy {T : Type*} [Fintype T] [Nonempty T]
    (b F Y : T → ℝ) (physical : T → Prop) {a A B C M σ q e : ℝ} {p K aExp : ℕ}
    (hq : 0 < q) (hq₂ : q ≤ 1/2) (ha : a=q^aExp) (haExp : p+1 ≤ aExp)
    (h4 : 4 ∣ K) (hK : 4*(p+2) ≤ K) (he : e=q^(K/4))
    (hb : ∀ v, 0 < b v) (hphys : ∀ v, physical v → b v ≤ q^(K-2))
    (hf : ∀ v, 0 ≤ F v) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hσ : σ ≤ M) (hAl : A ≤ (q^p)⁻¹) (hConst : 2*(A+B+C) ≤ (q^p)⁻¹)
    (hY : ∀ v, Y v ≤ b v*(A*(terminalMaximum b F+σ)+B*M))
    (hF : ∀ v, F v ≤ a*Y v+a*b v*C*M) :
    ∀ v, physical v → Y v ≤ e^3*M ∧ F v ≤ e^3*M := by
  have han : 0 ≤ a := by rw [ha]; positivity
  have ha₁ : a ≤ 1 := by rw [ha]; exact pow_le_one₀ hq.le (hq₂.trans (by norm_num))
  have hs := weighted_absorption_from_exponents hq hq₂ ha haExp hAl
  obtain ⟨_,hy,hf'⟩ := weighted_terminal_absorption b F Y hb hf han ha₁ hA hB hC hM hσ hs hY hF
  intro v hv
  have hh := physical_weighted_error_e3 hq (hq₂.trans (by norm_num)) h4 hK he
    (hphys v hv) (by positivity : 0 ≤ 2*(A+B+C)) hConst
  exact ⟨(hy v).trans (mul_le_mul_of_nonneg_right hh hM),
    (hf' v).trans (mul_le_mul_of_nonneg_right hh hM)⟩

/-- The scalar statements delivered by the actual coupled traversal:
a normalized output rule, one fresh-clock error, a disjoint row
coefficient bound, creator rather than reference ancestry, and a
local posterior-score approximation bound. The exponential precision
follows from these local statements instead of being a premise. -/
theorem source_weighted_maximum
    {V T I : Type*} [Fintype T] [Nonempty T] [Fintype I]
    (leaf : T → V) (physical : T → Prop)
    (rank depth : V → ℕ) (parent : V → V) (children : V → Finset V)
    (b τ err Δ : V → ℝ) (ω : V → V → ℝ) (β : V → I → ℝ) (ref : V → I → V)
    (Y r : T → ℝ) {A₀ K H bExp qExp fExp : ℕ} {CB CQ CF M : ℝ}
    (hK₁ : 16 ≤ K) (h4 : 4 ∣ K) (hA₁ : 1 ≤ A₀) (hH : H ≤ K)
    (hR : ∀ v, rank v ≤ H) (hDepth : ∀ v, depth v ≤ H)
    (hBn : 0 ≤ CB) (hQn : 0 ≤ CQ) (hFn : 0 ≤ CF) (hM : 1 ≤ M) :
    let q := Precision.q A₀ K
    let e := ε₀ A₀ K
    let a := Precision.a A₀ K
    let p := max (bExp+33) (max (bExp+qExp) (fExp+1))+3
    p+1 ≤ A₀ →
    4*(p+2) ≤ K →
    CB ≤ (q^bExp)⁻¹ →
    CQ ≤ (q^qExp)⁻¹ →
    CF ≤ (q^fExp)⁻¹ →
    (∀ v, ∃ j r' δ', InScope q j r' δ' ∧ j < K/2 ∧ τ v=r'*δ' ∧
      b v=outputs q (K/2-1-j) (r'*δ')) →
    (∀ v, rank v=0 → ∃ t, leaf t=v) →
    (∀ t, 0 ≤ err (leaf t)) →
    (∀ t, physical t → ∃ t₀, 0 ≤ t₀ ∧ t₀ ≤ 1 ∧ b (leaf t)=outputs q (K/2-1) t₀) →
    (∀ v u, u∈children v → 0 ≤ ω v u ∧ rank u+1=rank v ∧ b u=b v) →
    (∀ v, 0 < rank v → (∑ u ∈ children v, ω v u)=1) →
    (∀ v, 0 < rank v → err v ≤ (∑ u ∈ children v, ω v u*err u)+e^8) →
    (∀ v, (∑ l, |β v l|) ≤ CB*τ v) →
    (∀ v l, β v l ≠ 0 → ∃ t k τ' ρ', 0 < t ∧ t ≤ cap q ∧ U q t ≤ τ' ∧
      0 ≤ ρ' ∧ ρ' ≤ ColdStartV13.VisitScales.V q t ∧ 1 ≤ k ∧
      b v=outputs q k τ' ∧ b (ref v l)=outputs q (k-1) ρ') →
    (∀ v, depth v=0 → Δ v ≤ 0) →
    (∀ v, 0 < depth v → depth (parent v)+1=depth v ∧ b (parent v)≤b v) →
    (∀ v, 0 < depth v → Δ v ≤ Δ (parent v)+(∑ l, |β (parent v) l| *err (ref (parent v) l))) →
    (∀ t, Y t ≤ Δ (leaf t)+CB*b (leaf t)*CQ*M) →
    (∀ t, r t ≤ 2*b (leaf t)) →
    (∀ t, err (leaf t) ≤ a*Y t+a*CF*r t*M) →
    ∀ t, physical t → Y t ≤ e^3*M ∧ err (leaf t) ≤ e^3*M := by
  intro q e a p hpA hpK hB hQ hF hScope hLeaf hNonneg hPhys hBranch hMass hReturns
    hCoeff hOrigin hRoot hParent hShift hY hr hForce
  have hn : 2 ≤ n A₀ K :=
    (show 2 ≤ K by omega).trans ((Nat.le_self_pow (by omega : A₀ ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  obtain ⟨hq,hq₂,_⟩ := schedule_q (by omega : 1 ≤ K) hn
  have he : e=q^(K/4) := rfl
  have ha : a=q^A₀ := rfl
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have h2 : 2 ∣ K := dvd_trans (show 2 ∣ 4 by decide) h4
  have hfloor (v : V) : q^(K-2)/4 ≤ b v := by
    obtain ⟨j,R',δ',row,hj,_,h⟩ := hScope v
    rw [h]
    exact visit_weight_floor hq hq₂ h2 hj row
  have hb (v : V) : 0 < b v := lt_of_lt_of_le (by positivity) (hfloor v)
  have hTau (v : V) : τ v ≤ (q^16)⁻¹ := by
    obtain ⟨j,R',δ',row,hj,h,_⟩ := hScope v
    rw [h]
    exact (row.bounds hq hq₂).2.2.2.1.trans (cap_le hq)
  have hph (t : T) (ht : physical t) : b (leaf t) ≤ q^(K-2) := by
    obtain ⟨t₀,ht₀,ht₁,hEq⟩ := hPhys t ht
    rw [hEq]
    exact (physical_leaf_scale hq hq₂ ht₀ ht₁ h2 (by omega)).2
  have hRef (v : V) (l : I) (hl : β v l ≠ 0) : b (ref v l) ≤ (q^16)⁻¹*b v := by
    obtain ⟨t,k,τ',ρ',ht,hCap,hτ',hρ₀,hρ,hk,h1,h2⟩ := hOrigin v l hl
    rw [h1,h2]
    exact reference_weight_upper hq hq₂ ht hCap hτ' hρ₀ hρ k hk
  let d := terminalMaximum (b∘leaf) (err∘leaf)
  have hd : 0 ≤ d := by
    obtain ⟨t⟩ : Nonempty T := inferInstance
    exact (div_nonneg (hNonneg t) (hb (leaf t)).le).trans
      (terminalMaximum_ge (b∘leaf) (err∘leaf) t)
  let σ := (H:ℝ)*q^K
  have hσ0 : 0 ≤ σ := by unfold σ; positivity
  have hσ : σ ≤ M := (all_clock_residuals_le_one hq hq₂ hH).trans hM
  have hLeafBound (v : V) (hv : rank v=0) : err v ≤ b v*d := by
    obtain ⟨t,ht⟩ := hLeaf v hv
    have hh := (div_le_iff₀ (hb (leaf t))).1
      (terminalMaximum_ge (b∘leaf) (err∘leaf) t)
    change err (leaf t) ≤ d*b (leaf t) at hh
    simpa only [ht,mul_comm] using hh
  have hR' : ∀ v, err v ≤ b v*(d+σ) := by
    have hh := output_return_error rank b err (D:=d) (δ:=q^K) children ω
      (fun v u hu => (hBranch v u hu).1) hMass (fun v u hu => (hBranch v u hu).2)
      hLeafBound (fun v hv => le_trans (hReturns v hv) (add_le_add le_rfl
        (clock_residual_weighted hq hq₂ (by omega) h4 he (hfloor v))))
    intro v
    have hV : (rank v:ℝ) ≤ H := by exact_mod_cast hR v
    have hbb := (hb v).le
    exact (hh v).trans (by unfold σ; gcongr)
  let S := CB*(q^32)⁻¹
  let A := (H:ℝ)*S
  let B := CB*CQ
  let C := 2*CF
  have hSn : 0 ≤ S := by unfold S; positivity
  have hDn (v : V) : Δ v ≤ A*b v*(d+σ) := by
    have hx := creator_chain_error depth parent b Δ (S:=S) (E:=d+σ)
      hSn (add_nonneg hd hσ0) hRoot hParent
      (fun u hu => by
        let v := parent u
        have h := reference_shift_error hq (hb v).le hBn (add_nonneg hd hσ0)
          (hTau v) (β v) (fun l => err (ref v l)) (fun l => b (ref v l)) (hCoeff v)
          (hRef v) (fun l _ => hR' (ref v l))
        have hw := (hParent u hu).2
        refine (hShift u hu).trans (add_le_add le_rfl ?_)
        exact h.trans (by gcongr))
    have hh : (depth v:ℝ) ≤ H := by exact_mod_cast hDepth v
    refine (hx v).trans ?_
    have hv := (hb v).le
    unfold A
    gcongr
  have hY' (t : T) : Y t ≤ b (leaf t)*(A*(d+σ)+B*M) := by
    have hh := hDn (leaf t)
    unfold B
    nlinarith only [hY t,hh]
  have hF' (t : T) : err (leaf t) ≤ a*Y t+a*b (leaf t)*C*M := by
    have hh := mul_le_mul_of_nonneg_left (hr t) (show 0 ≤ a*CF*M by positivity)
    unfold C
    nlinarith only [hForce t,hh]
  have hKi : (H:ℝ) ≤ q⁻¹ := (by exact_mod_cast hH : (H:ℝ) ≤ K).trans (schedule_depth_le_inverse_q hK₁ hA₁)
  have ⟨hA0,hB0,hC0,hAl,hconst⟩ := coefficient_budget hq hq₂ hBn hQn hFn hB hQ hF H hKi
  exact scheduled_physical_terminal_accuracy (b∘leaf) (err∘leaf) Y physical hq hq₂
    ha hpA h4 hpK he (fun t => hb (leaf t)) hph hNonneg hA0 hB0 hC0
    (by linarith) hσ hAl hconst hY' hF'


end
end ColdStartV13.VisitScheduledAccuracy
