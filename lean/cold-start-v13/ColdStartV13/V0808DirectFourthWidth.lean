import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitNativeTraceSlots
import ColdStartV13.VisitActualMixedGainTape
import ColdStartV13.VisitFullArithmeticCore

/-! Pure fixed-width and clock part of the native fourth price. The count is
the actual padded old-phase array, not another phase or an extra moment.
Membership supplied by the manuscript's physical path roster is consumed
directly, without loading a new chart or any raw moment construction. -/
namespace ColdStartV13.V0808DirectFourthWidth
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitNativeTraceSlots (picked_val_lt picked_val_inj)
open ColdStartV13.ComparisonPhysicalDraws (pickSlot)
open ColdStartV13.VisitProjectionWeights (physicalWeights)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.Precision
open private preparationBudget from ColdStartV13.VisitFullArithmeticCore
noncomputable section

theorem parameters {A B d:ℕ} {ε κ:ℝ} (hA:16*(B+10)≤A) (hκ:0≤κ) (hmod:κ≤size d ε^B) :
    let s:=depthExponent A (size d ε)
    let K:=2^s
    let R:ℝ:=(2:ℝ)^bits A K s
    (d:ℝ)≤R ∧ 0<ξ A K κ ∧ (ξ A K κ)⁻¹≤R := by
  intro s K R
  obtain ⟨hcut,hfit,h4,_,hbits,hdya,_⟩ := selected_small_growth hA hκ hmod
  change A^2≤K at hcut
  change size d ε≤W K at hfit
  change ε₀ A K=R⁻¹ at hdya
  have hw := W_ge (K:=K) (by nlinarith)
  have hw1 : 1≤W K := by linarith
  have hR : (W K)^A=R := by
    have h:=congrArg Inv.inv hdya
    rw [inv_ε₀ h4,inv_inv] at h;exact h
  have hW : W K≤R := (le_self_pow₀ hw1 (by omega : A≠0)).trans_eq hR
  have hu : 0≤size d ε := (show (0:ℝ)≤16 by norm_num).trans (le_max_right _ _)
  have hM := m_pos (A:=A) (show 1≤K by nlinarith) hκ
  have hξ : 0<ξ A K κ := by unfold ξ;positivity
  refine ⟨(show (d:ℝ)≤size d ε from (le_max_left _ _).trans (le_max_left _ _)).trans (hfit.trans hW),hξ,?_⟩
  have hs : 4≤s:=exponent_ge_four (show 16≤K by nlinarith) rfl
  have hKne : K≠0 := pow_ne_zero _ (by decide : (2:ℕ)≠0)
  have hsne : s≠0 := by omega
  have hAne : A≠0 := by omega
  have hB : 1≤bits A K s := by unfold bits;exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hKne) (mul_ne_zero hsne hAne))
  have hAL : (1:ℝ)≤(A:ℝ)*bits A K s := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1≤A by omega)) (by exact_mod_cast hB)
  have hsteps:=steps_le (A:=A) (K:=K) (s:=s) (B:=B) (by nlinarith) hcut hbits hκ (hmod.trans (pow_le_pow_left₀ hu hfit _))
  calc
    _ = 1/ξ A K κ := by rw [one_div]
    _ ≤ (A:ℝ)*bits A K s/ξ A K κ := div_le_div_of_nonneg_right hAL hξ.le
    _ ≤ (steps A K s κ:ℝ) := Nat.le_ceil _
    _ ≤ _ := hsteps
    _ ≤ _ := (pow_le_pow_right₀ hw1 (by omega : B+9≤A)).trans_eq hR

variable {d : ℕ}

def width (C : Data d) (nw : ℕ) (g₁ g₂ : ℝ) : ℕ :=
  (paddedRows C.p C.H nw g₁ g₂).length+1

theorem width_literal (C : Data d) (nw : ℕ) (g₁ g₂ : ℝ) :
    width C nw g₁ g₂ = ((physicalWeights C.p C.H).length+1)+nw+1 := by
  unfold width
  rw [paddedRows_length]

theorem roster (C : Data d) (nw : ℕ) (paths : Fin nw→List (Edge C.p))
    (hinj : Function.Injective paths)
    (hp : ∀i,∃w,(paths i,w)∈physicalWeights C.p C.H) :
    nw≤(physicalWeights C.p C.H).length+1 := by
  let G : Fin nw→Fin ((physicalWeights C.p C.H).length+1) :=
    fun i=>⟨(pickSlot C.H (paths i)).val,picked_val_lt (hp i)⟩
  have hG : Function.Injective G := by
    intro i j hij
    have hv : (G i).val=(G j).val :=
      congrArg (fun z : Fin ((physicalWeights C.p C.H).length+1)=>z.val) hij
    exact hinj (picked_val_inj (hp i) (hp j) hv)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective G hG

theorem scheduled_width (C : Data d) (nw : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hinj : Function.Injective paths)
    (hp : ∀i,∃w,(paths i,w)∈physicalWeights C.p C.H) :
    (width C nw g₁ g₂ : ℝ)≤(2:ℝ)^C.L := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hk : C.k=2^C.s := rfl
  have hcnt := preparationBudget (d:=1) hA C.k16 hk C.cut (by decide)
  dsimp only at hcnt
  have hroster := roster C nw paths hinj hp
  have hWidth : width C nw g₁ g₂≤n C.A C.k^C.k := by
    rw [width_literal]
    change nw≤(physicalWeights (C.s*C.A) (C.k/2)).length+1 at hroster
    change ((physicalWeights (C.s*C.A) (C.k/2)).length+1)+nw+1≤_
    omega
  have hn : 1≤n C.A C.k := by
    unfold n M₀
    exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by have := C.k16; omega))
  have hpow : 1≤(n C.A C.k:ℝ)^C.k := one_le_pow₀ (by exact_mod_cast hn)
  have hp₄ : (n C.A C.k:ℝ)^C.k≤((n C.A C.k:ℝ)^C.k)^(C.k/4) :=
    le_self_pow₀ hpow (by have := C.k16;omega)
  have hε := congrArg Inv.inv (ε₀_dyadic (A:=C.A) C.k16 hk)
  simp only [ε₀,q,inv_pow,inv_inv] at hε
  exact (show (width C nw g₁ g₂:ℝ)≤(n C.A C.k:ℝ)^C.k by exact_mod_cast hWidth).trans
    (hp₄.trans_eq hε)

theorem actual_inputs (C : Data d) :
    let R : ℝ := (2:ℝ)^C.L
    (d:ℝ)≤R ∧ 0<ξ C.A C.k C.κ ∧ (ξ C.A C.k C.κ)⁻¹≤R ∧
      (10:ℝ)≤R^27 ∧ (117440512:ℝ)≤R^27 := by
  intro R
  obtain ⟨hD,hξ,hInv⟩ := parameters C.hA (zero_le_one.trans C.hk) C.hku
  have hR : 2≤R := by
    simpa only [R,pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) C.pars.2.2)
  have hR27 : (2:ℝ)^27≤R^27 := pow_le_pow_left₀ (by norm_num) hR 27
  exact ⟨hD,hξ,hInv,(by norm_num : (10:ℝ)≤2^27).trans hR27,
    (by norm_num : (117440512:ℝ)≤2^27).trans hR27⟩

end
end ColdStartV13.V0808DirectFourthWidth
#assert_standard_axioms ColdStartV13.V0808DirectFourthWidth.parameters
#assert_standard_axioms ColdStartV13.V0808DirectFourthWidth.width_literal
#assert_standard_axioms ColdStartV13.V0808DirectFourthWidth.roster
#assert_standard_axioms ColdStartV13.V0808DirectFourthWidth.scheduled_width
#assert_standard_axioms ColdStartV13.V0808DirectFourthWidth.actual_inputs
#print axioms ColdStartV13.V0808DirectFourthWidth.scheduled_width
#print axioms ColdStartV13.V0808DirectFourthWidth.actual_inputs
