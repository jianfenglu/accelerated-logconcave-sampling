import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialNativePhysicalGeometry
import ColdStartV13.VisitPrecisionAverage
import ColdStartV13.VisitScheduledInverseScore
import ColdStartV13.VisitStackPureInitialRowPrice

/-! Exact original p*+6 schedule and same initial active root numerical
canonical cap. No native weighted or probability premise is introduced. -/


/-! Schedule arithmetic for the original p*+6 endpoint, combined with
the literal rough native operator price a+(12 priceC)^2 a·(21 q^-2 a).
No moment, law, or pointwise geometry is assumed or altered here. -/
namespace ColdStartV13.V0808InitialHighNumeric
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitScheduledInverseScore (priceC)
noncomputable section
variable {d : ℕ}

def weight (C : Data d) : ℝ := C.a+(12*priceC C.q)^2*C.a*(21*C.q⁻¹^2*C.a)

theorem qInv_ge_two (C : Data d) : 2≤C.q⁻¹ := by
  have kk : 2≤C.k := by have hk:=C.k16; omega
  have aa : 1≤C.A := by have hA:=C.hA; omega
  have hb : (2:ℝ)≤C.k := by exact_mod_cast kk
  have hk : (1:ℝ)≤C.k := by linarith
  have z : 1≤C.A*4*C.k := by
    exact Nat.mul_le_mul (Nat.mul_le_mul aa (by decide:1≤4)) (by omega:1≤C.k)
  dsimp [Data.q,Precision.q,Precision.n,Precision.M₀]
  rw [inv_inv]
  push_cast
  simp only [←pow_mul]
  exact hb.trans (le_self_pow₀ hk (by omega))

theorem precision (C : Data d) {p : ℝ} (hp : p≤endPoint C.L+6) :
    1+p+3≤120*C.q⁻¹^3 := by
  let b : ℝ := (C.n:ℝ)^C.k
  have hk0 : C.k≠0 := (lt_of_lt_of_le (by decide : 0<16) C.k16).ne'
  have hA : 1≤C.A := by have := C.hA; omega
  have hkn : C.k≤C.n :=
    (Nat.le_self_pow (by omega : C.A≠0) C.k).trans (Nat.le_self_pow (by decide : 4≠0) (C.k^C.A))
  have hn : 1≤C.n := (show 1≤C.k by have := C.k16; omega).trans hkn
  have hkb : C.k≤C.n^C.k := hkn.trans (Nat.le_self_pow hk0 C.n)
  have hb : 1≤b := one_le_pow₀ (by exact_mod_cast hn)
  have hb3 : 1≤b^3 := one_le_pow₀ hb
  have hL : (C.L:ℝ)≤b^3 := by
    change (C.L:ℝ)≤((C.n:ℝ)^C.k)^3
    exact_mod_cast (Precision.bits_le C.k16 (s:=C.s) rfl C.cut).trans (Nat.pow_le_pow_left hkb 3)
  have hq : C.q⁻¹=b := by unfold Data.q b Precision.q Data.n; rw [inv_inv]
  rw [hq]
  unfold endPoint at hp
  linarith

theorem weight_nonneg (C : Data d) : 0≤weight C := by
  have ha := C.pars.1.le
  unfold weight
  positivity

theorem actual (C : Data d) {p : ℝ} (hp : p≤endPoint C.L+6) :
    weight C*(3*p)≤(C.q⁻¹)^106 := by
  let b := C.q⁻¹
  have hb : 2≤b := qInv_ge_two C
  have hb₀ : 0≤b := by linarith
  have hb₁ : 1≤b := by linarith
  have ha := C.pars.1.le
  have ha₁ := C.pars.2.1
  have hpow (m : ℕ) : (2:ℝ)^m≤b^m := pow_le_pow_left₀ (by norm_num) hb m
  have hPrice : priceC C.q≤b^39 := by
    change (2:ℝ)^30*b^9≤b^39
    calc
      _≤b^30*b^9 := mul_le_mul_of_nonneg_right (hpow 30) (pow_nonneg hb₀ _)
      _=_ := by rw [←pow_add]
  have hPrice₀ : 0≤priceC C.q := by
    change 0≤(2:ℝ)^30*b^9
    positivity
  have h12 : (12:ℝ)≤b^4 := (by norm_num : (12:ℝ)≤2^4).trans (hpow 4)
  have hDraw : 12*priceC C.q≤b^43 := by
    calc
      _≤b^4*b^39 := mul_le_mul h12 hPrice hPrice₀ (pow_nonneg hb₀ _)
      _=_ := by rw [←pow_add]
  have hSq : (12*priceC C.q)^2≤b^86 :=
    (pow_le_pow_left₀ (by positivity) hDraw 2).trans_eq (by rw [←pow_mul])
  have h21 : (21:ℝ)≤b^5 := (by norm_num : (21:ℝ)≤2^5).trans (hpow 5)
  have hGram : 21*b^2*C.a≤b^7 := by
    calc
      _≤21*b^2 := mul_le_of_le_one_right (by positivity) ha₁
      _≤b^5*b^2 := mul_le_mul_of_nonneg_right h21 (sq_nonneg b)
      _=_ := by rw [←pow_add]
  have h1 : C.a≤b^93 := ha₁.trans (one_le_pow₀ hb₁)
  have hW : weight C≤b^94 := by
    change C.a+(12*priceC C.q)^2*C.a*(21*b^2*C.a)≤_
    calc
      _≤b^93+(b^86*1)*b^7 := add_le_add h1
        (mul_le_mul (mul_le_mul hSq ha₁ ha (pow_nonneg hb₀ _)) hGram (by positivity) (by positivity))
      _=2*b^93 := by rw [mul_one,←pow_add, two_mul]
      _≤b*b^93 := mul_le_mul_of_nonneg_right hb (pow_nonneg hb₀ _)
      _=b^94 := (mul_comm b _).trans (pow_succ b 93).symm
  have hCap : 3*p≤360*b^3 := by linarith only [precision C hp]
  have h360 : (360:ℝ)≤b^9 := (by norm_num : (360:ℝ)≤2^9).trans (hpow 9)
  calc
    _≤weight C*(360*b^3) := mul_le_mul_of_nonneg_left hCap (weight_nonneg C)
    _≤b^94*(b^9*b^3) := mul_le_mul hW
      (mul_le_mul_of_nonneg_right h360 (pow_nonneg hb₀ _)) (by positivity) (by positivity)
    _=_ := by rw [←pow_add,←pow_add]

end
end ColdStartV13.V0808InitialHighNumeric

#assert_standard_axioms ColdStartV13.V0808InitialHighNumeric.actual
#print axioms ColdStartV13.V0808InitialHighNumeric.actual


/-! Only the actual original initial active curvature bank. It is
literally initialGram from the physical root, with no local table. -/
namespace ColdStartV13.V0808InitialNativeInitialBank
open Set Finset MeasureTheory
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableBounds ColdStartV13.Precision
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram initialGram_read)
open ColdStartV13.VisitInitialFejerSupport (activeRoots)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialNativePrior (prior)
noncomputable section
variable {d p : ℕ} {q L : ℝ}
local notation "E" => Space d

private theorem comparison_grid_count {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) :
    (Fintype.card (Clock (s*A)):ℝ)≤8*(Precision.q A K)⁻¹ ∧
    (Fintype.card (Cube (s*A)):ℝ)≤8*(Precision.q A K)⁻¹ := by
  have hm : K≤M₀ A K := Nat.le_self_pow (by omega) _
  have hn : 1≤Precision.n A K := (show 1≤K by omega).trans
    (hm.trans (Nat.le_self_pow (by decide) _))
  have hQ : (Precision.n A K:ℝ)≤(Precision.q A K)⁻¹ := by
    rw [Precision.q,inv_inv]
    have hN : (1:ℝ)≤Precision.n A K := by exact_mod_cast hn
    simpa only [pow_one] using pow_le_pow_right₀ hN (show 1≤K by omega)
  have h := card_cube_le (s*A)
  have h₀ : (2^(s*A):ℕ)^4=Precision.n A K := by unfold Precision.n; rw [M₀_dyadic hdy]
  rw [h₀] at h
  have h' : (Fintype.card (Cube (s*A)):ℝ)≤8*(Precision.n A K:ℝ) := by exact_mod_cast h
  have hC := h'.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))
  refine ⟨?_,hC⟩
  apply le_trans _ hC
  have hk : Fintype.card (Clock (s*A))≤Fintype.card (Cube (s*A)) := by
    simp only [Clock,Cube,Axis,Fintype.card_fin,Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact_mod_cast hk


/-- The upper pointwise bill is unchanged from the original bound;
only its active initial row proof is included here. -/
theorem cap (C : Data d) (x w v : E) :
    initialGram C.frame (prior C) (x,w) v v≤(21*C.q⁻¹^2*C.a)*‖v‖^2 := by
  let M := C.a*‖v‖^2
  have hm : 0≤M := mul_nonneg C.pars.1.le (sq_nonneg _)
  have hA : 90≤C.A := by have := C.hA; omega
  have hCard : (Fintype.card (Clock C.p):ℝ)≤8*C.q⁻¹ :=
    (comparison_grid_count hA C.k16 (show C.k=2^C.s from rfl)).1
  have hSub : ((activeRoots C.p).card:ℝ)≤Fintype.card (Clock C.p) := by
    exact_mod_cast Finset.card_le_univ (activeRoots C.p)
  have hb := V0808InitialHighNumeric.qInv_ge_two C
  have hQ : 8*C.q⁻¹≤21*C.q⁻¹^2 := by nlinarith only [hb,sq_nonneg (C.q⁻¹-2)]
  rw [initialGram_read]
  calc
    _≤∑ _j ∈ activeRoots C.p,M := by
      apply Finset.sum_le_sum
      intro j _
      have hr := rootRadius_bounds C.p j
      exact ((v13_normalized_posterior_curvature C.hk C.pars.1 hr.1 hr.2 C.hsc
        (C.hU.differentiable one_ne_zero) C.hlip C.x₀ C.hmode).2.1 (C.frame.rootSolve x w j) v).2
    _=((activeRoots C.p).card:ℝ)*M := by simp
    _≤(21*C.q⁻¹^2)*M := mul_le_mul_of_nonneg_right ((hSub.trans hCard).trans hQ) hm
    _=_ := by unfold M; ring

end
end ColdStartV13.V0808InitialNativeInitialBank
#assert_standard_axioms ColdStartV13.V0808InitialNativeInitialBank.cap

namespace ColdStartV13.V0808InitialNativeHighPayment
export ColdStartV13.V0808InitialHighNumeric (actual)
export ColdStartV13.V0808InitialNativeInitialBank (cap)
end ColdStartV13.V0808InitialNativeHighPayment

#assert_standard_axioms ColdStartV13.V0808InitialNativeHighPayment.actual
#assert_standard_axioms ColdStartV13.V0808InitialNativeHighPayment.cap
