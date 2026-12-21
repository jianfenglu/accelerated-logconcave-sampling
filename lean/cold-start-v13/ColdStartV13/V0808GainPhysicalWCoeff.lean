import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitScheduledInverseScore
import ColdStartV13.ClockScheduledDataCore

namespace ColdStartV13.V0808GainPhysicalWCoeff
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped ENNReal BigOperators
noncomputable section

def firstC (q a : ℝ) (n : ℕ) : ℝ :=
  24*(2*(n:ℝ)+1)*(priceC q)^2*a*(2+2*(n:ℝ))^2

/-- One whole physical row sum, its true chronological Hessian
multiplicity, and a column of norm at most two cost only q⁻¹⁰⁰ a.
The a factor is preserved; no comparison a≤ξ is used. -/
theorem actual {q a : ℝ} {m n : ℕ} (hb : 2≤q⁻¹) (ha : 0≤a)
    (hm : (m:ℝ)≤q⁻¹) (hn : (n:ℝ)≤q⁻¹) :
    4*(m:ℝ)*((n:ℝ)+1)*firstC q a n≤q⁻¹^100*a := by
  let b := q⁻¹
  have hB : 2≤b := hb
  have b₀ : 0≤b := by linarith
  have b₁ : 1≤b := by linarith
  have hm' : (m:ℝ)≤b := hm
  have hn' : (n:ℝ)≤b := hn
  have hs : (n:ℝ)+1≤2*b := by linarith
  have h₃ : 2*(n:ℝ)+1≤3*b := by linarith
  have h₄ : 2+2*(n:ℝ)≤4*b := by linarith
  have hp : (priceC q)^2=(2:ℝ)^60*b^18 := by
    unfold priceC
    change ((2:ℝ)^30*b^9)^2=_
    simp only [mul_pow,←pow_mul]
  have h₄₂ := pow_le_pow_left₀ (by positivity : 0≤2+2*(n:ℝ)) h₄ 2
  have hF : firstC q a n≤24*(3*b)*((2:ℝ)^60*b^18)*a*(4*b)^2 := by
    rw [firstC,hp]
    refine mul_le_mul ?_ h₄₂ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num))
        (by positivity)) ha
  calc
    _≤4*b*(2*b)*(24*(3*b)*((2:ℝ)^60*b^18)*a*(4*b)^2) := by
      refine mul_le_mul ?_ hF (by unfold firstC; positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num)) hs (by positivity) (by positivity)
    _=(4*2*24*3*16*(2:ℝ)^60)*b^23*a := by ring
    _≤(2:ℝ)^74*b^23*a := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) ha
    _≤b^74*b^23*a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hB 74) (by positivity)) ha
    _=b^97*a := by rw [←pow_add]
    _≤b^100*a := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ b₁ (by decide : 97≤100)) ha


private theorem regroup {q a c : ℝ} {n : ℕ} (ha : 0≤a) (hc : 0≤c) (hc₄ : c≤4) (G : ℝ≥0∞) :
    ENNReal.ofReal (firstC q a n*c)*(((n+1:ℕ):ℝ≥0∞)*G)≤
      ENNReal.ofReal (4*firstC q a n*((n:ℝ)+1))*G := by
  have h₀ : 0≤firstC q a n := by unfold firstC; positivity
  have hn : (0:ℝ)≤(n:ℝ)+1 := by positivity
  have hCast : (((n+1:ℕ):ℝ≥0∞))=ENNReal.ofReal ((n:ℝ)+1) := by
    calc
      _=ENNReal.ofReal (((n+1:ℕ):ℝ)) := (ENNReal.ofReal_natCast (n+1)).symm
      _=_ := congrArg ENNReal.ofReal (by simp only [Nat.cast_add,Nat.cast_one])
  calc
    _=(ENNReal.ofReal (firstC q a n*c)*(((n+1:ℕ):ℝ≥0∞)))*G := (mul_assoc _ _ _).symm
    _=ENNReal.ofReal ((firstC q a n*c)*((n:ℝ)+1))*G := by
      rw [hCast,←ENNReal.ofReal_mul (mul_nonneg h₀ hc)]
    _≤_ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hc₄ h₀).trans_eq (mul_comm _ _)) hn)) (by positivity)

theorem k_le_qInv {d : ℕ} (C : Data d) : (C.k:ℝ)≤C.q⁻¹ := by
  have hK : (16:ℝ)≤C.k := by exact_mod_cast C.k16
  have hk : (1:ℝ)≤C.k := (by norm_num : (1:ℝ)≤16).trans hK
  have ha : 1≤C.A := by have := C.hA; omega
  have z : 1≤C.A*4*C.k :=
    (by decide : 1≤1*1*16).trans
      (Nat.mul_le_mul (Nat.mul_le_mul ha (by decide : 1≤4)) C.k16)
  dsimp [Data.q,Precision.q,Precision.n,Precision.M₀]
  rw [inv_inv]
  push_cast
  simp only [←pow_mul]
  exact le_self_pow₀ hk (by omega)

/-- Single entire chronological W and its exact native Hessian multiplicity;
no count of unused ambient rows or additional norm assumption. -/
theorem absorb {d n : ℕ} (D : Data d) (hn : n≤D.k) {a c H : ℝ}
    (ha : 0≤c) (hc : c≤4) (S : ℝ≥0∞)
    (hW : a≤firstC D.q D.a n*c*H) (hH : ENNReal.ofReal H≤((n+1:ℕ):ℝ≥0∞)*S) :
    ENNReal.ofReal a≤ENNReal.ofReal (D.q⁻¹^100*D.a)*S := by
  have hq : (2:ℝ)≤D.q⁻¹ :=
    (show (2:ℝ)≤D.k by exact_mod_cast (show 2≤D.k by have := D.k16;omega)).trans (k_le_qInv D)
  have hnn : (n:ℝ)≤D.q⁻¹ := (show (n:ℝ)≤D.k by exact_mod_cast hn).trans (k_le_qInv D)
  have hf : 0≤firstC D.q D.a n := by
    unfold firstC
    have := D.pars.1
    positivity
  have hcoef := actual (m:=1) hq D.pars.1.le (by norm_num; linarith only [hq]) hnn
  have hp : 4*firstC D.q D.a n*((n:ℝ)+1)≤D.q⁻¹^100*D.a := by
    norm_num only [Nat.cast_one,mul_one] at hcoef
    calc
      _=4*((n:ℝ)+1)*firstC D.q D.a n := by ring
      _≤_ := hcoef
  calc
    _≤ENNReal.ofReal (firstC D.q D.a n*c*H) := ENNReal.ofReal_le_ofReal hW
    _=ENNReal.ofReal (firstC D.q D.a n*c)*ENNReal.ofReal H := ENNReal.ofReal_mul (mul_nonneg hf ha)
    _≤_ := (mul_le_mul_of_nonneg_left hH (by positivity)).trans
      ((regroup D.pars.1.le ha hc S).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hp) (by positivity)))

#print axioms absorb
#assert_standard_axioms ColdStartV13.V0808GainPhysicalWCoeff.absorb
end
end ColdStartV13.V0808GainPhysicalWCoeff
