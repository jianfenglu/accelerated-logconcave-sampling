import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitLengthEnds

/-! Exact numerical lemmas isolated from the baseline 0624dece
tail modules (LocalAvPolynomial/Size/Absorb, TerminalRetainedTail,
ConcreteClockCore, NativeHhatTailAbsorb). None uses a clock
solution, velocity bound, fitted source law or density ratio. -/
namespace ColdStartV13.V0808GainTailNumerics
open Set Real MeasureTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitLengthDensity
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem two_le (C:Data d): (2:ℝ)≤C.q⁻¹ :=by
  have hA:90≤C.A:=by have := C.hA;omega
  have hq:C.q≤1/2:=(ComparisonTableBounds.scheduled_row_inputs hA C.k16 rfl C.cut).2.2.1.trans (by norm_num)
  have hInv := (inv_le_inv₀ (by norm_num : (0:ℝ)<1/2) C.frame.q_pos).2 hq
  norm_num at hInv
  exact hInv

theorem bits (C:Data d):(C.L:ℝ)≤C.q⁻¹^3:=by
  have hA:1≤C.A:=by have := C.hA;omega
  have hk0:C.k≠0:=by have := C.k16;omega
  have hkn:C.k≤C.n:=
    (Nat.le_self_pow (by omega : C.A≠0) C.k).trans (Nat.le_self_pow (by decide : 4≠0) (C.k^C.A))
  have hkb:C.k≤C.n^C.k:=hkn.trans (Nat.le_self_pow hk0 C.n)
  unfold ClockScheduledHstarPrice.Data.q Precision.q
  rw [inv_inv,←Nat.cast_pow]
  exact_mod_cast (Precision.bits_le C.k16 (s:=C.s) rfl C.cut).trans (Nat.pow_le_pow_left hkb 3)

theorem qInv_pow_le {A K s j : ℕ} (hd : K=2^s) (hA : 90≤A) (hcut : A^2≤K)
    (hj : j≤38000) :
    (Precision.q A K)⁻¹^j≤(2:ℝ)^(19*Precision.bits A K s) := by
  have hA₂ : 90^2≤A^2 := Nat.pow_le_pow_left hA _
  have hJK : 4*j≤19*K := by omega
  have hq : (Precision.q A K)⁻¹=(2:ℝ)^(s*A*4*K) := by
    unfold Precision.q Precision.n Precision.M₀
    rw [inv_inv,hd]
    push_cast
    simp only [←pow_mul]
  rw [hq,←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  calc
    s*A*4*K*j = (s*A*K)*(4*j) := by ring
    _ ≤ (s*A*K)*(19*K) := Nat.mul_le_mul_left _ hJK
    _ = 19*Precision.bits A K s := by unfold Precision.bits; ring

theorem steps_growth (C:Data d):
    (Precision.steps C.A C.k C.s C.κ:ℝ)≤(Precision.ε₀ C.A C.k)^(-(1/16:ℝ)):=by
  have hW:Precision.size d C.eps≤Precision.W C.k:=(Precision.selected_fit C.A _).2
  have hD:(d:ℝ)≤Precision.W C.k:=(le_max_left _ _).trans ((le_max_left _ _).trans hW)
  have hκ:0≤C.κ:=(show (0:ℝ)≤1 by norm_num).trans C.hk
  have hκu:C.κ≤Precision.W C.k^C.cutoff:=
    C.hku.trans (pow_le_pow_left₀ (by unfold Precision.size; positivity) hW _)
  have hk:32≤C.k:=by have := C.hA; have := C.cut; nlinarith
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (Precision.small_growth hk rfl C.cut C.hA hD hκ hκu)

theorem terminal_slack {a ξ ε I K M : ℝ}
    (hε : 0≤ε) (hε₁ : ε≤1) (ha : ε≤a) (hξ : ε≤ξ)
    (hI : 0≤I) (hK : 0≤K) (hM : 0≤M) :
    ε^4*(1+I+K)≤a*(M+I+ξ*K+ε^2) := by
  have h₂ : ε^2≤ε := by nlinarith only [mul_nonneg hε (sub_nonneg.mpr hε₁)]
  have hₐ : ε^2≤a := h₂.trans ha
  have hₓ : ε^2≤ξ := h₂.trans hξ
  have ha₀ : 0≤a := hε.trans ha
  have h₁ : ε^4≤a*ε^2 := by nlinarith only [mul_le_mul_of_nonneg_right hₐ (sq_nonneg ε)]
  have h₃ : ε^4≤a*ξ := by nlinarith only [mul_le_mul hₐ hₓ (sq_nonneg ε) ha₀]
  have h₄ : ε^4≤a := h₁.trans (mul_le_of_le_one_right ha₀ (h₂.trans hε₁))
  calc
    _ = ε^4+ε^4*I+ε^4*K := by ring
    _ ≤ a*ε^2+a*I+(a*ξ)*K := add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_right h₄ hI))
      (mul_le_mul_of_nonneg_right h₃ hK)
    _ ≤ _ := by nlinarith only [mul_nonneg ha₀ hM]

/-- Small-growth on the original scheduled step count gives ξ ≥ ε₀.
No asymptotic lower bound on the input KL/Fisher is substituted. -/
theorem scheduled_slack {A K s : ℕ} {κ I B M : ℝ}
    (hA : 90≤A) (hCut : A^2≤K) (hDy : K=2^s) (hL : 1≤Precision.bits A K s)
    (hκ : 0≤κ) (hI : 0≤I) (hB : 0≤B) (hM : 0≤M)
    (hGrowth : (Precision.steps A K s κ:ℝ) ≤ (Precision.ε₀ A K)^(-(1/16:ℝ))) :
    let ε := Precision.ε₀ A K
    let ξ := Precision.ξ A K κ
    let a := Precision.a A K
    ε^4*(1+I+B)≤a*(M+I+ξ*B+ε^2) := by
  intro ε ξ a
  have hK : 16≤K := by nlinarith
  have hεp : 0<ε := Precision.ε₀_pos (by omega)
  have hε₁ : ε≤1 := by
    change Precision.ε₀ A K≤1
    rw [Precision.ε₀_dyadic hK hDy]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hq₀ : 0<Precision.q A K := Precision.q_pos (by omega)
  have hq₁ : Precision.q A K≤1 := by
    unfold Precision.q
    have hN : 1≤Precision.n A K := by
      unfold Precision.n Precision.M₀
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN))
  have hAK : A≤K/4 := by
    have ha' : 4*A≤A^2 := by nlinarith
    omega
  have hEa : ε≤a := pow_le_pow_of_le_one hq₀.le hq₁ hAK
  have hξ : 0<ξ := by
    have hm : 0<Precision.m A K κ := Precision.m_pos (by omega) hκ
    dsimp [ξ,Precision.ξ]
    positivity
  have hA₀ : 1≤(A:ℝ) := by exact_mod_cast (by omega : 1≤A)
  have hL₀ : 1≤(Precision.bits A K s:ℝ) := by exact_mod_cast hL
  have hNum : 1≤(A:ℝ)*Precision.bits A K s :=
    by simpa using mul_le_mul hA₀ hL₀ zero_le_one (zero_le_one.trans hA₀)
  have hN : 1/ξ≤(Precision.steps A K s κ:ℝ) :=
    (div_le_div_of_nonneg_right hNum hξ.le).trans (Nat.le_ceil _)
  have hRp : ε^(-(1/16:ℝ))≤ε⁻¹ := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hεp hε₁ (by norm_num)
  have hInv : 1/ξ≤1/ε := by
    rw [one_div ε]
    exact hN.trans (hGrowth.trans hRp)
  have hEξ : ε≤ξ := (one_div_le_one_div hξ hεp).mp hInv
  exact terminal_slack hεp.le hε₁ hEa hEξ hI hB hM

theorem dyadic (C:Data d):
    (2:ℝ)^(-30*(C.L:ℝ))*C.q⁻¹^660≤(Precision.ε₀ C.A C.k)^4:=by
  have hA:90≤C.A:=by have := C.hA;omega
  have hP:C.q⁻¹^660≤(2:ℝ)^(19*(C.L:ℝ)):=by
    have he:((19*C.L:ℕ):ℝ)=19*(C.L:ℝ):=by push_cast;rfl
    rw [←he,Real.rpow_natCast]
    exact qInv_pow_le (s:=C.s) rfl hA C.cut (by decide)
  have hE : (2:ℝ)^(-4*(C.L:ℝ))=(Precision.ε₀ C.A C.k)^4 :=by
    rw [Precision.ε₀_dyadic C.k16 (s:=C.s) rfl]
    change (2:ℝ)^(-4*(C.L:ℝ))=(((2:ℝ)^C.L)⁻¹)^4
    have he : (((2:ℝ)^C.L)⁻¹)=(2:ℝ)^(-(C.L:ℝ)):=by
      rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]
    rw [he,←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)) (-(C.L:ℝ)) 4]
    ring_nf
  rw [←hE]
  calc
    _≤(2:ℝ)^(-30*(C.L:ℝ))*(2:ℝ)^(19*(C.L:ℝ)):=mul_le_mul_of_nonneg_left hP (by positivity)
    _=(2:ℝ)^(-11*(C.L:ℝ)):=by rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))]; ring_nf
    _≤_:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hL:0≤(C.L:ℝ):=Nat.cast_nonneg _
      linarith only [hL])

def coeff (_C : Data d) : ℝ≥0∞ := ENNReal.ofReal (hi*5529600*Real.exp 1)
theorem slack (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) :
    ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4)*(1+Data.excess Λ ν) ≤
      ENNReal.ofReal C.a*
        (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
          ENNReal.ofReal (Precision.ε₀ C.A C.k)^2) := by
  let ε := Precision.ε₀ C.A C.k
  let ξ := Precision.ξ C.A C.k C.κ
  let K := Data.excess Λ ν
  have hA : 90≤C.A := by have := C.hA; omega
  have hκ : 0≤C.κ := (show (0:ℝ)≤1 by norm_num).trans C.hk
  have hξ : 0≤ξ := by unfold ξ Precision.ξ; positivity
  have hε : 0≤ε := (Precision.ε₀_pos (by have := C.k16;omega)).le
  have hK : K≠⊤ := ENNReal.ofReal_ne_top
  have hReal := scheduled_slack (I:=0) (M:=0) (B:=K.toReal)
    hA C.cut (s:=C.s) rfl C.pars.2.2 hκ le_rfl ENNReal.toReal_nonneg le_rfl
    (steps_growth C)
  have hh := ENNReal.ofReal_le_ofReal hReal
  simp only [zero_add,add_zero] at hh
  change ENNReal.ofReal (ε^4*(1+K.toReal)) ≤
    ENNReal.ofReal (C.a*(ξ*K.toReal+ε^2)) at hh
  rw [ENNReal.ofReal_mul (pow_nonneg hε _),ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) ENNReal.toReal_nonneg,
      ENNReal.ofReal_one,ENNReal.ofReal_toReal hK,ENNReal.ofReal_mul C.pars.1.le,
      ENNReal.ofReal_add (mul_nonneg hξ ENNReal.toReal_nonneg) (pow_nonneg hε _),
      ENNReal.ofReal_mul hξ,ENNReal.ofReal_toReal hK] at hh
  have hpow : ENNReal.ofReal (ε^2)=ENNReal.ofReal ε ^ 2 := ENNReal.ofReal_pow hε 2
  rw [hpow] at hh
  exact hh

#print axioms slack
#assert_standard_axioms ColdStartV13.V0808GainTailNumerics.slack
#print axioms dyadic
#assert_standard_axioms ColdStartV13.V0808GainTailNumerics.dyadic
#print axioms bits
#assert_standard_axioms ColdStartV13.V0808GainTailNumerics.bits
end
end ColdStartV13.V0808GainTailNumerics
