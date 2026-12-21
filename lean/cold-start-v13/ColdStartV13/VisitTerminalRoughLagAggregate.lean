import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ColdStartV13.VisitTerminalRoughLagAggregate
open MeasureTheory Finset
open scoped ENNReal BigOperators

/-- A single deterministic row cap, used after its actual fresh and relative
energy terms are estimated on the same original law. -/
theorem row_cap {u f c : ℝ≥0∞} {b K : ℝ} (hb : 2≤b) (hK : 0≤K)
    (h : u ≤ 2*f+4*c*ENNReal.ofReal K) (hf : f≤1)
    (hc : c≤ENNReal.ofReal (b^110)) : u≤ENNReal.ofReal (2+4*b^110*K) := by
  have hb₀ : 0≤b := by linarith
  have hh := h.trans (add_le_add (mul_le_mul_right hf 2)
    (mul_le_mul_left (mul_le_mul_right hc 4) (ENNReal.ofReal K)))
  rw [mul_one] at hh
  rw [ENNReal.ofReal_add (by norm_num : (0:ℝ)≤2)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hb₀ _)) hK),
    ENNReal.ofReal_mul (mul_nonneg (by norm_num) (pow_nonneg hb₀ _)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  simpa using hh

/-- Sum the two signed native score energies on the actual common law,
without independent marks, per-side entropy, or an a priori score moment.
The input is the squared scaled-operator estimate from the original
chart and the individual lag prices on that very same measure. -/
theorem same_law {Ω J E W : Type*} [MeasurableSpace Ω] [Fintype J]
    [NormedAddCommGroup E] [NormedAddCommGroup W]
    (μ : Measure Ω) (D H : Ω→E) (M : Ω→J→W) {b I K : ℝ} {j : ℕ}
    (hb : 2≤b) (hI : 0≤I) (hK : 0≤K) (hn : (Fintype.card J:ℝ)≤b^2)
    (hD : AEStronglyMeasurable D μ) (hH : AEStronglyMeasurable H μ)
    (hM : ∀ i, AEStronglyMeasurable (fun w=>M w i) μ)
    (ju : ∀ᵐ w ∂μ, ‖D w‖^2+‖H w‖^2≤b^j*∑i,‖M w i‖^2)
    (rows : ∀ i, (∫⁻ w,ENNReal.ofReal (‖M w i‖^2) ∂μ)≤
      ENNReal.ofReal (2+4*b^110*K)) :
    MemLp D 2 μ ∧ MemLp H 2 μ ∧
      (∫ w, ‖D w‖^2 ∂μ)+(∫ w, ‖H w‖^2 ∂μ)≤b^(j+114)*(1+I+K) := by
  classical
  let R : ℝ := 2+4*b^110*K
  let S : Ω→ℝ := fun w=>∑i,‖M w i‖^2
  have hb₀ : 0≤b := by linarith
  have hb₁ : 1≤b := by linarith
  have hR : 0≤R := by dsimp [R]; positivity
  have ni (i : J) : ∀ᵐ w ∂μ, 0≤‖M w i‖^2 :=
    ae_of_all _ (fun w=>sq_nonneg ‖M w i‖)
  have qi (i : J) : Integrable (fun w=>‖M w i‖^2) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable ((hM i).norm.pow 2) (ni i)).mp
    exact ne_of_lt ((rows i).trans_lt ENNReal.ofReal_lt_top)
  have qe (i : J) : (∫ w,‖M w i‖^2 ∂μ)≤R := by
    have hh := rows i
    rw [←ofReal_integral_eq_lintegral_ofReal (qi i) (ni i)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hR).mp hh
  have si : Integrable S μ := integrable_finsetSum _ (fun i _=>qi i)
  have G : Integrable (fun w=>b^j*S w) μ := si.const_mul _
  have di : Integrable (fun w=>‖D w‖^2) μ := by
    apply G.mono' (hD.norm.pow 2)
    filter_upwards [ju] with w hw
    change ‖‖D w‖^2‖≤b^j*S w
    rw [Real.norm_of_nonneg (sq_nonneg ‖D w‖)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hw
  have hi : Integrable (fun w=>‖H w‖^2) μ := by
    apply G.mono' (hH.norm.pow 2)
    filter_upwards [ju] with w hw
    change ‖‖H w‖^2‖≤b^j*S w
    rw [Real.norm_of_nonneg (sq_nonneg ‖H w‖)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hw
  refine ⟨(memLp_two_iff_integrable_sq_norm hD).2 di,
    (memLp_two_iff_integrable_sq_norm hH).2 hi,?_⟩
  have h2 : (2:ℝ)≤b^112 := calc
    _≤b:=hb
    _=b^1:=(pow_one _).symm
    _≤_:=pow_le_pow_right₀ hb₁ (by decide)
  have h4 : (4:ℝ)≤b^2 := calc
    _=(2:ℝ)^2:=by norm_num
    _≤_:=pow_le_pow_left₀ (by norm_num) hb 2
  have hp : b^2*b^110=b^112 := by rw [←pow_add]
  have hKR : 4*b^110*K≤b^112*K := by
    rw [←hp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (pow_nonneg hb₀ _)) hK
  have Rb : R≤b^112*(1+I+K) := calc
    _≤b^112+b^112*K:=add_le_add h2 hKR
    _=b^112*(1+K):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hb₀ _)
  have ib : (∫ w,S w ∂μ)≤b^2*(b^112*(1+I+K)) := calc
    _=∑i,∫ w,‖M w i‖^2 ∂μ:=integral_finsetSum _ (fun i _=>qi i)
    _≤∑_i:J, R:=sum_le_sum (fun i _=>qe i)
    _=(Fintype.card J:ℝ)*R:=by simp
    _≤_:=mul_le_mul hn Rb hR (pow_nonneg hb₀ _)
  calc
    _=∫ w,‖D w‖^2+‖H w‖^2 ∂μ:=(integral_add di hi).symm
    _≤∫ w,b^j*S w ∂μ:=integral_mono_ae (di.add hi) G ju
    _=b^j*(∫ w,S w ∂μ):=integral_const_mul _ _
    _≤b^j*(b^2*(b^112*(1+I+K))):=mul_le_mul_of_nonneg_left ib (pow_nonneg hb₀ _)
    _=(b^j*(b^2*b^112))*(1+I+K):=by ring
    _=b^(j+114)*(1+I+K):=by rw [←pow_add,←pow_add]
end ColdStartV13.VisitTerminalRoughLagAggregate

#print axioms ColdStartV13.VisitTerminalRoughLagAggregate.row_cap
#print axioms ColdStartV13.VisitTerminalRoughLagAggregate.same_law

