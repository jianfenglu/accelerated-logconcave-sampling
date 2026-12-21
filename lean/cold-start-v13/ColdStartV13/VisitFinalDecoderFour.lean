import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitScheduledAccuracy

namespace ColdStartV13.VisitFinalDecoderFour
open ColdStartV13.ClockScheduledHstarPrice
noncomputable section
variable {d : ℕ}

/-- Actual terminal schedule signs and constants in the decoder TV
bound. For the printed first path, q^(K−2) is the leaf radius upper
bound, m is its actual comparison center second moment (the creator
bound supplies q⁻⁴M), and N counts the original root plus outputs.
At exponent 8 the path error is uniformly negligible, and the whole
expression is bounded by 4ε₀(√d+|X|), with no runtime moment supplied
for an artificial ideal path. -/
theorem actual (C : Data d) (hd : 1≤d) {r X m : ℝ} (hX : 0≤X) (hr : 0≤r)
    (hrmax : r≤C.q^(C.k-2)) (_hm : 0≤m)
    (hmmax : m≤((C.q^4)⁻¹*(1+X+2*Real.sqrt (d:ℝ)))^2)
    {N : ℕ} (hN : N≤C.k) :
    let e := Precision.ε₀ C.A C.k
    (e^3*(1+X+2*Real.sqrt (d:ℝ)) + Real.sqrt (2*r^2*(d:ℝ)+r^4*C.a^2*m) + (N:ℝ)*e^8)/(2*e)+
      e*Real.sqrt ((1+C.a)*(d:ℝ))/2 ≤ 4*e*(Real.sqrt (d:ℝ)+X) := by
  intro e
  let D := Real.sqrt (d:ℝ)
  let M := D+X
  let B := 1+X+2*D
  have hq := C.frame.q_pos
  have hq₁ : C.q≤1 := by nlinarith [C.frame.q_ceil,sq_nonneg (C.q-1)]
  have hK := C.k16
  have hA : 1≤C.A := by have := C.hA;omega
  have hq4 : (0:ℝ)<C.q^4 := pow_pos hq _
  have he : e=C.q^(C.k/4) := rfl
  have he₀ : 0<e := by rw [he];exact pow_pos hq _
  have he₁ : e≤1 := by rw [he];exact pow_le_one₀ hq.le hq₁
  have heq : e≤C.q := calc
    e ≤ C.q^1 := by rw [he];exact pow_le_pow_of_le_one hq.le hq₁ (by omega)
    _ = _ := pow_one _
  have he₂ : e≤1/2 := by
    calc
      e≤C.q^2 := by rw [he]; exact pow_le_pow_of_le_one hq.le hq₁ (by omega)
      _≤_ := C.frame.q_ceil
  have hr₀ : r≤e^2/2 := by
    calc
      r≤e^2*C.q^2 := by
        rw [he,←pow_mul,←pow_add]
        exact hrmax.trans (pow_le_pow_of_le_one hq.le hq₁ (by omega))
      _≤e^2*(1/2) := mul_le_mul_of_nonneg_left C.frame.q_ceil (by positivity)
      _=e^2/2 := by ring
  have hrq : r≤C.q^4 := hrmax.trans (pow_le_pow_of_le_one hq.le hq₁ (by omega))
  have hD₀ : 0≤D := Real.sqrt_nonneg _
  have hD₁ : 1≤D := by
    change 1≤Real.sqrt (d:ℝ)
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hD₂ : D^2=(d:ℝ) := Real.sq_sqrt (by positivity)
  have hM₁ : 1≤M := by unfold M;linarith
  have hB₀ : 0≤B := by unfold B;positivity
  have hBM : B≤3*M := by unfold B M;linarith
  have hR : r*C.a*(C.q^4)⁻¹≤1 := by
    rw [←div_eq_mul_inv,div_le_iff₀ hq4,one_mul]
    exact (mul_le_of_le_one_right hr C.pars.2.1).trans hrq
  have hR' : 0≤r*C.a*(C.q^4)⁻¹ := by positivity [C.pars.1]
  have hTerm : r^4*C.a^2*m≤r^2*B^2 := calc
    _ ≤ r^4*C.a^2*((C.q^4)⁻¹*B)^2 := mul_le_mul_of_nonneg_left hmmax (by positivity)
    _ = r^2*((r*C.a*(C.q^4)⁻¹)*B)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hR' hB₀) (mul_le_of_le_one_left hB₀ hR) _) (by positivity)
  have hCost : Real.sqrt (2*r^2*(d:ℝ)+r^4*C.a^2*m)≤(5/2)*e^2*M := by
    have HS : 2*r^2*(d:ℝ)+r^4*C.a^2*m≤(r*(2*D+B))^2 := by
      rw [←hD₂]
      have H : 0≤r^2*(2*D^2+4*D*B) := by positivity
      nlinarith only [hTerm,H]
    have HE := Real.sqrt_le_sqrt HS
    rw [Real.sqrt_sq (by positivity)] at HE
    have hDM : D≤M := by unfold M;linarith
    have hdB : 2*D+B≤5*M := by linarith only [hDM,hBM]
    exact HE.trans ((mul_le_mul hr₀ hdB (by positivity) (by positivity)).trans_eq (by ring))
  have hCmp : e^3*B≤(3/2)*e^2*M := calc
    _ = e^2*(e*B) := by ring
    _ ≤ e^2*((1/2)*(3*M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he₂ hBM hB₀ (by norm_num)) (by positivity)
    _ = _ := by ring
  have ht : (N:ℝ)≤e⁻¹ :=
    ((by exact_mod_cast hN : (N:ℝ)≤C.k).trans (VisitScheduledAccuracy.schedule_depth_le_inverse_q hK hA)).trans
      ((inv_le_inv₀ hq he₀).2 heq)
  have hPath : (N:ℝ)*e^8≤e^2*M := calc
    _ ≤ e⁻¹*e^8 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = e^7 := by field_simp [he₀.ne']
    _ ≤ e^2 := pow_le_pow_of_le_one he₀.le he₁ (by decide)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hM₁
  have hBlur : e*Real.sqrt ((1+C.a)*(d:ℝ))/2≤e*M := by
    have H := Real.sqrt_le_sqrt (show (1+C.a)*(d:ℝ)≤(2*D)^2 by
      nlinarith [hD₂,mul_nonneg (sub_nonneg.mpr C.pars.2.1) (show 0≤(d:ℝ) by positivity)])
    rw [Real.sqrt_sq (by positivity)] at H
    nlinarith only [mul_le_mul_of_nonneg_left H he₀.le,mul_nonneg he₀.le hX]
  have hSum := add_le_add (add_le_add hCmp hCost) hPath
  have hS := div_le_div_of_nonneg_right hSum (show 0≤2*e by positivity)
  have hCal : (((3/2):ℝ)*e^2*M+((5/2):ℝ)*e^2*M+e^2*M)/(2*e)=((5/2):ℝ)*e*M := by
    field_simp [he₀.ne']; ring
  rw [hCal] at hS
  change _≤4*e*M
  exact (add_le_add hS hBlur).trans (by linarith only [mul_nonneg he₀.le (show 0≤M by positivity)])

end
end ColdStartV13.VisitFinalDecoderFour
#print axioms ColdStartV13.VisitFinalDecoderFour.actual
