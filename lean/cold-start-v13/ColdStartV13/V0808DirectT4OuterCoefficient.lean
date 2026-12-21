import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitSpectralTailDecay
import ColdStartV13.VisitPrecisionAverage

/-! The exact Appendix-B fixed-window H/Q constants, normalized for the
already checked shifted bracket. No upper moment or dyadic input is
proved here. -/
namespace ColdStartV13.V0808DirectT4OuterCoefficient
open Real MeasureTheory Set
open ColdStartV13.VisitSpectralTailDecay (threshold)
open ColdStartV13.VisitPrecisionAverage (endPoint)
noncomputable section

def hsBudget (v Ew Eu : ℝ) : ℝ := (4*v^2)*(Ew+4*v^2*Eu)

def specBudget (B L v Eu : ℝ) : ℝ :=
  ((threshold (B+8) L v)^2+2)*Eu+8*(2:ℝ)^(-4*L)

def cap (B L : ℝ) : ℝ :=
  let V := endPoint L+2
  (4*V^2)+16*V^4+(threshold (B+8) L V)^2+10

def coefficient (B L : ℝ) : ℝ := (220/9:ℝ)*Real.sqrt (cap B L)

theorem coefficient_nonneg (B L : ℝ) : 0≤coefficient B L := by
  unfold coefficient
  positivity

private theorem threshold_mono_v {B L v V : ℝ} (hL : 0≤L) (hv : 0≤v) (hV : v≤V) :
    threshold B L v≤threshold B L V := by
  unfold threshold
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hV 2) (by norm_num)) (sq_nonneg _)) hL

set_option maxHeartbeats 500000 in
theorem budget (B L v Ew Eu : ℝ) (hL : 0≤L) (hv : 0≤v) (hV : v≤endPoint L+2)
    (hW : 0≤Ew) (hU : 0≤Eu) :
    hsBudget v Ew Eu+specBudget B L v Eu≤cap B L*(Ew+Eu+(2:ℝ)^(-4*L)) := by
  let V := endPoint L+2
  let A := threshold (B+8) L v
  let A₀ := threshold (B+8) L V
  let ε := (2:ℝ)^(-4*L)
  have hA : 0≤A := by dsimp only [A,threshold]; positivity
  have hA₂ : A^2≤A₀^2 := pow_le_pow_left₀ hA (threshold_mono_v hL hv hV) 2
  have hv₂ : v^2≤V^2 := pow_le_pow_left₀ hv hV 2
  have hv₄ : v^4≤V^4 := pow_le_pow_left₀ hv hV 4
  have h₁ : 4*v^2≤cap B L := by
    change 4*v^2≤4*V^2+16*V^4+A₀^2+10
    nlinarith only [hv₂,sq_nonneg (V^2),sq_nonneg A₀]
  have h₂ : 16*v^4+A^2+2≤cap B L := by
    change 16*v^4+A^2+2≤4*V^2+16*V^4+A₀^2+10
    nlinarith only [hv₄,hA₂,sq_nonneg V]
  have h₃ : 8≤cap B L := by
    change 8≤4*V^2+16*V^4+A₀^2+10
    nlinarith only [sq_nonneg V,sq_nonneg (V^2),sq_nonneg A₀]
  have hε : 0≤ε := by dsimp only [ε]; positivity
  calc
    _ = (4*v^2)*Ew+(16*v^4+A^2+2)*Eu+8*ε := by dsimp only [hsBudget,specBudget,A,ε]; ring
    _ ≤ cap B L*Ew+cap B L*Eu+cap B L*ε :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hW)
        (mul_le_mul_of_nonneg_right h₂ hU)) (mul_le_mul_of_nonneg_right h₃ hε)
    _ = _ := by dsimp only [ε]; ring

set_option maxHeartbeats 550000 in
theorem fixed_price (B L v F Ew Eu : ℝ) (hL : 0≤L) (hv : 0≤v) (hV : v≤endPoint L+2)
    (hW : 0≤Ew) (hU : 0≤Eu) :
    (20/9:ℝ)*Real.sqrt F*
      (Real.sqrt (100*(hsBudget v Ew Eu+specBudget B L v Eu))+Real.sqrt (specBudget B L v Eu)) ≤
        coefficient B L*Real.sqrt F*Real.sqrt (Ew+Eu+(2:ℝ)^(-4*L)) := by
  let H := hsBudget v Ew Eu
  let Q := specBudget B L v Eu
  have hH : 0≤H := by dsimp only [H,hsBudget]; positivity
  have hK : 0≤cap B L := by unfold cap; positivity
  have hs : Real.sqrt (100*(H+Q))=10*Real.sqrt (H+Q) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤100),
      show Real.sqrt (100:ℝ)=10 from by rw [show (100:ℝ)=10^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤10)]]
  change (20/9:ℝ)*Real.sqrt F*(Real.sqrt (100*(H+Q))+Real.sqrt Q)≤_
  rw [hs]
  calc
    _ ≤ (20/9:ℝ)*Real.sqrt F*(10*Real.sqrt (H+Q)+Real.sqrt (H+Q)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left hH))) (by positivity)
    _ = (220/9:ℝ)*Real.sqrt F*Real.sqrt (H+Q) := by ring
    _ ≤ (220/9:ℝ)*Real.sqrt F*Real.sqrt (cap B L*(Ew+Eu+(2:ℝ)^(-4*L))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (budget B L v Ew Eu hL hv hV hW hU)) (by positivity)
    _ = _ := by unfold coefficient; rw [Real.sqrt_mul hK]; ring

theorem legal_high_window (L j : ℕ) (hj : j<100*L) {v : ℝ}
    (hv : v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3)) :
    0≤v ∧ v≤endPoint L+2 := by
  have hj' : (j:ℝ)+1≤100*(L:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
  have h0 : 0≤(j:ℝ) := by positivity
  exact ⟨by linarith only [hv.1,h0],by unfold endPoint; linarith only [hv.2,hj']⟩

end
end ColdStartV13.V0808DirectT4OuterCoefficient

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterCoefficient.budget
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterCoefficient.fixed_price
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterCoefficient.legal_high_window
