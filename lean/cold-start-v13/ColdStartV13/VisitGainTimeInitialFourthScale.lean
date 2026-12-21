import ColdStartV13.VisitGainTimeInitialNativeFourth
import ColdStartV13.VisitPostChartAbsoluteCompletion

/-! Calibrate the native old-phase finite precision fourth tariff at
the original full padded width and the original step size. -/
namespace ColdStartV13.VisitGainTimeInitialFourthScale
open Set MeasureTheory Module
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitPostChartPhysicalRaw (rawCap)
open ColdStartV13.VisitPostChartFourthTransport (price)
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitTerminalFullArrayPack (M)
open ColdStartV13.Precision
noncomputable section
variable {d : ℕ}
local notation "Wn" => VisitTerminalAllLabels.size
local notation "X" => Space d

theorem hessian (C : Data d) : 8*(14680064*C.q⁻¹^5*C.a)≤117440512 := by
  have hq₀ : 0<C.q := C.frame.q_pos
  have hq₂ : C.q^2≤1/2 := C.frame.q_ceil
  have hq₁ : C.q≤1 := by nlinarith only [hq₂,sq_nonneg (C.q-1)]
  have hA : 5≤C.A := by have := C.hA; omega
  have hqA : C.a=C.q^5*C.q^(C.A-5) := by
    change C.q^C.A = _
    rw [←pow_add,show 5+(C.A-5)=C.A by omega]
  have ha : C.q⁻¹ ^ 5 * C.a=C.q^(C.A-5) := by
    rw [hqA,inv_pow,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq₀.ne'),one_mul]
  calc
    _ = 117440512 * (C.q⁻¹^5 * C.a) := by ring
    _ ≤ 117440512 * 1 := mul_le_mul_of_nonneg_left
      (ha.symm ▸ pow_le_one₀ hq₀.le hq₁) (by norm_num)
    _ = _ := mul_one _

theorem exact_width (C : Data d) (g₁ g₂ : ℝ) :
    (paddedRows C.p (C.H-1+1) (Wn C.p (C.H-1)) g₁ g₂).length+1=M C.p (C.H-1) := by
  rw [paddedRows_length]

theorem scheduled :
    ∃ C₀ : ℕ, ∀ (C : Data d) (g₁ g₂ : ℝ),
      let n := (paddedRows C.p (C.H-1+1) (Wn C.p (C.H-1)) g₁ g₂).length+1
      price (finrank ℝ X+finrank ℝ (ArraySpace n d)) 10 117440512
        (ENNReal.ofReal (rawCap d n (ξ C.A C.k C.κ)))≤ENNReal.ofReal ((2:ℝ)^(C.L*C₀)) := by
  obtain ⟨C₀,hPrice⟩ := VisitPostChartManuscriptCost.quantitative 27
  refine ⟨C₀,?_⟩
  intro C g₁ g₂ n
  have hR : 2≤(2:ℝ)^C.L := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) C.pars.2.2)
  have hR27 : (2:ℝ)^27≤((2:ℝ)^C.L)^27 := pow_le_pow_left₀ (by norm_num) hR 27
  have hl : (10:ℝ)≤((2:ℝ)^C.L)^27 := (by norm_num : (10:ℝ)≤2^27).trans hR27
  have hh : (117440512:ℝ)≤((2:ℝ)^C.L)^27 :=
    (by norm_num : (117440512:ℝ)≤2^27).trans hR27
  have hw : n=M C.p (C.H-1) := exact_width C g₁ g₂
  rw [hw]
  exact hPrice (A:=C.A) (B:=C.cutoff) (d:=d) (ε:=C.eps) (κ:=C.κ) C.hA
    (zero_le_one.trans C.hk) C.hku (by norm_num) hl (by norm_num) hh

#print axioms hessian
#print axioms exact_width
#print axioms scheduled
end
end ColdStartV13.VisitGainTimeInitialFourthScale
