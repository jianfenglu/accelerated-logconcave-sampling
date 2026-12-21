import ColdStartV13.VisitTerminalPhaseBudget
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitCoefficientLocalNativePrice

namespace ColdStartV13.VisitStackAuxiliaryTerminalCore
open Finset Set MeasureTheory ProbabilityTheory Real InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientPrecisionCeiling ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open ColdStartV13.VisitTerminalNativeBudget ColdStartV13.VisitTerminalPhysicalPath
open ColdStartV13.VisitTerminalFullRows ColdStartV13.VisitTerminalResidual
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitTerminalPhysicalBudget
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitTerminalSourceTable
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Literal original full-array row comparison, under the identical
physical coefficient vector and same spare, before taking any bound. -/
theorem raw {M : Type*} [Fintype M] (C : Data d) (μ : Measure X)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (B : M→C.Y→ℝ) (N : M→C.Y→C.Y) :
    fullEnergy μ (dir ζ) (amp ζ s) B N p =
      energyAt μ (gain p) (full (gain p) (retained C.p C.H ζ s))
        (fun k y=>B k (keep y)) (fun k=>row (N k)) := by
  unfold fullEnergy energyAt
  rw [←physical_vector C.p1 ζ hs hp]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs,sq_abs]
  rfl

def localCap (C : Data d) (f : Field) := mulC C 1 (cap C) f

theorem finiteL (C : Data d) (f : Field) : localCap C f≠⊤ := by
  cases f <;> unfold localCap mulC bareC <;> finiteness

theorem weight_le {J : Type*} [Fintype J] (F : Option J→ℝ≥0∞) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) : weighted t F≤∑ j,F j := by
  have h1 : ENNReal.ofReal (t^2)≤1 := by
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [sq_nonneg (t-1/2),mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.1,ht.2]
  rw [weighted,Fintype.sum_option,add_comm]
  exact add_le_add_left ((mul_le_mul_left h1 (F none)).trans_eq (one_mul _)) _

theorem local_le (C : Data d) (f : Field) {p s : ℝ} (hp₀ : 10≤p)
    (hmax : p≤endPoint C.L+7) (hs : s∈Icc (0:ℝ) (1/16)) :
    mulC C s p f≤localCap C f := by
  have hχ₀ : 0≤2*s := by linarith only [hs.1]
  have hχ : 2*s≤2 := by linarith only [hs.2]
  have ha := C.pars.1
  have hpc : p≤cap C := by
    have h := VisitCoefficientPrecisionCeiling.ceiling C (p:=p-1) (by linarith)
    linarith
  have hb : bareC C s≤bareC C 1 := by
    unfold bareC
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hχ₀ (by linarith : 2*s≤2*1) 2)
      (mul_nonneg (sq_nonneg _) ha.le)
  have hS (k : ℝ) :
      ENNReal.ofReal (VisitCoefficientScaledPricing.scale k C.a p (2*s))≤
        ENNReal.ofReal (VisitCoefficientScaledPricing.scale k C.a (cap C) (2*1)) := by
    apply ENNReal.ofReal_le_ofReal
    have hcap : 0≤cap C := by linarith
    unfold VisitCoefficientScaledPricing.scale
    simpa only [mul_one] using (show 4*k^2*(1+p+3)*(2*s)^2*C.a≤
        4*k^2*(1+cap C+3)*2^2*C.a from by gcongr)
  cases f with
  | lag => exact mul_le_mul_right (add_le_add hb (hS _)) _
  | vel => exact mul_le_mul_right (add_le_add hb (mul_le_mul_right (hS _) _)) _
  | residual => exact hb

theorem increase {M : Type*} [Fintype M] {m : ℕ} (μ : Measure X) (p : ℝ)
    (e h : Fin (m+1)→ℝ) (B : M→ArraySpace m d→ℝ) (N : M→ArraySpace m d→ArraySpace m d)
    {G H : ℝ≥0∞} (h₀ : Controlled μ p e h B N G) (h₁ : G≤H) : Controlled μ p e h B N H := by
  intro hH
  obtain ⟨hi,hb⟩ := h₀ (lt_of_le_of_lt h₁ (lt_top_iff_ne_top.2 hH)).ne
  exact ⟨hi,hb.trans h₁⟩

theorem test (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) (x : X) (ζ : Reduction C.p C.H) (s p : ℝ)
    {a D : ℝ≥0∞} (h : a≤D) : a*billRows C t u μ x ζ s p≤testCost C t u μ x ζ s p D :=
  mul_le_mul' h (weight_le _ ht)

end
end ColdStartV13.VisitStackAuxiliaryTerminalCore
#print axioms ColdStartV13.VisitStackAuxiliaryTerminalCore.raw
#print axioms ColdStartV13.VisitStackAuxiliaryTerminalCore.finiteL
#print axioms ColdStartV13.VisitStackAuxiliaryTerminalCore.local_le
#print axioms ColdStartV13.VisitStackAuxiliaryTerminalCore.increase
#print axioms ColdStartV13.VisitStackAuxiliaryTerminalCore.test
