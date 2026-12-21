import ColdStartV13.VisitStackAuxiliaryBPNativeShear
import ColdStartV13.VisitTerminalArrayNorm

namespace ColdStartV13.VisitStackAuxiliaryBPSamePreshearPrice
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient factor)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitTerminalArrayNorm (rd)
open scoped ContDiff
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "S" => B p h d
local notation "T" => State d (M p h)
local notation "A" => ArraySpace (M p h) d

private def liftShear (j : Fin (M p h)) (t : ℝ) : T→L[ℝ]T :=
  (ContinuousLinearMap.fst ℝ X A+(t • readBlock j).comp (ContinuousLinearMap.snd ℝ X A)).prod
    (ContinuousLinearMap.snd ℝ X A)

private theorem shear_norm (j : Fin (M p h)) (t : ℝ) :
    ‖liftShear (d:=d) j t‖≤1+|t| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg zero_le_one (abs_nonneg t)) (fun v=>?_ )
  change max ‖v.1+t • peek j v‖ ‖v.2‖≤(1+|t|)*‖v‖
  apply max_le
  · calc
      _ ≤ ‖v.1‖+|t| *‖peek j v‖ := by
        have H := norm_add_le v.1 (t • peek j v)
        rwa [norm_smul,Real.norm_eq_abs] at H
      _ ≤ ‖v‖+|t| *‖v‖ := add_le_add (norm_fst_le v)
        (mul_le_mul_of_nonneg_left (rd j v) (abs_nonneg t))
      _ = _ := by ring
  · exact (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg t)))

/-- Removal of only the physical Y=X+B/2 shear from the exact
same selected chart. The original norm envelope pays the
preshear by at most 3/2; no phase, row, or inverse radius moves. -/
theorem actual (E : S≃S) (C : T≃T) (hC : C=native (E.trans (shearPack (1/2))))
    (hI : ContDiff ℝ 3 C.symm) {B₀ : ℝ} (hB : ∀x,‖fderiv ℝ C.symm x‖≤B₀) :
    ∀x,‖fderiv ℝ (native E).symm x‖≤B₀*(1+(1/2:ℝ)) := by
  let L : T→L[ℝ]T := liftShear (slot (p:=p) (h:=h) none) (1/2)
  have hL : (⇑L) = shearAmbient (p:=p) (h:=h) (d:=d) (1/2) := rfl
  have hE : (⇑(native E).symm)=(⇑C.symm) ∘ ⇑L := by
    funext y
    apply C.injective
    rw [Function.comp_apply,C.apply_symm_apply]
    conv_lhs => rw [hC,factor,Function.comp_apply,Equiv.apply_symm_apply]
    exact (congrFun hL y).symm
  intro x
  rw [hE,fderiv_comp x (hI.differentiable (by decide) _) L.differentiableAt,L.fderiv]
  have hN : ‖L‖≤1+(1/2:ℝ) := by
    simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] using shear_norm (d:=d) (slot (p:=p) (h:=h) none) (1/2)
  have hB₀ : 0≤B₀ := (norm_nonneg (fderiv ℝ C.symm (L x))).trans (hB (L x))
  exact ((fderiv ℝ C.symm (L x)).opNorm_comp_le L).trans
    (mul_le_mul (hB (L x)) hN (norm_nonneg L) hB₀)

end
end ColdStartV13.VisitStackAuxiliaryBPSamePreshearPrice
#print axioms ColdStartV13.VisitStackAuxiliaryBPSamePreshearPrice.actual
