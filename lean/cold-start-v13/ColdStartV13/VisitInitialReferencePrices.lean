import ColdStartV13.VisitWindowHeatDiv
import ColdStartV13.VisitUniformFamilyLift
import ColdStartV13.VisitMovingRelativeNativeScore
namespace ColdStartV13.VisitInitialReferencePrices
open Set MeasureTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitTimeHeatScorePrice ColdStartV13.VisitFamilyPoly ColdStartV13.VisitChartDivergence
open ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitPricedGainFlux ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitComplementDensity
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
abbrev Window := Icc (0:ℝ) (1/2)
def var (t : Window) := 1-t.val^2
theorem admissible (t : Window) : var t ∈ Icc (3/4:ℝ) 1 := by
  obtain ⟨t,h₀,h₁⟩ := t
  constructor <;> dsimp [var] <;> nlinarith [sq_nonneg t,mul_nonneg h₀ (sub_nonneg.mpr h₁)]
theorem positive (t : Window) : 0<var t := lt_of_lt_of_le (by norm_num : 0<(3/4:ℝ)) (admissible t).1
def cent {d n : ℕ} (R : Space d→L[ℝ]ArraySpace n d) (t : Window) : State d n→L[ℝ]Space d :=
  ContinuousLinearMap.fst ℝ _ _ +(t.val • R.adjoint).comp (ContinuousLinearMap.snd ℝ _ _)
theorem center_price {d n : ℕ} (R : Space d→L[ℝ]ArraySpace n d) :
    Family (fun (t : Window) (_ : State d n)=>cent R t) := by
  let a := ContinuousLinearMap.fst ℝ (Space d) (ArraySpace n d)
  let b := ContinuousLinearMap.snd ℝ (Space d) (ArraySpace n d)
  apply Family.param (C:=‖a‖+‖R.adjoint‖*‖b‖) (by positivity)
  intro t
  have ht : ‖t.val‖≤1 := by rw [Real.norm_of_nonneg t.property.1]; linarith [t.property.2]
  refine (norm_add_le a ((t.val •R.adjoint).comp b)).trans (add_le_add le_rfl ?_)
  apply ((t.val • R.adjoint).opNorm_comp_le b).trans
  rw [norm_smul]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (one_mul _)) (norm_nonneg _)
def B {d n : ℕ} (P : Measure (Space d)) (R : Space d→L[ℝ]ArraySpace n d) (t : Window) :=
  initVel (logDensity P (var t)) R t.val
theorem field {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] (R : Space d→L[ℝ]ArraySpace n d)
    (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ (Space d)) :
    Family (B P R) ∧ Family (fun t=>fderiv ℝ (B P R t)) ∧ Family (fun t=>div (B P R t)) ∧
      Family (fun t=>fderiv ℝ (div (B P R t))) := by
  let S := State d n
  let I : (Space d→L[ℝ]ℝ)→L[ℝ] S := ((ContinuousLinearMap.inr ℝ (Space d) (ArraySpace n d)).comp R).comp
    (toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hc := center_price R
  have hc' := hc.apply (Family.id (I:=Window) (E:=S))
  obtain ⟨C,hC,h⟩ := VisitWindowLogJet.window P (by norm_num : 0<(3/4:ℝ)) (by norm_num : (3/4:ℝ)≤1)
  obtain ⟨M,hM,hm⟩ := VisitWindowHeatDiv.window P (by norm_num : 0<(3/4:ℝ)) (by norm_num : (3/4:ℝ)≤1)
  have hs : Family (fun (t : Window) x=>sc P (var t) x) := Family.of_pow C hC.le 1
    (fun t x=>by simpa using (h _ (admissible t) x).1)
  have hds : Family (fun (t : Window)=>fderiv ℝ (sc P (var t))) := Family.of_pow (C+C^2) (by positivity) 2
    (fun t x=>(h _ (admissible t) x).2)
  have hdd : Family (fun (t : Window)=>fderiv ℝ (div (gradient (logDensity P (var t))))) := Family.of_pow M hM 3
    (fun t x=>hm _ (admissible t) x)
  have hB (t : Window) : B P R t=I ∘ sc P (var t) ∘ cent R t := rfl
  have hBs (t : Window) : Differentiable ℝ (sc P (var t)) :=
    ((logDensity_contDiff P (positive t) 2).fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hDB (t : Window) : fderiv ℝ (B P R t) = fun x=> I.comp ((fderiv ℝ (sc P (var t)) (cent R t x)).comp (cent R t)) := by
    rw [hB]; funext x
    exact (I.hasFDerivAt.comp x (((hBs t _).hasFDerivAt).comp x (cent R t).hasFDerivAt)).fderiv
  have hfp : Family (fun t=>fderiv ℝ (B P R t)) := by
    simp only [hDB]; exact (Family.const I).compCLM ((hds.pull hc').compCLM hc)
  refine ⟨(Family.const I).apply (hs.pull hc'),hfp,(Family.const tr).apply hfp,?_⟩
  let Rk := fun t : Window=>div (gradient (logDensity P (var t)))
  have hdif (t : Window) : Differentiable ℝ (Rk t) := by
    let l := logDensity P (var t)
    have hg : ContDiff ℝ 2 (gradient l) := (toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      ((logDensity_contDiff P (positive t) 3).fderiv_right (m:=2) (by norm_num))
    exact tr.differentiable.comp ((hg.fderiv_right (m:=1) (by norm_num)).differentiable_one)
  have hscale : Family (fun (t : Window) (_ : S)=> t.val • ContinuousLinearMap.id ℝ ℝ) :=
    Family.param (C:=‖ContinuousLinearMap.id ℝ ℝ‖) (norm_nonneg _) (fun t=>by
      rw [norm_smul,Real.norm_of_nonneg t.property.1]; exact (mul_le_mul_of_nonneg_right (by linarith [t.property.2] : t.val≤1) (norm_nonneg _)).trans_eq (one_mul _))
  have hdv (t : Window) : div (B P R t) = ((t.val • ContinuousLinearMap.id ℝ ℝ) ∘ Rk t ∘ cent R t) := by
    funext z
    exact init_div R hR t.val _ (logDensity_contDiff P (positive t) 2) z.1 z.2
  have hdD (t : Window) : fderiv ℝ (div (B P R t)) = fun x=>(t.val • ContinuousLinearMap.id ℝ ℝ).comp
      ((fderiv ℝ (Rk t) (cent R t x)).comp (cent R t)) := by
    rw [hdv]; funext x
    exact ((t.val • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.comp x (((hdif t _).hasFDerivAt).comp x (cent R t).hasFDerivAt)).fderiv
  simp only [hdD]
  exact hscale.compCLM ((hdd.pull hc').compCLM hc)
end
end ColdStartV13.VisitInitialReferencePrices
#print axioms ColdStartV13.VisitInitialReferencePrices.field
