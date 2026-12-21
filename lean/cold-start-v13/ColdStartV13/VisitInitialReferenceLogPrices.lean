import ColdStartV13.VisitInitialReferencePrices
namespace ColdStartV13.VisitInitialReferenceLogPrices
open Set MeasureTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitTimeHeatScorePrice ColdStartV13.VisitFamilyPoly ColdStartV13.VisitInitialReferencePrices
open ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitComplementDensity
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1000
private local instance {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] :
    NormedAddCommGroup (S→L[ℝ]T) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] :
    NormedSpace ℝ (S→L[ℝ]T) := ContinuousLinearMap.toNormedSpace
def refLog {d n : ℕ} (P : Measure (Space d)) (R : Space d→L[ℝ]ArraySpace n d) (t : Window) : State d n→ℝ :=
  Real.log ∘ rdens P R t.val
theorem fields {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] (R : Space d→L[ℝ]ArraySpace n d) :
    Family (fun t=>fderiv ℝ (refLog P R t)) ∧ Family (fun t=>fderiv ℝ (fderiv ℝ (refLog P R t))) := by
  let p := ContinuousLinearMap.snd ℝ (Space d) (ArraySpace n d)
  let M := (ContinuousLinearMap.compL ℝ (State d n) (Space d) ℝ).flip
  let N := (ContinuousLinearMap.compL ℝ (State d n) (ArraySpace n d) ℝ).flip p
  let G : (State d n)→L[ℝ](State d n)→L[ℝ]ℝ := N.comp ((-(innerSL ℝ : (ArraySpace n d)→L[ℝ](ArraySpace n d)→L[ℝ]ℝ)).comp p)
  have hc := center_price R
  have hc' := hc.apply (Family.id (I:=Window) (E:=(State d n)))
  obtain ⟨C,hC,h⟩ := VisitWindowLogJet.window P (by norm_num : 0<(3/4:ℝ)) (by norm_num : (3/4:ℝ)≤1)
  have hs : Family (fun (t : Window) x=>sc P (var t) x) := Family.of_pow C hC.le 1
    (fun t x=>by simpa using (h _ (admissible t) x).1)
  have hds : Family (fun (t : Window)=>fderiv ℝ (sc P (var t))) := Family.of_pow (C+C^2) (by positivity) 2
    (fun t x=>(h _ (admissible t) x).2)
  have hM : Family (fun (t : Window) (_ : State d n)=>M (cent R t)) := by
    obtain ⟨a,ha,hh⟩ := hc
    refine ⟨a,ha,fun t x=>?_⟩
    refine le_trans ?_ (hh t x)
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro l
    exact (l.opNorm_comp_le (cent R t)).trans_eq (mul_comm _ _)
  have hBs (t : Window) : Differentiable ℝ (sc P (var t)) :=
    ((logDensity_contDiff P (positive t) 2).fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hsc (t : Window) : fderiv ℝ (refLog P R t) = fun x=>M (cent R t) (sc P (var t) (cent R t x)) + G x := by
    have he : refLog P R t=fun x=>logDensity P (var t) (cent R t x)+Real.log (stdDensity (p x)) := by
      funext x; exact Real.log_mul ((gaussian_density_contDiff_pos P (positive t)).2 _).ne' (stdDensity_pos _).ne'
    rw [he]; funext x
    have hf := ((logDensity_contDiff P (positive t) 1).differentiable_one (cent R t x)).hasFDerivAt.comp x (cent R t).hasFDerivAt
    have hd := ((stdDensity_contDiff (E:=(ArraySpace n d))).log (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num)
    have hG : HasFDerivAt (fun z=>Real.log (stdDensity z)) (-(innerSL ℝ (p x))) (p x) := by
      have hh := (hd (p x)).hasFDerivAt
      apply hh.congr_fderiv
      ext v
      exact log_std_fderiv (p x) v
    exact (hf.add (hG.comp x p.hasFDerivAt)).fderiv
  have hD (t : Window) : fderiv ℝ (fderiv ℝ (refLog P R t)) = fun x=>
      (M (cent R t)).comp ((fderiv ℝ (sc P (var t)) (cent R t x)).comp (cent R t)) + G := by
    rw [hsc]; funext x
    exact (((M (cent R t)).hasFDerivAt.comp x ((hBs t _).hasFDerivAt.comp x (cent R t).hasFDerivAt)).add G.hasFDerivAt).fderiv
  exact ⟨by simp only [hsc]; exact (hM.apply (hs.pull hc')).add ((Family.const G).apply Family.id),
    by simp only [hD]; exact (hM.compCLM ((hds.pull hc').compCLM hc)).add (Family.const G)⟩
end
end ColdStartV13.VisitInitialReferenceLogPrices
#print axioms ColdStartV13.VisitInitialReferenceLogPrices.fields
