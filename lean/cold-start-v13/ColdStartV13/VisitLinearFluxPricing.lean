import ColdStartV13.VisitGradientDivergence
import ColdStartV13.VisitObservationScoreJacobian
import ColdStartV13.VisitSpatialFluxEnergy
namespace ColdStartV13.VisitLinearFluxPricing
open MeasureTheory ProbabilityTheory Finset Set Filter InnerProductSpace
open ColdStartV13.VisitObservationBochner ColdStartV13.VisitObservationBochnerClosure ColdStartV13.ForceMixing
open ColdStartV13.VisitSpatialJetEnergy ColdStartV13.VisitSpatialFluxEnergy ColdStartV13.VisitObservationScoreJacobian
open ColdStartV13.VisitGradientDivergence ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.GainActualForwardClock
open private ColdStartV13.VisitSpatialFluxEnergy.entry_deriv ColdStartV13.VisitSpatialFluxEnergy.cons_sum_aux from ColdStartV13.VisitSpatialFluxEnergy
open private ColdStartV13.VisitSpatialFluxEnergy.entry_smooth from ColdStartV13.VisitSpatialFluxEnergy
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι



omit [DecidableEq ι] in
theorem capped_family {α:Type} [Fintype α] (ν:Measure E) [IsProbabilityMeasure ν]
    (f:α→E→ℝ) (hf:∀ i,Continuous (f i)) {C:ℝ}
    (h:∀ z:E,(∑ i,(f i z)^2)≤C) : (∀ i,MemLp (f i) 2 ν) ∧ (∑ i,∫ z,(f i z)^2 ∂ν)≤C := by
  classical
  have H (i:α) : MemLp (f i) 2 ν := by
    apply (memLp_two_iff_integrable_sq (hf i).aestronglyMeasurable).2
    refine (integrable_const C).mono' ((hf i).pow 2).aestronglyMeasurable (ae_of_all _ (fun z=>?_))
    change ‖(f i z)^2‖≤C
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (single_le_sum (f:=fun j=>(f j z)^2) (fun j _=>sq_nonneg _) (mem_univ i)).trans (h z)
  have hh:=integral_mono (integrable_finsetSum univ (fun i _=>(H i).integrable_sq)) (integrable_const C) h
  rw [integral_finsetSum univ (fun i _=>(H i).integrable_sq),integral_const,probReal_univ,one_smul] at hh
  exact ⟨H,hh⟩

omit [DecidableEq ι] in
theorem priced_sum {α:Type} [Fintype α] (ν:Measure E)
    (f q:α→E→ℝ) (A B:ℝ) (hf:∀ i,MemLp (f i) 2 ν) (hq:∀ i,MemLp (q i) 2 ν) {C D:ℝ}
    (hC:(∑ i,∫ z,(f i z)^2 ∂ν)≤C) (hD:(∑ i,∫ z,(q i z)^2 ∂ν)≤D) :
    let u:=fun i (z:E)=>A*f i z+B*q i z
    (∀ i,MemLp (u i) 2 ν) ∧ (∑ i,∫ z,(u i z)^2 ∂ν)≤2*(A^2*C+B^2*D) := by
  intro u
  have hu (i:α) : MemLp (u i) 2 ν := ((hf i).const_mul A).add ((hq i).const_mul B)
  refine ⟨hu,?_⟩
  have h (i:α) : (∫ z,(u i z)^2 ∂ν)≤2*(A^2*(∫ z,(f i z)^2 ∂ν)+B^2*(∫ z,(q i z)^2 ∂ν)) := by
    have H := integral_mono (hu i).integrable_sq (((((hf i).integrable_sq.const_mul (A^2)).add ((hq i).integrable_sq.const_mul (B^2)))).const_mul 2)
      (show ∀ z:E,(u i z)^2≤2*(A^2*(f i z)^2+B^2*(q i z)^2) from fun z=>by dsimp [u];nlinarith only [sq_nonneg (A*f i z-B*q i z)])
    simp only [Pi.add_apply] at H
    simpa only [integral_const_mul,integral_add ((hf i).integrable_sq.const_mul (A^2)) ((hq i).integrable_sq.const_mul (B^2))] using H
  have hh:=sum_le_sum (s:=univ) (fun i _=>h i)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hC (sq_nonneg _)) (mul_le_mul_of_nonneg_left hD (sq_nonneg _))) (by norm_num))

end
end ColdStartV13.VisitLinearFluxPricing
#print axioms ColdStartV13.VisitLinearFluxPricing.priced_sum

