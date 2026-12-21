import ColdStartV13.VisitTerminalWeightedRows
import ColdStartV13.VisitTerminalPhysicalSpareBound
namespace ColdStartV13.VisitTerminalThreeMarkBudget
open MeasureTheory Real
open ColdStartV13.VisitTerminalProjectedLaw ColdStartV13.VisitTerminalWeightedRows
noncomputable section
variable {A B S T P E : Type*} [MeasurableSpace A] [MeasurableSpace B] [mS : MeasurableSpace S]
 [mT : MeasurableSpace T] [MeasurableSpace P]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
 [FiniteDimensional ℝ E]
omit [CompleteSpace E] in
theorem weighted_mem (μ : Measure A) (Y : A→P) (hY : Measurable Y) (K : P→(E→L[ℝ]E))
    (hK : StronglyMeasurable K) (C : ℝ) (hC : ∀y, ‖K y‖≤C)
    (F : A→E) (hm : Measurable F) (hf : MemLp F 2 μ) : MemLp (fun a=>K (Y a) (F a)) 2 μ := by
  apply hf.of_le_mul (c:=C)
  · apply Measurable.aestronglyMeasurable
    have h : Continuous (fun p:(E→L[ℝ]E)×E=>p.1 p.2) := by fun_prop
    exact h.measurable.comp ((hK.measurable.comp hY).prodMk hm)
  · filter_upwards with a
    exact ((K (Y a)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Curvature-weighted one-row budget. The Hessian square root depends on the retained
position on both sides; the native momentum score is not paid with its unweighted norm. -/
theorem curvature (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B) [IsFiniteMeasure ν]
    (lo : A→S) (hi : B→T) (hhi : Measurable hi) (Ylo : S→P) (Yhi : T→P)
    (hyL : Measurable Ylo) (hyH : Measurable Yhi) (K : P→(E→L[ℝ]E)) (hK : StronglyMeasurable K)
    (z f : A→E) (Z F : B→E) (hz : MemLp z 2 μ) (hf : MemLp f 2 μ) (hZ : MemLp Z 2 ν) (hF : MemLp F 2 ν)
    (hKz : MemLp (fun a=>K (Ylo (lo a)) (z a)) 2 μ) (hKf : MemLp (fun a=>K (Ylo (lo a)) (f a)) 2 μ)
    (hKZ : MemLp (fun a=>K (Yhi (hi a)) (Z a)) 2 ν) (hKF : MemLp (fun a=>K (Yhi (hi a)) (F a)) 2 ν)
    (h : ℝ)
    (hc : cost μ lo (fun a=>K (Ylo (lo a)) (z a + (1+h) • f a)) ≤
      cost ν hi (fun a=>K (Yhi (hi a)) (Z a + (1+h) • F a))) :
    (∫ a, ‖K (Ylo (lo a)) (μ[fun a=>z a+(1+h) • f a | mS.comap lo] a)‖^2 ∂μ) ≤
    2*(∫ a, ‖K (Yhi (hi a)) (ν[Z | mT.comap hi] a)‖^2 ∂ν)+
      2*(1+h)^2*(∫ a, ‖K (Yhi (hi a)) (ν[F | mT.comap hi] a)‖^2 ∂ν) := by
  have hlin := hz.add (hf.const_smul (1+h))
  have hkl := hKz.add (hKf.const_smul (1+h))
  have hkli : Integrable (fun a=>K (Ylo (lo a)) (z a + (1+h) • f a)) μ := by
    have hkl' : MemLp (fun a=>K (Ylo (lo a)) (z a)+(1+h) • K (Ylo (lo a)) (f a)) 2 μ := hkl
    simpa only [map_add,map_smul] using hkl'.integrable (by norm_num)
  have hleft := pull μ lo (fun a=>z a+(1+h) • f a) (K ∘ Ylo) (hK.comp_measurable hyL)
    (hlin.integrable (by norm_num)) hkli
  have hrightZ := pull ν hi Z (K ∘ Yhi) (hK.comp_measurable hyH) (hZ.integrable (by norm_num)) (hKZ.integrable (by norm_num))
  have hrightF := pull ν hi F (K ∘ Yhi) (hK.comp_measurable hyH) (hF.integrable (by norm_num)) (hKF.integrable (by norm_num))
  change (∫ a, ‖(K ∘ Ylo) (lo a) (μ[fun a=>z a+(1+h) • f a | mS.comap lo] a)‖^2 ∂μ)≤_
  rw [←hleft]
  apply hc.trans
  have hsplit := native_split ν hi hhi _ _ hKZ hKF (1+h)
  simp only [Function.comp_apply] at hrightZ hrightF
  rw [hrightZ,hrightF] at hsplit
  simpa only [map_add,map_smul] using hsplit
end
end ColdStartV13.VisitTerminalThreeMarkBudget
#print axioms ColdStartV13.VisitTerminalThreeMarkBudget.curvature
