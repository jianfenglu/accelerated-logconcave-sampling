import ColdStartV13.ModeratePhysicalReadout

/-!
# Square integrability under the two fresh noises of the comparison step

This closes the elementary propagation step separately from the
technical observation-tree growth bound supplying the impulse's L²
condition. It applies to the actual phase pushforward of (physicalstep).
-/
namespace ColdStartV13.ModerateComparisonMomentPropagation

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.ModeratePhysicalTV ColdStartV13.ModeratePhysicalReadout
open scoped NNReal ENNReal ProbabilityTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {X : Type*} [MeasurableSpace X]

def physicalUpdate (p : Measure X) (x w : X → E) (b : X → ℝ) (ξ : ℝ) :
    Measure (E × E) :=
  ((p.prod (stdGaussian E)).prod (stdGaussian E)).map
    (fun z : (X × E) × E =>
      (x z.1.1+b z.1.1 • (w z.1.1+z.1.2), (√(1+ξ))⁻¹ • (w z.1.1+√ξ • z.2)))

theorem physicalUpdate_memLp (p : Measure X) [IsProbabilityMeasure p]
    (x w : X → E) (b : X → ℝ) (ξ : ℝ)
    (hx : Measurable x) (hw : Measurable w) (hb : Measurable b) {C : ℝ}
    (hBound : ∀ z, |b z| ≤ C) (hX : MemLp x 2 p) (hW : MemLp w 2 p) :
    MemLp (id : E → E) 2 (physicalUpdate p x w b ξ).fst ∧
    MemLp (id : E → E) 2 (physicalUpdate p x w b ξ).snd := by
  let γ := stdGaussian E
  let Q := (p.prod γ).prod γ
  let Xn := fun z : (X × E) × E => x z.1.1+b z.1.1 • (w z.1.1+z.1.2)
  let Pn := fun z : (X × E) × E => (√(1+ξ))⁻¹ • (w z.1.1+√ξ • z.2)
  have hZ : MemLp (id : E → E) 2 γ := IsGaussian.memLp_two_id
  have hpr₁ : MeasurePreserving (fun z : (X × E) × E => z.1.1) Q p :=
    (measurePreserving_fst (μ:=p) (ν:=γ)).comp (measurePreserving_fst (μ:=p.prod γ) (ν:=γ))
  have hpr₂ : MeasurePreserving (fun z : (X × E) × E => z.1.2) Q γ :=
    (measurePreserving_snd (μ:=p) (ν:=γ)).comp (measurePreserving_fst (μ:=p.prod γ) (ν:=γ))
  have hpr₃ : MeasurePreserving (fun z : (X × E) × E => z.2) Q γ :=
    measurePreserving_snd (μ:=p.prod γ) (ν:=γ)
  have hX' := hX.comp_measurePreserving hpr₁
  have hW' := hW.comp_measurePreserving hpr₁
  have hG₁ := hZ.comp_measurePreserving hpr₂
  have hG₂ := hZ.comp_measurePreserving hpr₃
  have hB : MemLp (fun z : (X × E) × E => b z.1.1 • (w z.1.1+z.1.2)) 2 Q := by
    have hh := (hW'.add hG₁).norm.const_smul C
    apply hh.mono' (by fun_prop)
    refine Eventually.of_forall fun z => ?_
    change ‖b z.1.1 • (w z.1.1+z.1.2)‖ ≤ C*‖w z.1.1+z.1.2‖
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hBound _) (norm_nonneg _)
  have hXn : MemLp Xn 2 Q := hX'.add hB
  have hPn : MemLp Pn 2 Q := (hW'.add (hG₂.const_smul (√ξ))).const_smul ((√(1+ξ))⁻¹)
  have hXm : Measurable Xn := by unfold Xn; fun_prop
  have hPm : Measurable Pn := by unfold Pn; fun_prop
  have hXmap : (physicalUpdate p x w b ξ).fst = Q.map Xn := by
    rw [physicalUpdate,Measure.fst,Measure.map_map measurable_fst (hXm.prodMk hPm)]
    rfl
  have hPmap : (physicalUpdate p x w b ξ).snd = Q.map Pn := by
    rw [physicalUpdate,Measure.snd,Measure.map_map measurable_snd (hXm.prodMk hPm)]
    rfl
  rw [hXmap,hPmap]
  exact ⟨(memLp_map_measure_iff (by fun_prop) hXm.aemeasurable).2 hXn,
    (memLp_map_measure_iff (by fun_prop) hPm.aemeasurable).2 hPn⟩

theorem physicalUpdate_const_eq_readout (p : Measure X) [IsProbabilityMeasure p]
    (w : X → E) (hw : Measurable w) (x : E) (b ξ : ℝ) (hξ : 0 < ξ) :
    physicalUpdate p (fun _ => x) w (fun _ => b) ξ =
      (whitened p w ξ).map (readPhysical x b ξ) :=
  (physical_pair_realized p w hw hξ x b).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact comparison impulse: a finite weighted sum of the comparison
leaf forces, with a bounded random outer gain. The remaining technical
tree-growth input is square integrability of the actual leaf forces. -/
theorem comparison_impulse_memLp {ι : Type*} [Fintype ι]
    (p : Measure X) (P : X → E) (force : ι → X → E) (weight : ι → ℝ)
    (b : X → ℝ) (hb : Measurable b) {C : ℝ} (hbC : ∀ x, |b x| ≤ C)
    (hP : MemLp P 2 p) (hF : ∀ j, MemLp (force j) 2 p) :
    MemLp (fun x => P x-b x • ∑ j, weight j • force j x) 2 p := by
  have hSum : MemLp (fun x => ∑ j, weight j • force j x) 2 p := by
    exact memLp_finsetSum _ (fun j _ => (hF j).const_smul (weight j))
  have hProd : MemLp (fun x => b x • ∑ j, weight j • force j x) 2 p := by
    apply (hSum.norm.const_smul C).mono'
    · exact hb.aestronglyMeasurable.smul hSum.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      change ‖b x • ∑ j, weight j • force j x‖ ≤ C*‖∑ j, weight j • force j x‖
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbC x) (norm_nonneg _)
  exact hP.sub hProd

end
end ColdStartV13.ModerateComparisonMomentPropagation
