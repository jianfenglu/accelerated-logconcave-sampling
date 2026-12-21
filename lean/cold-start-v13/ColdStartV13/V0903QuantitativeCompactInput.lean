import ColdStartV13.ComparisonLengthContinuous
import ColdStartV13.VisitMeanForceGaussianPairRows
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.VisitLengthDensity
import ColdStartV13.StandardAxiomAudit

/-! Joint exponential moment for the retained compact array, under the actual
fresh scalar sample and the actual old phase × independent innovation banks. -/
namespace ColdStartV13.V0903QuantitativeCompactInput
open Set Filter MeasureTheory ProbabilityTheory Metric WithLp
open ComparisonLengthContinuous ComparisonPhysicalDraws ComparisonMomentStep
open VisitArrayConditioning VisitMeanForceGaussianPairRows VisitRankOneGaussian
open VisitOuterArithmetic VisitGaussianSupply ExponentialSquareMoment
noncomputable section
variable {p H d m : ℕ}
abbrev I (p H d:ℕ) := Input p H d
abbrev Row (p H m : ℕ) := Fin m ↪ Fin (actualCount p H) ⊕ Fin (actualCount p H)
def pack (j:Row p H m) (s:ℝ) (z:I p H d) : Space d × ArraySpace m d :=
  ((projectedAt s z).1.1, gather j (projectedAt s z).2)

theorem continuous_pack (j:Row p H m) :
    Continuous (fun z:ℝ×I p H d=>pack j z.1 z.2) := by
  have hG : Continuous (gather (d:=d) j) := by
    unfold gather
    apply (PiLp.continuous_toLp 2 (fun _ : Fin m × Fin d=>ℝ)).comp
    apply continuous_pi
    intro ij
    cases h : role j ij with
    | inl a => exact (by fun_prop : Continuous (fun z : ArraySpace (actualCount p H) d × ArraySpace (actualCount p H) d=>z.1 a))
    | inr a => exact (by fun_prop : Continuous (fun z : ArraySpace (actualCount p H) d × ArraySpace (actualCount p H) d=>z.2 a))
  exact ((continuous_fst.comp continuous_fst).comp projectedAt_continuous).prodMk
    (hG.comp (continuous_snd.comp projectedAt_continuous))

theorem pack_smul (j:Row p H m) (s a:ℝ) (z:I p H d) :
    pack j s (a • z) = a • pack j s z := by
  have hp : projectedAt s (a • z) = a • projectedAt s z := by
    unfold projectedAt
    rw [Prod.smul_mk]
    congr 1
    rw [Prod.smul_mk]
    congr 1
    unfold replaceProjection
    simp only [Prod.smul_fst,map_smul,smul_add,←smul_sub]
  unfold pack
  rw [hp]
  refine Prod.ext ?_ ?_
  · rfl
  ext ij
  change (role j ij).elim (fun t=>(a • (projectedAt s z).2.1) t)
    (fun t=>(a • (projectedAt s z).2.2) t) =
      a • (role j ij).elim (fun t=>(projectedAt s z).2.1 t) (fun t=>(projectedAt s z).2.2 t)
  cases role j ij <;> rfl

theorem bounded (j:Row p H m) :
    ∃ C:ℝ,0≤C ∧ ∀ s∈Icc (0:ℝ) (1/16),∀ z:I p H d,‖pack j s z‖≤C*‖z‖ := by
  let K : Set (ℝ×I p H d) := Icc (0:ℝ) (1/16) ×ˢ sphere 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere ..)
  obtain ⟨D,hD⟩ := hK.bddAbove_image (continuous_pack (d:=d) j).norm.continuousOn
  refine ⟨max 0 D,le_max_left _ _,fun s hs z=>?_⟩
  by_cases hz : z=0
  · subst z
    have e : pack j s (0:I p H d)=0 := by
      simpa only [zero_smul] using pack_smul j s 0 (0:I p H d)
    simp [e]
  · let y := ‖z‖⁻¹ • z
    have hy : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hK' : (s,y)∈K := ⟨hs,mem_sphere_zero_iff_norm.mpr hy⟩
    have hb : ‖pack j s y‖≤max 0 D :=
      (hD (mem_image_of_mem _ hK')).trans (le_max_right _ _)
    have hzy : z=‖z‖ • y := by
      unfold y; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
    calc
      ‖pack j s z‖=‖z‖*‖pack j s y‖ := by
        rw [hzy,pack_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),←hzy]
      _≤max 0 D*‖z‖ := by rw [mul_comm];exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem joint (j:Row p H m) (step:ℕ) (μ:Measure (I p H d)) [IsProbabilityMeasure μ] (hμ:HasMoment μ) :
    HasMoment (((baseMeasure d).prod μ).map (fun v=>pack j (VisitLengthDensity.sample step v.1) v.2)) := by
  let T := fun v:Realization d × I p H d=>pack j (VisitLengthDensity.sample step v.1) v.2
  have hm : Measurable T := (continuous_pack j).measurable.comp
    (((VisitLengthDensity.sample_measurable step).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨C,hC,hB⟩ := bounded (d:=d) j
  obtain ⟨a,ha,hI⟩ := hμ
  let b := a/(1+C^2)
  have hb : 0<b := div_pos ha (by positivity)
  have hab : b*C^2≤a := by
    have he : b*(1+C^2)=a := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,hb]
  refine ⟨b,hb,?_⟩
  have hme : Measurable (fun z:Space d × ArraySpace m d=>Real.exp (b*‖z‖^2)) := by fun_prop
  apply (integrable_map_measure hme.aestronglyMeasurable hm.aemeasurable).2
  have hI' : Integrable (fun v : Realization d×I p H d=>Real.exp (a*‖v.2‖^2)) ((baseMeasure d).prod μ) :=
    hI.comp_snd (baseMeasure d)
  refine hI'.mono' (hme.comp hm).aestronglyMeasurable (ae_of_all _ fun v=>?_ )
  rw [Function.comp_apply,Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  have hs : VisitLengthDensity.sample (d:=d) step v.1∈Icc 0 (1/16:ℝ) := by
    have h := KineticSourceClockSelector.sampleLength_mem_Ico (readScalar v.1 step 0) (readScalar v.1 step 1)
    exact ⟨(by norm_num : (0:ℝ)≤1/32).trans h.1,h.2.le⟩
  have he := pow_le_pow_left₀ (norm_nonneg _) (hB _ hs v.2) 2
  rw [mul_pow] at he
  calc
    _≤b*(C^2*‖v.2‖^2) := mul_le_mul_of_nonneg_left he hb.le
    _=(b*C^2)*‖v.2‖^2 := (mul_assoc _ _ _).symm
    _≤_ := mul_le_mul_of_nonneg_right hab (sq_nonneg _)

end
end ColdStartV13.V0903QuantitativeCompactInput
#assert_standard_axioms ColdStartV13.V0903QuantitativeCompactInput.joint
#print axioms ColdStartV13.V0903QuantitativeCompactInput.joint
