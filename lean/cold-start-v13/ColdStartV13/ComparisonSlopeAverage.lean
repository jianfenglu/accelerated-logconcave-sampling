import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ComparisonSlopeKernel
import ColdStartV13.PosteriorMoments

/-! Average the source regression and force-gap under the actual
parameterized law without a simultaneous pointwise choice. -/
namespace ColdStartV13.ComparisonSlopeAverage
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace MeasurableSpace
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonSlopeKernel
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.SourcePlaneIntegrability ColdStartV13.SourcePlaneMomentUse
open ColdStartV13.SourceShiftedPlane ColdStartV13.GibbsMode ColdStartV13.ScoreAlgebra
open ColdStartV13.HeatGapSmoothing
open private ColdStartV13.PosteriorMoments.lipschitz_memLp_of_id from ColdStartV13.PosteriorMoments
open private ColdStartV13.KineticRefreshCurrent.inner_integrable from ColdStartV13.KineticRefreshCurrent
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CountableOrCountablyGenerated A E]

theorem mixed_conditional_mean_memLp (η : Measure A) [IsProbabilityMeasure η]
    (κ : Kernel A (E×E)) [IsMarkovKernel κ]
    (hX : MemLp (fun z : A×(E×E) => z.2.1) 2 (η ⊗ₘ κ))
    (hG : MemLp (fun z : A×(E×E) => z.2.2) 2 (η ⊗ₘ κ)) :
    let μ := η ⊗ₘ κ.fst
    MemLp (Prod.snd : A×E→E) 2 μ ∧
      MemLp (fun z : A×E => ∫ g, g ∂κ.condKernel z) 2 μ := by
  intro μ
  let J := μ ⊗ₘ κ.condKernel
  let T : A×(E×E) ≃ᵐ (A×E)×E := MeasurableEquiv.prodAssoc.symm
  have hJ : (η ⊗ₘ κ).map T = J := by
    conv_lhs => rw [← κ.disintegrate κ.condKernel]
    exact Measure.compProd_assoc
  have hG' : MemLp (Prod.snd : (A×E)×E→E) 2 J := by
    rw [← hJ]
    exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable T.measurable.aemeasurable).2 hG
  have hx : MemLp (fun z : (A×E)×E => z.1.2) 2 J := by
    rw [← hJ]
    exact (memLp_map_measure_iff (measurable_snd.comp measurable_fst).aestronglyMeasurable
      T.measurable.aemeasurable).2 hX
  have hmap : J.map Prod.fst = μ := Measure.fst_compProd _ _
  have hX' : MemLp (Prod.snd : A×E→E) 2 μ := by
    rw [← hmap]
    exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable measurable_fst.aemeasurable).2 hx
  refine ⟨hX',?_⟩
  have hI := (memLp_two_iff_integrable_sq_norm hG'.aestronglyMeasurable).1 hG'
  change Integrable (fun z : (A×E)×E => ‖z.2‖^2) (μ ⊗ₘ κ.condKernel) at hI
  obtain ⟨hNear,hInt⟩ := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI
  have hM : AEStronglyMeasurable (fun z : A×E => ∫ g, g ∂κ.condKernel z) μ :=
    (continuous_id.stronglyMeasurable.integral_kernel (κ:=κ.condKernel)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hM).2
  refine hInt.mono' (hM.norm.pow 2) ?_
  filter_upwards [hNear] with z hz
  have hf : MemLp (id : E→E) 2 (κ.condKernel z) :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 hz
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_integral_sq_le hf

omit [CountableOrCountablyGenerated A E] in
theorem forceGap_integrable_general (μ : Measure A) [IsFiniteMeasure μ]
    {V : E→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ} {C : NNReal}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V))
    {X G : A→E} (hX : MemLp X 2 μ) (hG : MemLp G 2 μ) (ξ : ℝ) :
    Integrable (fun x => forceGap V (X x) (gradient V (X x)) (G x) ξ) μ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hGrad : LipschitzWith C (gradient V) := by
    change LipschitzWith C ((toDual ℝ E).symm ∘ fderiv ℝ V)
    simpa only [one_mul] using (toDual ℝ E).symm.isometry.lipschitzWith.comp hLip
  let D := ‖V 0‖+‖fderiv ℝ V 0‖+(C:ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hB (x : E) : ‖V x‖ ≤ D*(1+‖x‖)^2 := reference_potential_envelope hV hLip x
  have hX2 := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX
  have hVInt : Integrable (V ∘ X) μ := by
    have hQ := ((integrable_const (2:ℝ)).add (hX2.const_mul 2)).const_mul D
    refine hQ.mono' (hV.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => (hB (X x)).trans
      (mul_le_mul_of_nonneg_left (show (1+‖X x‖)^2 ≤ 2+2*‖X x‖^2 by nlinarith [sq_nonneg (1-‖X x‖)]) hD)
  have hV2 : MemLp (gradient V ∘ X) 2 μ := by
    let ν := μ.map X
    have hX' : MemLp (id : E→E) 2 ν := by
      exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hX.aemeasurable).2 hX
    exact (ColdStartV13.PosteriorMoments.lipschitz_memLp_of_id hGrad hX').comp_of_map hX.aemeasurable
  obtain ⟨D',hD',hB'⟩ := conjugate_quadratic_envelope hV.continuous hm hSC
  have hCG : Integrable (fun x => ShiftedPlaneAlgebra.conjugate V (G x)) μ := by
    have hCont := conjugate_continuous_of_finite (finite_conjugate_of_strong_convex hm hV.continuous hSC)
    have hG2 := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
    refine ((integrable_const (1:ℝ)).add hG2 |>.const_mul D').mono'
      (hCont.comp_aestronglyMeasurable hG.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => hB' (G x)
  have hi := ColdStartV13.KineticRefreshCurrent.inner_integrable μ hG hX
  have hd := hG.sub hV2
  have hDInt := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
  exact (((hVInt.add hCG).sub hi).add (hDInt.div_const _))

variable {p d : ℕ} {q L : ℝ}

theorem mixed_historyForceGap_integrable (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (j : ℕ) (η : Measure (HistoryLength j)) [IsProbabilityMeasure η]
    (hX : MemLp (fun z : HistoryLength j×(Space d×Space d) => z.2.1) 2
      (η ⊗ₘ historySlopeKernel F n ξ j))
    (hG : MemLp (fun z : HistoryLength j×(Space d×Space d) => z.2.2) 2
      (η ⊗ₘ historySlopeKernel F n ξ j))
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ} {C : NNReal}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) :
    Integrable (historyForceGap F n ξ j V) (η ⊗ₘ (historySlopeKernel F n ξ j).fst) := by
  obtain ⟨hx,hg⟩ := mixed_conditional_mean_memLp η (historySlopeKernel F n ξ j) hX hG
  exact forceGap_integrable_general _ hV hm hSC hLip hx hg ξ

end
end ColdStartV13.ComparisonSlopeAverage

#assert_standard_axioms ColdStartV13.ComparisonSlopeAverage.mixed_historyForceGap_integrable
#print axioms ColdStartV13.ComparisonSlopeAverage.mixed_historyForceGap_integrable
