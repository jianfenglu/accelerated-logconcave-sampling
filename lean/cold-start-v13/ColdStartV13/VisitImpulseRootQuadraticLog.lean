import ColdStartV13.VisitImpulseActualStaticConsumer

namespace ColdStartV13.VisitImpulseRootQuadraticLog
open MeasureTheory ProbabilityTheory ContinuousLinearMap Set
open ColdStartV13.VisitImpulseRawLogIntegrable ColdStartV13.VisitImpulseRootRawIntegrable
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatTail ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitImpulseInitialBlockRN
open ColdStartV13.InitialBlockCoordinates ColdStartV13.ComparisonTableTree
open scoped NNReal
noncomputable section

variable {X S : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup S] [MeasurableSpace S] [BorelSpace S] {p : ℕ} {q L : ℝ}

omit [CompleteSpace X] in
theorem heat_log {μ : Measure S} [IsFiniteMeasure μ] (hμ : Integrable (fun z : S=>(1+‖z‖)^2) μ)
    (P : Measure X) [IsProbabilityMeasure P] {t : ℝ} (ht : 0<t)
    (Q : S→X) (hQ : ∃ K : ℝ≥0,LipschitzWith K Q) :
    Integrable (fun z=>logDensity P t (Q z)) μ := by
  obtain ⟨K,hK⟩ := hQ
  obtain ⟨M,hM,hB⟩ := growth_lip Q hK
  obtain ⟨C,hC,hLog⟩ := log_density_le_growth P ht le_rfl
  refine (hμ.const_mul (C*(1+M)^2)).mono'
    ((logDensity_contDiff P ht 1).continuous.comp hK.continuous).measurable.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  refine (hLog t ⟨le_rfl,le_rfl⟩ (Q z)).trans ?_
  change C*(1+‖Q z‖)^2≤C*(1+M)^2*(1+‖z‖)^2
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [hB z,norm_nonneg z]

omit [CompleteSpace X] in
theorem std_log {μ : Measure S} [IsFiniteMeasure μ] (hμ : Integrable (fun z : S=>(1+‖z‖)^2) μ)
    (Q : S→X) (hQ : ∃ K : ℝ≥0,LipschitzWith K Q) :
    Integrable (fun z=>Real.log (stdDensity (Q z))) μ := by
  obtain ⟨K,hK⟩ := hQ
  obtain ⟨M,hM,hB⟩ := growth_lip Q hK
  let c := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X
  have hc : 0<c := by dsimp [c]; positivity [Real.pi_pos]
  have he (z : S) : Real.log (stdDensity (Q z))=Real.log c-‖Q z‖^2/2 := by
    unfold stdDensity
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    change Real.log c + -‖Q z‖^2/2=_
    ring
  have hI : Integrable (fun z=>‖Q z‖^2) μ := by
    refine (hμ.const_mul (M^2)).mono'
      (hK.continuous.measurable.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2
  exact ((integrable_const (Real.log c)).sub (hI.div_const _)).congr (ae_of_all _ fun z=>(he z).symm)

/-- The genuine root signed defect, including the changed position
reference under X+cB_c, is integrable on the original incoming
array. This is a qualitative consequence of the actual raw
quadratic moment, not a numerical dimension-dependent charge. -/
theorem initial_sheared_raw {μ : Measure S} [IsFiniteMeasure μ] (hμ : Integrable (fun z : S=>(1+‖z‖)^2) μ)
    (F : Frame p q L X) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹<1)
    (hF : ∀ v : ℝ,0<v→v≤1→ContDiff ℝ 1 (F.force v))
    (P₀ : Measure X) [IsProbabilityMeasure P₀] {c : ℝ} (hc : 0<1-c^2)
    (Z : S→X×X) (hZ : ∃ K : ℝ≥0,LipschitzWith K Z) :
    Integrable (fun z=>defect F (Z z).1 (Z z).2+
      (logDensity P₀ 1 (Z z).1-logDensity P₀ (1-c^2) ((Z z).1+c • initialBlock F (Z z)))) μ := by
  obtain ⟨K,hK⟩ := hZ
  let k := F.lip*(1-F.lip*F.rootBound)⁻¹
  let B := initialBlock F
  let D := fun x : X×X=>fderiv ℝ (fun y=>B (x.1,y)) x.2
  have hCorr : LipschitzWith k (rootCorrection F) := rootCorrection_lipschitz F hp
  have hSnd : LipschitzWith 1 (Prod.snd : X×X→X) := by
    refine (ContinuousLinearMap.snd ℝ X X).lipschitzWith.weaken ?_
    apply NNReal.coe_le_coe.mp
    change ‖ContinuousLinearMap.snd ℝ X X‖≤1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖z.2‖≤1*‖z‖
    simpa only [one_mul] using norm_snd_le z
  have hFst : LipschitzWith 1 (Prod.fst : X×X→X) := by
    refine (ContinuousLinearMap.fst ℝ X X).lipschitzWith.weaken ?_
    apply NNReal.coe_le_coe.mp
    change ‖ContinuousLinearMap.fst ℝ X X‖≤1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖z.1‖≤1*‖z‖
    simpa only [one_mul] using norm_fst_le z
  have hLip : LipschitzWith (1+k) B := hSnd.sub hCorr
  have hD : Integrable (fun z=>Real.log (D (Z z)).det) μ := by
    obtain ⟨M,hM,hDet⟩ := logdet (A:=X) (show (0:ℝ)≤k from k.coe_nonneg) (by exact_mod_cast hsmall)
    have hB : ContDiff ℝ 1 B := initialBlock_contDiff F hF one_ne_zero
    let J := ContinuousLinearMap.inr ℝ X X
    have hD' (x : X×X) : D x=(fderiv ℝ B x).comp J := by
      have hS : HasFDerivAt (fun y : X=>(x.1,y)) J x.2 := hasFDerivAt_prodMk_right x.1 x.2
      exact (((hB.differentiable one_ne_zero) x).hasFDerivAt.comp x.2 hS).fderiv
    have hM' : Measurable (fun x=>Real.log (D x).det) := by
      simp_rw [hD']
      have hJ : Continuous (fun _ : X×X=>J) := continuous_const
      exact (ContinuousLinearMap.continuous_det.comp
        ((hB.continuous_fderiv (by norm_num)).clm_comp hJ)).measurable.log
    refine Integrable.of_bound (hM'.comp hK.continuous.measurable).aestronglyMeasurable M ?_
    filter_upwards with z
    let x := Z z
    let g := fun y : X=>rootCorrection F (x.1,y)
    have hCg : ContDiff ℝ 1 g := (rootCorrection_contDiff F hF one_ne_zero).comp
      (contDiff_const.prodMk contDiff_id)
    have hLg : LipschitzWith k g :=
      (hCorr.comp ((LipschitzWith.const x.1).prodMk LipschitzWith.id)).weaken (by simp)
    have hg := ((hCg.differentiable one_ne_zero) x.2).hasFDerivAt
    have he : D x=1-fderiv ℝ g x.2 := ((hasFDerivAt_id x.2).sub hg).fderiv
    rw [Real.norm_eq_abs]
    exact he.symm ▸ hDet _ (hg.le_of_lipschitz hLg)
  have h₁ := std_log hμ (fun z=>(Z z).2) ⟨_,hSnd.comp hK⟩
  have h₂ := std_log hμ (fun z=>B (Z z)) ⟨_,hLip.comp hK⟩
  have h₃ := heat_log hμ P₀ (by norm_num : (0:ℝ)<1) (fun z=>(Z z).1)
    ⟨_,hFst.comp hK⟩
  let C := c • ContinuousLinearMap.id ℝ X
  have hC' : LipschitzWith (‖C‖₊ * ((1+k)*K)) (fun z=>c • B (Z z)) :=
    C.lipschitzWith.comp (hLip.comp hK)
  have h₄ := heat_log hμ P₀ hc (fun z=>(Z z).1+c • B (Z z))
    ⟨_,(hFst.comp hK).add hC'⟩
  exact ((h₁.sub h₂).sub hD).add (h₃.sub h₄)

end
end ColdStartV13.VisitImpulseRootQuadraticLog
#print axioms ColdStartV13.VisitImpulseRootQuadraticLog.initial_sheared_raw
