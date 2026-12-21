import ColdStartV13.PhysicalClockMoments
import ColdStartV13.ActualWarmAbsoluteScore
import ColdStartV13.ClockFirstWorkFromCaps
import ColdStartV13.ClockCorrectedFirstWork

/-! True local Φ⁰ warmed clock expectation. All first-work integrability
follows from the actual conditional Gaussian likelihood and the finite
implicit force table. Only geometric assertions about the physical
skew field are parameters of this consumer. -/
namespace ColdStartV13.ActualWarmClockFirstPrepared
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.LocalZeroGainClock ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN
open ColdStartV13.LocalZeroGainLag ColdStartV13.LocalZeroGainExpectation ColdStartV13.LocalZeroGainCoordinates
open ColdStartV13.ComparisonTableTree ColdStartV13.ClockDefectDerivative
open ColdStartV13.ClockWeightedDivergence ColdStartV13.ClockWeightedSkew ColdStartV13.ClockWeightedPair
open ColdStartV13.ClockCorrectedPair ColdStartV13.ClockCorrectedFirstWork
open ColdStartV13.ClockTableHessian ColdStartV13.ClockInverseCaps ColdStartV13.PhysicalClockMoments
open ColdStartV13.WarmClockFibre ColdStartV13.WarmFibreTail ColdStartV13.WarmSkewGrowth
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.ActualWarmAbsoluteScore
open ColdStartV13.ClockFirstWorkFromCaps ColdStartV13.ClockScoreTestGrowth
open ColdStartV13.ExactLMCMixing ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianSobolev (V)
open scoped ContDiff NNReal

noncomputable section
variable {i : Type} [Fintype i]
variable {ι : Type*} [Fintype ι]
variable {p : ℕ} {q L r : ℝ}

theorem referencePotential_smooth (n : ℕ∞ω) :
    ContDiff ℝ n (referencePotential (E:=V i)) := by
  unfold referencePotential quadratic
  simp_rw [← real_inner_self_eq_norm_sq]
  exact (contDiff_const.mul (ContDiff.inner ℝ contDiff_fst contDiff_fst)).add
    (contDiff_const.mul (ContDiff.inner ℝ contDiff_snd contDiff_snd))

theorem referencePotential_score_bound (z : V i×V i) :
    ‖fderiv ℝ referencePotential z‖≤2*(1+‖z‖) := by
  rw [(refPotential_derivative z).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact (gaussian_covector_bound z w).trans (mul_le_mul_of_nonneg_right (by gcongr; linarith)
    (norm_nonneg _))

set_option maxHeartbeats 2500000 in
theorem actual_warm_phi0_first_clock {U₀ : V i→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hU₀ : ContDiff ℝ 1 U₀)
    (hsc : StrongConvexOn univ κ⁻¹ U₀)
    (hLip₀ : ∀ x y,‖fderiv ℝ U₀ x-fderiv ℝ U₀ y‖≤‖x-y‖)
    (x₀ : V i) (hmode : ∀ x,U₀ x₀≤U₀ x)
    (F : Frame p q L (V i))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U₀ a)) (scaledPotential U₀ a) t)
    (hr : 0<r) (hr1 : r≤1) (x : V i) {k : NNReal}
    (hCorr : ∀ t ∈ Icc (0:ℝ) 1,LipschitzWith k (correction F hr hr1 t)) (hk' : k<1)
    (μ₀ : Measure (V i)) [IsProbabilityMeasure μ₀] {β c : ℝ} (hβ : β^2<1) (hc : c^2<1) (y : V i)
    (b : Module.Basis ι ℝ (V i×V i)) (K : (V i×V i)→(V i×V i)→L[ℝ](V i×V i))
    (hK : ContDiff ℝ 1 K)
    (hSk : ∀ z j l,b.coord j (K z (b l)) = -b.coord l (K z (b j)))
    {K₀ V₀ : ℝ} (hK₀ : ∀ z,‖K z‖≤K₀)
    (hFresh : ∀ z,‖skewVelocity b referencePotential K z‖≤V₀*(1+‖z‖))
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    let μ := warm (ell μ₀ β) y c
    let U := warmPotential (ell μ₀ β) y c
    let R := referencePotential (E:=V i)
    let T := fun z : ℝ×(V i×V i) => phi0 F hr hr1 z.1 (x,z.2)
    let Φ := fun z => T (t,z)
    let M := inverseFibre Φ
    let v := fun z => velocity T (t,z)
    let Δ := fun z => v z-fderiv ℝ Φ z (skewVelocity b U K z)
    let j := fun s z => Real.log (referenceDensity z)-Real.log (referenceDensity (T (s,z)))-
      Real.log (fderiv ℝ (fun w => T (s,w)) z).det
    Integrable (fun z => pairedScore Φ U R M z (Δ z)) μ ∧
    HasDerivAt (fun s => ∫ z,j s z ∂μ) (∫ z,pairedScore Φ U R M z (Δ z) ∂μ) t := by
  intro μ U R T Φ M v Δ j
  have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hF₃ (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 3 (F.force t) := by
    rw [hForce]
    exact actual_physical_force_smooth hk ha hU₀ hsc hLip₀ x₀ hmode t ht 3
  have hF₂ (t : ℝ) (ht : 0<t) (ht1 : t≤1) : ContDiff ℝ 2 (F.force t) := (hF₃ t ht ht1).of_le (by norm_num)
  have hF₁ (t : ℝ) (ht : 0<t) (ht1 : t≤1) : ContDiff ℝ 1 (F.force t) := (hF₂ t ht ht1).of_le (by norm_num)
  have hR₂ : ContDiff ℝ 2 R := referencePotential_smooth 2
  have hU₂ : ContDiff ℝ 2 U := by
    apply hR₂.sub
    exact (ell_contDiff μ₀ hβ).comp (contDiff_const.add (contDiff_snd.const_smul _))
  have hT : ContDiff ℝ 2 T := phi0_clock_contDiff F hr hr1 hF₂ x
  have hΦ₃ : ContDiff ℝ 3 Φ := by
    change ContDiff ℝ 3 ((id : (V i×V i)→(V i×V i))-correction F hr hr1 t ∘ (fun z => (x,z)))
    exact contDiff_id.sub ((correction_contDiff F hr hr1 t hF₃ (by norm_num)).comp
      (contDiff_const.prodMk contDiff_id))
  have hΦ₂ := hΦ₃.of_le (show (2:ℕ∞ω)≤3 by norm_num)
  have hv : Differentiable ℝ v := ((ContinuousLinearMap.apply ℝ (V i×V i) ((1,0):ℝ×(V i×V i))).contDiff.comp
    ((hT.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).comp (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero
  obtain ⟨hZ,hMom⟩ := warm_normalizer_and_exp_moment (ell μ₀ β) (ell_contDiff μ₀ hβ).continuous.measurable
    y hc (ell_upper μ₀ hβ)
  let : IsProbabilityMeasure (reference (V i)) := by unfold reference; infer_instance
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  obtain ⟨hUG,hUZ⟩ := warm_Gibbs_product (ell μ₀ β) y c hZ
  let : (base (V i)).IsAddHaarMeasure := by unfold base; infer_instance
  obtain ⟨hPull,hDP,hTr,hWV⟩ :=
    actual_physical_clock_kinematic_moments hk ha hU₀ hsc hLip₀ x₀ hmode F hForce hr hr1 x t ht'
      (hCorr t ht') hk' μ hMom
  have hScore := actual_warm_score_memLp μ₀ hβ hc y
  obtain ⟨D,hD,hUm⟩ := actual_warm_score_linear (c:=c) μ₀ hβ y
  have hPos (z : V i×V i) : 0<(fderiv ℝ Φ z).det :=
    (fibreDerivative F hr hr1 t (hCorr t ht') hk' hF₁ x z).2
  have hInv (z : V i×V i) : (fderiv ℝ Φ z).IsInvertible := by
    let e := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr (hPos z).ne')
    refine ⟨e.toContinuousLinearEquiv,ContinuousLinearMap.ext ?_⟩
    intro w
    change e w = fderiv ℝ Φ z w
    exact LinearMap.equivOfIsUnitDet_apply _ _
  let ψ := scoreTest Φ R U R
  have hψ : ContDiff ℝ 2 ψ := scoreTest_contDiff_two Φ R U R hΦ₃ hU₂ hR₂ hPos
  have hU₁ := hU₂.of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have hRd := hR₂.differentiable (by norm_num)
  have hUd := hU₂.differentiable (by norm_num)
  have hJ₀ (z : V i×V i) : ‖M z‖≤((1-k)⁻¹:NNReal) := by
    simpa only [NNReal.coe_inv,NNReal.coe_sub hk'.le,NNReal.coe_one] using
      (actual_clock_inverse_norm F hr hr1 hF₁ t (hCorr t ht') hk' x z).2
  let D' := max D 2
  have hD' : 0≤D' := hD.trans (le_max_left _ _)
  have hUR (z : V i×V i) : ‖fderiv ℝ U z‖≤D'*(1+‖z‖) :=
    (hUm z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hVR (z : V i×V i) : ‖fderiv ℝ R z‖≤D'*(1+‖z‖) :=
    (referencePotential_score_bound z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hCap := actual_physical_clock_phi_cap hk ha hU₀ hsc hLip₀ x₀ hmode F hForce hr hr1 x t
  obtain ⟨C,hC,hψG⟩ := corrected_test_gradient_from_caps Φ R U R hCap hΦ₂ hInv hPos hJ₀
    hRd hUd hRd hD' hUR hVR
  have hVelG := skew_linear_from_actual_scores b U R K hUR hVR hK₀ hFresh
  have hVelC := skewVelocity_continuous b U K hU₁ hK
  let E := V₀+(D'+D')*K₀*(∑ i,‖b i‖^2)
  have hE : 0≤E := by simpa only [norm_zero,add_zero,mul_one] using (norm_nonneg _).trans (hVelG 0)
  obtain ⟨hW₀,hW₁⟩ := score_first_work_integrable μ hMom (hψ.of_le (by norm_num)) hVelC hE hC hVelG hψG
  change μ=law (base (V i)) U at hUG
  change MemLp (fderiv ℝ U) 2 μ at hScore
  rw [hUG] at hScore hPull hDP hTr hWV hW₀ hW₁
  obtain ⟨hPairI,hPair⟩ := weighted_skew_corrected_clock_firstWork (base (V i)) b Φ R U R v K
    hΦ₂ hInv hPos hRd hU₁ hRd hv hK hψ hUZ hScore hPull hDP hTr hWV hSk hW₀ hW₁
  rw [← hUG] at hPairI hPair
  have hMom₂ : Integrable (fun z : V i×V i => ‖z‖^2) μ :=
    (ColdStartV13.PolynomialMoment.integrable_one_add_norm_pow hMom 2).mono'
      ((continuous_norm.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        linarith)
  obtain ⟨_,_,hder⟩ := actual_one_node_expectation F hr hr1 hF₂ x hCorr hk' μ hMom₂ ht
  have hrw (z : V i×V i) : referenceCovector (T (t,z))=fderiv ℝ R (Φ z) :=
    (refPotential_derivative (T (t,z))).fderiv.symm
  change HasDerivAt (fun s => ∫ z,j s z ∂μ)
    (∫ z,referenceCovector (T (t,z)) (v z)-traceVelocity M v z ∂μ) t at hder
  simp_rw [hrw] at hder
  refine ⟨hPairI,?_⟩
  rw [← hPair]
  exact hder

end
end ColdStartV13.ActualWarmClockFirstPrepared
