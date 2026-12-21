import ColdStartV13.VisitInitialRawTraceRisk
import ColdStartV13.VisitInitialCovarianceContractionBound

namespace ColdStartV13.VisitInitialRawContractionRisk
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap WithLp Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitInitialSignedNeumann
open ColdStartV13.VisitInitialConditionalRegressionIdentity ColdStartV13.VisitInitialJointRegressionRisk
open ColdStartV13.VisitInitialRawTraceRisk ColdStartV13.VisitInitialCovarianceContractionBound
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.GaussianConvolution ColdStartV13.PosteriorMoments
open private gain_data from ColdStartV13.VisitFullMomentumHeatScore
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "E" => X×X
local notation "S" => State d m
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

/-- Quantitative price of contracting the true original Q with any
pointwise bounded remainder operator. The operator may depend
arbitrarily on the same original raw state. No extra posterior,
phase, event-decoupling or conditional uniform risk is introduced. -/
theorem raw_contraction_risk (Λ : Measure E) [IsProbabilityMeasure Λ] (μ : Measure S)
    (b : Fin m→ℝ) (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    {p : ℝ} (hp : 10≤p)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k)
    (hμ : μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace m d)))
      (fun y=>k (WithLp.toLp 2 (rawRead b y))))
    (L : S→X→L[ℝ]X) (δ : ℝ) (hδ : 0≤δ) (hL : ∀y,‖L y‖≤δ) :
    (∫⁻ y,ENNReal.ofReal |∑i : Fin d,⟪e i,sourceQ Λ p (rawRead b y) (L y (e i))⟫_ℝ| ∂μ) ≤
      ENNReal.ofReal (3*δ*p*d) := by
  let β := precisionGain p
  let r := √p⁻¹
  have hp₀ : 0<p := by linarith
  have hp1 : 1≤p := by linarith
  have hr : 0<r := Real.sqrt_pos.mpr (inv_pos.mpr hp₀)
  obtain ⟨hβ,hβsq,_⟩ := gain_data hp₀
  have hβ₁ : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq.le)
  have hRead := mapped_raw b hb Λ μ β k hk.continuous.measurable hK hμ
  have hObs : IsProbabilityMeasure (momentumObservedLaw Λ β (√(1-β^2))) := by
    rw [actual_observed_cond Λ hβ hβ₁]
    infer_instance
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (rawRead_meas b).aemeasurable).1
      (hRead.symm ▸ hObs)
  let R := fun y : S=>∑ i : Fin d,ENNReal.ofReal (jointDiag k p (e i) (rawRead b y))
  have hR : Measurable R := Finset.measurable_sum Finset.univ (fun i _=>
    ((jointDiag_continuous k hk hkP p (e i)).measurable.comp (rawRead_meas b)).ennreal_ofReal)
  have hTrace : (∫⁻ y,R y ∂μ)≤ENNReal.ofReal ((d:ℝ)*p⁻¹) :=
    raw_trace Λ μ b hb k hk hkP hp hK hμ
  have hSame := raw_at_covariance Λ μ b hb k hk hkP hp hK hμ
  let c := δ*(1+p)^2
  let a := δ*(1+p)*(d:ℝ)
  have hc : 0≤c := by dsimp [c]; positivity
  have ha : 0≤a := by dsimp [a]; positivity
  have hpoint : ∀ᵐ y ∂μ,
      ENNReal.ofReal |∑i : Fin d,⟪e i,sourceQ Λ p (rawRead b y) (L y (e i))⟫_ℝ| ≤
        ENNReal.ofReal c*R y+ENNReal.ofReal a := by
    filter_upwards [hSame] with y hy
    let o := (rawRead b y).2
    let Y := β⁻¹ • o
    let prior := Λ.condKernel y.1
    let post := posterior prior r Y
    have hβY : β • Y=o := by dsimp [Y]; rw [smul_smul,mul_inv_cancel₀ hβ.ne',one_smul]
    obtain ⟨hPost,hMom⟩ := position_memLp prior hr Y
    let : IsProbabilityMeasure post := hPost
    have hEntry (i : Fin d) : ⟪e i,sourceQ Λ p (rawRead b y) (L y (e i))⟫_ℝ =
        (1+p)^2*covarianceBilin post (L y (e i)) (e i)-
          (1+p)*⟪e i,L y (e i)⟫_ℝ := by
      have hh := sourceQ_covariance Λ hp₀ y.1 Y (L y (e i)) (e i)
      dsimp only at hh
      rw [show precisionGain p • Y=o from hβY] at hh
      calc
        _ = ⟪sourceQ Λ p (rawRead b y) (L y (e i)),e i⟫_ℝ := real_inner_comm _ _
        _ = (1+p)^2*covarianceBilin post (L y (e i)) (e i)-
          (1+p)*⟪L y (e i),e i⟫_ℝ := hh
        _ = _ := by rw [real_inner_comm (L y (e i)) (e i)]
    have hTraceNonneg : 0≤∑i : Fin d,covarianceBilin post (e i) (e i) :=
      Finset.sum_nonneg (fun i _=>covarianceBilin_self_nonneg _)
    have hcov := contraction_le_trace post hMom (L y)
    have hid := id_contraction_le (L y)
    have he :
        |∑i : Fin d,⟪e i,sourceQ Λ p (rawRead b y) (L y (e i))⟫_ℝ| ≤
          c*(∑i : Fin d,covarianceBilin post (e i) (e i))+a := by
      simp_rw [hEntry]
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (1+p)),abs_of_nonneg (by positivity : 0≤1+p)]
      have h₁ := mul_le_mul_of_nonneg_left
        (hcov.trans (mul_le_mul_of_nonneg_right (hL y) hTraceNonneg)) (sq_nonneg (1+p))
      have h₂ := mul_le_mul_of_nonneg_left
        (hid.trans (mul_le_mul_of_nonneg_left (hL y) (by positivity : 0≤(d:ℝ)))) (by positivity : 0≤1+p)
      refine (add_le_add h₁ h₂).trans_eq ?_
      dsimp [c,a]
      ring
    refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hc hTraceNonneg) ha,ENNReal.ofReal_mul hc]
    congr 1
    congr 1
    unfold R
    simp_rw [hy]
    exact ENNReal.ofReal_sum_of_nonneg (fun i _=>covarianceBilin_self_nonneg _)
  refine (lintegral_mono_ae hpoint).trans ?_
  rw [lintegral_add_right _ (measurable_const (a:=ENNReal.ofReal a)),
    lintegral_const_mul _ hR,lintegral_const,measure_univ,mul_one]
  have hMul : ENNReal.ofReal c * (∫⁻ y,R y ∂μ) ≤
      ENNReal.ofReal c * ENNReal.ofReal ((d:ℝ)*p⁻¹) := by gcongr
  refine (add_le_add hMul (le_rfl : ENNReal.ofReal a≤ENNReal.ofReal a)).trans ?_
  rw [←ENNReal.ofReal_mul hc,
    ←ENNReal.ofReal_add (mul_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hp₀.le))) ha]
  apply ENNReal.ofReal_le_ofReal
  have hInv : p⁻¹≤1 := inv_le_one_of_one_le₀ hp1
  have hNum : (1+p)^2*p⁻¹+(1+p)≤3*p := by
    have hm : p*p⁻¹=1 := mul_inv_cancel₀ hp₀.ne'
    have hm₂ : p^2*p⁻¹=p := by
      calc
        _ = p*(p*p⁻¹) := by ring
        _ = _ := by rw [hm,mul_one]
    nlinarith [hm,hm₂]
  calc
    _ = δ*d*((1+p)^2*p⁻¹+(1+p)) := by dsimp [c,a]; ring
    _ ≤ δ*d*(3*p) := mul_le_mul_of_nonneg_left hNum (by positivity)
    _ = _ := by ring

#print axioms raw_contraction_risk
end
end ColdStartV13.VisitInitialRawContractionRisk
