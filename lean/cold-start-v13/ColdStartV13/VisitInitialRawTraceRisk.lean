import ColdStartV13.VisitInitialJointRegressionRisk

namespace ColdStartV13.VisitInitialRawTraceRisk
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap WithLp Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitInitialSignedNeumann
open ColdStartV13.VisitInitialConditionalRegressionIdentity ColdStartV13.VisitInitialJointRegressionRisk
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.GaussianConvolution ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitActualMixedGainTape
open private gain_data from ColdStartV13.VisitFullMomentumHeatScore
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "E" => X×X
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

/-- Almost-everywhere on the actual raw law, the continuous measured
diagonal is precisely the covariance of the original conditional
observation; no parametric conditional regularity premise. -/
theorem raw_at_covariance (Λ : Measure E) [IsProbabilityMeasure Λ] (μ : Measure (State d m))
    (b : Fin m→ℝ) (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    {p : ℝ} (hp : 10≤p)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k)
    (hμ : μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace m d)))
      (fun y=>k (WithLp.toLp 2 (rawRead b y)))) :
    ∀ᵐ y ∂μ,∀ v, jointDiag k p v (rawRead b y) =
      covarianceBilin (posterior (Λ.condKernel y.1) (√p⁻¹)
        ((precisionGain p)⁻¹ • (rawRead b y).2)) v v := by
  let β := precisionGain p
  have hp₀ : 0<p := by linarith
  have hP : (1+p)^2≠0 := (pow_pos (by linarith : 0<1+p) 2).ne'
  obtain ⟨hβ,hβsq,_⟩ := gain_data hp₀
  have hβ₁ : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq.le)
  have hRead := mapped_raw b hb Λ μ β k hk.continuous.measurable hK hμ
  have hX : μ.map (Prod.fst : State d m→X)=Λ.fst := by
    change μ.map ((Prod.fst : X×X→X) ∘ rawRead b)=Λ.fst
    rw [←Measure.map_map measurable_fst (rawRead_meas b),hRead,actual_observed_cond Λ hβ hβ₁]
    exact Measure.fst_compProd _ _
  have ha := conditional_q Λ k hk hkP hp hK
  rw [←hX] at ha
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha] with y hy
  intro v
  let o := (rawRead b y).2
  have he : β • (β⁻¹ • o)=o := by rw [smul_smul,mul_inv_cancel₀ hβ.ne',one_smul]
  have h := sourceQ_covariance Λ hp₀ y.1 (β⁻¹ • o) v v
  dsimp only at h
  rw [show precisionGain p • ((precisionGain p)⁻¹ • o)=o from he] at h
  change (⟪qJoint k p (y.1,o) v,v⟫_ℝ+(1+p)*‖v‖^2)/(1+p)^2 = _
  rw [hy,h,real_inner_self_eq_norm_sq,sub_add_cancel,mul_div_cancel_left₀ _ hP]

/-- Trace risk for the same raw law, by summing physical directions,
not by a dimension-independent assumption on each conditional law. -/
theorem raw_trace (Λ : Measure E) [IsProbabilityMeasure Λ] (μ : Measure (State d m))
    (b : Fin m→ℝ) (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    {p : ℝ} (hp : 10≤p)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k)
    (hμ : μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace m d)))
      (fun y=>k (WithLp.toLp 2 (rawRead b y)))) :
    (∫⁻ y,∑ i : Fin d, ENNReal.ofReal (jointDiag k p (e i) (rawRead b y)) ∂μ) ≤
      ENNReal.ofReal ((d:ℝ)*p⁻¹) := by
  have hm (i : Fin d) : Measurable (fun y : State d m=>ENNReal.ofReal (jointDiag k p (e i) (rawRead b y))) :=
    ((jointDiag_continuous k hk hkP p (e i)).measurable.comp (rawRead_meas b)).ennreal_ofReal
  have hp₀ : 0≤p := by linarith
  rw [lintegral_finsetSum Finset.univ (fun i _=>hm i)]
  calc
    _ ≤ ∑ _ : Fin d,ENNReal.ofReal p⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i,one_pow,mul_one] using
        raw_diag Λ μ b hb k hk hkP hp hK hμ (e i)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

#print axioms raw_at_covariance
#print axioms raw_trace
end
end ColdStartV13.VisitInitialRawTraceRisk
