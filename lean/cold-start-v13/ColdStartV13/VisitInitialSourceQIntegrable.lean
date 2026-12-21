import ColdStartV13.VisitInitialActualTestedExpectation
import ColdStartV13.VisitInitialJointRegressionRisk

namespace ColdStartV13.VisitInitialSourceQIntegrable
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialCotangentJets ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitInitialJointRegressionRisk ColdStartV13.VisitInitialSourceCoefficients
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitRawLogPrice ColdStartV13.VisitActualRawSecond
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitMovingGainScore
open ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitNativeObservedMoment ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitRawFullDensity ColdStartV13.VisitGaussianArrayLikelihood
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitController ColdStartV13.VisitGrid
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n
local notation "β" => precisionGain

/-- Take a derivative in the literal positive spare, so the root step
may be zero without introducing a nonzero-sample-length assumption. -/
theorem q_poly (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ y,0<k y)
    {p : ℝ} (hp : 0<β p) (b : Fin n→ℝ) (j : Fin n) (hb : b j≠0)
    (hz : Jet (rawZ k p b)) :
    Grows (fun y=>qJoint k p (rawRead b y)) := by
  let η := β p*b j
  have hη : η≠0 := mul_ne_zero hp.ne' hb
  let I : X→L[ℝ]E := atom j
  have he (y : E) : qJoint k p (rawRead b y) =
      η⁻¹ • (fderiv ℝ (rawZ k p b) y).comp I := by
    apply ContinuousLinearMap.ext
    intro v
    change _=η⁻¹ • fderiv ℝ (rawZ k p b) y (0,lift (basis j) v)
    rw [VisitInitialRawMarkDerivative.derivative k hk hkP hp b j y v]
    change _=η⁻¹ • (η • qJoint k p (rawRead b y) v)
    rw [smul_smul,inv_mul_cancel₀ hη,one_smul]
  obtain ⟨C,hC,a,hA⟩ := hz.grad
  refine ⟨‖η⁻¹‖*‖I‖*C,by positivity,a,?_⟩
  intro y
  change ‖‖qJoint k p (rawRead b y)‖‖≤_
  rw [norm_norm,he,norm_smul]
  calc
    _ ≤ ‖η⁻¹‖*(‖fderiv ℝ (rawZ k p b) y‖*‖I‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖η⁻¹‖*((C*(1+‖y‖)^a)*‖I‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [norm_norm] using hA y
    _ = _ := by ring

/-- The actual original phase conditional momentum score derivative
has a continuous raw array representative whose full operator norm
is integrable. No uniform posterior bound or altered attenuated law. -/
theorem actual {grid rows : ℕ} {q L : ℝ}
    (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀ i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let m := (paddedRows grid H nw g₁ g₂).length
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let b := observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
      (Fin.last m) (β p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    ∃ Q : State d (m+1)→X→L[ℝ]X, Continuous Q ∧
      Integrable (fun y=>‖Q y‖) μ ∧
      (∀ᵐ y ∂μ,Q y=sourceQ Λ p (rawRead b y)) := by
  intro m Λ b μ
  let M := State d (m+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨k,hk,hkP,hK,hRaw,_,_⟩ := VisitInitialRawMarkDerivative.actual F depth hξ history
    jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let f := raw k b
  have hμ : μ=densityLaw (vol d (m+1)) f :=
    hRaw.trans (fixed_ambient_density (fun y : M=>k (readL b y))
      (hk.comp (readL b).contDiff) (fun y=>hkP _)).1
  have hf := raw_jets k hk hkP b
  obtain ⟨g,hgμ,hgR⟩ := actual_native_raw_second_ratio F depth hξ history jstep
    H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let : (vol d (m+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hEq := density_unique (vol d (m+1)) g f hgR.smooth.continuous hf.1.continuous
    (fun y=>(hgR.pos y).le) (fun y=>(hf.2 y).le) (hgμ.symm.trans hμ)
  have hJet : Jet (fderiv ℝ (Real.log ∘ f)) := hEq ▸ ratio_jet hgR
  have hSp : 0<b (Fin.last m) := spare_native_positive grid H nw hg g₁ g₂ hp ζ hζ₀ hζ₁
  obtain ⟨hβ,_,hβsq⟩ := precisionGain_bounds hp
  have hβ₁ : β p≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq)
  have hz := raw_mark_jet k hk hkP hβ b (Fin.last m) hSp.ne' hJet
  let Q := fun y=>qJoint k p (rawRead b y)
  have hQ : Continuous Q := (qJoint_continuous k hk hkP p).comp
    (continuous_fst.prodMk ((lift b).adjoint.continuous.comp continuous_snd))
  have hm : HasMoment μ := actual_raw_moment F depth hξ history jstep H nw time hg
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let : IsFiniteMeasure μ := finite_of_moment hm
  have hpQ : Grows Q := q_poly k hk hkP hβ b (Fin.last m) hSp.ne' hz
  refine ⟨Q,hQ,poly_int hm hpQ hQ.norm,?_⟩
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have hRead := mapped_raw b hb Λ μ (β p) k hk.continuous.measurable hK hRaw
  have hX : μ.map (Prod.fst : M→X)=Λ.fst := by
    change μ.map ((Prod.fst : X×X→X) ∘ rawRead b)=Λ.fst
    rw [←Measure.map_map measurable_fst (rawRead_meas b),hRead,actual_observed_cond Λ hβ hβ₁]
    exact Measure.fst_compProd _ _
  have ha := conditional_q Λ k hk hkP hp hK
  rw [←hX] at ha
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha] with y hy
  exact hy (rawRead b y).2

#print axioms q_poly
#print axioms actual
end
end ColdStartV13.VisitInitialSourceQIntegrable
