import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarPairedProjection
import ColdStartV13.V0808GainB2IntegratedGeometry
import ColdStartV13.V0808GainExactUpperSide
import ColdStartV13.V0808InitialSideGainClock
import ColdStartV13.VisitTestedScorePrice

/-! Exact physical normalization of the held momentum score. The conditional
prior is the same canonical fibre of the unit density at all precisions. -/
namespace ColdStartV13.V0808GainStarSpareBinding
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitCoefficientPhysicalPath (retained mass full)
open VisitMomentumRegression (absoluteGain physical_noise_lower)
open VisitSparePrecisionSpeed (spareVariance)
open VisitSparePhysical (precisionGain)
open VisitNativeTraceRead (atom peek)
open ComparisonPhysicalDraws (readBlock)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitFiniteGaussianProjection (TameRatio)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitNativeTranslatedReference (ref)
open VisitPositionMixedScore (momScore momScore_eq_gradient)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open VisitGeneralActualEasyRead (ProjectedMark)
open VisitGeneralGainClock (time)
open V0808GainUpperSideThinMap (fibreMap fibreMap_derivative)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainUpperSideThinLog (sidePotential conditionalLog)
open V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainPhysicalSplitMap (split)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open V0808GainStarPairedProjection (normalized)
open RelativeDeBruijn (densityLaw)
open scoped ContDiff Gradient BigOperators ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {d grid h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "N" => (physicalCount grid h+size grid h)
local notation "j" => (Fin.last N)
local notation "S" => State d (N+1)
local notation "A" => ArraySpace (N+1) d

theorem scale (hg : 1≤grid) (ζ : Reduction grid (h+1)) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let c := ∑i,(physicalCoeffs ζ s i)^2
    let b := column ζ s p
    0<precisionGain p*b j ∧ precisionGain p*b j=Real.sqrt (1-c)*absoluteGain c p := by
  intro c b
  have hc : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc' : c≤1/128 := by
    change mass (physicalCoeffs ζ s)≤_
    rw [physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass hg ζ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  have hC : 0<Real.sqrt (1-c) := Real.sqrt_pos.mpr (by linarith)
  have hb := V0808GainB2IntegratedGeometry.compact_spare (h:=h) hg ζ rfl hs hp
  change precisionGain p*b j=full (precisionGain p) (retained grid (h+1) ζ s) (Fin.last _) at hb
  have hsqr : 0≤p/(1+p) := by positivity
  rw [full,Fin.lastCases_last,precisionGain,Real.sq_sqrt hsqr,←physical_mass ζ s] at hb
  change precisionGain p*b j=Real.sqrt (spareVariance c p) at hb
  rw [hb]
  exact ⟨Real.sqrt_pos.mpr (by linarith [(VisitSparePrecisionSpeed.spare_variance_bounds hc hc' hp).1]),
    by unfold absoluteGain; rw [←mul_div_assoc,mul_div_cancel_left₀ _ hC.ne']⟩

/-- Native pointwise score matching on any erased side, with the precise
variance normalization required for pointwise-in-precision OU projection. The
only probability relation used is the original finite split identity. -/
theorem actual (hg : 1≤grid) (ζ : Reduction grid (h+1)) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (ν : Measure S) [IsProbabilityMeasure ν] (f₁ : S→ℝ) (hT₁ : TameRatio f₁ 1)
    (hν : ν=(retainedBase j).withDensity (V0808GainSameLawFibre.mass volume (spareDensity j f₁)))
    (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hRead : ∀y,peek j (E y)=peek j y)
    (hShift : ∀y o,E (y+atom j o)=E y+atom j o)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀z,0<k z)
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (hD : ∀u,D (atom j u).2=0) (a : A) (ha : readBlock j a=0) :
    let c := ∑i,(physicalCoeffs ζ s i)^2
    let b := column ζ s p
    let f := obs E (raw k b)
    let κ := (canonicalSpare j f₁).comap (fun x : X=>(x,a)) (measurable_id.prodMk measurable_const)
    let J := sidePotential P r D a
    let B := positionOffset j a f₁ (sideTotal j a f₁) J
    let U := Function.uncurry (relativeJointLog κ B (absoluteGain c p))
    TameRatio f 1 →
    (densityLaw (vol d (N+1)) f).map (split j)=ν ⊗ₘ observeKernel (canonicalSpare j f₁) (absoluteGain c p) →
    U=conditionalLog P r D j a f (sideTotal j a f) ∧
    normalized κ (Real.sqrt (1-c)) (absoluteGain c p)=observedMark k p b E ∘ fibreMap j a := by
  intro c b f κ J B U hT hNative
  have hc : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc' : c≤1/128 := by
    change mass (physicalCoeffs ζ s)≤_
    rw [physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass hg ζ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  have hG : (absoluteGain c p)^2<1 := by
    have hh := physical_noise_lower hc hc' hp
    change 1/(2*p)≤1-(absoluteGain c p)^2 at hh
    linarith only [hh,(by positivity : 0<1/(2*p))]
  have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  obtain ⟨hU,hMom⟩ := V0808GainExactUpperSide.actual ν j f₁ hT₁ hν E hE hI
    hRead hShift k hk hK b hT hG hβ hNative P hr D hD a ha
  change U=conditionalLog P r D j a f (sideTotal j a f) at hU
  change ∀q : Y,momScore U q=(precisionGain p*b j) • observedMark k p b E (fibreMap j a q) at hMom
  refine ⟨hU,?_⟩
  have hfC := hT.1
  obtain ⟨_,C₀,A₀,b₀,_,_,hC₀,hA₀,hb₀,_,_,hUp,hLo,_⟩ := hT
  have hPos (y : S) : 0<f y := (mul_pos hA₀ (Real.exp_pos _)).trans_le (hLo y)
  have hTotal := sideTotal_pos j a f hfC.continuous hPos hC₀ hb₀ hUp
  have hRef := VisitTestedScorePrice.reference_ratio P hr D
  have hLog : Differentiable ℝ (fun y=>Real.log (f y/ref P r D y)) :=
    ((hfC.div (hRef.smooth.of_le (by norm_num))
      (fun y=>(hRef.pos y).ne')).log (fun y=>(div_pos (hPos y) (hRef.pos y)).ne')).differentiable_one
  funext z
  have hDif : DifferentiableAt ℝ U z := by
    have he := hU.trans (V0808GainUpperSideThinLog.log_eq P hr D j hD a ha f hPos hTotal)
    rw [he]
    exact (((hLog _).hasFDerivAt.comp z (fibreMap_derivative j a z)).add_const _).differentiableAt
  have hGrad : momScore U z=gradient (RetainedWarmLikelihood.ell (κ z.1) (absoluteGain c p)) z.2 := by
    rw [momScore_eq_gradient U z hDif]
    change gradient (fun o=>B z.1+RetainedWarmLikelihood.ell (κ z.1) (absoluteGain c p) o) z.2=_
    unfold gradient
    rw [fderiv_const_add]
  obtain ⟨hLambda,hScale⟩ := scale hg ζ hs hp
  unfold normalized
  rw [←hGrad,hMom z,←hScale,smul_smul,inv_mul_cancel₀ hLambda.ne',one_smul,Function.comp_apply]

/-- This is the clamped physical clock in the actual frame. Clamping is
inactive at every precision used by either signed window. -/
theorem project (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] {c a v : ℝ}
    (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) :
    let g := V0808InitialSideFrame.gain c
    let z := fun p=>normalized κ (Real.sqrt (1-c)) (g p)
    let hi := observeKernel κ (g v)
    letI := observeKernel_markov κ (g v)
    StronglyMeasurable (z v) → MemLp (z v) 2 (ν ⊗ₘ hi) →
    ProjectedMark ν hi a (time g v) (z v) z := by
  intro g z hi hm hL
  have w := V0808InitialSideFrame.chart hc hc' ha hv
  exact V0808GainStarPairedProjection.base ν κ (Real.sqrt (1-c)) w.toWindow
    (fun p hp=>by linarith only [(w.bounds hp).1]) hm hL

end
end ColdStartV13.V0808GainStarSpareBinding
#assert_standard_axioms ColdStartV13.V0808GainStarSpareBinding.scale
#assert_standard_axioms ColdStartV13.V0808GainStarSpareBinding.actual
#assert_standard_axioms ColdStartV13.V0808GainStarSpareBinding.project
#print axioms ColdStartV13.V0808GainStarSpareBinding.actual

