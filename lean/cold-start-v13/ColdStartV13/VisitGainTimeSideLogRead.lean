import ColdStartV13.VisitCanonicalObservedSideBundle
import ColdStartV13.VisitNativeArrayBilinear

/-! The literal fixed-array native score in the same positive side Haar chart. The named canonical observed side bundle supplies the original affine rejoin and reference factor. The score change is an exact side-constant log ratio, not an approximation. -/

namespace ColdStartV13.VisitNativeBracketNormalization
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitNativeArrayBilinear ColdStartV13.VisitSideGaussianReference
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedGaussianSplit
noncomputable section
set_option maxHeartbeats 1150000
variable {d n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def fibreMap (j : Fin n) (a : ArraySpace n d) (w : Space d×Space d) :=
  rejoin j (a,w)

def fibreLinear (j : Fin n) : (Space d×Space d)→L[ℝ]State d n :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp ((atom j).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem fibreMap_derivative (j : Fin n) (a : ArraySpace n d) (w : Space d×Space d) :
    HasFDerivAt (fibreMap j a) (fibreLinear j) w := by
  have e : fibreMap j a=(fun y=>fibreLinear j y+((0:Space d),a)) := by
    funext y
    apply Prod.ext
    · rfl
    · change a+(atom j y.2).2=(atom j y.2).2+a
      exact add_comm _ _
  rw [e]
  exact (fibreLinear j).hasFDerivAt.add_const _

theorem fixed_side (j : Fin n) (a : ArraySpace n d) (w : Space d×Space d)
    (f g : State d n→V) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (u v : Space d) :
    B (f ∘ fibreMap j a) (g ∘ fibreMap j a) w (u,0) (0,v) =
      B f g (fibreMap j a w) (u,0) (atom j v) := by
  unfold B
  rw [((hf _).hasFDerivAt.comp w (fibreMap_derivative j a w)).fderiv,
    ((hg _).hasFDerivAt.comp w (fibreMap_derivative j a w)).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have h₁ : fibreLinear (d:=d) j (u,0)=(u,0) := by
    change (u,(atom j (0:Space d)).2)=(u,0)
    rw [map_zero]
    rfl
  rw [h₁,show fibreLinear (d:=d) j (0,v)=atom j v from rfl]

/-- One inverse spare read radius is in the tested direction and one is
in the normalized momentum score. They are constants at fixed precision,
not spatial derivatives of the weights. -/
theorem bracket_scale (j : Fin n) (a : ArraySpace n d) (w : Space d×Space d)
    (f g : State d n→V) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (r : ℝ) (u v : Space d) :
    B (fun y=>r⁻¹ • f y) g (fibreMap j a w) (u,0) (r⁻¹ • atom j v) =
      (r⁻¹)^2 * B (f ∘ fibreMap j a) (g ∘ fibreMap j a) w (u,0) (0,v) := by
  rw [fixed_side j a w f g hf hg u v]
  unfold B
  have hd := ((hf (fibreMap j a w)).hasFDerivAt.const_smul r⁻¹).fderiv
  change fderiv ℝ (fun y=>r⁻¹ • f y) (fibreMap j a w) =
    r⁻¹ • fderiv ℝ f (fibreMap j a w) at hd
  rw [hd]
  simp only [smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring
end
end ColdStartV13.VisitNativeBracketNormalization
#print axioms ColdStartV13.VisitNativeBracketNormalization.bracket_scale

namespace ColdStartV13.VisitNativeSideLogScore
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitNativeBracketNormalization ColdStartV13.VisitSideReferenceExact ColdStartV13.VisitSideGaussianReference
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTranslatedReference ColdStartV13.VisitComplementDensity ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1100000
variable {d n : ℕ}

def sidePotential (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d)
    (a : ArraySpace n d) (x : Space d) :=
  -Real.log (density P r (x+D a))

theorem sidePotential_C2 (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (a : ArraySpace n d) :
    ContDiff ℝ 2 (sidePotential P r D a) :=
  ((logDensity_contDiff P hr 2).comp (contDiff_id.add contDiff_const)).neg

def conditionalLog (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d)
    (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (M : ℝ) (z : Space d×Space d) :=
  Real.log ((f (fibreMap j a z)/M) /
    (Real.exp (-sidePotential P r D a z.1)*stdDensity z.2))

/-- The true side-conditioned likelihood differs from the literal
native log-ratio only by a constant depending on the fixed side.
Its reference is exactly exp(-J_a(X)) times stationary Gaussian spare. -/
theorem log_eq (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (hD : ∀s,D (atom j s).2=0)
    (a : ArraySpace n d) (ha : readBlock j a=0)
    (f : State d n→ℝ) (hf : ∀ y,0<f y) {M : ℝ} (hM : 0<M) :
    let L := fun z=>Real.log (f z/ref P r D z)
    let c := stdDensity a/stdDensity (0:Space d)
    conditionalLog P r D j a f M = fun z=>L (fibreMap j a z)+Real.log (c/M) := by
  intro L c
  funext z
  have hDens : 0<density P r (z.1+D a) := (gaussian_density_contDiff_pos P hr).2 _
  have hZ : 0<density P r (z.1+D a)*stdDensity z.2 := mul_pos hDens (stdDensity_pos _)
  have hc : 0<c := div_pos (stdDensity_pos _) (stdDensity_pos _)
  change Real.log ((f (fibreMap j a z)/M)/(Real.exp (-(-Real.log (density P r (z.1+D a))))*stdDensity z.2)) =
    Real.log (f (fibreMap j a z)/ref P r D (fibreMap j a z))+Real.log (c/M)
  rw [neg_neg,Real.exp_log hDens,show ref P r D (fibreMap j a z)=c*(density P r (z.1+D a)*stdDensity z.2) from
    actual_reference P r D j hD a ha z,
    ←Real.log_mul (div_pos (hf _) (mul_pos hc hZ)).ne' (div_pos hc hM).ne']
  congr 1
  field_simp [hZ.ne',hc.ne',hM.ne']

theorem derivative (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (hD : ∀s,D (atom j s).2=0)
    (a : ArraySpace n d) (ha : readBlock j a=0)
    (f : State d n→ℝ) (hf : ∀ y,0<f y) {M : ℝ} (hM : 0<M)
    (z v : Space d×Space d) :
    let L := fun y=>Real.log (f y/ref P r D y)
    DifferentiableAt ℝ L (fibreMap j a z) →
    fderiv ℝ (conditionalLog P r D j a f M) z v =
      fderiv ℝ L (fibreMap j a z) (fibreLinear j v) := by
  intro L hL
  rw [log_eq P hr D j hD a ha f hf hM]
  exact congrArg (fun A : (Space d×Space d)→L[ℝ]ℝ=>A v)
    (((hL.hasFDerivAt.comp z (fibreMap_derivative j a z)).add_const _).fderiv)
end
end ColdStartV13.VisitNativeSideLogScore
#print axioms ColdStartV13.VisitNativeSideLogScore.derivative

namespace ColdStartV13.VisitSideLogDensityIdentification
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitNativeSideLogScore ColdStartV13.VisitNativeBracketNormalization
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitNativeTraceRead
noncomputable section
set_option maxHeartbeats 850000

theorem continuous_density_unique {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (f g : E→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀x,0≤f x) (hg₀ : ∀x,0≤g x)
    (h : densityLaw μ f=densityLaw μ g) : f=g := by
  have he := (withDensity_eq_iff_of_sigmaFinite (μ:=μ)
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp h
  apply Measure.eq_of_ae_eq (μ:=μ) _ hf hg
  filter_upwards [he] with x hx
  have hr := congrArg ENNReal.toReal hx
  exact (ENNReal.toReal_ofReal (hf₀ x)).symm.trans (hr.trans (ENNReal.toReal_ofReal (hg₀ x)))

/-- Pointwise identification of the canonical side log with the native log.
Measurable source disintegration supplies the genuine equality of laws;
continuity of the canonical reattenuated density upgrades it everywhere
before taking X or spare derivatives. -/
theorem identify {d n : ℕ} (P : Measure (Space d)) {r : ℝ}
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (a : ArraySpace n d)
    (f : State d n→ℝ) (hf : Continuous f) (hF : ∀z,0<f z) {M : ℝ} (hM : 0<M)
    (U : Space d×Space d→ℝ) :
    let q := fun z : Space d×Space d=>f (fibreMap j a z)/M
    let γ := fun z : Space d×Space d=>Real.exp (-sidePotential P r D a z.1)*stdDensity z.2
    Continuous (fun z=>γ z*Real.exp (U z)) →
    densityLaw ((volume : Measure (Space d)).prod volume) q =
      densityLaw ((volume : Measure (Space d)).prod volume) (fun z=>γ z*Real.exp (U z)) →
    U = conditionalLog P r D j a f M := by
  intro q γ hG hLaw
  have hQ : Continuous q := (hf.comp ((continuous_iff_continuousAt).2
    (fun z=>(fibreMap_derivative j a z).continuousAt))).div_const _
  have hP (z : Space d×Space d) : 0<γ z := mul_pos (Real.exp_pos _) (stdDensity_pos _)
  have hE := continuous_density_unique ((volume : Measure (Space d)).prod volume)
    q (fun z=>γ z*Real.exp (U z)) hQ hG
    (fun z=>(div_pos (hF _) hM).le) (fun z=>(mul_pos (hP z) (Real.exp_pos _)).le) hLaw
  funext z
  change U z=Real.log (q z/γ z)
  rw [congrFun hE z,mul_div_cancel_left₀ (Real.exp (U z)) (hP z).ne',Real.log_exp]
end
end ColdStartV13.VisitSideLogDensityIdentification
#print axioms ColdStartV13.VisitSideLogDensityIdentification.identify
