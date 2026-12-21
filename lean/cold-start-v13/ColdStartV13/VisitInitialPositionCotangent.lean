import ColdStartV13.VisitInitialReferencePDE
import ColdStartV13.VisitAggregateAdjoint
import ColdStartV13.VisitChartContinuity
import Mathlib.Tactic.Ring

namespace ColdStartV13.VisitInitialPositionCotangent
open MeasureTheory ProbabilityTheory Set ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitComplementDensity ColdStartV13.HeatEquation
open ColdStartV13.FisherHeatPointwise ColdStartV13.GaussianConvolution
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature
open ColdStartV13.VisitAggregateAdjoint ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitNativeDensityIBP ColdStartV13.VisitWeakAggregateIBP
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.ExponentialSquareMoment
open scoped ContDiff BigOperators RealInnerProductSpace
noncomputable section

section Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inverse Jacobian evaluated at the actual image, in one fixed
output direction. In particular the output position direction is held
at fixed observed tape and fixed spare, not at fixed raw tape. -/
def held (C : E≃E) (v : E) (x : E) : E := fderiv ℝ C.symm (C x) v

def correction (C : E≃E) (v : E) (x : E) : E := v-held C v x

omit [FiniteDimensional ℝ E] in
theorem held_smooth (C : E≃E) (hC : ContDiff ℝ 1 C)
    (hi : ContDiff ℝ 2 C.symm) (v : E) : ContDiff ℝ 1 (held C v) := by
  exact (ContinuousLinearMap.apply ℝ E v).contDiff.comp
    ((hi.fderiv_right (m:=1) (by norm_num)).comp hC)

omit [FiniteDimensional ℝ E] in
theorem push_held (C : E≃E) (hC : Differentiable ℝ C) (hi : Differentiable ℝ C.symm)
    (v : E) : push C (held C v)=fun _=>v := by
  funext y
  have h := DFunLike.congr_fun (pointwise_inverse C hC hi (C.symm y)).1 v
  simpa only [push,held,Equiv.apply_symm_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using h

/-- Exact spatial log-density transformation, with the Piola term
deduced from vanishing divergence of the pushed constant field. -/
theorem log_correction (C : E≃E) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm)
    (f : E→ℝ) (hf : Differentiable ℝ f) (hpos : ∀x,0<f x) (x v : E) :
    fderiv ℝ (Real.log ∘ obs C f) (C x) v -
      fderiv ℝ (Real.log ∘ f) x v =
    -fderiv ℝ (Real.log ∘ f) x (correction C v x) - div (correction C v) x := by
  have hw : ContDiff ℝ 1 (held C v) := held_smooth C (hC.of_le (by norm_num)) hi v
  have h := continuity_push C hC hi (held C v) hw.differentiable_one f hf hpos x
  rw [push_held C (hC.differentiable (by norm_num)) (hi.differentiable (by norm_num)) v] at h
  have hdiv : div (correction C v) x= -div (held C v) x := by
    have hs := ((hasFDerivAt_const v x).sub (hw.differentiable_one x).hasFDerivAt).fderiv
    change fderiv ℝ (correction C v) x = 0-fderiv ℝ (held C v) x at hs
    simp only [div,hs,zero_sub,ContinuousLinearMap.toLinearMap_neg,map_neg]
  change div (fun _ : E=>v) (C x) + fderiv ℝ (Real.log ∘ obs C f) (C x) v =
    div (held C v) x + fderiv ℝ (Real.log ∘ f) x (held C v x) at h
  have h0 : div (fun _ : E=>v) (C x)=0 := by simp [div]
  rw [h0,zero_add] at h
  rw [hdiv]
  change _ = -fderiv ℝ (Real.log ∘ f) x (v-held C v x) - _
  rw [map_sub]
  linarith
end Pullback

section Reference
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d n
local notation "A" => ArraySpace n d

def posScore (f q : S→ℝ) (x : S) (v : X) : ℝ :=
  fderiv ℝ (Real.log ∘ f) x (v,0)-fderiv ℝ (Real.log ∘ q) x (v,0)

def forceRead (P : Measure X) (R : X→L[ℝ]A) (t : ℝ) (x : S) (v : X) : ℝ :=
  -(fderiv ℝ (logDensity P (1-t^2)) (center R t x) v)

theorem reference_position (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]A)
    (t : ℝ) (ht : 0<1-t^2) (x : S) (v : X) :
    fderiv ℝ (Real.log ∘ rdens P R t) x (v,0) = -forceRead P R t x v := by
  let f := logDensity P (1-t^2)
  let C : S→L[ℝ]X := fst ℝ X A + (t • R.adjoint).comp (snd ℝ X A)
  have hpos := (gaussian_density_contDiff_pos P ht).2
  have hEq : (Real.log ∘ rdens P R t) = fun z=> f (center R t z)+Real.log (stdDensity z.2) := by
    funext z
    exact Real.log_mul (hpos _).ne' (stdDensity_pos _).ne'
  have hC : HasFDerivAt (center R t) C x := C.hasFDerivAt
  have hf := (logDensity_contDiff P ht 2).differentiable (by norm_num)
  have hG := (stdDensity_contDiff (E:=A)).log (fun z=>(stdDensity_pos z).ne')
  have hD := (((hf _).hasFDerivAt.comp x hC).add
    (((hG.differentiable (by norm_num) x.2).hasFDerivAt).comp x hasFDerivAt_snd)).fderiv
  change fderiv ℝ (fun z=> f (center R t z)+Real.log (stdDensity z.2)) x = _ at hD
  rw [hEq,hD]
  change fderiv ℝ f (center R t x) (v+t • R.adjoint 0) +
    fderiv ℝ (fun a=>Real.log (stdDensity a)) x.2 0 =
    -(-(fderiv ℝ f (center R t x) v))
  simp only [map_zero,smul_zero,add_zero,neg_neg]

/-- The actual initial reference (variance 1−t², translated position)
and zero-clock reference, not an arbitrary reference potential.
When C is the original initial map, forceRead on C x is the literal
Fout directional read after the named mean-force/log-heat match. -/
theorem cotangent (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]A)
    (t : ℝ) (ht : 0<1-t^2) (C : S≃S) (hC : ContDiff ℝ 2 C)
    (hi : ContDiff ℝ 2 C.symm) (f : S→ℝ) (hf : Differentiable ℝ f)
    (hpos : ∀x,0<f x) (x : S) (v : X) :
    posScore (obs C f) (rdens P R t) (C x) v - posScore f (rdens P R 0) x v -
      (forceRead P R t (C x) v-forceRead P R 0 x v) =
    -fderiv ℝ (Real.log ∘ f) x (correction C (v,0) x) - div (correction C (v,0)) x := by
  unfold posScore
  rw [reference_position P R t ht,reference_position P R 0 (by norm_num)]
  linarith [log_correction C hC hi f hf hpos x (v,0)]

/-- The force read above is the literal posterior mean force at the
original initial chart center, with the same radius and Gibbs potential. -/
theorem meanForce_read (G : X→ℝ) (hG : ContDiff ℝ 1 G) {L : NNReal}
    (hL : LipschitzWith L (gradient G))
    (hZ : Integrable (fun a=>Real.exp (-G a)) (volume : Measure X))
    (R : X→L[ℝ]A) (t : ℝ) (ht : 0<1-t^2) (x : S) (v : X) :
    forceRead (gibbs G) R t x v =
      ⟪meanForce (gibbs G) G (√(1-t^2)) (center R t x),v⟫_ℝ := by
  let P := gibbs G
  let : IsProbabilityMeasure P := gibbs_probability hZ
  let V := 1-t^2
  let y := center R t x
  have hsq : (√V)^2=V := Real.sq_sqrt ht.le
  have he : smoothedPotential P (√V) = fun z => -logDensity P V z := by
    funext z
    unfold smoothedPotential logDensity density prefactor normalizer HeatEquation.weight
    rw [hsq]
    simp_rw [norm_sub_rev z]
  have hd : DifferentiableAt ℝ (logDensity P V) y := (logDensity_contDiff P ht 1).differentiable_one y
  rw [meanForce_eq_gradient_smoothed hG hL hZ (Real.sqrt_pos.mpr ht),inner_gradient_left]
  change -(fderiv ℝ (logDensity P V) y v)=fderiv ℝ (smoothedPotential P (√V)) y v
  rw [he]
  change -(fderiv ℝ (logDensity P V) y v)=fderiv ℝ (-(logDensity P V)) y v
  simp only [hd.hasFDerivAt.neg.fderiv,neg_apply]
end Reference


#print axioms log_correction
#print axioms reference_position
#print axioms cotangent
#print axioms meanForce_read
end
end ColdStartV13.VisitInitialPositionCotangent
