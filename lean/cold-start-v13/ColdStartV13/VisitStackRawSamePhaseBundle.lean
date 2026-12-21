import ColdStartV13.VisitRawFullDensity
import ColdStartV13.VisitStackConditionalReference
import ColdStartV13.VisitFreshJointScore
import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitCoefficientReadJets

namespace ColdStartV13.VisitStackRetainedArrayScore
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Real
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitStackConditionalReference ColdStartV13.VisitComplementDensity
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {X A : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
  [MeasurableSpace A] [BorelSpace A]

def physicalRaw (Q : X→L[ℝ]A) (k : WithLp 2 (X×X)→ℝ) (y : X×A) :=
  pairDensity (stdDensity (E:=X)) y * k (WithLp.toLp 2 (y.1,Q.adjoint y.2))

def rawRelative (μ : Measure X) (Q : X→L[ℝ]A) (k : WithLp 2 (X×X)→ℝ) (y : X×A) :=
  Real.log (physicalRaw Q k y)-Real.log (heat μ 1 y.1*stdDensity y.2)

def βscore (β : ℝ) (k : WithLp 2 (X×X)→ℝ) (x o : X) : X :=
  β⁻¹ • (toDual ℝ X).symm (fderiv ℝ (fun v : X=>Real.log (k (WithLp.toLp 2 (x,v)))) o)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
/-- Exact cancelling base factor for the native density from
actual_uniform_gain_likelihood. Only the shared retained score
depends on the array, with no change of precision or conditional law. -/
theorem relative_factor (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : X→L[ℝ]A) (k : WithLp 2 (X×X)→ℝ) (hk : ∀w,0<k w) (y : X×A) :
    rawRelative μ Q k y =
      (Real.log (stdDensity y.1)-Real.log (heat μ 1 y.1))+
      Real.log (k (WithLp.toLp 2 (y.1,Q.adjoint y.2))) := by
  have hx := stdDensity_pos y.1
  have hy := stdDensity_pos y.2
  have hμ := heat_pos μ (by norm_num : 0<(1:ℝ)) y.1
  change Real.log ((stdDensity y.1*stdDensity y.2)*k (WithLp.toLp 2 (y.1,Q.adjoint y.2)))-
    Real.log (heat μ 1 y.1*stdDensity y.2)=_
  rw [Real.log_mul (mul_pos hx hy).ne' (hk _).ne',Real.log_mul hx.ne' hy.ne',Real.log_mul hμ.ne' hy.ne']
  ring

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
/-- The literal p-vector restriction on every raw array direction.
The adjoint that re-inserts the score is the same Q used by the
native density, and multiplying by β recovers the original m. -/
theorem array_read (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : X→L[ℝ]A) (k : WithLp 2 (X×X)→ℝ) (hk : ∀w,0<k w)
    (hK : ContDiff ℝ 1 k) {β : ℝ} (hb : β≠0)
    (x : X) (y v : A) (hRaw : DifferentiableAt ℝ (rawRelative μ Q k) (x,y)) :
    fderiv ℝ (rawRelative μ Q k) (x,y) (0,v)=
      inner ℝ ((β • Q) (βscore β k x (Q.adjoint y))) v := by
  let g := fun o : X=>Real.log (k (WithLp.toLp 2 (x,o)))
  let K := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hG : Differentiable ℝ g :=
    (((hK.log (fun z=>(hk z).ne')).comp
      (K.contDiff.comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp))
  let L := ContinuousLinearMap.inr ℝ X A
  have hi : HasFDerivAt (fun a : A=>(x,a)) L y :=
    hasFDerivAt_prodMk_right x y
  have hp := (hRaw.hasFDerivAt.comp y hi).fderiv
  have he : (fun b : A=>rawRelative μ Q k (x,b))=
      fun b => (Real.log (stdDensity x)-Real.log (heat μ 1 x))+g (Q.adjoint b) :=
    funext (fun b=>relative_factor μ Q k hk (x,b))
  change fderiv ℝ (fun a : A=>rawRelative μ Q k (x,a)) y=
    (fderiv ℝ (rawRelative μ Q k) (x,y)).comp L at hp
  rw [he,fderiv_const_add] at hp
  change fderiv ℝ (g ∘ (Q.adjoint : A→X)) y=
    (fderiv ℝ (rawRelative μ Q k) (x,y)).comp L at hp
  rw [fderiv_comp y (hG _) Q.adjoint.differentiableAt,ContinuousLinearMap.fderiv] at hp
  have h := congrArg (fun d : A→L[ℝ]ℝ=>d v) hp
  change fderiv ℝ g (Q.adjoint y) (Q.adjoint v)=
    fderiv ℝ (rawRelative μ Q k) (x,y) (0,v) at h
  rw [←h,βscore,smul_apply,map_smul,smul_smul,mul_inv_cancel₀ hb,one_smul,
    ←ContinuousLinearMap.adjoint_inner_right,←toDual_apply_apply,
    (toDual ℝ X).apply_symm_apply]
end
end ColdStartV13.VisitStackRetainedArrayScore
#print axioms ColdStartV13.VisitStackRetainedArrayScore.relative_factor
#print axioms ColdStartV13.VisitStackRetainedArrayScore.array_read

namespace ColdStartV13.VisitStackRawPhaseScore
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitStackRetainedArrayScore ColdStartV13.VisitStackConditionalReference
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.RelativeDeBruijn ColdStartV13.GaussianConvolution
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitInitialRawMarkDerivative
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open private smoothed_eq from ColdStartV13.VisitFreshJointScore
open scoped ContDiff RealInnerProductSpace BigOperators
noncomputable section

variable {d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "S" => X×Y
local notation "J" => WithLp 2 (X×X)

/-- The one exact retained column, including its distinguished spare.
No rows are dropped when passing from the normalized read to momentum. -/
theorem momentum_lift (β : ℝ) (b : Fin m→ℝ) :
    (β • lift (d:=d) b) = lift (fun j=>β*b j) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,lift_apply]
  ring

theorem normalized_lift {β : ℝ} (hβ : β≠0) (b : Fin m→ℝ) (y : Y) :
    normalizedRead β (fun j=>β*b j) y=(lift b).adjoint y := by
  ext i
  simp only [normalizedRead,smul_apply,PiLp.smul_apply,
    smul_eq_mul,adjoint_apply_coord]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hβ]

theorem relative_regular (μ : Measure X) [IsProbabilityMeasure μ]
    (b : Fin m→ℝ) (k : J→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀w,0<k w) :
    ContDiff ℝ 2 (rawRelative μ (lift (d:=d) b) k) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let D := (ContinuousLinearMap.fst ℝ X Y).prod
    ((lift (d:=d) b).adjoint.comp (ContinuousLinearMap.snd ℝ X Y))
  have he : rawRelative μ (lift (d:=d) b) k = fun y : S=>
      Real.log (stdDensity y.1)+(smoothedPotential μ 1 y.1)+Real.log (k (L (D y))) := by
    funext y
    rw [relative_factor μ (lift (d:=d) b) k hkP y,smoothed_eq]
    change (Real.log (stdDensity y.1)-Real.log (heat μ 1 y.1))+
      Real.log (k (L (D y))) =
        Real.log (stdDensity y.1)+(-Real.log (heat μ 1 y.1))+Real.log (k (L (D y)))
    ring
  rw [he]
  exact (((stdDensity_contDiff.log (fun x : X=>(stdDensity_pos x).ne')).comp contDiff_fst).add
    ((smoothedPotential_contDiff μ (by norm_num : 0<(1:ℝ))).comp contDiff_fst)).add
      ((hk.log (fun x=>(hkP x).ne')).comp (L.contDiff.comp D.contDiff))

/-- The differential of the true raw/reference likelihood in every
array direction, on the original shared physical phase. Its Γ-relative
marginal part cancels; the same native conditional OU score survives. -/
theorem array_same_phase (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] {p : ℝ} (hp : 10≤p)
    (b : Fin m→ℝ) (k : J→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀w,0<k w)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian J) k) :
    let β := precisionGain p
    let e := fun j=>β*b j
    ∀ᵐ x ∂Λ.fst, ∀ (y v : Y),
      fderiv ℝ (rawRelative ν (lift b) k) (x,y) (0,v) =
      inner ℝ (lift e (z (Λ.condKernel x) β (normalizedRead β e y))) v := by
  intro β e
  obtain ⟨hβ,_,_⟩ := precisionGain_bounds hp
  have hReg := (relative_regular ν b k hk hkP).differentiable (by norm_num)
  filter_upwards [fibre_score Λ hp k hk hkP hK] with x hx
  intro y v
  have hZ : βscore β k x ((lift b).adjoint y) =
      z (Λ.condKernel x) β ((lift b).adjoint y) := by
    have h := congrArg (fun D : X→L[ℝ]ℝ=>(toDual ℝ X).symm D) (hx ((lift b).adjoint y))
    change (toDual ℝ X).symm (β⁻¹ •
      fderiv ℝ (fun a=>mid k (x,a)) ((lift b).adjoint y)) =
      (toDual ℝ X).symm (β⁻¹ • fderiv ℝ (RetainedWarmLikelihood.ell (Λ.condKernel x) β)
        ((lift b).adjoint y)) at h
    rw [map_smul,map_smul] at h
    exact h
  rw [array_read ν (lift b) k hkP (hk.of_le (by norm_num)) hβ.ne' x y v (hReg (x,y)),
    hZ,momentum_lift,normalized_lift hβ.ne' b y]

/-- Transfer the conditional pointwise equality to the literal raw
ambient tape without making a choice of continuous conditional version. -/
theorem attached (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X)
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 10≤p)
    (b : Fin m→ℝ) (k : J→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀w,0<k w)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian J) k)
    (γ : Measure S) (hX : γ.map (Prod.fst : S→X)=Λ.fst) :
    let β := precisionGain p
    let e := fun j=>β*b j
    ∀ᵐ y ∂γ, ∀ v : Y, fderiv ℝ (rawRelative ν (lift b) k) y (0,v) =
      inner ℝ (lift e (z (Λ.condKernel y.1) β (normalizedRead β e y.2))) v := by
  intro β e
  have h := array_same_phase Λ ν hp b k hk hkP hK
  rw [←hX] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with y hy
  exact hy y.2
end
end ColdStartV13.VisitStackRawPhaseScore
#print axioms ColdStartV13.VisitStackRawPhaseScore.array_same_phase
#print axioms ColdStartV13.VisitStackRawPhaseScore.attached

#print axioms ColdStartV13.VisitStackRetainedArrayScore.physicalRaw
#print axioms ColdStartV13.VisitStackRetainedArrayScore.rawRelative
#print axioms ColdStartV13.VisitStackRetainedArrayScore.βscore
#print axioms ColdStartV13.VisitStackRawPhaseScore.momentum_lift
#print axioms ColdStartV13.VisitStackRawPhaseScore.normalized_lift
#print axioms ColdStartV13.VisitStackRawPhaseScore.relative_regular
