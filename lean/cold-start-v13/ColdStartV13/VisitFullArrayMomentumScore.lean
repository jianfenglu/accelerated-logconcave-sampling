import ColdStartV13.WarmArrayLikelihood
import ColdStartV13.RetainedWarmLikelihood
import ColdStartV13.VisitSourceSubarray
import ColdStartV13.VisitSpareSource
import ColdStartV13.VisitFullMomentumHeatScore
import ColdStartV13.VisitPositionHessianRoot
import ColdStartV13.VisitSpareMehlerProjection

/-! Literal score and spatial derivative in v13 Eq. (gain). The recorded
density is the true relative RN density of the actual Gaussian array;
the normalized mark z and the full Hessian Q use the same beta. -/
namespace ColdStartV13.VisitFullArrayMomentumScore
open MeasureTheory ProbabilityTheory InnerProductSpace Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.WarmArrayLikelihood
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSourceSubarray
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.VisitPositionHessianRoot
open scoped ENNReal ContDiff InnerProduct
noncomputable section
variable {I Y : Type*} [Fintype I]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)
local notation "Γ" => (stdGaussian Y)

def arrayLaw (μ : Measure X) (J : X→L[ℝ]Y) (β : ℝ) : Measure Y :=
  ((retainedLaw μ β).prod Γ).map (fun q => replaceProjection J q.1 q.2)

def arrayRelativeLog (μ : Measure X) (J : X→L[ℝ]Y) (β : ℝ) (A : Y) : ℝ :=
  ell μ β (J.adjoint A)

def fullMark (μ : Measure X) (β : ℝ) (y : X) : X :=
  β⁻¹ • (toDual ℝ X).symm (fderiv ℝ (ell μ β) y)

def fullQ (μ : Measure X) (β : ℝ) (y : X) : X→L[ℝ]X :=
  (β^2)⁻¹ • hessianOp (ell μ β) y

def arrayColumn (J : X→L[ℝ]Y) (β : ℝ) : X→L[ℝ]Y := β • J

theorem actual_array_relative_density (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) {β : ℝ} (hβ : β^2<1) :
    arrayLaw μ J β = (Γ).withDensity (fun A => ENNReal.ofReal (Real.exp (arrayRelativeLog μ J β A))) := by
  let f := fun y : X => ENNReal.ofReal (Real.exp (ell μ β y))
  let F := fun q : X×Y => replaceProjection J q.1 q.2
  let g := fun A : Y => f (J.adjoint A)
  have hf : Measurable f := (ell_contDiff μ hβ).continuous.measurable.exp.ennreal_ofReal
  have hF : Measurable F := by unfold F replaceProjection; fun_prop
  have hg : Measurable g := hf.comp J.adjoint.continuous.measurable
  have he : g ∘ F = f ∘ Prod.fst := by
    funext q
    unfold g F
    simp only [Function.comp_apply,read_replacement J hJ]
  change ((retainedLaw μ β).prod Γ).map F = (Γ).withDensity g
  rw [retainedLaw_eq_tilted_reference_density μ hβ,prod_withDensity_left hf]
  change ((((γ).prod Γ).withDensity (f ∘ Prod.fst)).map F) = _
  rw [←he]
  have hΓ : ((γ).prod Γ).map F = Γ := replaceProjection_stdLaw J hJ
  ext A hA
  rw [Measure.map_apply hF hA,withDensity_apply _ (hA.preimage hF),withDensity_apply _ hA]
  have hm := setLIntegral_map (μ:=(γ).prod Γ) hA hg hF
  rw [hΓ] at hm
  exact hm.symm

theorem actual_array_relative_logRN (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) {β : ℝ} (hβ : β^2<1) :
    (fun A => MeasureTheory.llr (arrayLaw μ J β) Γ A) =ᵐ[Γ] arrayRelativeLog μ J β := by
  let g := fun y => ENNReal.ofReal (Real.exp (arrayRelativeLog μ J β y))
  have hg : Measurable g :=
    (((ell_contDiff μ hβ).continuous.comp J.adjoint.continuous).measurable.exp.ennreal_ofReal)
  have hRN := Measure.rnDeriv_withDensity Γ hg
  rw [← actual_array_relative_density μ J hJ hβ] at hRN
  filter_upwards [hRN] with y hy
  change Real.log (((arrayLaw μ J β).rnDeriv Γ y).toReal) = _
  rw [hy]
  change Real.log ((ENNReal.ofReal (Real.exp (arrayRelativeLog μ J β y))).toReal) = _
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),Real.log_exp]

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- First equation in Eq. (gain), in pointwise Riesz coordinates.
The unnormalized source column is mβ. -/
theorem actual_array_score_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) {β : ℝ} (hb : 0<β) (hβ : β^2<1) (A : Y) :
    (toDual ℝ Y).symm (fderiv ℝ (arrayRelativeLog μ J β) A) =
      arrayColumn J β (fullMark μ β (J.adjoint A)) := by
  have hd := ((ell_contDiff μ hβ).differentiable (by norm_num) (J.adjoint A)).hasFDerivAt
  have hA := (hd.comp A J.adjoint.hasFDerivAt).fderiv
  change fderiv ℝ (arrayRelativeLog μ J β) A = _ at hA
  apply ext_inner_right ℝ
  intro w
  rw [toDual_symm_apply,hA,ContinuousLinearMap.comp_apply]
  unfold arrayColumn fullMark
  rw [smul_apply,map_smul,smul_smul,mul_inv_cancel₀ hb.ne',one_smul,
    ←ContinuousLinearMap.adjoint_inner_right,toDual_symm_apply]

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Second equation in Eq. (gain): differentiating z on the physical
array inserts precisely mβᵀ, with the factor β occurring only once. -/
theorem actual_array_mark_derivative_eq (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) {β : ℝ} (hb : 0<β) (hβ : β^2<1) (A : Y) :
    fderiv ℝ (fun y => fullMark μ β (J.adjoint y)) A =
      (fullQ μ β (J.adjoint A)).comp (arrayColumn J β).adjoint := by
  let D := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((ell_contDiff μ hβ).fderiv_right (m:=1) (by norm_num)).differentiable_one (J.adjoint A)
  have hD := ((D.hasFDerivAt.comp _ hd.hasFDerivAt).const_smul β⁻¹).comp A J.adjoint.hasFDerivAt
  have hF := hD.fderiv
  change fderiv ℝ (fun y : Y => fullMark μ β (J.adjoint y)) A = _ at hF
  rw [hF]
  ext1 u
  change β⁻¹ • D (fderiv ℝ (fderiv ℝ (ell μ β)) (J.adjoint A) (J.adjoint u)) =
    (β^2)⁻¹ • D (fderiv ℝ (fderiv ℝ (ell μ β)) (J.adjoint A) ((β • J).adjoint u))
  have hAdj : (β • J).adjoint = β • J.adjoint := by
    simp only [map_smulₛₗ,RCLike.conj_to_real]
  rw [hAdj,smul_apply,map_smul,map_smul,smul_smul]
  congr 1
  field_simp [hb.ne']

theorem fullMark_memLp (μ : Measure X) [IsProbabilityMeasure μ] {p : ℝ} (hp : 0<p)
    (hK : InformationTheory.klDiv μ γ≠⊤) :
    MemLp (fullMark μ (precisionGain p)) 2 (retainedLaw μ (precisionGain p)) := by
  have h := (actual_precision_score_energy μ hp hK).1
  let D := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hF : fullMark μ (precisionGain p) = D ∘ normalizedMomentumScore μ p := by
    funext y
    unfold fullMark normalizedMomentumScore
    simp only [Function.comp_apply,D,map_smul]
    rfl
  rw [hF]
  exact D.comp_memLp' h

end
end ColdStartV13.VisitFullArrayMomentumScore
open ColdStartV13.VisitFullArrayMomentumScore
