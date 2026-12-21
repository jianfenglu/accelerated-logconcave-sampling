
import ColdStartV13.VisitSourceSpareScoreProjection
import ColdStartV13.RetainedWarmLikelihood
import ColdStartV13.VisitSourceSpareFibreLaw

/-! The actual fixed-retained-array Bayes slice and the score/Hessian in
the spare coordinate. A retained array with contraction b*A has
β²=b²+r² and stationary residual (P-b*A)/sqrt(1-b²). -/
namespace ColdStartV13.VisitFullArraySpareDerivative
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set Filter
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.HeatEquation
open ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitSpareReadNormalization
open ColdStartV13.GaussianSobolev (V)
open scoped InnerProduct ContDiff
open private tilted_const_add from ColdStartV13.GainHeatTiltLaw
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I

def exponent (a : ℝ) (y P : X) : ℝ :=
  -‖a • P-y‖^2/(2*(1-a^2))+‖y‖^2/2

theorem exponent_on_y {a : ℝ} (ha : a^2<1) (y P : X) :
    exponent a y P =
      (2*inner ℝ P (a • y)-a^2*‖P‖^2-‖a • y‖^2)/(2*(1-a^2)) := by
  unfold exponent
  rw [norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right]
  field_simp [(sub_pos.mpr ha).ne']
  ring

theorem exponent_on_P {a : ℝ} (ha : a^2<1) (y P : X) :
    exponent a y P =
      (2*inner ℝ (a • P) y-‖a • P‖^2-a^2*‖y‖^2)/(2*(1-a^2)) := by
  rw [exponent_on_y ha]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right]

def spareRead (b r β : ℝ) (A S : X) : X := β⁻¹ • (b • A+r • S)

set_option maxHeartbeats 700000 in
theorem exact_array_exponent {b r β : ℝ} (hb : b^2<1) (hβ₀ : 0<β)
    (hβ : β^2<1) (hbr : β^2=b^2+r^2) (A S P : X) :
    let ρ := √(1-b^2)
    let γ := r/ρ
    exponent β (spareRead b r β A S) P =
      exponent b A P + exponent γ S (retainedResidual (b^2) (b • A) P) := by
  intro ρ γ
  have hτ : 0<1-b^2 := sub_pos.mpr hb
  have hρ : 0<ρ := sqrt_pos.mpr hτ
  have hρ₂ : ρ^2=1-b^2 := sq_sqrt hτ.le
  have hγ₂ : γ^2 = r^2/(1-b^2) := by rw [show γ=r/ρ from rfl,div_pow,hρ₂]
  have hγ : γ^2<1 := by
    rw [hγ₂]
    exact (div_lt_one₀ hτ).mpr (by linarith only [hbr,hβ])
  have hY : β • spareRead b r β A S = b • A+r • S := by
    unfold spareRead
    rw [smul_smul,mul_inv_cancel₀ hβ₀.ne',one_smul]
  have hV : γ • retainedResidual (b^2) (b • A) P = (r/(1-b^2)) • (P-b • A) := by
    change γ • (ρ⁻¹ • (P-b • A)) = _
    rw [smul_smul]
    have he : γ*ρ⁻¹ = r/(1-b^2) := by
      rw [show γ=r/ρ from rfl,←hρ₂]
      field_simp [hρ.ne']
    rw [he]
  rw [exponent_on_y hβ,hY,exponent_on_P hb,exponent_on_P hγ,hV,hγ₂,hbr]
  simp only [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right,inner_add_right,inner_sub_left]
  have hΔ : 1-b^2-r^2≠0 := by linarith only [hbr,hβ]
  have hDen : 1-r^2/(1-b^2)=(1-b^2-r^2)/(1-b^2) := by field_simp [hτ.ne']
  rw [hDen,show 1-(b^2+r^2)=1-b^2-r^2 by ring]
  field_simp [hτ.ne',hΔ]
  ring

def retainedPrior (μ : Measure X) (b : ℝ) (A : X) : Measure X :=
  μ.tilted (fun P => exponent b A P)

/-- The canonical retained prior used below is the literal Gaussian Bayes
tilt for the sufficient retained read A=bP+√(1-b²)G, not an arbitrary
momentum prior. The extra Gaussian-reference term cancels in normalization. -/
theorem retainedPrior_eq_rawBayes (μ : Measure X) (b : ℝ) (A : X) :
    retainedPrior μ b A = μ.tilted (fun P => -‖b • P-A‖^2/(2*(1-b^2))) := by
  unfold retainedPrior
  have hE : (fun P => exponent b A P) =
      fun P => ‖A‖^2/2 + -‖b • P-A‖^2/(2*(1-b^2)) := by
    funext P
    unfold exponent
    ring
  rw [hE,tilted_const_add]

def relativePartition (μ : Measure X) (b : ℝ) (A : X) : ℝ :=
  ∫ P, exp (exponent b A P) ∂μ

theorem integrable_relative_weight (μ : Measure X) [IsProbabilityMeasure μ]
    {b : ℝ} (hb : b^2<1) (A : X) :
    Integrable (fun P => exp (exponent b A P)) μ := by
  apply Integrable.of_bound (by unfold exponent; fun_prop) (exp (‖A‖^2/2))
  exact ae_of_all _ fun P => by
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    unfold exponent
    exact exp_le_exp.mpr (add_le_of_nonpos_left
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)))

def relativeFactor (F : Type*) [AddCommGroup F] [Module ℝ F] (a : ℝ) : ℝ :=
  prefactor F (1-a^2)/prefactor F 1

theorem relativeFactor_pos {a : ℝ} (ha : a^2<1) : 0<relativeFactor X a := by
  unfold relativeFactor prefactor
  have h := sub_pos.mpr ha
  positivity

theorem exp_ell_eq_relativePartition (μ : Measure X) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : a^2<1) (y : X) :
    exp (ell μ a y) = relativeFactor X a * relativePartition μ a y := by
  let ν := scaledPrior μ a
  let v := 1-a^2
  have hv : 0<v := sub_pos.mpr ha
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun z : X => a • z) μ by fun_prop)).mpr inferInstance
  have hD := (gaussian_density_contDiff_pos ν hv).2 y
  have hP : 0<prefactor X 1 := by unfold prefactor; positivity
  have hZ : normalizer ν v y * exp (‖y‖^2/2) = relativePartition μ a y := by
    unfold normalizer ν scaledPrior
    rw [integral_map (by fun_prop) (by unfold weight; fun_prop),← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    change weight v y (a • z)*exp (‖y‖^2/2) = exp (exponent a y z)
    rw [weight,← exp_add]
    rfl
  unfold ell
  change exp (log (density ν v y)-log (prefactor X 1)+‖y‖^2/2) = _
  rw [exp_add,exp_sub,exp_log hD,exp_log hP,density,← hZ]
  unfold relativeFactor
  ring

set_option maxHeartbeats 1100000 in
theorem actual_spare_likelihood_from_array {b r β : ℝ} (hb : b^2<1)
    (hβ₀ : 0<β) (hβ : β^2<1) (hbr : β^2=b^2+r^2)
    (μ : Measure X) [IsProbabilityMeasure μ] (A : X) :
    let ρ := √(1-b^2)
    let γ := r/ρ
    let ν := fixedRetainedPrior (retainedPrior μ b A) (b^2) (b • A)
    ∃ C : ℝ, ∀ S, ell ν γ S = ell μ β (spareRead b r β A S)+C := by
  intro ρ γ ν
  have hτ : 0<1-b^2 := sub_pos.mpr hb
  have hρ : 0<ρ := sqrt_pos.mpr hτ
  have hγ : γ^2<1 := by
    rw [show γ=r/ρ from rfl,div_pow,show ρ^2=1-b^2 from sq_sqrt hτ.le]
    exact (div_lt_one₀ hτ).mpr (by linarith only [hbr,hβ])
  let K := retainedPrior μ b A
  let Z := relativePartition μ b A
  have hZ : 0<Z := integral_exp_pos (integrable_relative_weight μ hb A)
  let : IsProbabilityMeasure K := isProbabilityMeasure_tilted (integrable_relative_weight μ hb A)
  let : IsProbabilityMeasure ν := fixedRetainedPrior_probability K (b^2) (b • A)
  let c := relativeFactor X γ/(relativeFactor X β*Z)
  have hc : 0<c := div_pos (relativeFactor_pos hγ) (mul_pos (relativeFactor_pos hβ) hZ)
  refine ⟨log c,?_⟩
  intro S
  have hI : relativePartition ν γ S = relativePartition μ β (spareRead b r β A S)/Z := by
    unfold relativePartition ν fixedRetainedPrior
    rw [integral_map (by unfold retainedResidual; fun_prop) (by unfold exponent; fun_prop)]
    change (∫ z, exp (exponent γ S (retainedResidual (b^2) (b • A) z)) ∂K) = _
    unfold K retainedPrior
    rw [integral_tilted,← integral_div]
    apply integral_congr_ae
    refine ae_of_all _ fun P => ?_
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div,← exp_add,← exact_array_exponent hb hβ₀ hβ hbr A S P]
    rfl
  apply exp_injective
  rw [exp_add,exp_log hc,exp_ell_eq_relativePartition ν hγ,exp_ell_eq_relativePartition μ hβ,hI]
  unfold c
  field_simp [hZ.ne',(relativeFactor_pos (I:=I) hβ).ne']

set_option maxHeartbeats 1000000 in
theorem actual_spare_gain_Dz_eq {b r β : ℝ} (hb : b^2<1) (hr : 0<r)
    (hβ₀ : 0<β) (hβ : β^2<1) (hbr : β^2=b^2+r^2)
    (μ : Measure X) [IsProbabilityMeasure μ] (A S u v : X) :
    let γ := r/√(1-b^2)
    let ν := fixedRetainedPrior (retainedPrior μ b A) (b^2) (b • A)
    let V := spareRead b r β A
    (fun y => fderiv ℝ (ell ν γ) y u/r) S = fderiv ℝ (ell μ β) (V S) u/β ∧
    fderiv ℝ (fun y => fderiv ℝ (ell ν γ) y u/r) S v =
      r*(fderiv ℝ (fun x => fderiv ℝ (ell μ β) x u) (V S) v/β^2) := by
  intro γ ν V
  obtain ⟨C,hL⟩ := actual_spare_likelihood_from_array hb hβ₀ hβ hbr μ A
  have hL' : ell ν γ = (fun y => ell μ β (V y)+C) := funext hL
  have hR (y : X) : HasFDerivAt V ((r/β) • ContinuousLinearMap.id ℝ X) y := by
    have h := ((((hasFDerivAt_id (𝕜:=ℝ) y).const_smul r).const_add (b • A)).const_smul β⁻¹)
    convert h using 1
    · funext w
      rfl
    · rw [smul_smul]
      congr 1
      ring
  have hD (y : X) : fderiv ℝ (ell ν γ) y u/r = fderiv ℝ (ell μ β) (V y) u/β := by
    have he := ((((ell_contDiff μ hβ).differentiable (by norm_num) (V y)).hasFDerivAt.comp
      y (hR y)).add_const C).fderiv
    change fderiv ℝ (fun z => ell μ β (V z)+C) y = _ at he
    rw [hL',he,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    field_simp [hβ₀.ne',hr.ne']
  refine ⟨hD S,?_⟩
  simp_rw [hD]
  have hTest : ContDiff ℝ 1 (fun x => fderiv ℝ (ell μ β) x u) :=
    ((ell_contDiff μ hβ).fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hA := (((hTest.differentiable one_ne_zero (V S)).hasFDerivAt.comp S (hR S)).const_mul β⁻¹)
  have hSeq : (fun y => fderiv ℝ (ell μ β) (V y) u/β) =
      (fun y => β⁻¹*((fun x => fderiv ℝ (ell μ β) x u) ∘ V) y) := by
    funext z
    change fderiv ℝ (ell μ β) (V z) u/β = β⁻¹*fderiv ℝ (ell μ β) (V z) u
    rw [div_eq_mul_inv,mul_comm]
  rw [hSeq]
  simp only [hA.fderiv,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  field_simp [hβ₀.ne']

end
end ColdStartV13.VisitFullArraySpareDerivative

#print axioms ColdStartV13.VisitFullArraySpareDerivative.exact_array_exponent
#print axioms ColdStartV13.VisitFullArraySpareDerivative.exp_ell_eq_relativePartition
#print axioms ColdStartV13.VisitFullArraySpareDerivative.actual_spare_likelihood_from_array
#print axioms ColdStartV13.VisitFullArraySpareDerivative.actual_spare_gain_Dz_eq

#print axioms ColdStartV13.VisitFullArraySpareDerivative.retainedPrior_eq_rawBayes
