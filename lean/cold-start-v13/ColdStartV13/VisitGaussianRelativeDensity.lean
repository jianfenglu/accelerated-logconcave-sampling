import ColdStartV13.GaussianSobolev
import ColdStartV13.VisitRetainedDensityAlignment
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The ordinary physical Gibbs momentum potential gives precisely
the Gaussian-relative lower joint log-density. The normalizer depends
on retained position, but never on the OU momentum variable. -/
namespace ColdStartV13.VisitGaussianRelativeDensity
open Real MeasureTheory ProbabilityTheory Filter
open ColdStartV13.GaussianSobolev (V potential gaussian gaussian_eq_stdGaussian)
open private partition_integrable from ColdStartV13.GaussianSobolev
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitRetainedDensityAlignment
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)

def rawRelative (W : V I → ℝ) (o : V I) : ℝ := potential o-W o
def relativeNormalizer (W : V I → ℝ) : ℝ := ∫ o, exp (rawRelative W o) ∂Γ
def normalizedRelative (W : V I → ℝ) (o : V I) : ℝ :=
  rawRelative W o-log (relativeNormalizer W)

theorem gaussian_relative_integrable (W : V I → ℝ)
    (hW : Integrable (fun o => exp (-W o)) (volume : Measure (V I))) :
    Integrable (fun o => exp (rawRelative W o)) Γ := by
  rw [←gaussian_eq_stdGaussian]
  change Integrable (fun o => exp (rawRelative W o)) ((volume : Measure (V I)).tilted (fun o => -potential o))
  apply (integrable_tilted_iff (partition_integrable (ι:=I)) _).2
  have he (o : V I) : exp (-potential o) • exp (rawRelative W o) = exp (-W o) := by
    rw [smul_eq_mul,←exp_add]
    congr 1
    unfold rawRelative
    ring
  simp_rw [he]
  exact hW

theorem gaussian_relative_norm_positive (W : V I → ℝ)
    (hW : Integrable (fun o => exp (-W o)) (volume : Measure (V I))) :
    0 < relativeNormalizer W :=
  integral_exp_pos (gaussian_relative_integrable W hW)

theorem normalizedRelative_exp (W : V I → ℝ)
    (hW : Integrable (fun o => exp (-W o)) (volume : Measure (V I))) (o : V I) :
    exp (normalizedRelative W o) = exp (rawRelative W o)/relativeNormalizer W := by
  unfold normalizedRelative
  rw [exp_sub,exp_log (gaussian_relative_norm_positive W hW)]

theorem normalizedRelative_integrable_mass (W : V I → ℝ)
    (hW : Integrable (fun o => exp (-W o)) (volume : Measure (V I))) :
    Integrable (fun o => exp (normalizedRelative W o)) Γ ∧
      (∫ o, exp (normalizedRelative W o) ∂Γ) = 1 := by
  simp_rw [normalizedRelative_exp W hW]
  refine ⟨(gaussian_relative_integrable W hW).div_const _,?_⟩
  rw [integral_div]
  exact div_self (gaussian_relative_norm_positive W hW).ne'

theorem gibbs_eq_normalizedRelative (W : V I → ℝ)
    (hW : Integrable (fun o => exp (-W o)) (volume : Measure (V I))) :
    gibbs W = (Γ).tilted (normalizedRelative W) := by
  have h₀ : (Γ).tilted (rawRelative W) = gibbs W := by
    rw [←gaussian_eq_stdGaussian]
    change ((volume : Measure (V I)).tilted (fun o => -potential o)).tilted (rawRelative W) = _
    rw [tilted_tilted (partition_integrable (ι:=I))]
    congr 1
    funext x
    unfold rawRelative
    simp only [Pi.add_apply]
    ring
  rw [←h₀]
  unfold Measure.tilted
  rw [(normalizedRelative_integrable_mass W hW).2]
  simp only [normalizedRelative_exp W hW,relativeNormalizer,div_one]

theorem normalized_relative_hessian (W : V I → ℝ) (o : V I) :
    fderiv ℝ (fderiv ℝ (normalizedRelative W)) o =
      fderiv ℝ (fderiv ℝ (rawRelative W)) o := by
  have he : fderiv ℝ (normalizedRelative W) = fderiv ℝ (rawRelative W) := by
    funext y
    exact fderiv_sub_const _
  rw [he]

theorem normalizedRelative_joint_measurable (W : V I → V I → ℝ)
    (hW : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (fun x => normalizedRelative (W x))) := by
  have hm : Measurable (Function.uncurry (fun x => rawRelative (W x))) := by
    unfold Function.uncurry rawRelative potential
    exact ((continuous_norm.pow 2).measurable.const_mul (1/2:ℝ)).comp measurable_snd |>.sub hW
  have hz : Measurable (fun x => relativeNormalizer (W x)) :=
    hm.exp.stronglyMeasurable.integral_prod_right'.measurable
  exact hm.sub (hz.log.comp measurable_fst)

theorem physical_gibbs_fibres_align_joint (U : V I → ℝ) (W : V I → V I → ℝ)
    (κ : Kernel (V I) (V I)) (hU : Measurable U)
    (hIU : Integrable (fun x => exp (U x)) (volume : Measure (V I)))
    (hW : Measurable (Function.uncurry W))
    (hWZ : ∀ x, Integrable (fun o => exp (-W x o)) (volume : Measure (V I)))
    (hκ : ∀ x, κ x = gibbs (W x)) :
    let K := fun z : S => U z.1+normalizedRelative (W z.1) z.2
    Integrable (fun z => exp (K z)) ((volume : Measure (V I)).prod Γ) ∧
      (((volume : Measure (V I)).tilted U) ⊗ₘ κ) =
       ((volume : Measure (V I)).prod Γ).tilted K := by
  let V := fun x => normalizedRelative (W x)
  have hM := normalizedRelative_joint_measurable W hW
  have hN (x : GaussianSobolev.V I) := normalizedRelative_integrable_mass (W x) (hWZ x)
  have he : κ = conditionalTiltKernel Γ V := by
    ext x
    rw [hκ x,normalized_conditionalTiltKernel_apply Γ V hM x (hN x).2,
      gibbs_eq_normalizedRelative (W x) (hWZ x)]
  rw [he]
  exact retained_normalized_tilt_alignment volume Γ U V hU hM hIU (fun x => (hN x).1)
    (fun x => (hN x).2)

end
end ColdStartV13.VisitGaussianRelativeDensity
open ColdStartV13.VisitGaussianRelativeDensity
#print axioms physical_gibbs_fibres_align_joint
#print axioms normalized_relative_hessian
