import ColdStartV13.VisitCoefficientActualSlots
import ColdStartV13.VisitCoefficientSourceBochner
/-! Exact normalized density factorization, not merely equality of log
gradients: the true complete array disintegrates into the retained row and
precisely the standardized spare OU law in the price bank. -/
namespace ColdStartV13.VisitCoefficientExactDisintegration
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.VisitFullArraySpareDerivative ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitSpareReadNormalization
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.HeatEquation
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem factor_power {v : ℝ} (_hv : 0≤1-v^2) :
    relativeFactor X v = (√(1-v^2))⁻¹ ^ Module.finrank ℝ X := by
  unfold relativeFactor prefactor
  rw [mul_one,←div_pow,Real.sqrt_mul (show 0≤2*π by positivity)]
  congr 1
  have hn : √(2*π)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_inv,div_inv_eq_mul]
  field_simp

theorem factor_pair {b r β : ℝ} (hb : b^2<1) (hβ : β^2<1) (hbr : β^2=b^2+r^2) :
    let γ := r/√(1-b^2)
    γ^2<1 ∧ relativeFactor X β=relativeFactor X b*relativeFactor X γ := by
  intro γ
  have hu : 0<1-b^2 := sub_pos.mpr hb
  have ht : (1-b^2)*(1-γ^2)=1-β^2 := by
    dsimp only [γ]
    rw [div_pow,Real.sq_sqrt hu.le,hbr];field_simp [hu.ne'];ring
  have hg : 0<1-γ^2 := pos_of_mul_pos_right (ht.symm ▸ sub_pos.mpr hβ) hu.le
  refine ⟨sub_pos.mp hg,?_⟩
  rw [factor_power (sub_nonneg.mpr hβ.le),factor_power hu.le,factor_power hg.le,←ht,Real.sqrt_mul hu.le,
    mul_inv,mul_pow]

theorem exact_weight (μ : Measure X) [IsProbabilityMeasure μ] {b r β : ℝ}
    (hb : b^2<1) (hb₀ : 0<β) (hβ : β^2<1) (hbr : β^2=b^2+r^2) (A S : X) :
    let γ := r/√(1-b^2)
    let ν := fixedRetainedPrior (retainedPrior μ b A) (b^2) (b • A)
    exp (ell μ β (spareRead b r β A S))=exp (ell μ b A)*exp (ell ν γ S) := by
  intro γ ν
  let R := retainedResidual (b^2) (b • A)
  let Z := relativePartition μ b A
  have hZ : Z≠0 := by
    have hh := exp_ell_eq_relativePartition μ hb A
    intro hz
    change _=relativeFactor X b*Z at hh
    rw [hz,mul_zero] at hh
    exact (Real.exp_ne_zero _) hh
  let : IsProbabilityMeasure (retainedPrior μ b A) := isProbabilityMeasure_tilted (integrable_relative_weight μ hb A)
  let : IsProbabilityMeasure ν := fixedRetainedPrior_probability _ _ _
  obtain ⟨hγ,hF⟩ := factor_pair (d:=d) hb hβ hbr
  have hR : Measurable R := by unfold R retainedResidual;fun_prop
  have hobs : Measurable (fun P : X=>exp (exponent γ S P)) := by unfold exponent;fun_prop
  have hpart : relativePartition ν γ S=Z⁻¹*relativePartition μ β (spareRead b r β A S) := by
    change (∫ P,exp (exponent γ S P) ∂(retainedPrior μ b A).map R)=_
    rw [integral_map hR.aemeasurable hobs.aestronglyMeasurable]
    unfold retainedPrior
    rw [integral_tilted]
    unfold relativePartition
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all;intro P
    change (exp (exponent b A P)/Z)*exp (exponent γ S (R P))=Z⁻¹*exp (exponent β (spareRead b r β A S) P)
    rw [exact_array_exponent hb hb₀ hβ hbr,Real.exp_add];ring
  rw [exp_ell_eq_relativePartition μ hβ,exp_ell_eq_relativePartition μ hb,exp_ell_eq_relativePartition ν hγ,hpart,hF]
  change _=relativeFactor X b*Z*(relativeFactor X γ*(Z⁻¹*_))
  field_simp
  dsimp only [γ];ring
end
end ColdStartV13.VisitCoefficientExactDisintegration
#print axioms ColdStartV13.VisitCoefficientExactDisintegration.exact_weight
