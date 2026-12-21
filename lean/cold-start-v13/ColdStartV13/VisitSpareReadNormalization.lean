import ColdStartV13.VisitSparePrecisionSpeed
import ColdStartV13.GaussianSobolev

/-! The spare coordinate is forced by the realized full-precision rank-one
read. Attenuating it introduces only the chosen independent Gaussian;
the normalized latent is exactly p-independent even at a fixed retained row. -/
namespace ColdStartV13.VisitSpareReadNormalization
open Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitSparePrecisionSpeed
noncomputable section
variable {I : Type*} [Fintype I]
local notation "S" => (V I×V I)

def retainedResidual (c : ℝ) (m P : V I) : V I :=
  (√(1-c))⁻¹ • (P-m)

def retainedGain (c p : ℝ) : ℝ := √(spareVariance c p)/√(1-c)

theorem full_spare_eq_residual {c : ℝ} (hc : c < 1)
    (m P F : V I) (hRead : m+√(1-c) • F = P) :
    F = retainedResidual c m P := by
  have h₀ : 0 < √(1-c) := sqrt_pos.mpr (sub_pos.mpr hc)
  rw [retainedResidual,←hRead,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ h₀.ne',one_smul]

theorem normalized_gain_coefficient {c p : ℝ} (hc : c < 1) :
    retainedGain c p*(√(1-c))⁻¹ = √(spareVariance c p)/(1-c) := by
  unfold retainedGain
  have h₀ : 0 < √(1-c) := sqrt_pos.mpr (sub_pos.mpr hc)
  calc
    _ = √(spareVariance c p)/(√(1-c)*√(1-c)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    _ = _ := by rw [←pow_two,Real.sq_sqrt (sub_nonneg.mpr hc.le)]

theorem actual_spare_attenuation_from_read {c p : ℝ} (hc : c < 1)
    (m P F G : V I) (hRead : m+√(1-c) • F = P) :
    retainedGain c p • F + √(1-(retainedGain c p)^2) • G =
      (√(spareVariance c p)/(1-c)) • (P-m) + √(1-(retainedGain c p)^2) • G := by
  rw [full_spare_eq_residual hc m P F hRead,retainedResidual,smul_smul,normalized_gain_coefficient hc]

end
end ColdStartV13.VisitSpareReadNormalization
open ColdStartV13.VisitSpareReadNormalization
#print axioms full_spare_eq_residual
#print axioms actual_spare_attenuation_from_read
