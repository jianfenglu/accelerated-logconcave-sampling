import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact normalization of the Gram-bootstrap change of density
from a Gibbs fibre weight h to h/r². This preserves the energy ratio
between normalized and deliberately unnormalized reweighting. -/
namespace ColdStartV13.VisitGramGibbsReweight

open Real MeasureTheory MeasureTheory.Measure
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.GaussianSobolev (V)
noncomputable section
variable {I : Type*} [Fintype I]

def gramTilt (W r : V I → ℝ) : V I → ℝ := fun x => W x+2*log (r x)
def gramWeight (r : V I → ℝ) (x : V I) : ℝ := (r x)⁻¹^2

theorem exp_gram_weight {r : V I → ℝ} {x : V I} (hr : 0 < r x) :
    exp (-2*log (r x)) = gramWeight r x := by
  unfold gramWeight
  rw [show -2*log (r x) = -(2*log (r x)) by ring,
    exp_neg,show 2*log (r x) = (2:ℕ)*log (r x) by norm_num,exp_nat_mul,exp_log hr,inv_pow]

theorem gram_tilt_gibbs_eq (W r : V I → ℝ)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I))) :
    gibbs (gramTilt W r) = (gibbs W).tilted (fun x => -2*log (r x)) := by
  unfold gibbs gramTilt
  rw [tilted_tilted hZ]
  congr 1
  funext x
  change -(W x+2*log (r x)) = -W x + -2*log (r x)
  ring

theorem gram_weight_integrable (W r : V I → ℝ)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I))) (hrM : Measurable r)
    {ε : ℝ} (hε : 0 < ε) (hB : ∀ x, ε ≤ r x) :
    Integrable (gramWeight r) (gibbs W) ∧ 0 < ∫ x, gramWeight r x ∂gibbs W := by
  have : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hZ
  have hM : Measurable (gramWeight r) := hrM.inv.pow_const 2
  have hBound (x : V I) : ‖gramWeight r x‖ ≤ ε⁻¹^2 := by
    unfold gramWeight
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hε.trans_le (hB x)).le) (inv_anti₀ hε (hB x)) 2
  have hI : Integrable (gramWeight r) (gibbs W) :=
    Integrable.of_bound hM.aestronglyMeasurable (ε⁻¹^2) (ae_of_all _ hBound)
  have hE : (fun x => exp (-2*log (r x))) = gramWeight r :=
    funext fun x => exp_gram_weight (hε.trans_le (hB x))
  have hG : Integrable (fun x => exp (-2*log (r x))) (gibbs W) := by simpa only [hE] using hI
  refine ⟨hI,?_⟩
  have := integral_exp_pos hG
  simpa only [hE] using this

theorem gram_reweighted_exact (W r g : V I → ℝ)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I))) (hrM : Measurable r)
    {ε : ℝ} (hε : 0 < ε) (hB : ∀ x, ε ≤ r x) :
    (∫ x, gramWeight r x*g x ∂gibbs W) =
      (∫ x, gramWeight r x ∂gibbs W)*(∫ x, g x ∂gibbs (gramTilt W r)) := by
  let v := ∫ x, gramWeight r x ∂gibbs W
  have hv := (gram_weight_integrable W r hZ hrM hε hB).2
  have hE : (fun x => exp (-2*log (r x))) = gramWeight r :=
    funext fun x => exp_gram_weight (hε.trans_le (hB x))
  rw [gram_tilt_gibbs_eq W r hZ,integral_tilted]
  simp only [smul_eq_mul,hE]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change gramWeight r x*g x = v*(exp (-2*log (r x))/v*g x)
    rw [exp_gram_weight (hε.trans_le (hB x))]
    have hv₀ : v ≠ 0 := hv.ne'
    field_simp [hv₀]

end
end ColdStartV13.VisitGramGibbsReweight

open ColdStartV13.VisitGramGibbsReweight
#print axioms gram_weight_integrable
#print axioms gram_reweighted_exact
