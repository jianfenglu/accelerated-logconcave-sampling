import ColdStartV13.VisitCoefficientReadJets
import ColdStartV13.VisitFullMomentumHeatScore
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import ColdStartV13.StandardAxiomAudit

/-! The seed has identically zero momentum jets at every legitimate gain;
the exceptional position set is fixed independently of gain and velocity. -/
namespace ColdStartV13.V0106SeedMarks
open MeasureTheory ProbabilityTheory ColdStartV13.VisitArrayConditioning
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitCoefficientReadJets
open private standard_ell_zero from ColdStartV13.VisitFullMomentumHeatScore
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

theorem standard (b : ℝ) (hb : b^2<1) :
    (z (d:=d) γ b=0) ∧ (Q (d:=d) γ b=0) := by
  have h : ell γ b=(0 : X→ℝ) := funext (standard_ell_zero hb)
  have hz : z (d:=d) γ b=0 := by
    funext x
    simp [z,h]
  exact ⟨hz,by
    funext x
    simp [Q,hz]
    change b⁻¹ • (0 : X→L[ℝ]X)=0
    exact _root_.smul_zero (M:=ℝ) (A:=X→L[ℝ]X) b⁻¹⟩

theorem entrance (ν : Measure X) [IsProbabilityMeasure ν] :
    ∀ᵐx ∂ν, ∀ b : ℝ, b^2<1 →
      z ((ν.prod γ).condKernel x) b=0 ∧ Q ((ν.prod γ).condKernel x) b=0 := by
  let K := Kernel.const X γ
  have he : ν.prod γ=(ν.prod γ).fst⊗ₘK := by rw [Measure.fst_prod,Measure.compProd_const]
  have h := eq_condKernel_of_measure_eq_compProd K he
  rw [Measure.fst_prod] at h
  filter_upwards [h] with x hx
  intro b hb
  have hx' : (ν.prod γ).condKernel x=γ := hx.symm
  rw [hx']
  exact standard b hb

end
end ColdStartV13.V0106SeedMarks
#assert_standard_axioms ColdStartV13.V0106SeedMarks.entrance

#assert_standard_axioms ColdStartV13.V0106SeedMarks.standard
#print axioms ColdStartV13.V0106SeedMarks.standard
