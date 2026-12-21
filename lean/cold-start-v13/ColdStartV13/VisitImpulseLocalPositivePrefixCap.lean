import ColdStartV13.VisitImpulseLocalSignedClockQuadrature

/-! A positive original clock quadrature preserves a uniform signed
conditional prefix budget on one fixed local source. -/
namespace ColdStartV13.VisitImpulseLocalPositivePrefixCap
open Set Finset MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open scoped ENNReal
noncomputable section
variable {H : Type*} [MeasurableSpace H]

theorem actual (μ:Measure H) [SFinite μ] (p:ℕ) (hp:1≤p) (F:H→ℝ→ℝ)
    (hF:Measurable (Function.uncurry F)) (hI:∀ᵐh ∂μ,IntegrableOn (F h) (Ioc (0:ℝ) 1))
    (K:ℝ≥0∞) (hK:∀t∈Icc (0:ℝ) 1,(∫⁻h,ENNReal.ofReal |F h t| ∂μ)≤K):
    (∫⁻h,∑j:Clock p,ENNReal.ofReal (clenshawCurtis (gridN p) j)*
      ENNReal.ofReal |∫t in Ioc (0:ℝ) (node ((2^p)^2) j),F h t| ∂μ)≤K:=by
  refine (VisitImpulseLocalSignedClockQuadrature.integrated μ p hp F hF hI).trans ?_
  calc
    _≤∫⁻_t in Ioc (0:ℝ) 1,K:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hK t ⟨ht.1.le,ht.2⟩
    _=_:=by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]
      norm_num

end
end ColdStartV13.VisitImpulseLocalPositivePrefixCap
#print axioms ColdStartV13.VisitImpulseLocalPositivePrefixCap.actual
