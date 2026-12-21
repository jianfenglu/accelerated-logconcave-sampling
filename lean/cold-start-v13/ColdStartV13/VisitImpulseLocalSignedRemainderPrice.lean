import ColdStartV13.VisitImpulseSignedPairBound
import ColdStartV13.VisitImpulseTestIntegrability

/-! Bound the signed original remainder after, not before, moving the
physical current off Rloc. The constants here are purely real algebra,
with one extra half from the original clock. -/
namespace ColdStartV13.VisitImpulseLocalSignedRemainderPrice
open MeasureTheory InnerProductSpace
open scoped ENNReal
noncomputable section

theorem combine {Y E:Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ:Measure Y} {P:Y→ℝ} {A R D Δ:Y→E}
    (hP:Integrable P μ) (hA:MemLp A 2 μ) (hR:MemLp R 2 μ)
    (hD:MemLp D 2 μ) (hΔ:MemLp Δ 2 μ)
    (hS:(∫y,P y ∂μ)= -(∫y,inner ℝ (A y) (R y) ∂μ)) :
    ENNReal.ofReal |∫ y,P y-(1/2:ℝ)*inner ℝ (D y) (Δ y) ∂μ|≤
      ((∫⁻y,ENNReal.ofReal (‖A y‖^2) ∂μ)+(∫⁻y,ENNReal.ofReal (‖R y‖^2) ∂μ))+
      ((∫⁻y,ENNReal.ofReal (‖D y‖^2) ∂μ)+(∫⁻y,ENNReal.ofReal (‖Δ y‖^2) ∂μ)) :=by
  let f:=fun y=>inner ℝ (A y) (R y)
  let g:=fun y=>inner ℝ (D y) (Δ y)
  have hf:Integrable f μ:=VisitImpulseTestIntegrability.pair hA hR
  have hg:Integrable g μ:=VisitImpulseTestIntegrability.pair hD hΔ
  have hmR:AEMeasurable (fun y=>ENNReal.ofReal (‖R y‖^2)) μ:=
    (hR.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hmΔ:AEMeasurable (fun y=>ENNReal.ofReal (‖Δ y‖^2)) μ:=
    (hΔ.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  change ENNReal.ofReal |∫ y,P y-(1/2:ℝ)*g y ∂μ|≤_
  rw [integral_sub hP (hg.const_mul _),integral_const_mul,hS]
  refine (ENNReal.ofReal_le_ofReal (show |-(∫y,f y ∂μ)-(1/2:ℝ)*(∫y,g y ∂μ)|≤
    |∫y,f y ∂μ|+|∫y,g y ∂μ| from ?_)).trans ?_
  · calc
      _≤|-(∫y,f y ∂μ)|+|(1/2:ℝ)*(∫y,g y ∂μ)|:=abs_sub _ _
      _≤_:=by rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith [abs_nonneg (∫y,g y ∂μ)]
  · rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_le_add (VisitImpulseSignedPairBound.integral hf hmR)
      (VisitImpulseSignedPairBound.integral hg hmΔ)

end
end ColdStartV13.VisitImpulseLocalSignedRemainderPrice
#print axioms ColdStartV13.VisitImpulseLocalSignedRemainderPrice.combine
