import ColdStartV13.QuadraticDualityBridge

namespace ColdStartV13.VisitGaussianV0704Step80TransportTest
open ColdStartV13.TransportFromLSI ColdStartV13.QuadraticDualityBridge
open MeasureTheory
open scoped BoundedContinuousFunction NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [SecondCountableTopology E] in
private theorem integrable_bounded (p : Measure E) [IsProbabilityMeasure p] (f : E→ᵇℝ) :
    Integrable f p :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x=>f.norm_coe_le_norm x)

/-- Bounded Lipschitz tests can use the true primal quadratic
transport bound without selecting any conditional optimal plan.
The positive-root case is the only nontrivial one along a posterior
coupling of two different entering centers. -/
theorem one_sided (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (f : E→ᵇℝ) {L : ℝ≥0} (hL : 0<L) (hF : LipschitzWith L f) {r : ℝ} (hr : 0<r)
    (h : primalHalfW2Sq p q≤ENNReal.ofReal (r^2/2)) :
    (∫ x,f x ∂p)-(∫ x,f x ∂q)≤(L:ℝ)*r := by
  let c₀ := r/(L:ℝ)
  let b := r^2/2
  let u : E→ᵇℝ:=c₀ • f
  let v : E→ᵇℝ:=u-BoundedContinuousFunction.const E b
  have hL' : 0<(L:ℝ) := by exact_mod_cast hL
  have hc₀ : 0<c₀ := div_pos hr hL'
  have hEq : c₀*(L:ℝ)=r := div_mul_cancel₀ _ hL'.ne'
  have hAdm : AdmissiblePair u v := by
    intro x y
    have H : |f x-f y|≤(L:ℝ)*‖x-y‖ := by
      simpa only [Real.norm_eq_abs] using hF.norm_sub_le x y
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self (f x-f y)).trans H) hc₀.le
    have hx : c₀*(L:ℝ)*‖x-y‖=r*‖x-y‖ := by rw [hEq]
    change c₀*f x-b-c₀*f y≤‖x-y‖^2/2
    unfold b
    calc
      _ ≤ r*‖x-y‖-r^2/2 := by nlinarith only [hh,hx]
      _ ≤ _ := by nlinarith only [sq_nonneg (‖x-y‖-r)]
  have hD : ENNReal.ofReal ((∫ x,v x ∂p)-∫ x,u x ∂q)≤dualHalfW2Sq p q :=
    le_iSup (fun z : {z : (E→ᵇℝ)×(E→ᵇℝ) // AdmissiblePair z.1 z.2} =>
      ENNReal.ofReal ((∫ x,z.1.2 x ∂p)-∫ x,z.1.1 x ∂q)) ⟨(u,v),hAdm⟩
  have hR := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤r^2/2)).mp
    (hD.trans ((dualHalfW2Sq_le_primalHalfW2Sq p q).trans h))
  have hi (μ : Measure E) [IsProbabilityMeasure μ] :
      (∫ x,u x ∂μ)=c₀*(∫ x,f x ∂μ) := integral_const_mul _ _
  have hv : (∫ x,v x ∂p)=(∫ x,u x ∂p)-b := by
    change (∫ x,u x-b ∂p)=_
    rw [integral_sub (integrable_bounded p u) (integrable_const b),integral_const,probReal_univ,one_smul]
  rw [hv,hi p,hi q] at hR
  have lead : c₀*((∫ x,f x ∂p)-(∫x,f x ∂q))≤c₀*((L:ℝ)*r) := by
    unfold b at hR
    calc
      _ = c₀*(∫ x,f x ∂p)-c₀*(∫ x,f x ∂q) := by ring
      _ ≤ r^2/2+r^2/2 := by linarith only [hR]
      _ = _ := by rw [←mul_assoc,hEq];ring
  exact le_of_mul_le_mul_left lead hc₀

theorem absolute (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (f : E→ᵇℝ) {L : ℝ≥0} (hL : 0<L) (hF : LipschitzWith L f) {r : ℝ} (hr : 0<r)
    (h : primalHalfW2Sq p q≤ENNReal.ofReal (r^2/2)) :
    |(∫ x,f x ∂p)-(∫ x,f x ∂q)|≤(L:ℝ)*r := by
  have ha := one_sided p q f hL hF hr h
  have hb := one_sided p q (-f) hL hF.neg hr h
  change (∫ x,-f x ∂p)-(∫ x,-f x ∂q)≤_ at hb
  rw [integral_neg,integral_neg] at hb
  exact abs_le.mpr ⟨by linarith only [hb],ha⟩

end
end ColdStartV13.VisitGaussianV0704Step80TransportTest
#print axioms ColdStartV13.VisitGaussianV0704Step80TransportTest.absolute
