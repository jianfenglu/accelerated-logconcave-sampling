import ColdStartV13.VisitLengthDensity
import ColdStartV13.VisitLengthEnds
import ColdStartV13.V0903QuantitativeLengthDominance
import ColdStartV13.StandardAxiomAudit

/-! Every length in the actual open support has a concrete two-normal input.
Neither selection of a smooth density in s nor a measurable image of an
arbitrary predicate is used to transfer pointwise prices to this support. -/
namespace ColdStartV13.V0903QuantitativeLengthRealize
open Real Set MeasureTheory
open VisitOuterArithmetic (sampleLength)
open VisitLengthDensity (hi lo law density density_measurable law_eq_density)
open VisitLengthEnds (absSlope absSlope_measurable)
open V0903QuantitativeLengthDominance (slope)
open scoped ENNReal
noncomputable section

theorem realize {s:ℝ}(hs:s∈Ioo lo hi):∃g:ℝ,sampleLength (1/16) g 0=s:=by
  let u:=32*s-1
  have lo':(1:ℝ)/32<s:=hs.1
  have hi':s<(1:ℝ)/16:=hs.2
  have u0:0≤u:=by dsimp [u];linarith
  have u1:u<1:=by dsimp [u];linarith
  have den:0<1-u^2:=by nlinarith [mul_pos (sub_pos.mpr u1) (show 0<1+u by linarith)]
  let e:=u^2/(1-u^2)
  have e0:0≤e:=div_nonneg (sq_nonneg _) den.le
  have frac:e/(1+e)=u^2:=by
    apply (div_eq_iff (show 1+e≠0 by linarith)).2
    dsimp [e]
    field_simp [den.ne']
    ring
  refine ⟨sqrt (2*e),?_⟩
  unfold sampleLength
  rw [Real.sq_sqrt (by positivity : 0≤2*e)]
  rw [show (2*e+(0:ℝ)^2)/2=e by ring]
  change 1/16/2*(1+sqrt (e/(1+e)))=s
  rw [frac,Real.sqrt_sq u0]
  dsimp [u];ring

theorem support (d t:ℕ):∀ᵐs ∂(law d t+slope),s∈Ioo lo hi:=by
  rw [ae_add_measure_iff]
  constructor
  · rw [law_eq_density,ae_withDensity_iff density_measurable.ennreal_ofReal]
    exact ae_of_all _ (fun x h => by
      by_contra hx
      simp [density,hx] at h)
  · change ∀ᵐs ∂V0903QuantitativeLengthDominance.base.withDensity (fun r=>ENNReal.ofReal (absSlope r)),s∈Ioo lo hi
    rw [ae_withDensity_iff absSlope_measurable.ennreal_ofReal]
    exact ae_of_all _ (fun x h => by
      by_contra hx
      simp [absSlope,hx] at h)

end
end ColdStartV13.V0903QuantitativeLengthRealize
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthRealize.realize
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthRealize.support
