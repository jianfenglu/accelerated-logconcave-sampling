import ColdStartV13.V0903QuantitativeLengthDominance
import ColdStartV13.V0903QuantitativeProject

/-! True length/slope Young integration: only K, the canonical physical
table curvature, must have a measurable representative. The selected
upper full-tree bill J need not be jointly Borel. Do not use Hölder
on two arbitrary nonmeasurable positive tests. -/
namespace ColdStartV13.V0903QuantitativeLengthCross
open Set Real MeasureTheory
open VisitLengthDensity (law)
open scoped ENNReal
noncomputable section

/-- r is the length comparison factor: scale Young first, and only
then pay the K term, preserving its fraction of the global M. -/
theorem scalar {x y b r:ℝ}(hx:0≤x)(hy:0≤y)(hr:0<r):
    b*(x+sqrt (x*y))≤(b+8*r*b^2)*x+(32*r)⁻¹*y:=by
  have h:=V0903QuantitativeProject.cross hx hy (r*b)
  have e:r*((32*r)⁻¹*y)=y/32:=by field_simp
  apply (mul_le_mul_iff_right₀ hr).mp
  nlinarith only [h,e]

/-- No measurable choice in J is needed. Later choose r so that the
native K survival (≤4M) receives its correct K/32 positive debit. -/
theorem integrate {S:Type*}[MeasurableSpace S](μ:Measure S)(F:S→ℝ≥0∞)
    (J:S→ℝ≥0∞)(K:S→ℝ)(mK:AEMeasurable K μ){b r:ℝ}(hb:0≤b)(hr:0<r)
    (point:∀ᵐ s ∂μ,∃j:ℝ,0≤j ∧ 0≤K s ∧ ENNReal.ofReal j≤J s ∧
       F s≤ENNReal.ofReal (b*(j+sqrt (j*K s)))):
    (∫⁻s,F s ∂μ)≤ENNReal.ofReal (b+8*r*b^2)*(∫⁻s,J s ∂μ)+
      ENNReal.ofReal ((32*r)⁻¹)*(∫⁻s,ENNReal.ofReal (K s) ∂μ):=by
  let c:=ENNReal.ofReal (b+8*r*b^2)
  let t:=ENNReal.ofReal ((32*r)⁻¹)
  have nC:0≤b+8*r*b^2:=by positivity
  have nT:0≤(32*r)⁻¹:=by positivity
  have z:∀ᵐs ∂μ,F s≤c*J s+t*ENNReal.ofReal (K s):=by
    filter_upwards [point] with s hs
    obtain ⟨j,hj,hk,ij,h⟩:=hs
    apply (h.trans (ENNReal.ofReal_le_ofReal (scalar hj hk hr))).trans
    rw [ENNReal.ofReal_add (mul_nonneg nC hj) (mul_nonneg nT hk),ENNReal.ofReal_mul nC,ENNReal.ofReal_mul nT]
    exact add_le_add (mul_le_mul_right ij _) le_rfl
  calc
    _ ≤ ∫⁻s,c*J s+t*ENNReal.ofReal (K s) ∂μ:=lintegral_mono_ae z
    _ = _ := by
      have mk:AEMeasurable (fun s=>t*ENNReal.ofReal (K s)) μ:=aemeasurable_const.mul mK.ennreal_ofReal
      rw [lintegral_add_right' _ mk,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end
end ColdStartV13.V0903QuantitativeLengthCross
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthCross.scalar
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthCross.integrate
