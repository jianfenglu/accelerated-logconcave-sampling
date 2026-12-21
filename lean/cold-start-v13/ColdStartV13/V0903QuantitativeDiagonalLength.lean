import ColdStartV13.V0903QuantitativeLengthOmegaPaid
import ColdStartV13.V0903QuantitativeLengthCross

/-! The genuinely interpolated signed diagonal gap is integrated at fixed
s with the original probability length law. Only the curvature leg is
Borel; this avoids a spurious joint measurability hypothesis on selected
score densities. The two post-length charges remain separated. -/
namespace ColdStartV13.V0903QuantitativeDiagonalLength
open Set Real MeasureTheory
open VisitLengthDensity (law lo hi)
open VisitLengthEnds (cutoffConstant tailConstant)
open ClockSurvivalTablePrice (survivalMeasure)
open VisitOuterArithmetic (sampleLength)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (endPoint)
open scoped ENNReal
noncomputable section

theorem actual (d t:ℕ){L:ℝ}(hL:1≤L)(Q:ℝ→ℝ→ℝ≥0∞)(K F:ℝ→ℝ≥0∞)(mK:Measurable K)
    {J B M Bk:ℝ≥0∞}{b r e:ℝ}(hb:0≤b)(hr:0<r)(he:0≤e)
    (surv:(∫⁻s,∫⁻p,Q s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d t)≤J)
    (cap:∀s∈Icc (0:ℝ) (1/16),∀p∈Icc 10 (endPoint L+6),Q s p≤B)
    (survK:(∫⁻s,K s ∂survivalMeasure d t)≤4*M)(capK:∀s∈Ioo 0 hi,K s≤Bk)
    (pt:∀g:ℝ,let s:=sampleLength (1/16) g 0
       ∃j:ℝ,0≤j ∧ ENNReal.ofReal j≤(∫⁻p,Q s p ∂bracketMeasure L)+ENNReal.ofReal e ∧
         F s≤ENNReal.ofReal (b*(j+sqrt (j*((K s).toReal+e))))):
    let c:=ENNReal.ofReal (cutoffConstant L)
    let z:=ENNReal.ofReal (tailConstant L)
    let es:=ENNReal.ofReal e
    (∫⁻s,F s ∂law d t)≤
      ENNReal.ofReal (b+8*r*b^2)*(c*(J+es)+z*((B+es)*ENNReal.ofReal hi))+
      ENNReal.ofReal ((32*r)⁻¹)*(c*(4*M)+z*(Bk*ENNReal.ofReal hi)+es):=by
  intro c z es
  let G:=fun s=> (∫⁻p,Q s p ∂bracketMeasure L)+es
  have paid:=V0903QuantitativeLengthOmegaPaid.actual d t hL Q G (C:=1) (R:=es)
    (by simp) surv cap (fun _=>by dsimp only [G];rw [one_mul])
  simp only [one_mul] at paid
  have jbound:(∫⁻s,G s ∂law d t)≤c*(J+es)+z*((B+es)*ENNReal.ofReal hi):=le_self_add.trans paid
  have bk:=V0903QuantitativeLengthDominance.price d t (zero_le_one.trans hL) K Bk capK
  have kbound:(∫⁻s,K s ∂law d t)≤c*(4*M)+z*(Bk*ENNReal.ofReal hi):=
    le_self_add.trans (bk.trans (add_le_add (mul_le_mul_right survK c) le_rfl))
  let k:=fun s:ℝ=>(K s).toReal+e
  have mk:Measurable k:=mK.ennreal_toReal.add measurable_const
  have fin:(∫⁻s,ENNReal.ofReal (k s) ∂law d t)≤c*(4*M)+z*(Bk*ENNReal.ofReal hi)+es:=by
    calc
      _ ≤ ∫⁻s,K s+es ∂law d t := by
        apply lintegral_mono;intro s
        dsimp only [k];rw [ENNReal.ofReal_add ENNReal.toReal_nonneg he]
        exact add_le_add ENNReal.ofReal_toReal_le le_rfl
      _ ≤ _ := by rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one];exact add_le_add kbound le_rfl
  have support:∀ᵐs ∂law d t,s∈Ioo lo hi:=
    (ae_add_measure_iff.mp (V0903QuantitativeLengthRealize.support d t)).1
  have cross:=V0903QuantitativeLengthCross.integrate (law d t) F G k mk.aemeasurable hb hr (by
    filter_upwards [support] with s hs
    obtain ⟨g,hg⟩:=V0903QuantitativeLengthRealize.realize hs
    obtain ⟨j,hj,pj,fj⟩:=pt g
    refine ⟨j,hj,add_nonneg ENNReal.toReal_nonneg he,?_,?_⟩
    · simpa only [hg] using pj
    · simpa only [hg] using fj)
  exact cross.trans (add_le_add (mul_le_mul_right jbound _) (mul_le_mul_right fin _))

end
end ColdStartV13.V0903QuantitativeDiagonalLength
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiagonalLength.actual
