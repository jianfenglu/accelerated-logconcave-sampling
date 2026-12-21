import ColdStartV13.V0903QuantitativeLengthRealize
import ColdStartV13.VisitBracketProbability

/-! Transfer the same selected Ω's true survival integral and p★+6
window to the genuine sampled length and absolute slope together.
The selected Ω is not assumed jointly Borel; even the scalar test F
is permitted to be just a dominated extended nonnegative payoff. -/
namespace ColdStartV13.V0903QuantitativeLengthOmegaPaid
open MeasureTheory Set Real
open VisitLengthDensity (lo hi law)
open VisitLengthEnds (cutoffConstant tailConstant)
open ClockSurvivalTablePrice (survivalMeasure)
open V0903QuantitativeLengthDominance (slope)
open VisitOuterArithmetic (sampleLength)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (endPoint)
open scoped ENNReal
noncomputable section

theorem actual (d t:ℕ){L:ℝ}(hL:1≤L)(Q:ℝ→ℝ→ℝ≥0∞)(F:ℝ→ℝ≥0∞)
    {J B C R:ℝ≥0∞}(hC:C≠⊤)
    (surv:(∫⁻s,∫⁻p,Q s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d t)≤J)
    (cap:∀s∈Icc (0:ℝ) (1/16),∀p∈Icc 10 (endPoint L+6),Q s p≤B)
    (point:∀g:ℝ,let s:=sampleLength (1/16) g 0
       F s≤C*((∫⁻p,Q s p ∂bracketMeasure L)+R)):
    (∫⁻s,F s ∂law d t)+(∫⁻s,F s ∂slope)≤
      ENNReal.ofReal (cutoffConstant L)*(C*(J+R))+
        ENNReal.ofReal (tailConstant L)*((C*(B+R))*ENNReal.ofReal hi):=by
  let μ:=bracketMeasure L
  let _ : IsProbabilityMeasure μ:=VisitBracketProbability.bracket_probability hL
  let G:=fun s=>∫⁻p,Q s (max 10 p) ∂μ
  let f:ℝ→ℝ≥0∞:=(Ioo lo hi).indicator F
  have hp:∀ᵐp ∂μ,p∈Ioc (10:ℝ) (endPoint L):=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have pG(s:ℝ):G s=∫⁻p,Q s p ∂μ:=lintegral_congr_ae (hp.mono (fun p w=>congrArg (Q s) (max_eq_right w.1.le)))
  have fg(s:ℝ):f s≤C*(G s+R):=by
    by_cases hs:s∈Ioo lo hi
    · rw [show f s=F s from indicator_of_mem hs _,pG]
      obtain ⟨g,hg⟩:=V0903QuantitativeLengthRealize.realize hs
      simpa only [hg] using point g
    · rw [show f s=0 from indicator_of_notMem hs _];exact bot_le
  have capG(s:ℝ)(hs:s∈Ioo (0:ℝ) hi):G s≤B:=by
    rw [pG]
    apply (lintegral_mono_ae (hp.mono (fun p w=>cap s ⟨hs.1.le,hs.2.le⟩ p ⟨w.1.le,by linarith only [w.2]⟩))).trans
    simp
  have h := V0903QuantitativeLengthDominance.price d t (zero_le_one.trans hL) f (C*(B+R))
    (fun s hs=>(fg s).trans (mul_le_mul_right (add_le_add (capG s hs) le_rfl) C))
  have p := ClockSurvivalTablePrice.omega_row_price d t G f C R hC (ae_of_all _ fg)
  have eq:F=ᵐ[law d t+V0903QuantitativeLengthDominance.slope] f:=(V0903QuantitativeLengthRealize.support d t).mono (fun s hs=>(indicator_of_mem hs F).symm)
  rw [lintegral_congr_ae (ae_add_measure_iff.mp eq).1,lintegral_congr_ae (ae_add_measure_iff.mp eq).2]
  exact h.trans (add_le_add (mul_le_mul_right (p.trans (mul_le_mul_right (add_le_add surv le_rfl) _)) _) le_rfl)


/-- The exact constant from the two genuine KL projection prices; collect
the shared boundary once before length integration. -/
def factor (L:ℝ):ℝ≥0∞:=1+ENNReal.ofReal (2*(1+endPoint L)^2)*(ENNReal.ofReal (1/2)+ENNReal.ofReal (exp 2))

theorem first (d t:ℕ){L:ℝ}(hL:1≤L)(Q:ℝ→ℝ→ℝ≥0∞)(F:ℝ→ℝ≥0∞)
    {J B R:ℝ≥0∞}
    (surv:(∫⁻s,∫⁻p,Q s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d t)≤J)
    (cap:∀s∈Icc (0:ℝ) (1/16),∀p∈Icc 10 (endPoint L+6),Q s p≤B)
    (pt:∀g:ℝ,let s:=sampleLength (1/16) g 0
       let M:=∫⁻p,Q s p ∂bracketMeasure L
       F s≤M+(ENNReal.ofReal (2*(1+endPoint L)^2)*(ENNReal.ofReal (1/2)*M+ENNReal.ofReal (exp 2)*(M+R))+R)):
    (∫⁻s,F s ∂law d t)+(∫⁻s,F s ∂slope)≤
        ENNReal.ofReal (cutoffConstant L)*(factor L*(J+R))+
        ENNReal.ofReal (tailConstant L)*((factor L*(B+R))*ENNReal.ofReal hi):=by
  apply actual d t hL Q F (C:=factor L) (R:=R) (ENNReal.add_ne_top.2 ⟨by simp,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)⟩) surv cap
  intro g s
  let M:=∫⁻p,Q s p ∂bracketMeasure L
  let b:=ENNReal.ofReal (2*(1+endPoint L)^2)
  let c:=ENNReal.ofReal (1/2)
  let e:=ENNReal.ofReal (exp 2)
  apply (pt g).trans
  change M+(b*(c*M+e*(M+R))+R)≤(1+b*(c+e))*(M+R)
  calc
    _ ≤ M+(b*(c*(M+R)+e*(M+R))+R):=by gcongr;exact le_self_add
    _ = _ := by ring

end
end ColdStartV13.V0903QuantitativeLengthOmegaPaid
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthOmegaPaid.actual
#assert_standard_axioms ColdStartV13.V0903QuantitativeLengthOmegaPaid.first
