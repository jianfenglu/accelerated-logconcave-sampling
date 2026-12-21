import ColdStartV13.V0903TimeTerminalWindow
namespace ColdStartV13.V0903TimeSurvivalReceiver
open Set Real MeasureTheory
open VisitLengthDensity (lo hi law)
open VisitLengthEnds (cutoffConstant tailConstant)
open VisitPrecisionAverage (endPoint)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal
noncomputable section

/-- Terminal time price in terms of the actual two-clock upper envelope,
paid once by survival and once at the finite boundary. Neither the
selected likelihood underlying Ω nor Ω itself must be Borel. -/
theorem actual (d j:ℕ){L:ℝ}(hL:1≤L)(D T:ℝ→ℝ→ℝ)(Ω:ℝ→ℝ→ℝ≥0∞)
    {C R B J:ℝ≥0∞}(c:C≠⊤)(r:R≠⊤)(b:B≠⊤)
    (mD:Measurable (fun w:Ioo lo hi×Ici (10:ℝ)=>D w.1.val w.2.val))
    (mT:Measurable (fun w:Ioo lo hi×Ici (10:ℝ)=>T w.1.val w.2.val))
    (der:∀p,10≤p→ContinuousOn (fun s=>D s p) (Icc lo hi) ∧
      (∀s∈Ioo lo hi,DifferentiableAt ℝ (fun t=>D t p) s) ∧ IntervalIntegrable (deriv (fun s=>D s p)) volume lo hi)
    (rough:∃A,∀s∈Ioo lo hi,(∫⁻p,ENNReal.ofReal |T s p| ∂bracketMeasure L)≤ENNReal.ofReal A)
    (cap:∀s∈Ioo lo hi,∀p∈Ioc 10 (endPoint L),Ω s p≤B)
    (surv:(∫⁻s,∫⁻p,Ω s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d j)≤J)
    (pt:∀s∈Ioo lo hi,
      let U:=C*((∫⁻p,Ω s p ∂bracketMeasure L)+R)
      (∫⁻p,ENNReal.ofReal |D s p| ∂bracketMeasure L)≤U ∧
      (∫⁻p,ENNReal.ofReal |deriv (fun t=>D t p) s-(1/2:ℝ)*T s p| ∂bracketMeasure L)≤U):
    ENNReal.ofReal (∫s,∫p,T s p ∂bracketMeasure L ∂law d j)≤
      2*(ENNReal.ofReal (cutoffConstant L)*(C*(J+R))+
        ENNReal.ofReal (tailConstant L)*((C*(B+R))*ENNReal.ofReal hi)):=by
  let Q:=bracketMeasure L
  let :IsProbabilityMeasure Q:=VisitBracketProbability.bracket_probability hL
  let G:=fun s=>∫⁻p,Ω s (max 10 p) ∂Q
  have same(s):G s=∫⁻p,Ω s p ∂Q:=lintegral_congr_ae ((V0903TimeJointDomain.precision_support L).mono
    (fun p hp=>congrArg (Ω s) (max_eq_right hp.1.le)))
  let U:ℝ→ℝ≥0∞:=(Ioo lo hi).indicator (fun s=>C*(G s+R))
  let N:=C*(B+R)
  have fN:N≠⊤:=ENNReal.mul_ne_top c (ENNReal.add_ne_top.mpr ⟨b,r⟩)
  have uu (s):U s≤C*(G s+R):=by
    by_cases hs:s∈Ioo lo hi
    · exact le_of_eq (indicator_of_mem hs _)
    · rw [show U s=0 from indicator_of_notMem hs _];exact bot_le
  have limit(s)(hs:s∈Ioo (0:ℝ) hi):U s≤ENNReal.ofReal N.toReal:=by
    rw [ENNReal.ofReal_toReal fN]
    by_cases h:s∈Ioo lo hi
    · have g:G s≤B:=by
        rw [same]
        exact (lintegral_mono_ae ((V0903TimeJointDomain.precision_support L).mono (cap s h))).trans (by simp)
      exact (uu s).trans (mul_le_mul_right (add_le_add g le_rfl) C)
    · rw [show U s=0 from indicator_of_notMem h _];exact bot_le
  have use:=V0903TimeTerminalWindow.actual d j hL D T U N.toReal mD mT der limit rough
  have price:=use (fun s hs=>by
    rw [show U s=C*(G s+R) from indicator_of_mem hs _,same]
    exact pt s hs)
  rw [ENNReal.ofReal_toReal fN] at price
  have paid:=ClockSurvivalTablePrice.omega_row_price d j G U C R c (ae_of_all _ uu)
  exact price.trans (mul_le_mul' le_rfl (add_le_add
    (mul_le_mul' le_rfl (paid.trans (mul_le_mul_right (add_le_add surv le_rfl) _))) le_rfl))
/-- Collect the exact three-row Young cost and the two KL boundary prices against
the same nonnegative budget. No use of the large compact integrability bounds. -/
def factor (L t:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (1/2)*(ENNReal.ofReal ((13+3*t)*exp 2)+
    ENNReal.ofReal (2*(1+endPoint L)^2)*(ENNReal.ofReal (1/2)+ENNReal.ofReal (exp 2))+
    1+ENNReal.ofReal (60*exp 2))+ENNReal.ofReal (exp 2)

theorem collect (L t:ℝ)(M e:ℝ≥0∞):
    let J:=M+e
    ENNReal.ofReal (1/2)*(ENNReal.ofReal ((13+3*t)*exp 2)*J+
      (ENNReal.ofReal (2*(1+endPoint L)^2)*(ENNReal.ofReal (1/2)*M+ENNReal.ofReal (exp 2)*J)+e)+
        ENNReal.ofReal (60*exp 2)*J)≤factor L t*J ∧ ENNReal.ofReal (exp 2)*J≤factor L t*J:=by
  intro J
  let a:=ENNReal.ofReal ((13+3*t)*exp 2)
  let b:=ENNReal.ofReal (2*(1+endPoint L)^2)
  let c:=ENNReal.ofReal (1/2:ℝ)
  let d:=ENNReal.ofReal (exp 2)
  let k:=ENNReal.ofReal (60*exp 2)
  change c*(a*J+(b*(c*M+d*J)+e)+k*J)≤(c*(a+b*(c+d)+1+k)+d)*J ∧ d*J≤_
  have hm:M≤J:=le_add_right le_rfl
  have he:e≤J:=le_add_left le_rfl
  constructor
  · calc
      _ ≤ c*(a*J+(b*(c*J+d*J)+J)+k*J):=by gcongr
      _ = (c*(a+b*(c+d)+1+k))*J:=by ring
      _ ≤ _:=mul_le_mul' (le_add_right le_rfl) le_rfl
  · exact mul_le_mul' (le_add_left le_rfl) le_rfl
end
end ColdStartV13.V0903TimeSurvivalReceiver
#assert_standard_axioms ColdStartV13.V0903TimeSurvivalReceiver.actual

#assert_standard_axioms ColdStartV13.V0903TimeSurvivalReceiver.collect
