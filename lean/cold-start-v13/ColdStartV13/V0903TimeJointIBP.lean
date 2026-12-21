import ColdStartV13.V0903TimePhysicalIBP
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.V0903TimeJointIBP
open MeasureTheory Set
open VisitLengthDensity V0903ActualLengthWindow
noncomputable section

/-- Average the signed time-rate over the *same* finite precision law
and the controller length law. No derivative under a precision
integral, no unpriced derivative in precision, and no boundary terms
at an unachieved sampled length are introduced. -/
theorem actual (d j:ℕ)(ρ:Measure ℝ)[IsFiniteMeasure ρ](D T C:ℝ→ℝ→ℝ)
    (rate:∀ᵐp ∂ρ,ContinuousOn (fun s=>D s p) (Icc lo hi) ∧
      (∀s∈Ioo lo hi,HasDerivAt (fun t=>D t p) ((1/2:ℝ)*T s p+C s p) s) ∧
      IntervalIntegrable (deriv (fun s=>D s p)) volume lo hi)
    (iT:Integrable T.uncurry ((law d j).prod ρ))(iC:Integrable C.uncurry ((law d j).prod ρ))
    (iS:Integrable (fun w:ℝ×ℝ=>densitySlope w.1*D w.1 w.2) ((volume.restrict (Ioc lo hi)).prod ρ)):
    (1/2:ℝ)*(∫s,∫p,T s p ∂ρ ∂law d j)=
       -(∫s in lo..hi,densitySlope s*(∫p,D s p ∂ρ))-(∫s,∫p,C s p ∂ρ ∂law d j) := by
  let S:=fun s p=>densitySlope s*D s p
  have eq:∀ᵐp ∂ρ,(1/2:ℝ)*(∫s,T s p ∂law d j)=
      -(∫s in lo..hi,S s p)-(∫s,C s p ∂law d j):=by
    filter_upwards [rate,iC.prod_left_ae] with p hp ic
    have weighted:Integrable (fun s=>density s*C s p):=by
      change Integrable (fun s=>C s p) (law d j) at ic
      rw [law_eq_density] at ic
      have paid:=(integrable_withDensity_iff_integrable_smul' (μ:=(volume:Measure ℝ)) density_measurable.ennreal_ofReal
        (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).mp ic
      simpa only [ENNReal.toReal_ofReal (density_nonneg _),smul_eq_mul] using paid
    exact V0903TimePhysicalIBP.actual d j (fun s=>D s p) (fun s=>T s p) (fun s=>C s p)
      hp.1 hp.2.1 hp.2.2 weighted.intervalIntegrable
  have xS:Integrable (fun p=>∫s in lo..hi,S s p) ρ:=by
    simp only [intervalIntegral.integral_of_le lo_lt_hi.le]
    exact iS.integral_prod_right
  have xC:Integrable (fun p=>∫s,C s p ∂law d j) ρ:=iC.integral_prod_right
  rw [integral_integral_swap iT,←integral_const_mul,integral_congr_ae eq,integral_sub (show Integrable (fun p=> -(∫s in lo..hi,S s p)) ρ from xS.neg) xC,
    integral_neg,←integral_integral_swap iC]
  congr 2
  have h:Integrable S.uncurry ((volume.restrict (uIoc lo hi)).prod ρ):=by
    rw [uIoc_of_le lo_lt_hi.le];exact iS
  rw [←intervalIntegral_integral_swap h]
  apply intervalIntegral.integral_congr
  intro s _
  exact integral_const_mul _ _
end
end ColdStartV13.V0903TimeJointIBP
#assert_standard_axioms ColdStartV13.V0903TimeJointIBP.actual
