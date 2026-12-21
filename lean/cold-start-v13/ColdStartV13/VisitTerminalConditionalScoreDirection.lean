import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ColdStartV13.VisitTerminalConditionalScoreDirection
open MeasureTheory Real
noncomputable section

variable {N : Type*} [MeasurableSpace N]

/-- Relative score on the second projection at a fixed retained
(x,O₀): average the original joint relative score, then add the
difference of the two actual conditional means of the reference
force.  The normalizers are those of the same physical fibres. -/
theorem relative_directional (ν : Measure N) (p q : ℝ→N→ℝ) (t : ℝ)
    (dp dq : N→ℝ)
    (hp : ∀ n,0<p t n) (hq : ∀ n,0<q t n)
    (hpM : 0<∫ n,p t n ∂ν) (hqM : 0<∫ n,q t n ∂ν)
    (hP : HasDerivAt (fun s=>∫ n,p s n ∂ν) (∫ n,dp n ∂ν) t)
    (hQ : HasDerivAt (fun s=>∫ n,q s n ∂ν) (∫ n,dq n ∂ν) t)
    (hdp : Integrable dp ν)
    (hcross : Integrable (fun n=>p t n*(dq n/q t n)) ν) :
    HasDerivAt (fun s=>log (∫ n,p s n ∂ν)-log (∫ n,q s n ∂ν))
      ((∫ n,p t n*(dp n/p t n-dq n/q t n) ∂ν)/(∫ n,p t n ∂ν)+
        (∫ n,p t n*(dq n/q t n) ∂ν)/(∫ n,p t n ∂ν)-
        (∫ n,q t n*(dq n/q t n) ∂ν)/(∫ n,q t n ∂ν)) t := by
  have h := (hP.log hpM.ne').sub (hQ.log hqM.ne')
  have hAlg :
      (fun n=>p t n*(dp n/p t n-dq n/q t n))=(fun n=>dp n-p t n*(dq n/q t n)) := by
    funext n
    rw [mul_sub]
    congr 1
    field_simp [(hp n).ne']
  have hQeq : (fun n=>q t n*(dq n/q t n))=dq := by
    funext n
    field_simp [(hq n).ne']
  convert h using 1
  rw [hAlg,hQeq,integral_sub hdp hcross,sub_div]
  ring

#print axioms relative_directional
end
end ColdStartV13.VisitTerminalConditionalScoreDirection
