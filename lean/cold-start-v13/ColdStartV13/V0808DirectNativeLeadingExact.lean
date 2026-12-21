import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectLeadingSignedL1

/-! The signed leading summand is the literal real quadratic Hessian, not a
positive-part substitute. Positive semidefiniteness comes from the original
path potential at each true clock point. -/
namespace ColdStartV13.V0808DirectNativeLeadingExact
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitActualPathHessianPrice (pathPotential path_potential_regular pathRadius)
open ColdStartV13.VisitTerminalCharts (clip clip_mem)
open ColdStartV13.V0808InitialHEBRootStarTable (V star radius)
open ColdStartV13.V0808DirectNativeKernel (s)
open ColdStartV13.V0808DirectNativeWindow (Tape)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.V0808DirectLeadingSignedL1 (cost reads)
open ColdStartV13.V0808DirectLeadingWindow (written)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def signed (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (a : Tape C) : ℝ :=
  let t := clip (1/2) a.1.1
  let q := reads C Λ ζ a
  s a.1.2*fderiv ℝ (fderiv ℝ (V C t)) (q.1+t • B C.frame t q.1 q.2.1) q.2.2 q.2.2

theorem fidelity (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (a : Tape C) :
    (cost C Λ ζ a).toReal=signed C Λ ζ a := by
  let t := clip (1/2) a.1.1
  let q := reads C Λ ζ a
  have ht : t∈Icc (0:ℝ) (1/2) := clip_mem (by norm_num) _
  have hs : 0≤s a.1.2 := (clip_mem (show (0:ℝ)≤1/16 by norm_num) a.1.2.1.1).1
  let W := pathPotential C.U C.a (C.w t u none).d
  have hWV : W=V C t := by
    change GaussianConvolution.smoothedPotential _ (pathRadius (C.w t u none).d)=_
    rw [radius]; rfl
  have h0 : 0≤fderiv ℝ (fderiv ℝ (V C t)) (q.1+t • B C.frame t q.1 q.2.1) q.2.2 q.2.2 := by
    rw [←hWV]
    exact ((path_potential_regular C.hk C.pars.1 (C.gain ht u none) C.hU C.hsc
      C.hlip C.x₀ C.hmode).2.1 _ _).1
  change (ENNReal.ofReal (s a.1.2)*ENNReal.ofReal _).toReal=s a.1.2*_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal h0]

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H) :
    Integrable (native C Λ ζ (signed C Λ ζ)) (window C step) ∧
      (∫ w,|native C Λ ζ (signed C Λ ζ) w| ∂window C step)≤(written C step u Λ ζ).toReal := by
  have h := (V0808DirectLeadingSignedL1.actual C step u Λ ν hKL ζ).2
  have he : (fun a=>(cost C Λ ζ a).toReal)=signed C Λ ζ := funext (fidelity C u Λ ζ)
  simpa only [he] using h

end
end ColdStartV13.V0808DirectNativeLeadingExact

#assert_standard_axioms ColdStartV13.V0808DirectNativeLeadingExact.fidelity
#print axioms ColdStartV13.V0808DirectNativeLeadingExact.fidelity
#assert_standard_axioms ColdStartV13.V0808DirectNativeLeadingExact.actual
#print axioms ColdStartV13.V0808DirectNativeLeadingExact.actual
