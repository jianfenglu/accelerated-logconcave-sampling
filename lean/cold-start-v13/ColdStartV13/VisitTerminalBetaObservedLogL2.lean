import ColdStartV13.VisitTerminalBetaGaussianDominatedPolynomialL2
import ColdStartV13.VisitTerminalBetaLogEnvelope

namespace ColdStartV13.VisitTerminalBetaObservedLogL2
open Real MeasureTheory
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The actual normalized physical likelihood relative to its
stationary Gaussian/Gibbs reference is in L² on the moving physical
law itself. The input envelopes are the already proved two-sided
Haar densities, with the unchanged side, not conditional ratios. -/
theorem actual (m : Measure E) (hm : HasGaussianMass m) (f g : E→ℝ)
    (hf : Continuous f) (hg : Continuous g)
    {L U a b Lg Ug ag bg : ℝ}
    (hL : 0<L) (hU : 0<U) (ha : 0<a) (hb : 0<b)
    (hLg : 0<Lg) (hUg : 0<Ug) (hag : 0<ag) (hbg : 0<bg)
    (hF : ∀x,L*exp (-b*‖x‖^2)≤f x ∧ f x≤U*exp (-a*‖x‖^2))
    (hG : ∀x,Lg*exp (-bg*‖x‖^2)≤g x ∧ g x≤Ug*exp (-ag*‖x‖^2)) :
    MemLp (logRatio f g) 2 (densityLaw m f) := by
  have hpF (x : E) : 0<f x := (mul_pos hL (exp_pos _)).trans_le (hF x).1
  have hpG (x : E) : 0<g x := (mul_pos hLg (exp_pos _)).trans_le (hG x).1
  have hc : Continuous (logRatio f g) :=
    (hf.log (fun x=>(hpF x).ne')).sub (hg.log (fun x=>(hpG x).ne'))
  let C := |log L|+|log U|+|log Lg|+|log Ug|
  let Q := b+a+bg+ag
  have hC : 0≤C := by dsimp [C]; positivity
  have hQ : 0≤Q := by dsimp [Q]; positivity
  refine VisitTerminalBetaGaussianDominatedPolynomialL2.actual m hm f
    hf.measurable (fun x=>(hpF x).le) hU ha (fun x=>(hF x).2) (logRatio f g) 2
    (K:=C+Q) (add_nonneg hC hQ) hc.aestronglyMeasurable hc.aestronglyMeasurable ?_
  intro x
  have h := VisitTerminalBetaLogEnvelope.ratio hL hU hLg hUg hb.le ha.le hbg.le hag.le
      (hpF x) (hpG x) (hF x).1 (hF x).2 (hG x).1 (hG x).2
  rw [Real.norm_eq_abs]
  change |log (f x)-log (g x)|≤_
  refine h.trans ?_
  change C+Q*‖x‖^2≤(C+Q)*(1+‖x‖)^2
  have h1 : (1:ℝ)≤(1+‖x‖)^2 := by nlinarith only [norm_nonneg x,sq_nonneg ‖x‖]
  have h2 : ‖x‖^2≤(1+‖x‖)^2 := by nlinarith only [norm_nonneg x]
  calc
    _ ≤ C*(1+‖x‖)^2+Q*(1+‖x‖)^2 := by
      simpa only [mul_one] using add_le_add
        (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hQ)
    _ = _ := by ring

end
end ColdStartV13.VisitTerminalBetaObservedLogL2
#print axioms ColdStartV13.VisitTerminalBetaObservedLogL2.actual
