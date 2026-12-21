import ColdStartV13.VisitTerminalBetaLogEnvelope
import ColdStartV13.VisitTerminalBetaKLTangentDomain
import ColdStartV13.RelativeDeBruijn

namespace ColdStartV13.VisitTerminalBetaEntropyAbsoluteDomain
open Real MeasureTheory
open ColdStartV13.RelativeDeBruijn (entropyDensity logRatio)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The absolute density and time-tangent Gaussian envelopes from the
physical marginal imply its actual relative-entropy differentiation
domain. This also certifies finite relative entropy, independently
of the totalization of KL on ENNReal. -/
theorem actual (m : Measure E) (hm : HasGaussianMass m) (f δ : ℝ→E→ℝ) (g : E→ℝ) (D : Set ℝ)
    (hf : ∀t∈D,Continuous (f t)) (hg : Continuous g)
    {L U H a b Lg Ug ag bg : ℝ}
    (hL : 0<L) (hU : 0<U) (hH : 0≤H) (ha : 0<a) (hb : 0<b)
    (hLg : 0<Lg) (hUg : 0<Ug) (hag : 0<ag) (hbg : 0<bg)
    (hF : ∀t∈D,∀ x,L*exp (-b*‖x‖^2)≤f t x ∧ f t x≤U*exp (-a*‖x‖^2) ∧
      ‖δ t x‖≤H*exp (-a*‖x‖^2))
    (hG : ∀x,Lg*exp (-bg*‖x‖^2)≤g x ∧ g x≤Ug*exp (-ag*‖x‖^2)) :
    (∀x,0<g x) ∧ Integrable g m ∧
    (∀t∈D,(∀x,0<f t x) ∧ Integrable (f t) m ∧ Integrable (entropyDensity (f t) g) m) ∧
    ∃ B : E→ℝ,Integrable B m ∧
      ∀ x t,t∈D→‖δ t x*(logRatio (f t) g x)‖≤B x := by
  have hpG (x:E) : 0<g x := (mul_pos hLg (exp_pos _)).trans_le (hG x).1
  have hpF (t : ℝ) (ht : t∈D) (x:E) : 0<f t x :=
    (mul_pos hL (exp_pos _)).trans_le (hF t ht x).1
  have hgI : Integrable g m := ((hm ag hag).const_mul Ug).mono'
    hg.aestronglyMeasurable (ae_of_all _ (fun x=>by rw [norm_of_nonneg (hpG x).le];exact (hG x).2))
  have hfI (t : ℝ) (ht : t∈D) : Integrable (f t) m :=
    ((hm a ha).const_mul U).mono' (hf t ht).aestronglyMeasurable
      (ae_of_all _ (fun x=>by rw [norm_of_nonneg (hpF t ht x).le];exact (hF t ht x).2.1))
  let C := |log L|+|log U|+|log Lg|+|log Ug|
  let Q := a+b+ag+bg
  have hc : 0≤C := by dsimp [C]; positivity
  have hq : 0≤Q := by dsimp [Q]; positivity
  have hLog (t : ℝ) (ht : t∈D) (x:E) :
      ‖logRatio (f t) g x‖≤(C+Q)*(1+‖x‖^2) := by
    rw [Real.norm_eq_abs]
    have h := VisitTerminalBetaLogEnvelope.ratio hL hU hLg hUg hb.le ha.le hbg.le hag.le
      (hpF t ht x) (hpG x) (hF t ht x).1 (hF t ht x).2.1 (hG x).1 (hG x).2
    change |log (f t x)-log (g x)|≤_
    apply h.trans
    change C+(b+a+bg+ag)*‖x‖^2≤_
    have hEq : b+a+bg+ag=Q := by dsimp [Q];ring
    rw [hEq]
    nlinarith only [hq,mul_nonneg hc (sq_nonneg ‖x‖)]
  have hdom (t : ℝ) (ht : t∈D) (x:E) : ‖f t x‖≤U*exp (-a*‖x‖^2) := by
    rw [norm_of_nonneg (hpF t ht x).le]
    exact (hF t ht x).2.1
  obtain ⟨J,hJ,hJ'⟩ := VisitTerminalBetaKLTangentDomain.actual m hm U (C+Q) a hU.le
    (add_nonneg hc hq) ha f (fun t=>logRatio (f t) g) D hdom hLog
  obtain ⟨B,hB,hB'⟩ := VisitTerminalBetaKLTangentDomain.actual m hm H (C+Q) a hH
    (add_nonneg hc hq) ha δ (fun t=>logRatio (f t) g) D
    (fun t ht x=>(hF t ht x).2.2) hLog
  refine ⟨hpG,hgI,?_,B,hB,hB'⟩
  intro t ht
  refine ⟨hpF t ht,hfI t ht,?_⟩
  have hLc : Continuous (logRatio (f t) g) :=
    (((hf t ht).log (fun x=>(hpF t ht x).ne')).sub (hg.log (fun x=>(hpG x).ne')))
  have hProd : Integrable (fun x=>f t x*logRatio (f t) g x) m :=
    hJ.mono' ((hf t ht).mul hLc).aestronglyMeasurable (ae_of_all _ (fun x=>hJ' x t ht))
  exact (hProd.sub (hfI t ht)).add hgI

end
end ColdStartV13.VisitTerminalBetaEntropyAbsoluteDomain
#print axioms ColdStartV13.VisitTerminalBetaEntropyAbsoluteDomain.actual
