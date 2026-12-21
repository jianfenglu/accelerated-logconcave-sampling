import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTerminalCompactRetainedJets
import ColdStartV13.VisitMomentumRegression
import ColdStartV13.VisitTerminalWindowAnalyticPredecessors

/-! The same normalized spare law as the auxiliary gain: uniform
analytic jets are obtained on an actual bounded precision window,
with lower variance at least 1/(2*v), never with clipped hidden data
or the terminal scaledGain formula. -/
namespace ColdStartV13.V0808GainAbsoluteWindowJets
open Set Real MeasureTheory ContinuousLinearMap
open VisitMomentumRegression (absoluteGain)
open VisitSparePrecisionSpeed (spare_observation_bounds)
open VisitTerminalActualCompactGain (chart safeStd safePos)
open VisitTerminalSignedNativeNumerator (Relative)
open VisitFiniteGaussianProjection (TameRatio)
open scoped ContDiff
noncomputable section
variable {X V G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

omit [MeasurableSpace V] [BorelSpace V] in
/-- Exact common Gaussian and jet envelope; parameter q is not a
spatial derivative and the family T is the genuine inverse read. -/
theorem pull (C : X×V→L[ℝ]G) {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (ha : 10≤a) (hav : a≤v) (f : (X×V)×G→ℝ)
    (hT : TameRatio f 1) (hF : ContDiff ℝ ∞ f) (hFR : Relative f f) :
    let T := fun q=>(chart C (absoluteGain c q)).symm
    let g := fun q x=>f (T q x)
    (∃B L κ b : ℝ,0<B ∧ 0<L ∧ 0<κ ∧ 0<b ∧
        (∀q∈Icc a v,∀z,g q z≤B*exp (-κ*‖z‖^2)) ∧
        (∀q∈Icc a v,∀z,L*exp (-b*‖z‖^2)≤g q z)) ∧
    (∀j : ℕ,∃D≥0,∃k : ℕ,∀q∈Icc a v,∀z,
       ‖iteratedFDeriv ℝ j (g q) z‖≤D*(1+‖z‖)^k*g q z) := by
  intro T g
  let δ := √(1/(2*v))
  have hv : 0<v := by linarith
  have hδ : 0<δ := sqrt_pos.mpr (div_pos zero_lt_one (by positivity))
  have hGain (q : ℝ) (hq : q∈Icc a v) :
      (1/2≤absoluteGain c q ∧ absoluteGain c q≤1) ∧
      1/(2*q)≤1-(absoluteGain c q)^2 := by
    have h := spare_observation_bounds hc hc' (ha.trans hq.1)
    exact ⟨h.1,h.2.2.1⟩
  have hStd (q : ℝ) (hq : q∈Icc a v) :
      δ≤safeStd (absoluteGain c q) ∧ safeStd (absoluteGain c q)≤1 := by
    have hh := hGain q hq
    have hp : 0<q := by linarith [hq.1]
    have hn : 0<1-(absoluteGain c q)^2 := (div_pos zero_lt_one (by positivity)).trans_le hh.2
    rw [show safeStd (absoluteGain c q)=√(1-(absoluteGain c q)^2) by
      simp [safeStd,show (absoluteGain c q)^2<1 by linarith]]
    exact ⟨sqrt_le_sqrt ((div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*q)
      (mul_le_mul_of_nonneg_left hq.2 (by norm_num : 0≤(2:ℝ)))).trans hh.2),
      by simpa only [sqrt_one] using (sqrt_le_sqrt
        (show 1-(absoluteGain c q)^2≤1 by linarith [sq_nonneg (absoluteGain c q)]))⟩
  have hDir (q : ℝ) (hq : q∈Icc a v) : ‖absoluteGain c q • C‖≤‖C‖ := by
    refine (ContinuousLinearMap.opNorm_smul_le (absoluteGain c q) C).trans ?_
    rw [Real.norm_of_nonneg (show 0 ≤ absoluteGain c q by linarith only [(hGain q hq).1.1])]
    exact mul_le_of_le_one_left (norm_nonneg C) (hGain q hq).1.2
  have hChart (q : ℝ) (_hq : q∈Icc a v) :=
    VisitTerminalPhysicalObservationChartBounds.actual (absoluteGain c q • C) (safePos (absoluteGain c q))
  exact VisitTerminalUniformAffineEnvelope.pull (Icc a v) T
    (P:=1+δ⁻¹*(1+‖C‖)) (R:=2+‖C‖)
    (le_add_of_nonneg_right (by positivity)) (by linarith [norm_nonneg C])
    (fun q hq=>(hChart q hq).2.trans (by
      have hC : 1+‖absoluteGain c q • C‖≤1+‖C‖ := by linarith only [hDir q hq]
      have hm := mul_le_mul (inv_anti₀ hδ (hStd q hq).1) hC
        (by positivity : 0≤1+‖absoluteGain c q • C‖) (inv_nonneg.mpr hδ.le)
      linarith only [hm]))
    (fun q hq=>(hChart q hq).1.trans (by linarith [hDir q hq,(hStd q hq).2]))
    f hT f hF hFR

/-- Uniform log-jet bounds on the actual canonical observed mass, with
the exact Gaussian read. The hypotheses are source-density smoothness
and derivative ratios, not a hidden p-uniform jet condition. -/
theorem mass (C : X×V→L[ℝ]G) {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (ha : 10≤a) (hav : a≤v) (f : (X×V)×G→ℝ)
    (hT : TameRatio f 1) (hF : ContDiff ℝ ∞ f) (hFR : Relative f f) :
    let T := fun q=>(chart C (absoluteGain c q)).symm
    let m := fun q (y : X×G)=>∫w : V,f (T q (y,w))
    (∀q∈Icc a v,∀y,0<m q y) ∧
    (∀q∈Icc a v,ContDiff ℝ ∞ (m q)) ∧
    (∀j : ℕ,∃D≥0,∃k : ℕ,∀q∈Icc a v,∀y,
      ‖iteratedFDeriv ℝ (j+1) (log ∘ m q) y‖≤D*(1+‖y‖)^k) := by
  intro T m
  let g := fun q z=>f (T q z)
  have hg (q : ℝ) : ContDiff ℝ ∞ (g q) := hF.comp (T q).contDiff
  obtain ⟨⟨B,L,κ,b,hB,hL,hκ,hb,hU,hLo⟩,hJ⟩ := pull C hc hc' ha hav f hT hF hFR
  choose D hD k hK using hJ
  obtain ⟨hP,hs,hBound⟩ := VisitTerminalUniformMarginal.signedJets g g hav hB hL hκ hb
    (fun q _=>hg q) (fun q _=>hg q) hU hLo k (fun j=>⟨D j,hD j,hK j⟩)
  exact ⟨hP,hs,VisitTerminalUniformLogQuotient.log_ratio (Icc a v) m hs hP k hBound⟩

end
end ColdStartV13.V0808GainAbsoluteWindowJets
#assert_standard_axioms ColdStartV13.V0808GainAbsoluteWindowJets.pull
#assert_standard_axioms ColdStartV13.V0808GainAbsoluteWindowJets.mass
#print axioms ColdStartV13.V0808GainAbsoluteWindowJets.mass
