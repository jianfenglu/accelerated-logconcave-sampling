import ColdStartV13.VisitControllerWindowFTC
import ColdStartV13.VisitActualFejerDiscrepancy
import ColdStartV13.VisitPathAnchorAssembly
import ColdStartV13.VisitPathMainBudget

namespace ColdStartV13.VisitActualGainTimeAbsorb
open Set Filter MeasureTheory
open scoped Interval
open ColdStartV13.Quadrature ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthOmega
open ColdStartV13.VisitPathComparisonScalar ColdStartV13.VisitActualFejerDiscrepancy
open ColdStartV13.VisitControllerWindowFTC
noncomputable section

def scale (n:ℕ):ℝ:=(Real.sqrt (order n:ℝ))⁻¹

theorem mismatch_meas (n:ℕ):Measurable (massMismatch (ν n)):=by
  have hh:Measurable (VisitFejerCumulative.cdf n):=by
    unfold VisitFejerCumulative.cdf
    refine Finset.measurable_fun_sum _ (fun i _=>?_)
    exact measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const
  have he:massMismatch (ν n)=(fun t=>VisitFejerCumulative.cdf n (2*t)/2-t):=by
    funext t
    unfold massMismatch
    rw [cdf_eq]
  rw [he]
  exact ((hh.comp (measurable_const.mul measurable_id)).div_const 2).sub measurable_id

theorem signed_window (d step n:ℕ) (hn:0<n) (F:ℝ→ℝ→ℝ)
    (H:Integrable (onPair F) (Window (law d step) (1/2))):
    Integrable (onPair (fun t s=>s*massMismatch (ν n) t*F t s)) (Window (law d step) (1/2)):=by
  let μ:=law d step
  let I:=Ioc (0:ℝ) (1/2)
  have hw:Measurable (fun z:ℝ×ℝ=>z.1*massMismatch (ν n) z.2):=
    measurable_fst.mul ((mismatch_meas n).comp measurable_snd)
  have hWin:∀ᵐ z ∂Window μ (1/2),z.1∈Icc (0:ℝ) (1/16) ∧ z.2∈I:=by
    change ∀ᵐ z ∂μ.prod (volume.restrict I),z.1∈Icc (0:ℝ) (1/16) ∧ z.2∈I
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Icc).inter
      (measurable_snd measurableSet_Ioc))).2
    filter_upwards [VisitPathLengthFTC.support d step] with s hs
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact ⟨hs,ht⟩
  refine (H.norm.const_mul (scale n/4)).mono' (hw.aestronglyMeasurable.mul H.aestronglyMeasurable) ?_
  filter_upwards [hWin] with z hz
  change ‖(z.1*massMismatch (ν n) z.2)*F z.2 z.1‖≤(scale n/4)*‖F z.2 z.1‖
  rw [norm_mul,Real.norm_eq_abs (z.1*massMismatch (ν n) z.2)]
  exact mul_le_mul_of_nonneg_right (signed_coefficient hn hz.1 ⟨hz.2.1.le,hz.2.2⟩) (norm_nonneg _)

set_option maxHeartbeats 700000 in
/-- True-clock and true-length scalar integration after the quantified
gain/time derivative and fresh anchor estimates have been supplied.
Neither D=B+ε nor the curvature supremum comparison is a premise. -/
theorem actual {J:Type*} [Nonempty J] (d step n:ℕ) (hn:0<n)
    (t₀:J→ℝ) (Kpath:J→ℝ→ℝ) (F K E:ℝ→ℝ→ℝ) (Cfull:ℝ→ℝ)
    (C₀ T θ η:ℝ) (hT:0≤T) (hη:0≤η) (hηsmall:3*η≤1/4) (hθ:θ+3*η≤1/2)
    (ht:∀j,t₀ j∈Icc (0:ℝ) (1/2))
    (h₀:∀ᵐ s ∂law d step,F 0 s=C₀)
    (hcont:∀ᵐ s ∂law d step,ContinuousOn (fun t=>F t s) (Icc (0:ℝ) (1/2)))
    (hclock:∀ᵐ s ∂law d step,∀t∈Ioo (0:ℝ) (1/2),HasDerivAt (fun u=>F u s) (s*K t s+E t s) t)
    (hKpos:∀ᵐ s ∂law d step,∀t∈Icc (0:ℝ) (1/2),0≤s*K t s)
    (hK:Integrable (onPair (fun t s=>s*K t s)) (Window (law d step) (1/2)))
    (hE:Integrable (onPair E) (Window (law d step) (1/2)))
    (hpath:∀j,0≤(t₀ j)^2*omega d step (Kpath j))
    (hsup:BddAbove (range (fun j=>(t₀ j)^2*omega d step (Kpath j))))
    (hGain:let M:=sSup (range (fun j=>(t₀ j)^2*omega d step (Kpath j)))
     ∀j,|(t₀ j)^2*omega d step (Kpath j)-
          t₀ j*(∫s,F (t₀ j) s-C₀ ∂law d step)|≤θ*M+η*T)
    (hfull:|(∫s,Cfull s-C₀ ∂law d step)-(∫s,F (1/2) s-C₀ ∂law d step)|≤η*T)
    (herr:timeAvg (law d step) (1/2) (fun t s=>|E t s|)≤
      η*(T+timeAvg (law d step) (1/2) (fun t s=>s*K t s))):
    let μ:=law d step
    let c:ℝ:=1/2
    let M:=sSup (range (fun j=>(t₀ j)^2*omega d step (Kpath j)))
    let B:=timeAvg μ c (fun t s=>s*K t s)
    let D:=∫s,Cfull s-C₀ ∂μ
    let Q:=timeAvg μ c (fun t s=>s*massMismatch (ν n) t*(s*K t s+E t s))
    M≤B+6*η*T ∧ scale n*D-Q≥scale n*M/2-6*scale n*η*T:=by
  intro μ c M B D Q
  let ε:=D-B
  let F₁:=fun t s=>s*K t s
  let E₁:=fun t s=>|E t s|
  let H:=fun j=>(t₀ j)^2*omega d step (Kpath j)
  have hc:0≤c:=by norm_num [c]
  have hcc:c∈Icc (0:ℝ) c:=⟨hc,le_rfl⟩
  have hα:0≤scale n:=inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hM:0≤M:=(hpath (Classical.choice (inferInstance:Nonempty J))).trans
    (le_csSup hsup ⟨_,rfl⟩)
  have hB:0≤B:=by
    unfold B timeAvg
    apply integral_nonneg_of_ae
    filter_upwards [hKpos] with s hs
    exact intervalIntegral.integral_nonneg hc hs
  have hA:Integrable (onPair E₁) (Window μ c):=hE.abs
  have hinj(t:ℝ)(h:t∈Icc (0:ℝ) c):
      |(∫s,F t s-C₀ ∂μ)-timeAvg μ t F₁|≤timeAvg μ c E₁:=
    integrate μ h F K E C₀ h₀ hcont hclock hK hE
  have hD:|ε|≤η*T+η*(T+B):=by
    have hfull' : |D-(∫s,F c s-C₀ ∂μ)|≤η*T:=hfull
    have htime : |(∫s,F c s-C₀ ∂μ)-B|≤η*(T+B):=(hinj c hcc).trans herr
    calc
      _≤|D-(∫s,F c s-C₀ ∂μ)|+|(∫s,F c s-C₀ ∂μ)-B|:=abs_sub_le _ _ _
      _≤_:=add_le_add hfull' htime
  have hPrice:∀j,H j≤t₀ j*B+(θ*M+3*η*(T+B)):=by
    intro j
    have hJ:=ht j
    have hi:=((le_abs_self _).trans (hinj (t₀ j) hJ)).trans herr
    have hb:=budget_prefix μ hJ F₁ hK hKpos
    have hj:∫s,F (t₀ j) s-C₀ ∂μ≤B+η*(T+B):=by linarith only [hi,hb]
    have hg: H j-t₀ j*(∫s,F (t₀ j) s-C₀ ∂μ)≤θ*M+η*T:=
      (le_abs_self _).trans (hGain j)
    have hh:=mul_le_mul_of_nonneg_left hj hJ.1
    have hp:=mul_le_mul_of_nonneg_right hJ.2 (mul_nonneg hη (add_nonneg hT hB))
    nlinarith only [hg,hh,hp,mul_nonneg hη hT,mul_nonneg hη hB]
  have hPath:M≤B/2+θ*M+(3*η)*(T+B):=
    (VisitPathAnchorAssembly.supremum H t₀ B (θ*M+3*η*(T+B)) (fun j=>⟨(ht j).1,(ht j).2⟩)
      hB hPrice).trans_eq (by ring)
  have hErr:|ε|+timeAvg μ c E₁/4≤(3*η)*(T+B):=by
    linarith only [hD,show timeAvg μ c E₁≤η*(T+B) from herr,mul_nonneg hη hT,mul_nonneg hη hB]
  have hm:=signed_window d step n hn F₁ hK
  have he:=signed_window d step n hn E hE
  have hk':=restrict_time μ hcc F₁ hK
  have hm':=restrict_time μ hcc _ hm
  have he':=restrict_time μ hcc _ he
  have ha':=restrict_time μ hcc E₁ hA
  have hsign:∀ᵐ s ∂μ,∀t∈Icc (0:ℝ) c,|s*massMismatch (ν n) t|≤scale n/4:=by
    filter_upwards [VisitPathLengthFTC.support d step] with s hs
    exact fun t ht=>signed_coefficient hn hs ht
  have Hfinal:=VisitPathMainBudget.consume μ (ν n) c (scale n) K E M T θ (3*η) D ε hc hα hM hT
    (by positivity) hηsmall hθ hsign hKpos hk'.1 hm'.1 he'.1 ha'.1 hk'.2 hm'.2 he'.2 ha'.2
    (by unfold ε B;ring) hPath hErr
  simpa only [Q,show 2*(3*η)*T=6*η*T by ring,
    show 2*scale n*(3*η)*T=6*scale n*η*T by ring] using Hfinal
end
end ColdStartV13.VisitActualGainTimeAbsorb
#print axioms ColdStartV13.VisitActualGainTimeAbsorb.actual
