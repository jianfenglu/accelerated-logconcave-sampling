import ColdStartV13.VisitActualGainTimeAbsorb
import ColdStartV13.StandardAxiomAudit

/-! Unchanged scalar absorption conclusion, with the exact all-prefix
FTC identity as its internal input instead of a stronger pointwise
differentiability hypothesis. The original measured clock must independently
supply this identity. Neither quantitative estimate is proved here. -/
namespace ColdStartV13.V0808ActualGainTimePrefix
open Set Filter MeasureTheory
open scoped Interval
open ColdStartV13.Quadrature ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthOmega
open ColdStartV13.VisitPathComparisonScalar ColdStartV13.VisitActualFejerDiscrepancy
open ColdStartV13.VisitControllerWindowFTC
open ColdStartV13.VisitActualGainTimeAbsorb (scale signed_window)
noncomputable section

theorem integrate_prefix (μ:Measure ℝ) [IsFiniteMeasure μ] {t c:ℝ} (ht:t∈Icc (0:ℝ) c)
    (J K E:ℝ→ℝ→ℝ) (J₀:ℝ)
    (hPrefix:∀ᵐ s ∂μ,∀r∈Icc (0:ℝ) c,J r s-J₀=∫ v in (0:ℝ)..r,s*K v s+E v s)
    (hK:Integrable (onPair (fun v s=>s*K v s)) (Window μ c))
    (hE:Integrable (onPair E) (Window μ c)):
    |(∫s,J t s-J₀ ∂μ)-timeAvg μ t (fun v s=>s*K v s)|≤
      timeAvg μ c (fun v s=>|E v s|):=by
  have hK' := restrict_time μ ht _ hK
  have hE' := restrict_time μ ht _ hE
  have hA : Integrable (onPair (fun v s=>|E v s|)) (Window μ c) := hE.abs
  have hA' := restrict_time μ ht _ hA
  have hJ : (fun s=>J t s-J₀)=ᵐ[μ] fun s=>
      (∫ r in (0:ℝ)..t,s*K r s)+(∫ r in (0:ℝ)..t,E r s) := by
    filter_upwards [hPrefix,hK'.1,hE'.1] with s hP hk he
    rw [hP t ht,intervalIntegral.integral_add hk he]
  apply le_trans _ (budget_prefix μ ht _ hA (ae_of_all _ (fun _ _ _=>abs_nonneg _)))
  unfold timeAvg
  rw [integral_congr_ae hJ,integral_add hK'.2 hE'.2,add_sub_cancel_left]
  have hn : |∫ s,(∫ r in (0:ℝ)..t,E r s) ∂μ|≤∫ s,|∫ r in (0:ℝ)..t,E r s| ∂μ :=
    norm_integral_le_integral_norm (μ:=μ) (fun s : ℝ=>∫ r in (0:ℝ)..t,E r s)
  refine hn.trans ?_
  apply integral_mono_ae hE'.2.norm hA'.2
  exact ae_of_all _ (fun _=>intervalIntegral.norm_integral_le_integral_norm ht.1)

set_option maxHeartbeats 700000 in
/-- True-clock and true-length scalar integration after the quantified
gain/time derivative and fresh anchor estimates have been supplied.
Neither D=B+ε nor the curvature supremum comparison is a premise. -/
theorem actual {J:Type*} [Nonempty J] (d step n:ℕ) (hn:0<n)
    (t₀:J→ℝ) (Kpath:J→ℝ→ℝ) (F K E:ℝ→ℝ→ℝ) (Cfull:ℝ→ℝ)
    (C₀ T θ η:ℝ) (hT:0≤T) (hη:0≤η) (hηsmall:3*η≤1/4) (hθ:θ+3*η≤1/2)
    (ht:∀j,t₀ j∈Icc (0:ℝ) (1/2))
    (hPrefix:∀ᵐ s ∂law d step,∀t∈Icc (0:ℝ) (1/2),
      F t s-C₀=∫ r in (0:ℝ)..t,s*K r s+E r s)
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
    integrate_prefix μ h F K E C₀ hPrefix hK hE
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
end ColdStartV13.V0808ActualGainTimePrefix
#assert_standard_axioms ColdStartV13.V0808ActualGainTimePrefix.integrate_prefix
#assert_standard_axioms ColdStartV13.V0808ActualGainTimePrefix.actual
#print axioms ColdStartV13.V0808ActualGainTimePrefix.actual
