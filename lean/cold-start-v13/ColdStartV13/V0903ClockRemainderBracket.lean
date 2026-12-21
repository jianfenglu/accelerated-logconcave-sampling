import ColdStartV13.VisitBracketProbability
import ColdStartV13.VisitTerminalBracketEndpointBudget
import ColdStartV13.StandardAxiomAudit

/-! Translate the genuine upper remainder array costs at p+2, using
only the manuscript's *local* crude cap through the upper endpoint+2.
In particular the argument does not assume conditional bounds globally. -/
namespace ColdStartV13.V0903ClockRemainderBracket
open Set Real MeasureTheory
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal
noncomputable section

theorem shift (L:ℝ)(hL:1≤L){S:ℝ}(hS:0≤S)(f:ℝ→ℝ)(mf:Measurable f)(nf:∀p,0≤f p)
    (cap:∀p∈Icc 10 (endPoint L+2),f p≤(2:ℝ)^(20*L)*S)
    (G:ℝ→ℝ≥0∞)(bound:∀p∈Ioc 10 (endPoint L),G p≤ENNReal.ofReal (60*f (p+2))):
    (∫⁻p,G p ∂bracketMeasure L)≤
      ENNReal.ofReal (60*exp 2*((∫p,f p ∂bracketMeasure L)+(2:ℝ)^(-4*L)*S)):=by
  let P:=bracketMeasure L
  let :IsProbabilityMeasure P:=VisitBracketProbability.bracket_probability hL
  let K:=(2:ℝ)^(20*L)*S
  let I:=Icc (10:ℝ) (endPoint L+2)
  let F:=I.indicator f
  let T:=fun x:ℝ=>x+2
  have hK:0≤K:=by positivity
  have hP:∀ᵐ p ∂P,p∈Ioc (10:ℝ) (endPoint L):=by
    dsimp only [P,bracketMeasure]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have mF:Measurable F:=mf.indicator measurableSet_Icc
  have nF(p:ℝ):0≤F p:=indicator_nonneg (fun z _=>nf z) _
  have bF(p:ℝ):F p≤K:=by
    by_cases h:p∈I
    · rw [show F p=f p from indicator_of_mem h f];exact cap p h
    · rw [show F p=0 from indicator_of_notMem h f];exact hK
  have aeF:F=ᵐ[P] f:=hP.mono (fun p hp=>indicator_of_mem (show p∈I from ⟨hp.1.le,by linarith only [hp.2]⟩) f)
  have aeT:∀ᵐp ∂P,F (T p)=f (p+2):=hP.mono (fun p hp=>
    indicator_of_mem (show p+2∈I from ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) f)
  have hu:=VisitTerminalBracketEndpointBudget.upper_shift hL hS F mF nF bF
  change (∫p,F (T p) ∂P)≤exp 2*((∫p,F p ∂P)+(2:ℝ)^(-4*L)*S) at hu
  rw [integral_congr_ae aeF] at hu
  have it:Integrable (F ∘ T) P:=Integrable.of_bound
    (mF.comp (measurable_id.add_const 2)).aestronglyMeasurable K <|
    ae_of_all _ (fun p=>by change ‖F (T p)‖≤K;rw [Real.norm_of_nonneg (nF _)];exact bF _)
  calc
    _ ≤ ∫⁻p,ENNReal.ofReal (60*F (T p)) ∂P:=by
      apply lintegral_mono_ae
      filter_upwards [hP,aeT] with p hp he
      rw [he];exact bound p hp
    _ = ENNReal.ofReal (60*(∫p,F (T p) ∂P)):=by
      change (∫⁻p,ENNReal.ofReal (60*(F ∘ T) p) ∂P)=ENNReal.ofReal (60*(∫p,(F ∘ T) p ∂P))
      rw [←ofReal_integral_eq_lintegral_ofReal (it.const_mul 60)
        (ae_of_all _ (fun p=>mul_nonneg (by norm_num) (nF (T p)))),integral_const_mul]
    _ ≤ _:=ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans_eq (by ring))

/-- Replace the true Borel conditional costs by the Ω upper bill without
requiring the precision-indexed smooth likelihood witnesses to be jointly
measurable. Lower integration monotonicity suffices. -/
theorem dominated (L:ℝ)(hL:1≤L){S:ℝ}(hS:0≤S)(f:ℝ→ℝ)(mf:Measurable f)(nf:∀p,0≤f p)
    (Ω:ℝ→ℝ≥0∞)(point:∀p∈Icc 10 (endPoint L+2),ENNReal.ofReal (f p)≤Ω p)
    (cap:∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S))
    (G:ℝ→ℝ≥0∞)(bound:∀p∈Ioc 10 (endPoint L),G p≤ENNReal.ofReal (60*f (p+2))):
    (∫⁻p,G p ∂bracketMeasure L)≤ENNReal.ofReal (60*exp 2)*
      ((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S)):=by
  let P:=bracketMeasure L
  let :IsProbabilityMeasure P:=VisitBracketProbability.bracket_probability hL
  let K:=(2:ℝ)^(20*L)*S
  have nk:0≤K:=by dsimp only [K];positivity
  have bf(p:ℝ)(hp:p∈Icc 10 (endPoint L+2)):f p≤K:=
    (ENNReal.ofReal_le_ofReal_iff nk).1 ((point p hp).trans (cap p hp))
  have hP:∀ᵐ p ∂P,p∈Icc (10:ℝ) (endPoint L+2):=by
    have hs:∀ᵐ p ∂P,p∈Ioc (10:ℝ) (endPoint L):=by
      dsimp only [P,bracketMeasure]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    exact hs.mono (fun p hp=>⟨hp.1.le,by linarith only [hp.2]⟩)
  have it:Integrable f P:=Integrable.of_bound mf.aestronglyMeasurable K
    (hP.mono (fun p hp=>by rw [Real.norm_of_nonneg (nf p)];exact bf p hp))
  have mean:ENNReal.ofReal (∫p,f p ∂P)≤∫⁻p,Ω p ∂P:=
    (ofReal_integral_eq_lintegral_ofReal it (ae_of_all _ nf)).le.trans
      (lintegral_mono_ae (hP.mono (fun p hp=>point p hp)))
  refine (shift L hL hS f mf nf bf G bound).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤60*exp 2),
    ENNReal.ofReal_add (integral_nonneg nf) (by positivity)]
  gcongr

end
end ColdStartV13.V0903ClockRemainderBracket
#assert_standard_axioms ColdStartV13.V0903ClockRemainderBracket.shift

#assert_standard_axioms ColdStartV13.V0903ClockRemainderBracket.dominated
