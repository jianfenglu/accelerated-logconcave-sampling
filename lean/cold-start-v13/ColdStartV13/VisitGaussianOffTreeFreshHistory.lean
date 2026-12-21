import ColdStartV13.VisitGaussianOffTreeMeasurableEnd

namespace ColdStartV13.VisitGaussianOffTreeFreshHistory
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGaussianOffTreeOrbit
noncomputable section

/-- A genuinely joint kernel map with prescribed fixed-history fibers
retains the same history, rather than replacing it by an independent
copy. The true end-clock is an instance, with γ as the fixed output. -/
theorem retain {H Z E:Type*} [MeasurableSpace H] [MeasurableSpace Z] [MeasurableSpace E]
    (μ:Measure H) [IsProbabilityMeasure μ] (Γ:Measure Z) [IsProbabilityMeasure Γ]
    (γ:Measure E) [IsProbabilityMeasure γ] (f:H×Z→E) (hf:Measurable f)
    (hγ:∀h,Γ.map (fun z=>f (h,z))=γ):
    (μ.prod Γ).map (fun p=>(p.1,f p))=μ.prod γ:=by
  let F:=fun p:H×Z=>(p.1,f p)
  have hm:Measurable F:=measurable_fst.prodMk hf
  refine (Measure.prod_eq (μ:=μ) (ν:=γ) ?_).symm
  intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht),Measure.prod_apply ((hs.prod ht).preimage hm)]
  have h: (fun x=>Γ ((Prod.mk x) ⁻¹' (F ⁻¹' (s ×ˢ t))))=s.indicator (fun _=>γ t):=by
    funext x
    by_cases hx:x∈s
    · have he:(Prod.mk x) ⁻¹' (F ⁻¹' (s ×ˢ t))=(fun z=>f (x,z)) ⁻¹' t:=by
        ext z
        simp [F,hx]
      have hsF : Measurable (fun z : Z => f (x,z)) := hf.comp measurable_prodMk_left
      rw [he,indicator_of_mem hx,←Measure.map_apply hsF ht,hγ]
    · have he:(Prod.mk x) ⁻¹' (F ⁻¹' (s ×ˢ t))=∅:=by
        ext z
        simp [F,hx]
      rw [he,measure_empty,indicator_of_notMem hx]
  rw [h,lintegral_indicator hs,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]

variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E

/-- V07.04: the literal end spare is independent of the entering
history, on the actual fresh two-port product rather than a new copy
of the whole coupled traversal. All stored radii and speeds are allowed. -/
theorem actual {H:Type*} [MeasurableSpace H] (μ:Measure H) [IsProbabilityMeasure μ]
    (C:Data d) {r R δ:ℝ} (hr:0<r) (hr1:r≤1) (hR:0<R) (hR1:R≤1/2) (hδ:0<δ)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r R δ A φ Ψ)
    (x:H→E) (hx:Measurable x):
    let γ:=stdGaussian E
    (μ.prod (γ.prod γ)).map (fun p:H×Z=>(p.1,(Ψ (x p.1) 1 p.2).2))=μ.prod γ:=by
  intro γ
  let f:=fun p:H×Z=>(Ψ (x p.1) 1 p.2).2
  have hf:Measurable f:=
    (VisitGaussianOffTreeMeasurableEnd.measurable_end C hr hr1 hR hR1 hδ A φ Ψ HG).comp
      ((hx.comp measurable_fst).prodMk measurable_snd)
  apply retain μ (γ.prod γ) γ f hf
  intro h
  have hP:=((HG.2.2.2 (x h)).2 1 (by norm_num)).1
  exact (measurePreserving_snd.comp hP).map_eq
end
end ColdStartV13.VisitGaussianOffTreeFreshHistory
#print axioms ColdStartV13.VisitGaussianOffTreeFreshHistory.actual
