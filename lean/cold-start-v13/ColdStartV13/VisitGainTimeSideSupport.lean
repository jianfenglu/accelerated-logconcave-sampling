import ColdStartV13.VisitCanonicalObservedSideBundle

/-! Almost-everywhere uniqueness on the actual retained side upgrades
to the entire spare-erased subspace, not the whole ambient array. This
avoids any uncountable intersection of precision-dependent null sets. -/
namespace ColdStartV13.VisitGainTimeSideSupport
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSideGaussianReference ColdStartV13.VisitNativeSideFibres
open ColdStartV13.VisitRetainedDensitySplit ColdStartV13.VisitNativeFibreMass
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitPositiveNormalizedFibre (mass mass_measurable)
noncomputable section
variable {d n : ℕ}

theorem actual (j : Fin n) (f : State d n→ℝ) (hF : Measurable f)
    (hpos : ∀z,0<f z) (ν : Measure (State d n))
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f)))
    (g h : ArraySpace n d→ℝ) (hg : Continuous g) (hh : Continuous h)
    (he : ∀ᵐ a ∂(retainedSwap ν).fst, g a=h a) :
    ∀ a,readBlock j a=0→g a=h a := by
  let V := (volume : Measure (Space d))
  let m := mass V (spareDensity j f)
  have hM : Measurable m := mass_measurable V _ (spareDensity_measurable j f hF)
  have hm (z : State d n) : m z≠0 := by
    have hS : Measurable (fun w : Space d=>spareDensity j f (z,w)) :=
      (spareDensity_measurable j f hF).comp measurable_prodMk_left
    intro hz
    have hzero := (lintegral_eq_zero_iff (μ:=V) hS).1 hz
    obtain ⟨w,hw⟩ := hzero.exists
    exact (ENNReal.ofReal_pos.mpr (div_pos (hpos _) (sideScale_pos z))).ne' hw
  have hswap : (retainedSwap ν).fst=ν.map Prod.snd := by
    unfold retainedSwap Measure.fst
    rw [Measure.map_map measurable_fst MeasurableEquiv.prodComm.measurable]
    rfl
  have he' : ∀ᵐ y : State d n ∂ν,g y.2=h y.2 := by
    rw [hswap] at he
    exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun hg.measurable hh.measurable)).1 he
  have hu : ∀ᵐ y : State d n ∂retainedBase j,g y.2=h y.2 := by
    rw [hν] at he'
    have hA := (ae_withDensity_iff hM).1 he'
    exact hA.mono (fun y hy=>hy (hm y))
  rw [VisitNativeSidePositionMarginal.retained_eq j] at hu
  have hside : ∀ᵐ a ∂baseSide j,g a=h a := (Measure.ae_ae_of_ae_prod hu).exists.choose_spec
  let J := lift (d:=d) (basis j)
  let U := remainder J
  let Γ := stdGaussian (ArraySpace n d)
  let : Γ.IsOpenPosMeasure := by
    change (stdGaussian (ArraySpace n d)).IsOpenPosMeasure
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    have hγ : ∀ᵐ u : ArraySpace n d ∂volume, ENNReal.ofReal (stdDensity u)≠0 :=
      ae_of_all _ (fun u=>(ENNReal.ofReal_pos.2 (stdDensity_pos u)).ne')
    exact (withDensity_absolutelyContinuous' stdDensity_contDiff.continuous.measurable.ennreal_ofReal.aemeasurable hγ).isOpenPosMeasure
  change ∀ᵐ a ∂Γ.map U,g a=h a at hside
  have hp : ∀ᵐ a ∂Γ,g (U a)=h (U a) :=
    (ae_map_iff U.continuous.measurable.aemeasurable (measurableSet_eq_fun hg.measurable hh.measurable)).1 hside
  have hEq : g ∘ U=h ∘ U :=
    Measure.eq_of_ae_eq (μ:=Γ) hp (hg.comp U.continuous) (hh.comp U.continuous)
  intro a ha
  have hU : U a=a := by
    change a-J (J.adjoint a)=a
    have hJa : J.adjoint a=0 := by
      rw [←read_adj] at ha
      exact ha
    rw [hJa,map_zero,sub_zero]
  simpa only [Function.comp_apply,hU] using congrFun hEq a

#print axioms actual
end
end ColdStartV13.VisitGainTimeSideSupport
