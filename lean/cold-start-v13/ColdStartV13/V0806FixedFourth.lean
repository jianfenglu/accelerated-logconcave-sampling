import ColdStartV13.VisitPostChartAbsoluteCompletion
import ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw
import ColdStartV13.VisitStackAuxiliaryFixedLengthIsometry
import ColdStartV13.V0806NativeFixedLengthDensity
import ColdStartV13.VisitPostChartNative
import ColdStartV13.VisitTerminalSameDensityTame
import ColdStartV13.StandardAxiomAudit

/-! Fourth moment of the absolute full score on the genuine deterministic
fixed-length observed law. The raw law is obtained by the actual compact
keep, not by conditioning on, or replacing with, a sampled length. -/
namespace ColdStartV13.V0806FixedFourth
open Set MeasureTheory ProbabilityTheory Module WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitPostChartFourthTransport (fourth price)
open ColdStartV13.VisitPostChartPhysicalRaw (rawCap)
open ColdStartV13.VisitPostChartObservedPhase (phaseCap)
open ColdStartV13.VisitPostChartWhitening (diagCap cap_pos)
open ColdStartV13.VisitActualSourceScoreFourth (scalarGaussianFourth)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

def Paid (C : Data d) (H : C.H=h+1) (E : S C≃S C) (K : ℕ) : Prop :=
  ∀ (hist : ℕ→ℝ×ℝ) (j : ℕ),
    let Λ := phaseLaw C.frame h (Precision.ξ C.A C.k C.κ) hist j
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h (Precision.ξ C.A C.k C.κ) hist j).1
    ∀ (ζ : Reduction C.p C.H) {s p : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤p →
      ∀ (k : Joint X→ℝ), ContDiff ℝ 2 k → (∀z,0<k z) →
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
        let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
        let g := obs E (raw k b)
        observed Λ ζ s p H E=densityLaw (vol d (M C.p h)) g ∧
          fourth (observed Λ ζ s p H E) g≤ENNReal.ofReal ((2:ℝ)^(C.L*K))

/-- Only bounds on the actual chart used in the observed law. -/
def ChartPrice (C : Data d) (E : S C≃S C) : Prop :=
  ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
    ∃ l J : ℝ, 0≤l ∧ l≤((2:ℝ)^C.L)^27 ∧ 0≤J ∧ J≤((2:ℝ)^C.L)^27 ∧
      (∀x,‖fderiv ℝ E.symm (E x)‖≤l) ∧ (∀x,‖fderiv ℝ (fderiv ℝ E) x‖≤J)

private theorem phase (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ) (j : ℕ)
    {p : ℝ} (hp : 10≤p) :
    let ξ := Precision.ξ C.A C.k C.κ
    let β := precisionGain p
    let P := momentumObservedLaw (phaseLaw C.frame depth ξ hist j) β (√(1-β^2))
    ∃ f : X×X→ℝ, ContDiff ℝ 2 f ∧ (∀x,0<f x) ∧
      P.map (WithLp.toLp 2)=densityLaw volume (f ∘ (@WithLp.ofLp 2 (X×X))) ∧
      fourth P f≤ENNReal.ofReal (phaseCap d ξ) := by
  intro ξ β P
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  obtain ⟨hb,_,hβ₁⟩ := precisionGain_bounds hp
  have hβ0 : 0≤β := hb.le
  have hβU : β≤1 := (sq_le_sq₀ hb.le (by norm_num : 0≤(1:ℝ))).1 (by simpa using hβ₁)
  cases j with
  | succ j => exact VisitPostChartObservedPhase.actual C.frame depth hξ hist j hβ0 hβU
  | zero =>
    have hinit : phaseLaw C.frame depth ξ hist 0=(stdGaussian X).prod (stdGaussian X) := rfl
    have hσ : β^2+(√(1-β^2))^2=1 := by
      rw [Real.sq_sqrt (by linarith : 0≤1-β^2)]
      ring
    have hunit : P=(stdGaussian X).prod (stdGaussian X) := by
      dsimp only [P]
      rw [hinit]
      exact VisitPostChartInitialPhase.observed hσ
    let f := stdDensity ∘ (@WithLp.toLp 2 (X×X))
    have hC : ContDiff ℝ 2 f := stdDensity_contDiff.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff
    refine ⟨f,hC,fun _=>stdDensity_pos _,?_,?_⟩
    · rw [hunit,stdGaussian_product_toL2]
      exact stdGaussian_eq_densityLaw
    · rw [hunit]
      apply (VisitPostChartInitialPhase.score d).trans
      apply ENNReal.ofReal_le_ofReal
      have hc : 4≤diagCap ξ := by
        unfold diagCap
        have := div_nonneg (by positivity : (0:ℝ)≤1+ξ) hξ.le
        linarith
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hc 4
      have h64 : (64:ℝ)≤(diagCap ξ)^4*4 := by nlinarith
      unfold phaseCap
      have hGauss : 0≤scalarGaussianFourth := by
        unfold scalarGaussianFourth
        exact integral_nonneg (fun _=>by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64 (sq_nonneg (d:ℝ)))
        hGauss).trans_eq (by ring)

/-- Before applying the chart, the very same deterministic compact law
has the same uniform source-side fourth tariff for every entering phase,
including the authentic Gaussian seed at j=0. -/
theorem raw_actual (C : Data d) (H : C.H=h+1) (hist : ℕ→ℝ×ℝ) (j : ℕ)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist j
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist j).1
    let Γ := observed Λ ζ s p H (id : S C→S C)
    ∃ g, Γ=densityLaw (vol d (M C.p h)) g ∧ ContDiff ℝ 2 g ∧
      (∀x,0<g x) ∧ fourth Γ g≤ENNReal.ofReal (rawCap d (M C.p h) ξ) := by
  intro ξ Λ iΛ Γ
  let n := M C.p h
  let A := ArraySpace n d
  let β := precisionGain p
  let P := momentumObservedLaw Λ β (√(1-β^2))
  let Q := lift (d:=d) (column (H ▸ ζ : Reduction C.p (h+1)) s p)
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X :=
    VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) (grid:=C.p) (h:=h) C.p1 (H ▸ ζ) hs hp
  have ho : Measurable (observeMomentum (E:=X) β (√(1-β^2))) := by
    unfold observeMomentum
    fun_prop
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
  obtain ⟨f,hC,hpos,hP,h4⟩ := phase C h hist j hp
  have hMap : Γ=(P.prod (stdGaussian A)).map (VisitPostChartRawFourth.fill Q id) :=
    VisitStackAuxiliaryFixedLengthRawDraw.actual Λ C.p1 ζ H hs hp
  obtain ⟨hD,hS,hpositive,hM⟩ := VisitPostChartRawFourth.mem P (stdGaussian A) id measurable_id
    (show HasLaw (id : A→A) (stdGaussian A) (stdGaussian A) from ⟨by fun_prop,Measure.map_id⟩)
    Q hQ f hpos hC hP
  rw [hMap]
  refine ⟨_,hD,hS,hpositive,hM.trans ?_⟩
  have hGauss : 0≤scalarGaussianFourth := by
    unfold scalarGaussianFourth
    exact integral_nonneg (fun _=>by positivity)
  have hph : 0≤phaseCap d ξ :=
    mul_nonneg (pow_nonneg (cap_pos hξ) _) (mul_nonneg (by positivity) hGauss)
  have hz := VisitPostChartTaggedFourth.gaussian n d
  unfold rawCap
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16),ENNReal.ofReal_add hph
    (mul_nonneg (sq_nonneg _) hGauss),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (add_le_add h4 hz) _

/-- This applies to any truthfully identified actual chart (root-only,
signed chronological, or whole tree with its actual terminal shear). -/
theorem of_price : ∃ K : ℕ, ∀ {d h : ℕ} (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h)), ChartPrice C E → Paid C H E K := by
  obtain ⟨K,hBudget⟩ := VisitPostChartManuscriptCost.quantitative 27
  refine ⟨K,?_⟩
  intro d h C H E ⟨hC,hI,l,J,hl,hlU,hJ,hJU,hL,hH⟩ hist j Λ iΛ ζ s p hs hp k hk hpos hLaw b g
  let n := M C.p h
  let ξ := Precision.ξ C.A C.k C.κ
  let Γ := observed Λ ζ s p H (id : State d (M C.p h)→State d (M C.p h))
  let T : Space d×ArraySpace (ColdStartV13.ClockScheduledRetainedColumn.Total C.p C.H+1) d→State d (M C.p h) :=
    take (grid:=C.p) (d:=d) H
  have hT : Measurable T := measurable_take (grid:=C.p) (d:=d) H
  have hΓ : IsProbabilityMeasure Γ := by
    rw [show Γ= ((momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).prod
      (stdGaussian (ArraySpace n d))).map (VisitStackAuxiliaryFixedLengthRawDraw.fill (lift b)) from
        VisitStackAuxiliaryFixedLengthRawDraw.actual Λ C.p1 ζ H hs hp]
    have ho : Measurable (observeMomentum (E:=Space d) (precisionGain p) (√(1-(precisionGain p)^2))) := by
      unfold observeMomentum
      fun_prop
    let : IsProbabilityMeasure (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))) :=
      (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff
      (VisitStackAuxiliaryFixedLengthRawDraw.measurable_fill (lift b)).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure Γ := hΓ
  have hPush : Γ.map E=observed Λ ζ s p H E := by
    change ((wide Λ ζ s p).map T).map (⇑E)=(wide Λ ζ s p).map ((⇑E : State d (M C.p h)→State d (M C.p h)) ∘ T)
    exact Measure.map_map hC.continuous.measurable hT
  obtain ⟨g₀,hg₀,hgC,hgP,hg4⟩ := VisitPostChartNative.reindexed rfl Γ
    (raw_actual C H hist j ζ hs hp) E hC hI hl hJ hL hH
  change Γ.map E=densityLaw (vol d n) g₀ at hg₀
  change fourth (Γ.map E) g₀≤price (finrank ℝ (Space d)+finrank ℝ (ArraySpace n d)) l J
    (ENNReal.ofReal (rawCap d n ξ)) at hg4
  rw [hPush] at hg₀ hg4
  have hg := V0806NativeFixedLengthDensity.actual Λ C.p1 ζ H hs hp k hk hpos hLaw E hC hI
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  have eq : g=g₀ := VisitTerminalSameDensityTame.same (vol d n) g g₀ hg.2.1.continuous hgC.continuous
    (fun x=>(hg.2.2 x).le) (fun x=>(hgP x).le) (hg.1.symm.trans hg₀)
  refine ⟨hg.1,?_⟩
  rw [eq]
  have hh : h=C.H-1 := by omega
  subst h
  exact hg4.trans (hBudget C.hA (zero_le_one.trans C.hk) C.hku hl hlU hJ hJU)

#print axioms raw_actual
#print axioms of_price
end
end ColdStartV13.V0806FixedFourth

#assert_standard_axioms ColdStartV13.V0806FixedFourth.raw_actual
#assert_standard_axioms ColdStartV13.V0806FixedFourth.of_price
