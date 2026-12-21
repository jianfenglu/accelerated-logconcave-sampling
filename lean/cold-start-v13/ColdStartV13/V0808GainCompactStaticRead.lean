import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRawCosts
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark

/-! Exact static high curvature on the observed compact gain chart.
The old mark is taken through the same physical restriction, then the
literal bracket Fubini arrives at the unchanged scheduled C.Z row. -/
namespace ColdStartV13.V0808GainCompactStaticRead
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take measurable_take wide_integral)
open ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark (at_keep continuous_mark)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitActualPathHessianPrice (pathRead pathRadius)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.V0808PaidGainHessian (root root_geometry)
open ColdStartV13.V0808GainRawKernel (Param x s β e)
open ColdStartV13.V0808GainRawJoint (Tape score measurable_score)
open ColdStartV13.V0808GainRawCosts (average state)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitSparePhysical (precisionGain)
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Same-law compact static Hessian square, with the genuine normalized
mark from the same chart and physical reduction as the gain integrand. -/
theorem actual (C : Data d) (H : C.H=h+1) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (j : C.Idx) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {ℓ : ℝ} (hℓ : ℓ∈Icc 0 (1/16))
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm)
    (D : ArraySpace (M C.p h) d→L[ℝ]X) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (hR : r=pathRadius (C.w t u j).d)
    (hCenter : ∀ x y,(E (take H (x,y))).1+D (E (take H (x,y))).2=
      pathRead x (C.w t u j).d (C.obs t u j x) (keep y))
    (k : ℝ→Joint X→ℝ) (hk : ∀p,10≤p→ContDiff ℝ 2 (k p))
    (hkP : ∀p,10≤p→∀w,0<k p w)
    (hLaw : ∀p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    (∫⁻ p, let q := max 10 p
      let b := column (H ▸ ζ : Reduction C.p (h+1)) ℓ q
      ∫⁻ y,ENNReal.ofReal (‖root C r hr (y.1+D y.2) (observedMark (k q) q b E y)‖^2)
        ∂observed Λ ζ ℓ q H E ∂bracketMeasure C.L)=C.Z ht u Λ ζ j ℓ := by
  let cent := fun y : State d (M C.p h)=>y.1+D y.2
  let F := fun a : Tape C=>ENNReal.ofReal (‖root C r hr (cent (E (state C H a))) (score C Λ ζ a)‖^2)
  have hF : Measurable F := by
    have hc : Continuous cent := continuous_fst.add (D.continuous.comp continuous_snd)
    have hs : Measurable (state C H) := (measurable_take H).comp
      (measurable_fst.fst.snd.prodMk measurable_snd)
    have hB : Measurable (fun a=>root C r hr (cent (E (state C H a)))) :=
      (root_geometry C hr hr₁).1.measurable.comp (hc.measurable.comp (hE.measurable.comp hs))
    have hm := (continuous_fst.clm_apply continuous_snd :
      Continuous (fun p : (X→L[ℝ]X)×X=>p.1 p.2)).measurable
    exact ((hm.comp (hB.prodMk (measurable_score C Λ ζ))).norm.pow_const 2).ennreal_ofReal
  obtain ⟨J,hJ,hJLaw⟩ := V0808GainRawKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let Q := fun q : X×ℝ=>∫⁻ y,F (((ℓ,q.1),q.2),y) ∂J ((ℓ,q.1),q.2)
  have hQ : Measurable Q :=
    hF.lintegral_kernel_prod_right'.comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd)
  let prec : Measure ℝ := bracketMeasure C.L
  let : SFinite prec := by unfold prec bracketMeasure; infer_instance
  have hEq (p : ℝ) :
      (∫⁻ y,ENNReal.ofReal (‖root C r hr (cent y)
        (observedMark (k (max 10 p)) (max 10 p)
          (column (H ▸ ζ : Reduction C.p (h+1)) ℓ (max 10 p)) E y)‖^2)
        ∂observed Λ ζ ℓ (max 10 p) H E)=∫⁻x,Q (x,p) ∂Λ.fst := by
    let q := max 10 p
    have hq : 10≤q := le_max_left _ _
    let b := column (H ▸ ζ : Reduction C.p (h+1)) ℓ q
    let G := fun y=>ENNReal.ofReal (‖root C r hr (cent y) (observedMark (k q) q b E y)‖^2)
    have hCen : Continuous cent := continuous_fst.add (D.continuous.comp continuous_snd)
    have hG : Measurable G := (((((root_geometry C hr hr₁).1.comp hCen).clm_apply
      (continuous_mark q b E hI (k q) (hk q hq) (hkP q hq))).norm).pow 2).measurable.ennreal_ofReal
    change (∫⁻ y,G y ∂observed Λ ζ ℓ q H E)=_
    rw [wide_integral Λ ζ ℓ q H E hE.measurable G hG]
    apply lintegral_congr_ae
    filter_upwards [at_keep Λ C.p1 ζ H hℓ hq E (k q) (hk q hq) (hkP q hq) (hLaw q hq)] with x hx
    let v : Param d := ((ℓ,x),p)
    have he : e C ζ v=full (β v) (retained C.p C.H ζ ℓ) := by
      unfold e s
      rw [show v.1.1=ℓ from rfl,clip_eq hℓ]
    change _=∫⁻ y,F (v,y) ∂J v
    rw [hJLaw v,he]
    apply lintegral_congr
    intro y
    unfold G F score
    dsimp only
    rw [hx y,he]
    rfl
  change (∫⁻ p,∫⁻ y,ENNReal.ofReal (‖root C r hr (cent y)
    (observedMark (k (max 10 p)) (max 10 p)
      (column (H ▸ ζ : Reduction C.p (h+1)) ℓ (max 10 p)) E y)‖^2)
      ∂observed Λ ζ ℓ (max 10 p) H E ∂prec)=_
  simp_rw [hEq]
  rw [←lintegral_prod_symm Q hQ.aemeasurable,lintegral_prod Q hQ.aemeasurable]
  have ha : (∫⁻ x,∫⁻ p,Q (x,p) ∂prec ∂Λ.fst)=V0808GainRawCosts.average C Λ ζ F ℓ := by
    unfold V0808GainRawCosts.average
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro p
    unfold Q
    rw [hJLaw]
    rfl
  rw [ha]
  exact V0808GainRawCosts.K C H ht u j hℓ Λ ζ E D hr hR hCenter

end
end ColdStartV13.V0808GainCompactStaticRead

#assert_standard_axioms ColdStartV13.V0808GainCompactStaticRead.actual
#print axioms ColdStartV13.V0808GainCompactStaticRead.actual
