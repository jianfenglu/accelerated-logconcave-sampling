import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldWeightedBridge
import ColdStartV13.V0808DirectStarMeas
import ColdStartV13.V0808DirectAnyHeightRead
import ColdStartV13.VisitCoefficientPhysicalChart
import ColdStartV13.PosteriorHessianContinuity

/-! The literal sharp-Hessian and initial Gram tests on the original compact
three-read law.  The split is at the same scheduled height, gain, κ and E;
both parts are finite-valued Borel tests (not new envelope inputs). -/
namespace ColdStartV13.V0808InitialHeldWeightedPrices
open Set MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal BigOperators
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.ComparisonTableTree (rootRadius rootRadius_bounds)
open ColdStartV13.VisitInitialFejerSupport (activeRoots)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock twoBlock_fst twoBlock_snd)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram initialGram_read)
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808InitialHEBWeightedRay (cost gram)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead rootOnly)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.GibbsCurvature (gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawMomentumBudget (continuous_momentum)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => (X×(X×X))

theorem gram_continuous (C : Data d) : Continuous (gram C) := by
  let : IsProbabilityMeasure (prior C) := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hRoot (i : Clock C.p) :
      Continuous (fun w : Q => C.frame.rootSolve w.1 w.2.1 i) := by
    have hPair : Continuous (fun w : Q => (w.1,w.2.1)) :=
      continuous_fst.prodMk continuous_snd.fst
    have h := (VisitCoefficientPhysicalChart.root_smooth C i).continuous.comp
      ((twoBlock (ι:=Fin d)).continuous.comp hPair)
    change Continuous (fun w : Q=>C.frame.rootSolve
      (ImplicitRowBlockLift.projectBlock false (twoBlock (w.1,w.2.1)))
      (ImplicitRowBlockLift.projectBlock true (twoBlock (w.1,w.2.1))) i) at h
    simpa only [twoBlock_fst,twoBlock_snd] using h
  have hH (i : Clock C.p) : Continuous (fun w : Q =>
      fderiv ℝ (fderiv ℝ (smoothedPotential (prior C) (rootRadius C.p i)))
        (C.frame.rootSolve w.1 w.2.1 i)) := by
    let q := fun w : Q => (rootRadius C.p i,C.frame.rootSolve w.1 w.2.1 i)
    have hq : Continuous q := continuous_const.prodMk (hRoot i)
    apply continuous_iff_continuousAt.2
    intro w
    exact (PosteriorHessianContinuity.smoothed_hessian_continuousAt (prior C) (q w)
      (rootRadius_bounds C.p i).1).comp hq.continuousAt
  have hG : Continuous (fun w : Q=>∑ i ∈ activeRoots C.p,
      fderiv ℝ (fderiv ℝ (smoothedPotential (prior C) (rootRadius C.p i)))
        (C.frame.rootSolve w.1 w.2.1 i) w.2.2 w.2.2) :=
    continuous_finsetSum _ (fun i _=>((hH i).clm_apply continuous_snd.snd).clm_apply continuous_snd.snd)
  have h := ENNReal.continuous_ofReal.comp hG
  change Continuous (fun w : Q=>ENNReal.ofReal (∑ i ∈ activeRoots C.p,
    ForceMixing.smoothHessian (prior C) (rootRadius C.p i)
      (C.frame.rootSolve w.1 w.2.1 i) w.2.2 w.2.2)) at h
  unfold gram
  simpa only [initialGram_read] using h

theorem star_continuous (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    Continuous (star C t) := by
  have h := (V0808DirectStarMeas.actual C).comp
    (continuous_const.prodMk continuous_id : Continuous (fun q : Q => (t,q)))
  change Continuous (fun q : Q=>star C (VisitTerminalCharts.clip (1/2) t) q) at h
  rwa [clip_eq ht] at h

theorem measurable_cost (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    Measurable (cost C t) :=
  (star_continuous C ht).measurable.add
    ((measurable_const : Measurable (fun _ : Q=>ENNReal.ofReal ((12*priceC C.q)^2*C.a))).mul
      (gram_continuous C).measurable)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge C.p))
    (hpaths : Function.Injective paths) {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (Real.sqrt (1-β^2))
    let n := (paddedRows C.p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)), Continuous E→Continuous E.symm →
      let Γ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
      let Z := momentum k β ∘ (rawRead b ∘ E.symm)
      let s := sampleLength (1/16) g₁ g₂
      let R := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,Z y))
      let c := ENNReal.ofReal ((12*priceC C.q)^2*C.a)
      (∫⁻ y,cost C t (R y) ∂Γ) =
        pricedRead (grid:=C.p) C.H Λ s p (star C t) +
          c*pricedRead (grid:=C.p) C.H Λ s p (gram C) ∧
      pricedRead (grid:=C.p) C.H Λ s p (cost C t) =
        pricedRead (grid:=C.p) C.H Λ s p (star C t) +
          c*pricedRead (grid:=C.p) C.H Λ s p (gram C) := by
  intro Λ β ρ n ζ η b hK E hE hi Γ Z s R c
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  have hRead := V0808DirectAnyHeightRead.actual C.frame depth hξ hist step H nw C.H time C.p1
    g₁ g₂ paths hpaths hp k hk hkP hK E hE hi
  have mZ : Measurable Z :=
    (continuous_momentum k hk hkP β).measurable.comp ((rawRead_meas b).comp hi.measurable)
  have mR : Measurable R :=
    (measurable_fst.comp hi.measurable).prodMk
      (((readBlock (d:=d) (0 : Fin (n+1))).continuous.measurable.comp
        (measurable_snd.comp hi.measurable)).prodMk mZ)
  have mS : Measurable (star C t) := (star_continuous C ht).measurable
  have mG : Measurable (gram C) := (gram_continuous C).measurable
  have h:
      (∫⁻ y,cost C t (R y) ∂Γ) =
        pricedRead (grid:=C.p) C.H Λ s p (star C t) +
          c*pricedRead (grid:=C.p) C.H Λ s p (gram C) := by
    calc
      _ = (∫⁻ y,star C t (R y) ∂Γ)+c*(∫⁻ y,gram C (R y) ∂Γ) := by
        change (∫⁻ y,star C t (R y)+c*gram C (R y) ∂Γ)=_
        have mS' : Measurable (fun y : State d (n+1)=>star C t (R y)) := mS.comp mR
        have mG' : Measurable (fun y : State d (n+1)=>gram C (R y)) := mG.comp mR
        rw [lintegral_add_left mS',lintegral_const_mul c mG']
      _ = _ := congrArg₂ (fun v w=>v+c*w) (hRead _ mS) (hRead _ mG)
  exact ⟨h,(hRead _ (measurable_cost C ht)).symm.trans h⟩

end
end ColdStartV13.V0808InitialHeldWeightedPrices
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedPrices.gram_continuous
#print axioms ColdStartV13.V0808InitialHeldWeightedPrices.gram_continuous
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedPrices.star_continuous
#print axioms ColdStartV13.V0808InitialHeldWeightedPrices.star_continuous
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedPrices.measurable_cost
#print axioms ColdStartV13.V0808InitialHeldWeightedPrices.measurable_cost
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedPrices.actual
#print axioms ColdStartV13.V0808InitialHeldWeightedPrices.actual
