import ColdStartV13.V0808GainBookPairedPhysicalRead
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainLiteralRootBook
import ColdStartV13.V0808GainBookPairedHilbertPoint
import ColdStartV13.V0808GainBookRootSlot
import ColdStartV13.V0808GainBookLocalEnergy
import ColdStartV13.V0808GainBookTrueBank
import ColdStartV13.V0808GainBookTariffScale
import ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy

/-! Actual root route of the exact selected Book, at its supplied
continuous time (including zero) or its literal grid root. -/
namespace ColdStartV13.V0808GainBookPhysicalPairedFixedRoot
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitStackScaledPath (Program center weightsOk)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackFullSourceLaw (fitted rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitStackLocalReferenceFactor (rootDefect)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitNativeChronologicalBridge (assignedRadius assignedRadius_pos label relativeRadius)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds at_slot)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitStackConditionalReference (heat)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential scaled_integrable gibbs_integrable_of_mode gibbs_probability)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.V0808GainBookTrueBank (S)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
private def paidPrior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)

theorem actual (C : Data d) (H : C.H=h+1) (u : C.ClockChoice) (τ : ℝ)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hRoot : RootMaterial C E c τ) :
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let D := (lift (d:=d) c).adjoint
    let L := fun y=>Real.log (ColdStartV13.VisitChartContinuity.obs E (raw k b) y/ref (paidPrior C) (1-τ^2) D y)
    let Γ := observed Λ ζ s p H E
    let Δ := scale (d:=d) (physicalRadius C.q) (fun k=>(bounds C.frame k).1.ne')
    (∫⁻ y,ENNReal.ofReal (‖dx (fderiv ℝ L y-fderiv ℝ (rawLog (paidPrior C) (raw k b)) (E.symm y))‖^2+
      ‖Δ.symm (G L y-lift b (Z k b E y))‖^2)∂Γ)≤
      ENNReal.ofReal (C.q⁻¹^11)*S C H u τ Λ ζ s p := by
  intro b D L Γ Δ
  obtain ⟨f,e,hEq,hW,he,hτ,hPrim,hCenter,hAll⟩ := hRoot
  let μ := paidPrior C
  let : IsProbabilityMeasure μ :=
    gibbs_probability (scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
        C.hsc C.hU.continuous C.x₀ C.hmode))
  obtain ⟨j,hB⟩ := hAll μ
  cases hB with
  | root _ ht f θ hθ hθF hθI =>
    let e := extend (Equiv.refl X) id (fun x=>(θ x).toEquiv)
    let s₀ : Slots (M C.p h) 0 := .root (slot none)
    let h₀ : s₀.rows.Nodup := List.nodup_singleton _
    have hChart : E = VisitNativeTraceReinsertion.chart s₀ h₀ e := hEq
    have hFit : E = fitted s₀ h₀ e := hEq
    have hMθ : VisitCoefficientInitialNativeLag.Matches C τ θ := fun x z=>(hθ (x,z)).trans (hPrim (x,z))
    have hPos : 0<1-τ^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hρ : 0<Real.sqrt (1-τ^2) := Real.sqrt_pos.mpr hPos
    have hB : Book μ (.root : Radii 0) (.root τ f) (Real.sqrt (1-τ^2)) e
        (fun _ z=>rootDefect μ τ (θ z.1) z.1 z.2) := .root τ ht f θ hθ hθF hθI
    obtain ⟨K,hK,hMark,hPoint⟩ :=
      V0808GainBookPairedHilbertPoint.actual hB hρ hW he s₀ h₀ D hCenter k hk hkP b
    have hRad (i : VisitStackArrayRows.Idx 0) :
        physicalRadius C.q (label s₀ i)=relativeRadius (.root : Radii 0) i := by
      change physicalRadius C.q (slot (p:=C.p) (h:=h) none)=1
      exact at_slot C.q none
    have hReads := V0808GainBookPairedPhysicalRead.actual μ hPos s₀ h₀ .root (.root τ f) e D hCenter
      (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne') hRad k hk hkP b E hEq hE hI Γ
    let J := fun x : X=>-Real.log (heat μ 1 x)
    obtain ⟨hJ,hRel⟩ := V0808GainBookLocalEnergy.thermal_log (d:=d) μ k b
    let F := rel J k b
    have hSame (z : State d (M C.p h)) :=
      (show ColdStartV13.VisitStackBookLagAssembly.Marked μ (.root : Radii 0) (.root τ f) e
        (fun _ z=>rootDefect μ τ (θ z.1) z.1 z.2) (s₀.pack (E z)) ((fderiv ℝ F z).comp s₀.fill)
        (K (E z)) from by
          have q := hMark (E z)
          rw [←hFit,E.symm_apply_apply z,hRel] at q
          exact q)
    have hKt (a : VisitStackScaledReadRows.ReadIdx 0) : Measurable (fun y=>ENNReal.ofReal (‖K y a‖^2)) :=
      (((continuous_apply a).comp hK).norm.pow 2).measurable.ennreal_ofReal
    have hCost : (∑ a : VisitStackScaledReadRows.ReadIdx 0,∫⁻ y,ENNReal.ofReal (‖K y a‖^2)∂Γ)=
        ∫⁻ x,VisitCoefficientInitialOmega.scoreEnergy C τ Λ ζ s x p∂Λ.fst := by
      rw [←lintegral_finsetSum _ (fun a _=>hKt a)]
      calc
        _=(∫⁻ y,ENNReal.ofReal (‖VisitStackAuxiliaryBPActualRootView.rootView C τ E θ F
          (ColdStartV13.VisitTerminalActualUpperLaw.pack y)‖^2)∂Γ) := by
          apply lintegral_congr
          intro y
          let z := E.symm y
          have hNative : ColdStartV13.VisitStackBookLagAssembly.Marked μ (.root : Radii 0) (.root τ f) e
              (fun _ z=>rootDefect μ τ (θ z.1) z.1 z.2)
              (s₀.pack (VisitNativeTraceReinsertion.chart s₀ h₀ e z))
              ((fderiv ℝ F z).comp s₀.fill) (K (E z)) := by
            rw [←hChart]
            exact hSame z
          have h := V0808GainBookRootSlot.actual C τ f θ _ F z E (K (E z)) hNative
          rw [show E z=y from E.apply_symm_apply y] at h
          exact (ENNReal.ofReal_sum_of_nonneg (fun a _=>sq_nonneg (‖K y a‖))).symm.trans
            (congrArg ENNReal.ofReal h)
        _=_ := VisitStackAuxiliaryFixedLengthViewEnergy.root_energy C H Λ ζ hs hp ht θ hMθ E
          hE.continuous hI.continuous J hJ k hk hkP hLaw
    have hCoeff := V0808GainBookTariffScale.actual C 0 (Nat.zero_le C.k)
    have hPower : ∀ y,ENNReal.ofReal (‖dx (fderiv ℝ L y-fderiv ℝ (rawLog (paidPrior C) (raw k b)) (E.symm y))‖^2+
        ‖(scale (d:=d) (assignedRadius s₀ (.root : Radii 0))
          (fun a=>(assignedRadius_pos s₀ (.root : Radii 0) a).ne')).symm
          (G L y-lift b (Z k b E y))‖^2)≤
        ENNReal.ofReal (C.q⁻¹^11)*∑ a : VisitStackScaledReadRows.ReadIdx 0,ENNReal.ofReal (‖K y a‖^2) := by
      intro y
      have hp := hPoint y
      rw [←hFit,Real.sq_sqrt hPos.le] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right hCoeff zero_le)
    rw [hReads]
    refine (lintegral_mono hPower).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ (fun j _=>hKt j),hCost]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    unfold S
    rw [Fintype.sum_option]
    exact le_self_add

#assert_standard_axioms ColdStartV13.V0808GainBookPhysicalPairedFixedRoot.actual
end
end ColdStartV13.V0808GainBookPhysicalPairedFixedRoot
