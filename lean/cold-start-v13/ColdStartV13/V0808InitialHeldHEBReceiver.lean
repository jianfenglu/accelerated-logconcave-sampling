import ColdStartV13.V0808InitialHeldScheduledPaid
import ColdStartV13.V0808InitialHEBRootPaid
import ColdStartV13.V0808DirectAnyHeightRead
import ColdStartV13.GainFieldLipschitz
import ColdStartV13.GainActualForwardClock
import ColdStartV13.HeatFlowVelocity

/-! Dock the now literal held U to the original three-read hEB price.
This consumes the true weighted W test supplied by the separate
native weighted ray; it does not price the weighted term or the final time error. -/
namespace ColdStartV13.V0808InitialHeldHEBReceiver
open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped Gradient ENNReal NNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis observedColumn precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw vol)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
open ColdStartV13.V0808InitialHeldSideFactor (swapSpare)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly pricedRead)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.HeatFlowVelocity (heatPotential heatPotential_eq_smoothed)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.GainActualForwardClock (actual_meanForce_lipschitz)
open ColdStartV13.GainFieldLipschitz (lipschitz_scaled_gradient)
open ColdStartV13.ForceMixing (meanForce meanForce_eq_gradient_smoothed)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => (X×X)
local notation "Q" => (X×(X×X))

/-- Exact entering reference at manuscript variance one. -/
theorem enteringLip (C : Data d) :
    let F := scaledPotential C.U C.a
    let P := gibbs F
    let J₀ := fun x : X=>-logDensity P 1 x
    LipschitzWith (⟨C.a,C.pars.1.le⟩:NNReal) (gradient J₀) := by
  intro F P J₀
  have hs : ContDiff ℝ 1 (fun x : X => Real.sqrt C.a • x) :=
    (show ContDiff ℝ 1 (fun _ : X => Real.sqrt C.a) from contDiff_const).smul
      (show ContDiff ℝ 1 (fun x : X => x) from contDiff_id)
  have hF : ContDiff ℝ 1 F := by
    change ContDiff ℝ 1 (C.U ∘ (fun x : X => Real.sqrt C.a • x))
    exact C.hU.comp hs
  have hZ := scaled_integrable C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  let : IsProbabilityMeasure P := gibbs_probability hZ
  have hL : LipschitzWith (⟨C.a,C.pars.1.le⟩:NNReal) (gradient F) :=
    lipschitz_scaled_gradient (C.hU.differentiable one_ne_zero) C.hlip ⟨C.a,C.pars.1.le⟩
  have hJ : J₀=smoothedPotential P 1 := by
    change heatPotential P 1=smoothedPotential P 1
    simpa only [Real.sqrt_one] using heatPotential_eq_smoothed P (show (0:ℝ)<1 by norm_num)
  have hM : meanForce P F 1=gradient (smoothedPotential P 1) :=
    funext (meanForce_eq_gradient_smoothed hF hL hZ zero_lt_one)
  rw [hJ,←hM]
  exact actual_meanForce_lipschitz C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1 zero_lt_one le_rfl

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
      densityLaw (stdGaussian (Joint X)) k →
    let n := (paddedRows C.p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let M := State d (n+1)
    let i : Fin (n+1) := 0
    let j := Fin.last n
    let A := ArraySpace (n+1) d
    let R := lift (d:=d) (basis i)
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let β := absoluteGain (∑a,(η a)^2) p
    let b := observedColumn (spareCompletion η) j (precisionGain p)
    let s := sampleLength (1/16) g₁ g₂
    let P := gibbs (scaledPotential C.U C.a)
    let J₀ := fun x=>-logDensity P 1 x
    ∀ E : M≃M, (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let Γ₁ := (unitInput C.frame depth ξ hist step H nw time g₁ g₂ paths ζ).map E
    let Γ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
    let u := fun y=>score k J₀ (rawRead b (E.symm y))
    let I := ENNReal.ofReal (canonicalFisher C.frame depth ξ J₀ (step+1) (pastLengths (step+1) hist))
    let L : Q→X := fun a=>paid C t s a.1 a.2.1 a.2.2
    let R₀ := fun y : M=>((E.symm y).1,(readBlock 0 (E.symm y).2,
      momentum k (precisionGain p) (rawRead b (E.symm y))))
    letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    ∃ f₁ : M→ℝ, Γ₁=densityLaw (vol d (n+1)) f₁ ∧ Measurable L ∧
      let κ₁ := unitSpare j f₁
      let κ := fun a : A=>Kernel.sectR (swapSpare κ₁) a
      let B₁ := fun a : A=>∫ z : Z,f₁ (restore j (a,z)) ∂((volume : Measure X).prod volume)
      let J := fun (a : A) (x : X)=>-Real.log (density P (1-t^2) (x+t • R.adjoint a))
      let A₀ := fun (a : A) (x : X)=>Real.log (row j a f₁ x/B₁ a)+J a x
      let U := fun y : M=>gradient (fun x=>A₀ (face j y).1 x+
        ell (κ (face j y).1 x) β (readBlock j y.2)) y.1
      ∀ (W : M→X) (weighted : Q→ℝ≥0∞), Measurable weighted →
        (∀ᵐ y ∂Γ,ENNReal.ofReal (‖W y‖^2)≤weighted (R₀ y)) →
        MemLp u 2 Γ ∧
          (∫⁻y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ)≤
            2*I+(2*pricedRead (grid:=C.p) C.H Λ s p (fun a=>ENNReal.ofReal (‖L a‖^2))+
              pricedRead (grid:=C.p) C.H Λ s p weighted) := by
  intro Λ hK n ζ M i j A R η β b s P J₀ E he Γ₁ Γ u I L R₀
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  obtain ⟨f₁,hΓ₁,mL,hTrace,_⟩ :=
    V0808InitialHeldScheduledPaid.actual C depth hξ hist step H nw time g₁ g₂ paths hpaths
      ht hp k hk hkP hK E he
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hI⟩ := V0808InitialPositionSelectedChart.actual C ht i E he
  refine ⟨f₁,hΓ₁,mL,?_⟩
  intro κ₁ κ B₁ J A₀ U W weighted mWeighted hW
  have h := V0808InitialHEBRootPaid.actual C.frame depth hξ hist step H nw time C.p1 g₁ g₂
    paths hpaths hp k hk hkP J₀ (enteringLip C) hK E hE.continuous hI.continuous
    U W L weighted mL mWeighted hTrace hW
  have hRead (Htable : ℕ) := V0808DirectAnyHeightRead.actual C.frame depth hξ hist
    step H nw Htable time C.p1 g₁ g₂ paths hpaths hp k hk hkP hK E hE.continuous hI.continuous
  have hEq (φ : Q→ℝ≥0∞) (mφ : Measurable φ) :
      pricedRead (grid:=C.p) H Λ s p φ=pricedRead (grid:=C.p) C.H Λ s p φ :=
    ((hRead H) φ mφ).symm.trans ((hRead C.H) φ mφ)
  have mSq : Measurable (fun a=>ENNReal.ofReal (‖L a‖^2)) := (mL.norm.pow_const 2).ennreal_ofReal
  change MemLp u 2 Γ ∧
    (∫⁻y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ)≤
      2*I+(2*pricedRead (grid:=C.p) H Λ s p (fun a=>ENNReal.ofReal (‖L a‖^2))+
        pricedRead (grid:=C.p) H Λ s p weighted) at h
  rw [hEq _ mSq,hEq _ mWeighted] at h
  exact h
end
end ColdStartV13.V0808InitialHeldHEBReceiver
#assert_standard_axioms ColdStartV13.V0808InitialHeldHEBReceiver.enteringLip
#print axioms ColdStartV13.V0808InitialHeldHEBReceiver.enteringLip
#assert_standard_axioms ColdStartV13.V0808InitialHeldHEBReceiver.actual
#print axioms ColdStartV13.V0808InitialHeldHEBReceiver.actual
