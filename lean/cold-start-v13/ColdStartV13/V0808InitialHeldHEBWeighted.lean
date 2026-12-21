import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldHEBReceiver
import ColdStartV13.V0808InitialHeldWeightedPrices
import ColdStartV13.VisitGaussianDirection

/-! The canonical held U and the genuine time H_N jet use the same
selected padded chart and old normalized momentum. The original H_N
conditional eligibility is paid by the sharp plus Gram test; only the
outer integration and native lag charge remain as quantitative work. -/
namespace ColdStartV13.V0808InitialHeldHEBWeighted
open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped Gradient ENNReal NNReal MeasureTheory ProbabilityTheory BigOperators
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
open ColdStartV13.V0808InitialNativeSideHeat (potential)
open ColdStartV13.V0808InitialNativeAugmentedHessian (hNRoot)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier)
open ColdStartV13.V0808InitialHEBWeightedRay (cost gram)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => (X×X)
local notation "Q" => (X×(X×X))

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
    let r := Real.sqrt ((precisionGain p)^2-∑ a,(η a)^2)
    let P := gibbs (scaledPotential C.U C.a)
    let J₀ := fun x=>-logDensity P 1 x
    ∀ E : M≃M, (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let Γ₁ := (unitInput C.frame depth ξ hist step H nw time g₁ g₂ paths ζ).map E
    let Γ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
    let u := fun y=>score k J₀ (rawRead b (E.symm y))
    let I := ENNReal.ofReal (canonicalFisher C.frame depth ξ J₀ (step+1) (pastLengths (step+1) hist))
    let L : Q→X := fun a=>paid C t s a.1 a.2.1 a.2.2
    letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    ∃ D : X→X≃X, (∀ x z,D x z=B C.frame t x z) ∧
      (∀ y,E y=replaceRow R (fun x z=>D x z) y) ∧
      ∃ f₁ : M→ℝ, Γ₁=densityLaw (vol d (n+1)) f₁ ∧ Measurable L ∧
      let κ₁ := unitSpare j f₁
      let κ := fun a : A=>Kernel.sectR (swapSpare κ₁) a
      let B₁ := fun a : A=>∫ z : Z,f₁ (restore j (a,z)) ∂((volume : Measure X).prod volume)
      let J := fun (a : A) (x : X)=>-Real.log (density P (1-t^2) (x+t • R.adjoint a))
      let A₀ := fun (a : A) (x : X)=>Real.log (row j a f₁ x/B₁ a)+J a x
      let U := fun y : M=>gradient (fun x=>A₀ (face j y).1 x+
        ell (κ (face j y).1 x) β (readBlock j y.2)) y.1
      let Zβ := fun y : M => momentum k (precisionGain p) (rawRead b (E.symm y))
      let W := fun y : M =>
        let w := readBlock i y.2
        let hJ := (V0808InitialNativeSideHeat.actual C ht w).1
        hNRoot (potential C t w) hJ (multiplier D s w) y.1 (r • Zβ y)
      MemLp u 2 Γ ∧
        (∫⁻ y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ) ≤
          2*I+(2*pricedRead (grid:=C.p) C.H Λ s p (fun a=>ENNReal.ofReal (‖L a‖^2))+
            (pricedRead (grid:=C.p) C.H Λ s p (star C t)+
              ENNReal.ofReal ((12*priceC C.q)^2*C.a)*pricedRead (grid:=C.p) C.H Λ s p (gram C))) := by
  intro Λ hK n ζ M i j A R η β b s r P J₀ E he Γ₁ Γ u I L
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  obtain ⟨D,_,_,_,hD,_,_,_,hOn,hE,hI⟩ := V0808InitialPositionSelectedChart.actual C ht i E he
  obtain ⟨f₁,hΓ₁,mL,hMain⟩ := V0808InitialHeldHEBReceiver.actual C depth hξ hist step H nw
    time g₁ g₂ paths hpaths ht hp k hk hkP hK E he
  refine ⟨D,hD,hOn,f₁,hΓ₁,mL,?_⟩
  intro κ₁ κ B₁ J A₀ U Zβ W
  let R₀ := fun y : M=>((E.symm y).1,(readBlock i (E.symm y).2,Zβ y))
  have hs : s∈Icc (0:ℝ) (1/16) := VisitGaussianDirection.sampleLength_small g₁ g₂
  have hβ₂ : (precisionGain p)^2≤1 := (precisionGain_bounds hp).2.2
  have hr : r∈Icc (0:ℝ) 1 := ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr
    ((sub_le_self _ (Finset.sum_nonneg (fun _ _=>sq_nonneg _))).trans hβ₂)⟩
  have hW (y : M) : ENNReal.ofReal (‖W y‖^2)≤cost C t (R₀ y) :=
    V0808InitialHeldWeightedBridge.actual C ht i E D hD hOn hs hr Zβ y
  have hPrice := (V0808InitialHeldWeightedPrices.actual C depth hξ hist step H nw time
    g₁ g₂ paths hpaths ht hp k hk hkP hK E hE.continuous hI.continuous).2
  have hMeas := V0808InitialHeldWeightedPrices.measurable_cost C ht
  have h := hMain W (cost C t) hMeas (ae_of_all Γ hW)
  change pricedRead (grid:=C.p) C.H Λ s p (cost C t)=_ at hPrice
  rw [hPrice] at h
  exact h

end
end ColdStartV13.V0808InitialHeldHEBWeighted
#assert_standard_axioms ColdStartV13.V0808InitialHeldHEBWeighted.actual
#print axioms ColdStartV13.V0808InitialHeldHEBWeighted.actual
