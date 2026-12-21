import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldWeightedAvAbsorbed
import ColdStartV13.V0808InitialHeldAvJoin
import ColdStartV13.V0808InitialHeldOldFisherSampled

/-! True selected-chart HEB fixed-endpoint bound and the corresponding
compact sampled scalar charges. The literal zero-length score integral
remains visible. No chart-family or high-to-retained conditional
disintegration is silently assumed. -/
namespace ColdStartV13.V0808InitialHeldSampledJoin
open Set Filter MeasureTheory ProbabilityTheory WithLp InformationTheory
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
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher price)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808InitialHeldWeightedAv (bracketRead)
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy poly)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => (X×X)
local notation "Q" => (X×(X×X))

theorem fixed (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    let k := likelihood C depth ξ hist step p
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
    let I := fisher C depth ξ hist step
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
          2*I+(2*(∫⁻ x,scoreEnergy C t Λ (zeroLocal C.p C.H) s x p ∂Λ.fst)+
            (pricedRead (grid:=C.p) C.H Λ s p (star C t)+
              ENNReal.ofReal ((12*priceC C.q)^2*C.a)*pricedRead (grid:=C.p) C.H Λ s p (gram C))) := by
  intro Λ k n ζ M i j A R η β b s r P J₀ E he Γ₁ Γ u I L
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  have hk : ContDiff ℝ 2 k ∧ (∀z,0<k z) ∧
      (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k :=
    (V0808CanonicalOldLikelihood.actual C.frame depth hξ hist step).2 p hp
  obtain ⟨D,hD,hOn,f₁,hΓ₁,mL,hBound⟩ :=
    V0808InitialHeldHEBWeighted.actual C depth hξ hist step H nw time g₁ g₂ paths hpaths
      ht hp k hk.1 hk.2.1 hk.2.2 E he
  refine ⟨D,hD,hOn,f₁,hΓ₁,mL,?_⟩
  intro κ₁ κ B₁ J A₀ U Zβ W
  refine ⟨hBound.1,hBound.2.trans ?_⟩
  exact add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl
    (V0808DirectHeldFalseSquare.fixed C ht Λ s hp)) le_rfl)

local notation "Clock" => Icc (0:ℝ) (1/2)

def lagAv (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s,bracketRead C Λ (zeroLocal C.p C.H) s
    (fun a=>ENNReal.ofReal (‖paid C t s a.1 a.2.1 a.2.2‖^2)) ∂law d step

def weightedAv (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (t : ℝ) : ℝ≥0∞ :=
  let ζ := zeroLocal C.p C.H
  let c := ENNReal.ofReal ((12*priceC C.q)^2*C.a)
  ∫⁻ s,ENNReal.ofReal s*(bracketRead C Λ ζ s (star C t)+c*bracketRead C Λ ζ s (gram C)) ∂law d step

def clockClip (t : ℝ) : Clock :=
  ⟨VisitTerminalCharts.clip (1/2) t,VisitTerminalCharts.clip_mem (by norm_num) _⟩

def writtenAt (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (v : Clock) : ℝ≥0∞ :=
  ∫⁻ s,ENNReal.ofReal s*C.Z v.property u Λ (zeroLocal C.p C.H) none s ∂law d step

def written (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (t : ℝ) : ℝ≥0∞ :=
  writtenAt C step u Λ (clockClip t)

def gramBudget (C : Data d) (step : ℕ) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) (Ipos : ℝ≥0∞) : ℝ≥0∞ :=
  let c := ENNReal.ofReal ((12*priceC C.q)^2*C.a)
  (ENNReal.ofReal (1/16:ℝ)*c)*
    (ENNReal.ofReal (cutoffConstant C.L)*bill C step Λ ν Ipos+
      ENNReal.ofReal (hi*5529600*Real.exp 1)*
        (ENNReal.ofReal C.a*
          (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
            ENNReal.ofReal (Precision.ε₀ C.A C.k)^2)))

def zeroLag (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : ℝ≥0∞ :=
  ∫⁻ t in Clock,actualAvg C step Λ (fun _=>scoreEnergy C t Λ (zeroLocal C.p C.H) 0)

private theorem half_add (F G : ℝ→ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀t∈Clock,F t≤G t+B) :
    (∫⁻ t in Clock,F t)≤(∫⁻ t in Clock,G t)+ENNReal.ofReal (1/2:ℝ)*B := by
  calc
    _ ≤∫⁻ t in Clock,G t+B := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht=>h t ht)
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const (a:=B)),lintegral_const,
        Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm B]

theorem weighted_point (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    {t : ℝ} (ht : t∈Clock) :
    weightedAv C step Λ t≤writtenAt C step u Λ ⟨t,ht⟩+gramBudget C step Λ ν Ipos :=
  V0808InitialHeldWeightedAvAbsorbed.actual C step ht u Λ ν hKL Ipos

theorem weighted_clock (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) :
    (∫⁻ t in Clock,weightedAv C step Λ t)≤
      (∫⁻ t in Clock,written C step u Λ t)+ENNReal.ofReal (1/2:ℝ)*gramBudget C step Λ ν Ipos := by
  apply half_add
  intro t ht
  have he : clockClip t=⟨t,ht⟩ := Subtype.ext (VisitTerminalCharts.clip_eq ht)
  have hw : written C step u Λ t=writtenAt C step u Λ ⟨t,ht⟩ :=
    congrArg (writtenAt C step u Λ) he
  exact (weighted_point C step u Λ ν hKL Ipos ht).trans_eq
    (congrArg (fun w=>w+gramBudget C step Λ ν Ipos) hw.symm)

theorem sampled (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (u : C.ClockChoice)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv (phaseLaw C.frame depth ξ hist (step+1)) (ν.prod (stdGaussian X))≠⊤) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let k := likelihood C depth ξ hist step
    let I := fisher C depth ξ hist step
    V0808InitialHeldOldFisherSampled.sampled C Λ step (price C k) +
      2*(∫⁻ t in Clock,lagAv C step Λ t)+(∫⁻ t in Clock,weightedAv C step Λ t) ≤
    I+2*(2*zeroLag C step Λ+
      ENNReal.ofReal (1/2:ℝ)*(ENNReal.ofReal (poly C*C.a)*bill C step Λ ν I))+
      ((∫⁻ t in Clock,written C step u Λ t)+
        ENNReal.ofReal (1/2:ℝ)*gramBudget C step Λ ν I) := by
  intro Λ k I
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  exact add_le_add (add_le_add (V0808InitialHeldOldFisherSampled.actual C depth hξ hist step)
    (mul_le_mul' le_rfl (V0808InitialHeldAvJoin.lag_half C step u Λ ν hKL I)))
    (weighted_clock C step u Λ ν hKL I)

end
end ColdStartV13.V0808InitialHeldSampledJoin
#assert_standard_axioms ColdStartV13.V0808InitialHeldSampledJoin.fixed
#print axioms ColdStartV13.V0808InitialHeldSampledJoin.fixed
#assert_standard_axioms ColdStartV13.V0808InitialHeldSampledJoin.weighted_point
#print axioms ColdStartV13.V0808InitialHeldSampledJoin.weighted_point
#assert_standard_axioms ColdStartV13.V0808InitialHeldSampledJoin.weighted_clock
#print axioms ColdStartV13.V0808InitialHeldSampledJoin.weighted_clock
#assert_standard_axioms ColdStartV13.V0808InitialHeldSampledJoin.sampled
#print axioms ColdStartV13.V0808InitialHeldSampledJoin.sampled
