import ColdStartV13.VisitInitialEntropyInitialSignedAverage
import ColdStartV13.VisitImpulseLocalEntropyInputSelected
import ColdStartV13.VisitImpulseNativeHhatAllClocks

namespace ColdStartV13.VisitImpulseClockEstimates
open Set Filter MeasureTheory ProbabilityTheory InformationTheory WithLp ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledHstarPrice.Data
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitInitialEntropyJointRaw ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitInitialEntropySelectedBounds ColdStartV13.VisitInitialEntropyJointAverage
open ColdStartV13.VisitInitialEntropyInitialSigned ColdStartV13.VisitMixedBracketAverage
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialPhysicalFields
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn
open scoped ENNReal
open ColdStartV13.VisitInitialEntropyInitialSignedAverage (clip)
open scoped BigOperators
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- In all three clock charges the length is from the same original
scalar pair in the same supplied Gaussian bank, not a fresh length. -/
theorem sameSample (step : ℕ) (o : Realization d) :
    VisitLengthDensity.sample step o =
      sampleLength (1/16) (readScalar o step 0) (readScalar o step 1) := rfl

/-- The two harmless clamping presentations agree on the actual
precision bracket. The initial and local bounds do not change p. -/
theorem samePrecision (C : Data d) :
    ∀ᵐ p ∂bracketMeasure C.L,clip C p=max 10 p := by
  filter_upwards [VisitCoefficientOmegaResidual.supportP C] with p hp
  unfold clip
  rw [min_eq_left hp.2]

def physical {d : ℕ} (C : Data d) : Reduction C.p C.H := fun _=>⟨1,by norm_num⟩

def localSigned (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : ℝ≥0∞ :=
  VisitInitialEntropyActualAverage.actualAvg C step Λ
    (fun s x p=>ENNReal.ofReal |VisitImpulseLocalEntropyInputSelected.tested C Λ (physical C) s x p|)

def localLag (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0:ℝ) 1,∑ j : VisitImpulseLocalClockSelectedSum.Selected C,
    ∫⁻ s,∫⁻ x,∫⁻ p,VisitImpulseNativeMixedBill.cross C
      (VisitImpulseNativeHhatAllClocks.choice C t) Λ x j.1 j.2 (physical C) s (max 10 p)
      ∂bracketMeasure C.L ∂Λ.fst ∂VisitLengthDensity.law d step

def rootPrice (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (1/2:ℝ)*(1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*
    pricePolynomial C.q⁻¹)

def localScorePrice (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (4*C.q⁻¹^4)*VisitImpulseLocalClockActualSelected.onePolynomial C

def localLagPrice (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal C.q⁻¹*VisitImpulseNativeHhatManuscriptPrice.price C

def clockPrice (C : Data d) : ℝ≥0∞ :=
  rootPrice C+1+localScorePrice C+localLagPrice C

private theorem a_le_sqrt (C : Data d) :
    ENNReal.ofReal C.a≤ENNReal.ofReal (Real.sqrt C.a) := by
  have ha := C.pars.1
  have hs := Real.sqrt_le_one.mpr C.pars.2.1
  have h₀ : 0≤Real.sqrt C.a := Real.sqrt_nonneg _
  have h₁ := Real.sq_sqrt ha.le
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [h₁,mul_nonneg h₀ (sub_nonneg.mpr hs)])

/-- Clock estimates of manuscript §6.5, not the entropy projection.
The actual initial remainder is compared to its signed C* integral.
The local p_A test is signed inside the expectation, and hhat·Delta
is charged on the original same physical selected fibre. All three
charges use the original common phase, length bank, and precision. -/
theorem manuscript : ∃Amin:ℕ,∀{d h:ℕ} (C : Data d) (_hA : Amin≤C.A) (_hH : h+1=C.H)
    (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
    (depth : ℕ) {ξ : ℝ} (_hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep step time : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let Budget := C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+
      ENNReal.ofReal (Precision.ε₀ C.A C.k)^2
    let g₁ := fun o : Realization d=>readScalar o step 0
    let g₂ := fun o : Realization d=>readScalar o step 1
    let n := fun o=> (paddedRows C.p (h+1) (Wn C.p h) (g₁ o) (g₂ o)).length
    let M := fun o=>State d (n o+1)
    let R := fun o=>lift (d:=d) (basis (0:Fin (n o+1)))
    let a := fun o=>paddedCoeff C.p (h+1) (Wn C.p h) (g₁ o) (g₂ o)
    let ζ := fun o (_ : Fin (n o))=>(1:ℝ)
    let b := fun o w=>observedColumn (spareCompletion (a o)) (Fin.last (n o)) (precisionGain (clip C w))
    let μ := fun o w=>rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time
      (g₁ o) (g₂ o) (paths C.p h) (ζ o) (clip C w)
    let sl := fun o=>sampleLength (1/16) (g₁ o) (g₂ o)
    let T := fun o=>chartT C.frame C.p1 (R o)
    let P := gibbs (scaledPotential C.U C.a)
    ∃ k : ℝ→Joint (Space d)→ℝ,
      (∀w≥10,ContDiff ℝ 2 (k w) ∧ (∀y,0<k w y) ∧
        (momentumObservedLaw Λ (precisionGain w) (√(1-(precisionGain w)^2))).map (WithLp.toLp 2)=
          densityLaw (stdGaussian (Joint (Space d))) (k w)) ∧
      ∃ e : ∀(o : Realization d), ℝ→ℝ→M o≃M o,
        (∀o w t,t∈IntTime→∀y,e o w t y=T o (t,y)) ∧
        let A := fun o w=>∫ y,j P (R o) (T o) (1/2) y ∂μ o w
        let L := fun o w (y : ℝ×M o)=>Real.log (obs (e o w y.1) (raw (k (clip C w)) (b o w)) y.2)-
          Real.log (rdens P (R o) y.1 y.2)
        let B := fun o r=>initVel (logDensity P (1-r^2)) (R o) r
        let V := fun o w r y=>adv (T o) (e o w r) r y-B o r y
        let D := fun o w r=>∫ y,∑ i : Fin d,post (rdens P (R o) r) (slice (L o w) r) (B o r) (V o w r)
          (Xdir (n o) i) 0 (coeff (a o) (ζ o) (clip C w) • Sdir (n o) i) 0 y
          ∂(μ o w).map (fun y=>T o (r,y))
        let Q := fun o w=>sl o*(∫ r in (0:ℝ)..(1/2),(initialCDF C.p r-r)*D o w r)
        (∫⁻ o,∫⁻ w,ENNReal.ofReal |A o w-Q o w| ∂bracketMeasure C.L ∂baseMeasure d)+
          localSigned C step Λ+localLag C step Λ ≤
            clockPrice C*ENNReal.ofReal (Real.sqrt C.a)*Budget := by
  obtain ⟨A₀,H₀⟩ := VisitInitialEntropyInitialSignedAverage.manuscript
  obtain ⟨A₁,H₁⟩ := VisitImpulseLocalEntropyInputSelected.manuscript
  obtain ⟨A₂,H₂⟩ := VisitImpulseNativeHhatAllClocks.actual
  refine ⟨max A₀ (max A₁ A₂),?_⟩
  intro d h C hA hH i a₀ u depth ξ hξ history jstep step time ν _ Ipos Λ hKL Budget g₁ g₂ n M R a ζ b μ sl T P
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  have hA₀ : A₀≤C.A := (le_max_left _ _).trans hA
  have hA₁ : A₁≤C.A := (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  have hA₂ : A₂≤C.A := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
  obtain ⟨k,hk,e,he,hI⟩ :=
    H₀ C hA₀ hH i a₀ u depth hξ history jstep step time ν Ipos hKL
  refine ⟨k,hk,e,he,?_⟩
  let aR := ENNReal.ofReal C.a
  let aS := ENNReal.ofReal (Real.sqrt C.a)
  have ahat : aR≤aS := a_le_sqrt C
  have ht : (0:ℝ)∈Icc 0 (1/2) := by norm_num
  have hK := H₁ C hA₁ Λ ν hKL step Ipos ht (physical C)
  have hL := H₂ C hA₂ step Λ ν hKL Ipos ht (physical C)
  have hb : VisitImpulseLocalClockActualSelected.manuscriptT C step Λ ν Ipos=Budget := rfl
  rw [hb] at hK hL
  have hk' : localSigned C step Λ≤localScorePrice C*aR*Budget := hK
  have hl' : localLag C step Λ≤localLagPrice C*aR*Budget := hL
  dsimp only
  refine (add_le_add (add_le_add hI hk') hl').trans ?_
  have hr : ENNReal.ofReal (1/2:ℝ)*(aR*
      (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*pricePolynomial C.q⁻¹)*Budget) =
      rootPrice C*aR*Budget := by unfold rootPrice; ring
  change (ENNReal.ofReal (1/2:ℝ)*(aR*
      (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*pricePolynomial C.q⁻¹)*Budget)+
        aS*Budget)+(localScorePrice C*aR*Budget)+(localLagPrice C*aR*Budget)≤
    clockPrice C*aS*Budget
  rw [hr]
  calc
    _≤ (rootPrice C*aS*Budget+aS*Budget)+(localScorePrice C*aS*Budget)+(localLagPrice C*aS*Budget) :=
      add_le_add (add_le_add (add_le_add (mul_le_mul' (mul_le_mul' le_rfl ahat) le_rfl) le_rfl)
        (mul_le_mul' (mul_le_mul' le_rfl ahat) le_rfl)) (mul_le_mul' (mul_le_mul' le_rfl ahat) le_rfl)
    _ = _ := by unfold clockPrice; ring

#print axioms sameSample
#print axioms samePrecision
#print axioms manuscript
end
end ColdStartV13.VisitImpulseClockEstimates
