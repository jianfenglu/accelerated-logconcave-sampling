import ColdStartV13.V0106PhysicalBill
import ColdStartV13.V0106PreparedAdapters
import ColdStartV13.V0106ClockShrink
import ColdStartV13.VisitImpulseClockQEnvelope
import ColdStartV13.VisitMeanForceManuscriptPressure

/-! The physical all-history clock invoice gives the exact prepared aggregate.
The two retained entropies, scheduled table maximum and compact root signed
observable here are precisely the fields of the original stock row. -/
namespace ColdStartV13.V0106PreparedAggregate
open MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning ClockScheduledHstarPrice GibbsCurvature
open V0106PrefixReceiver V0106EndToEndReceiver V0106PreparedAdapters
open ScheduledComparisonLaw RandomLengthDisintegration KineticActualHistoryAveraging
open KineticCanonicalFisherHistory KineticLengthHistoryLaw OuterTableColumns
open VisitImpulseClockEstimates (clockPrice)
open VisitImpulseClockQEnvelope (qEnvelope)
open VisitMeanForcePressurePolynomial (qPolynomial)
open V0106PaidPairDrop (tariff)
open scoped ENNReal
noncomputable section

/-- The literal signed compact root integral; there is no free chart, cutoff,
precision law, choice of loop address, or absolute-value replacement. -/
def root {d : ℕ} (C : Data d) (hist : Hist) (j : ℕ) : ℝ :=
  let Λ := phaseLaw C.frame (n C) (theta C) hist j
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist j).1
  ∫ s,∫ w,VisitEdropInitialCompactSigned.value (h:=n C) C.frame Λ (s,w)
    ∂bracketMeasure C.L ∂lengthScalarLaw

theorem depth {d : ℕ} (C : Data d) : n C+1=C.H ∧ n C ≤ C.k := by
  have h := C.k16
  unfold n ClockScheduledHstarPrice.Data.H
  omega

/-- Specialize the checked original all-history bill, with the same time index
`j` in the genuine maximum and preparation, before absorbing its absolute
charges against the existing calibrated dyadic tariff. -/
theorem actual (W : ReadsOf) (hW : ∀ {d : ℕ} (C : Data d) hist j, (W C).Q hist j = root C hist j) :
    ∃ N : ℕ, ∀ {d : ℕ} (C : Data d), N ≤ C.A → C.U 0=0 → (∀ x,C.U 0≤C.U x) →
    let _ : IsProbabilityMeasure (prior C) := priorProbability C
    ∀ (hist : Hist) j, h C j (pastLengths j hist) ≠ ⊤ → maxExtended C hist j ≠ ⊤ →
      (∫ s,(preAt C j (pastLengths j hist) s).toReal ∂lengthScalarLaw) - (h C j (pastLengths j hist)).toReal ≤
        (W C).Q hist j + tariff (alpha C) * T C hist j := by
  obtain ⟨N₀,H₀⟩ := V0106PhysicalBill.actual
  let δ : ℝ := 1/16777216
  obtain ⟨N₁,H₁⟩ := V0106ClockShrink.native 0 δ (by norm_num) (by norm_num [δ]) 0
  refine ⟨max N₀ N₁,?_⟩
  intro d C hA h0 hm hPrior hist j hOld hMax
  let k := pastLengths j hist
  let Λ := phaseLaw C.frame (n C) (theta C) hist j
  let ν := gibbs (V C)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist j).1
  let K := momentum C j k
  let X := M C hist j+z C j k+(eps C)^2
  have hθ := (VisitMeanForceManuscriptPressure.parameter_range C).1
  have hI : 0 ≤ i C j k := canonicalFisher_nonneg _ _ _ _ _ _
  have hM : 0≤M C hist j := ENNReal.toReal_nonneg
  have hz : 0≤z C j k := weightedMomentum_nonneg C j k hOld
  have he : 0≤eps C := (Precision.ε₀_pos (A:=C.A) ((by decide : 1≤16).trans C.k16)).le
  have hx : 0≤X := by dsimp only [X]; positivity
  have hEx : Data.excess Λ ν=ENNReal.ofReal K := by
    unfold Data.excess K momentum sourceMomentumEntropy sourcePhaseEntropy sourcePositionEntropy
    rw [pastKernel_eq_frozenPhase]
  have hMax' : C.maximum j Λ=ENNReal.ofReal (M C hist j) := (ENNReal.ofReal_toReal hMax).symm
  have hB : VisitEdropInitialPaidSignedQ.budget C j Λ ν 0=ENNReal.ofReal X := by
    unfold VisitEdropInitialPaidSignedQ.budget
    rw [add_zero,hMax',hEx,←ENNReal.ofReal_mul hθ.le,←ENNReal.ofReal_pow he]
    change ENNReal.ofReal (M C hist j)+ENNReal.ofReal (z C j k)+ENNReal.ofReal ((eps C)^2)=ENNReal.ofReal X
    rw [←ENNReal.ofReal_add hM hz,←ENNReal.ofReal_add (add_nonneg hM hz) (sq_nonneg (eps C))]
  obtain ⟨hH,hh⟩ := depth C
  have hpay := H₀ C ((le_max_left _ _).trans hA) hH hh hθ hist j j j h0 hm hOld
  change (∫ s,(preAt C j k s).toReal ∂lengthScalarLaw)-(h C j k).toReal ≤
    root C hist j+(clockPrice C*ENNReal.ofReal (Real.sqrt C.a)*VisitEdropInitialPaidSignedQ.budget C j Λ ν 0).toReal+6000*C.a*i C j k at hpay
  have hα : V0106Scale.alpha C.A C.k=alpha C := by
    rw [alpha_dyadic]
    exact V0106Scale.alpha_native C.A C.s
  have hfit := (H₁ C ((le_max_right _ _).trans hA)).2
  rw [hα,show δ*alpha C=tariff (alpha C) by unfold δ tariff; ring] at hfit
  have hτ : 0≤tariff (alpha C) := by unfold tariff alpha; positivity
  have hFee : clockPrice C*ENNReal.ofReal (Real.sqrt C.a) ≤ ENNReal.ofReal (tariff (alpha C)) :=
    (mul_le_mul' ((VisitImpulseClockQEnvelope.actual C).trans
      ((self_le_add_right (qEnvelope C.q⁻¹) (2*qPolynomial C.q⁻¹)).trans (self_le_add_right _ _))) le_rfl).trans hfit
  have h6000 : (6000:ℝ≥0∞)*ENNReal.ofReal (Real.sqrt C.a) ≤ ENNReal.ofReal (tariff (alpha C)) :=
    (mul_le_mul' (self_le_add_left _ _) le_rfl).trans hfit
  have hs : C.a≤Real.sqrt C.a := by
    apply (Real.le_sqrt C.pars.1.le C.pars.1.le).2
    nlinarith only [mul_nonneg C.pars.1.le (sub_nonneg.mpr C.pars.2.1)]
  have hSeed : 6000*C.a≤tariff (alpha C) := by
    have hle : ENNReal.ofReal (6000*C.a)≤ENNReal.ofReal (tariff (alpha C)) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0≤(6000:ℝ))]
      exact (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hs)).trans (by simpa using h6000)
    exact (ENNReal.ofReal_le_ofReal_iff hτ).mp hle
  have hClock : (clockPrice C*ENNReal.ofReal (Real.sqrt C.a)*VisitEdropInitialPaidSignedQ.budget C j Λ ν 0).toReal ≤ tariff (alpha C)*X := by
    rw [hB]
    have hle := mul_le_mul' hFee (le_refl (ENNReal.ofReal X))
    rw [←ENNReal.ofReal_mul hτ] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hτ hx))
  rw [hW C hist j]
  have hT : T C hist j=X+i C j k := by dsimp only [T,X]; ring
  calc
    _ ≤ root C hist j + (clockPrice C*ENNReal.ofReal (Real.sqrt C.a)*VisitEdropInitialPaidSignedQ.budget C j Λ ν 0).toReal+6000*C.a*i C j k := hpay
    _ ≤ root C hist j + tariff (alpha C)*X+tariff (alpha C)*i C j k := add_le_add (add_le_add_right hClock _) (mul_le_mul_of_nonneg_right hSeed hI)
    _ = _ := by rw [hT]; ring

end
end ColdStartV13.V0106PreparedAggregate
#assert_standard_axioms ColdStartV13.V0106PreparedAggregate.actual
#print axioms ColdStartV13.V0106PreparedAggregate.actual
