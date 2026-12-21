import ColdStartV13.V0106HistoryPressure
import ColdStartV13.V0106IndependentKinetic
import ColdStartV13.V0106ClockShrink
import ColdStartV13.StandardAxiomAudit

/-! The checked literal pressure supplies just the pressure field of
the original stock receipt, with the common native force readback.
This does not depend on the pre-noise aggregate or endpoint prices. -/
namespace ColdStartV13.V0106PreparedPressure
open MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning ClockScheduledHstarPrice GibbsCurvature
open V0106PrefixReceiver V0106EndToEndReceiver
open ScheduledComparisonLaw RandomLengthDisintegration KineticActualHistoryAveraging
open KineticCanonicalFisherHistory
open VisitMeanForcePressurePolynomial VisitMeanForceSurvivalBudget
open VisitImpulseClockQEnvelope (qEnvelope)
open V0106PaidPairDrop (tariff)
open scoped ENNReal
noncomputable section

private theorem sqrt_a_bound {d : ℕ} (C : Data d) : theta C ≤ Real.sqrt C.a := by
  have ha := C.pars.1
  have hden : 0 < C.κ+C.a := by linarith [C.hk]
  have hone : 1 ≤ C.κ+C.a := by linarith [C.hk]
  have hm : Precision.m C.A C.k C.κ ≤ C.a := by
    change C.a/(C.κ+C.a) ≤ C.a
    exact (div_le_iff₀ hden).2
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hone ha.le)
  unfold theta Precision.ξ
  calc
    _ ≤ (1/32:ℝ)*Real.sqrt C.a :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num)
    _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) (by norm_num)

/-- The exact `Stock.pressure` field for any original read family with the
native force. The final composition's measured read updates only Δ, so
its native force equality is reflexivity. -/
theorem actual (W : ReadsOf)
    (hW : ∀ {d : ℕ} (C : Data d) j k, (W C).F j k = V0106IndependentKinetic.force C j k) :
    ∃ N : ℕ, ∀ {d : ℕ} (C : Data d), N ≤ C.A →
      ∀ (hist : Hist) j, h C j (pastLengths j hist) ≠ ⊤ →
        maxExtended C hist j ≠ ⊤ → 0 ≤ z C j (pastLengths j hist) →
        (W C).F j (pastLengths j hist) ≤ tariff (alpha C)*T C hist j := by
  obtain ⟨N₀,hPressure⟩ := V0106HistoryPressure.pressure
  let δ : ℝ := 1/16777216
  obtain ⟨N₁,hShrink⟩ := V0106ClockShrink.native 0 δ (by norm_num) (by norm_num [δ]) 0
  refine ⟨max N₀ N₁,?_⟩
  intro d C hA hist j hOld hMax hZ
  let k := pastLengths j hist
  let Λ := phaseLaw C.frame (n C) (theta C) hist j
  let ν := gibbs (V C)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist j).1
  have hPhase : pastKernel C.frame (n C) (theta C) j k = Λ :=
    pastKernel_eq_frozenPhase C.frame (n C) (theta C) j hist
  have hKL : klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤ := by
    change klDiv (pastKernel C.frame (n C) (theta C) j k) (ν.prod (stdGaussian (Space d))) ≠ ⊤ at hOld
    rwa [hPhase] at hOld
  let K := sourceMomentumEntropy C.frame (n C) (theta C) j ν k
  have hEx : Data.excess Λ ν = ENNReal.ofReal K := by
    unfold Data.excess K sourceMomentumEntropy sourcePhaseEntropy sourcePositionEntropy
    rw [hPhase]
  have hM : C.maximum j Λ = ENNReal.ofReal (M C hist j) := by
    change C.maximum j Λ = ENNReal.ofReal ((C.maximum j Λ).toReal)
    exact (ENNReal.ofReal_toReal hMax).symm
  have hθp : 0 < theta C := (VisitMeanForceManuscriptPressure.parameter_range C).1
  have he : 0 ≤ eps C := (Precision.ε₀_pos (A:=C.A) (show 1≤C.k from (by decide : 1≤16).trans C.k16)).le
  have hM₀ : 0 ≤ M C hist j := ENNReal.toReal_nonneg
  let X := M C hist j+z C j k+(eps C)^2
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hI : 0 ≤ i C j k := canonicalFisher_nonneg _ _ _ _ _ _
  have hXle : X ≤ T C hist j := by
    change M C hist j+z C j k+(eps C)^2 ≤ M C hist j+i C j k+z C j k+(eps C)^2
    linarith only [hI]
  have hZle : z C j k ≤ T C hist j := by
    change z C j k ≤ M C hist j+i C j k+z C j k+(eps C)^2
    linarith only [hM₀,hI,sq_nonneg (eps C)]
  have hPT : pressureT C j Λ ν 0=ENNReal.ofReal X := by
    unfold pressureT
    rw [add_zero,hM,hEx,←ENNReal.ofReal_mul hθp.le,←ENNReal.ofReal_pow he]
    change ENNReal.ofReal (M C hist j) + ENNReal.ofReal (z C j k) +
      ENNReal.ofReal ((eps C)^2) = ENNReal.ofReal X
    rw [←ENNReal.ofReal_add hM₀ hZ,←ENNReal.ofReal_add (add_nonneg hM₀ hZ) (sq_nonneg (eps C))]
  have hRaw := hPressure C ((le_max_left _ _).trans hA) hist j j hKL
  change ENNReal.ofReal (V0106IndependentKinetic.force C j k) ≤
    qPolynomial C.q⁻¹*(ENNReal.ofReal ((theta C)^2)*Data.excess Λ ν+
      ENNReal.ofReal C.a*pressureT C j Λ ν 0) at hRaw
  rw [hEx,hPT,←ENNReal.ofReal_mul (sq_nonneg (theta C)),
    ←ENNReal.ofReal_mul C.pars.1.le] at hRaw
  have hs : C.a ≤ Real.sqrt C.a := by
    apply (Real.le_sqrt C.pars.1.le C.pars.1.le).2
    nlinarith only [mul_nonneg C.pars.1.le (sub_nonneg.mpr C.pars.2.1)]
  have hK : (theta C)^2*K ≤ Real.sqrt C.a*T C hist j := by
    calc
      _ = theta C*z C j k := by change (theta C)^2*K=theta C*(theta C*K); ring
      _ ≤ Real.sqrt C.a*z C j k := mul_le_mul_of_nonneg_right (sqrt_a_bound C) hZ
      _ ≤ _ := mul_le_mul_of_nonneg_left hZle (Real.sqrt_nonneg _)
  have hA' : C.a*X ≤ Real.sqrt C.a*T C hist j :=
    mul_le_mul hs hXle hX (Real.sqrt_nonneg _)
  have ha : V0106Scale.alpha C.A C.k = alpha C := by
    rw [alpha_dyadic]
    exact V0106Scale.alpha_native C.A C.s
  have hFit := (hShrink C ((le_max_right _ _).trans hA)).2
  have heq : δ*V0106Scale.alpha C.A C.k=tariff (alpha C) := by
    rw [ha]
    unfold δ tariff
    ring
  rw [heq] at hFit
  have h2 : 2*qPolynomial C.q⁻¹*ENNReal.ofReal (Real.sqrt C.a) ≤ ENNReal.ofReal (tariff (alpha C)) := by
    have h2' : 2*qPolynomial C.q⁻¹ ≤ qEnvelope C.q⁻¹+2*qPolynomial C.q⁻¹+6000 :=
      (self_le_add_left _ _).trans (self_le_add_right _ _)
    exact (mul_le_mul' h2' le_rfl).trans hFit
  have ht : 0 ≤ tariff (alpha C) := by unfold tariff; rw [alpha_dyadic]; positivity
  have hT : 0 ≤ T C hist j := hX.trans hXle
  rw [hW]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht hT)).mp
  calc
    _ ≤ _ := hRaw
    _ ≤ qPolynomial C.q⁻¹*(ENNReal.ofReal (Real.sqrt C.a*T C hist j)+
        ENNReal.ofReal (Real.sqrt C.a*T C hist j)) :=
      mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hK) (ENNReal.ofReal_le_ofReal hA'))
    _ = (2*qPolynomial C.q⁻¹*ENNReal.ofReal (Real.sqrt C.a))*ENNReal.ofReal (T C hist j) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),←two_mul]
      ac_rfl
    _ ≤ ENNReal.ofReal (tariff (alpha C))*ENNReal.ofReal (T C hist j) :=
      mul_le_mul' h2 le_rfl
    _ = _ := (ENNReal.ofReal_mul ht).symm

end
end ColdStartV13.V0106PreparedPressure

#assert_standard_axioms ColdStartV13.V0106PreparedPressure.actual
#print axioms ColdStartV13.V0106PreparedPressure.actual

