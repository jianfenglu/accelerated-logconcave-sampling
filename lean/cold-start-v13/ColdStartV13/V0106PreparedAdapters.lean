import ColdStartV13.V0106EndToEndReceiver
import ColdStartV13.KineticPhaseEntropyBudget
import ColdStartV13.V0106BudgetArithmetic

/-! Exact borrowed ingredients for Prepared, independently of the
open endpoint gain/time and terminal projection theorems. The final
same-law aggregate and force inequalities and their price absorption
remain explicit inputs to this lean receiver. -/
namespace ColdStartV13.V0106PreparedAdapters
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
open VisitArrayConditioning ClockScheduledHstarPrice V0106PrefixReceiver V0106EndToEndReceiver
open KineticActualHistoryAveraging KineticLengthHistoryLaw KineticPhaseEntropyBudget
open KineticCanonicalFisherHistory
open GibbsCurvature ModerateInitializationEntropy HeatTail RandomLengthDisintegration
open ComparisonEntropySchedule Precision

noncomputable section
variable {d : ℕ}

theorem targetProbability (C : Data d) : IsProbabilityMeasure (gibbs (V C)) := by
  have hi : Integrable (fun x => Real.exp (-scaledPotential C.U C.a x)) volume :=
    scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
        C.hsc C.hU.continuous C.x₀ C.hmode)
  let : IsProbabilityMeasure (prior C) := priorProbability C
  have hEq : heatLaw (prior C) 1 = gibbs (V C) := (heat_potential_density hi).2.2
  rw [←hEq]
  exact ColdStartV13.HeatEndpoint.isProbabilityMeasure_heatLaw _ _

abbrev momentum (C : Data d) (j : ℕ) (k : Key j) :=
  sourceMomentumEntropy C.frame (n C) (theta C) j (gibbs (V C)) k

theorem theta_nonneg (C : Data d) : 0 ≤ theta C := by
  unfold theta Precision.ξ
  positivity

theorem momentum_nonneg (C : Data d) (j : ℕ) (k : Key j)
    (hf : h C j k ≠ ⊤) : 0 ≤ momentum C j k := by
  let P := pastKernel C.frame (n C) (theta C) j k
  let : IsProbabilityMeasure P := (pastKernel_markov C.frame (n C) (theta C) j).isProbabilityMeasure _
  let : IsProbabilityMeasure (gibbs (V C)) := targetProbability C
  change 0 ≤ (klDiv P ((gibbs (V C)).prod (stdGaussian (Space d)))).toReal -
    (klDiv P.fst (gibbs (V C))).toReal
  rw [←(phase_conditional_entropy_eq P (gibbs (V C)) (stdGaussian (Space d)) hf).2.2]
  exact ENNReal.toReal_nonneg

theorem weightedMomentum_nonneg (C : Data d) (j : ℕ) (k : Key j)
    (hf : h C j k ≠ ⊤) : 0 ≤ z C j k :=
  mul_nonneg (theta_nonneg C) (momentum_nonneg C j k hf)

abbrev preAt (C : Data d) [IsProbabilityMeasure (prior C)] (j : ℕ) (k : Key j) (s : ℝ) :=
  preNoiseEntropy C.frame (n C) (theta C) (prior C) j (k,s)
abbrev postAt (C : Data d) (j : ℕ) (k : Key j) (s : ℝ) := h C (j+1) (nextKey j k s)
abbrev nextReg (C : Data d) (j : ℕ) (k : Key j) (s : ℝ) := r C (j+1) (nextKey j k s)

/-- The precise existing V0106SourceHeat.retained hypothesis on the actual
fresh length law, with the required actual outgoing conditional KL. -/
def PointHeat (C : Data d) [IsProbabilityMeasure (prior C)] (j : ℕ) (k : Key j) : Prop :=
  ∀ᵐ s ∂lengthScalarLaw, preAt C j k s < ⊤ →
    postAt C j k s < ⊤ ∧
    0 ≤ nextReg C j k s ∧ nextReg C j k s ≤ (preAt C j k s).toReal-(postAt C j k s).toReal

/-- In particular the old finite pre-noise price makes the outgoing
KL finite. The two outgoing amounts use the true fresh length measure. -/
theorem heat (C : Data d) [IsProbabilityMeasure (prior C)] (j : ℕ) (k : Key j)
    (hPre : pre C j k ≠ ⊤) (point : PointHeat C j k)
    (iR : Integrable (nextReg C j k) lengthScalarLaw) :
    post C j k ≠ ⊤ ∧ 0 ≤ rNext C j k ∧ rNext C j k ≤ G C j k := by
  let : IsProbabilityMeasure (gibbs (V C)) := targetProbability C
  have mA : Measurable (preAt C j k) :=
    (preNoiseEntropy_measurable C.frame (n C) (theta C) (prior C) j).comp
      (measurable_const.prodMk (measurable_id : Measurable (id : ℝ→ℝ)))
  have mY : Measurable (postAt C j k) :=
    (sourcePhaseEntropy_measurable C.frame (n C) (theta C) (j+1) (gibbs (V C))).comp
       ((appendScalar_measurePreserving j).measurable.comp
           (measurable_const.prodMk (measurable_id : Measurable (id : ℝ→ℝ))))
  have hGood : ∀ᵐ s ∂lengthScalarLaw, postAt C j k s ≤ preAt C j k s ∧
      0 ≤ nextReg C j k s ∧ nextReg C j k s ≤ (preAt C j k s).toReal-(postAt C j k s).toReal := by
    filter_upwards [point,ae_lt_top mA hPre] with s hs hp
    obtain ⟨hy,hr,hh⟩ := hs hp
    exact ⟨(ENNReal.toReal_le_toReal hy.ne hp.ne).mp (by linarith only [hr,hh]),hr,hh⟩
  have hY : post C j k ≠ ⊤ :=
    ne_top_of_le_ne_top hPre (lintegral_mono_ae (hGood.mono fun _ hs => hs.1))
  have iA := integrable_toReal_of_lintegral_ne_top mA.aemeasurable hPre
  have iY := integrable_toReal_of_lintegral_ne_top mY.aemeasurable hY
  refine ⟨hY,integral_nonneg_of_ae (hGood.mono fun _ hs => hs.2.1), ?_⟩
  have hh := integral_mono_ae iR (iA.sub iY) (hGood.mono fun _ hs => hs.2.2)
  change (∫s,nextReg C j k s ∂lengthScalarLaw) ≤
    (∫s,(preAt C j k s).toReal-(postAt C j k s).toReal ∂lengthScalarLaw) at hh
  rw [integral_sub iA iY,pre_read C j k hPre,post_read C j k hY] at hh
  exact hh

/-- Exact scheduled root and force tariff consolidation for Prepared.
The unabsorbed q₀/clock prices may be large; only their actual calibrated
sum against sqrt(a) is required here, as in V0106ClockShrink. -/
theorem native_tariffs (C : Data d) [IsProbabilityMeasure (prior C)] (W : Reads d)
    (hist : Hist) (j : ℕ) {clock q₀ : ℝ} (hc : 0 ≤ clock) (hq : 0 ≤ q₀)
    (hs : (clock+2*q₀+6000)*Real.sqrt C.a ≤ V0106PaidPairDrop.tariff (alpha C)) :
    let k := pastLengths j hist
    h C j k ≠ ⊤ →
    (pre C j k).toReal-(h C j k).toReal ≤
      W.Q hist j+clock*Real.sqrt C.a*(M C hist j+z C j k+(eps C)^2)+6000*C.a*i C j k →
    W.F j k ≤ q₀*((theta C)^2*momentum C j k+C.a*(M C hist j+z C j k+(eps C)^2)) →
    ((pre C j k).toReal-(h C j k).toReal ≤
        W.Q hist j+V0106PaidPairDrop.tariff (alpha C)*T C hist j) ∧
      W.F j k ≤ V0106PaidPairDrop.tariff (alpha C)*T C hist j := by
  intro k ho hagg hforce
  have hk : 1 ≤ C.k := by have := C.k16; omega
  have hθ := V0106BudgetArithmetic.xi (A:=C.A) hk C.hk
  exact V0106BudgetArithmetic.combine hc hq C.pars.1.le C.pars.2.1
    (theta_nonneg C) hθ ENNReal.toReal_nonneg
    (canonicalFisher_nonneg _ _ _ _ _ _) (momentum_nonneg C j k ho) hs hagg hforce

/-- Assemble the literal stock row from the original Bochner receipts.
Only finite genuine prefix/maximum, source heat, average, aggregate,
force and calibrated price readbacks are supplied; both open upstream
inequalities are absent from this adapter. -/
theorem row (C : Data d) [IsProbabilityMeasure (prior C)] (W : Reads d)
    (E : Prices) (hist : Hist) (j : ℕ) :
    let k := pastLengths j hist
    h C j k ≠ ⊤ → pre C j k ≠ ⊤ → maxExtended C hist j ≠ ⊤ →
    PointHeat C j k → Integrable (nextReg C j k) lengthScalarLaw →
    (∫s,S C (j+1) (nextKey j k s) ∂lengthScalarLaw) =
      ScoreAlgebra.sharp (∫s,(postAt C j k s).toReal ∂lengthScalarLaw)
        (rNext C j k) (alpha C) (pNext C j k) →
    (∫s,(preAt C j k s).toReal ∂lengthScalarLaw)-(h C j k).toReal ≤
      W.Q hist j+V0106PaidPairDrop.tariff (alpha C)*T C hist j →
    W.F j k ≤ V0106PaidPairDrop.tariff (alpha C)*T C hist j →
    alpha C*E.length ≤ 1/16 →
    E.q*Real.sqrt C.a+6*E.gainTime ≤ 1/16777216 →
    Stock C W E hist j := by
  intro k ho hp hm hPoint iR hAvg hag hp' hl ht
  let : IsProbabilityMeasure (gibbs (V C)) := targetProbability C
  obtain ⟨hy,hR,hHeat⟩ := heat C j k hp hPoint iR
  rw [pre_read C j k hp] at hag
  rw [post_read C j k hy] at hAvg
  exact ⟨ho,hp,hm,weightedMomentum_nonneg C j k ho,hR,hHeat,hag,hp',hAvg,hl,ht⟩

end
end ColdStartV13.V0106PreparedAdapters
#assert_standard_axioms ColdStartV13.V0106PreparedAdapters.heat
#assert_standard_axioms ColdStartV13.V0106PreparedAdapters.native_tariffs
#assert_standard_axioms ColdStartV13.V0106PreparedAdapters.row
#print axioms ColdStartV13.V0106PreparedAdapters.row
