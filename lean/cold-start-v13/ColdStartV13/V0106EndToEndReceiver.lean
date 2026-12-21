import ColdStartV13.V0106PrefixReceiver
import ColdStartV13.V0106NormalizedFinalReceiver
import ColdStartV13.VisitFinalAnalyticData

/-! V01.06 and V01.07 receivers from the exact row-by-row proposition.
The adapter to the full executable is checked separately from
the cold stock analytic convergence source. Slow production donors can
be supplied as ordinary theorem arguments, never admitted axioms. -/
namespace ColdStartV13.V0106EndToEndReceiver
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VisitArrayConditioning ClockScheduledHstarPrice GibbsCurvature
open V0106PrefixReceiver V0106NormalizedFinalReceiver
open ConditionSplitAbsorption Precision RandomLengthDisintegration
open V13OriginalNormalization VisitScheduledActualOutput V0107Theorem V0107Main

noncomputable section

abbrev ReadsOf := ∀ {d : ℕ}, Data d → Reads d
abbrev PricesOf := ∀ {d : ℕ}, Data d → Prices

/-- Probability of the exact scaled Gibbs prior, as required by the
original pre-noise reference kernel. -/
theorem priorProbability {d : ℕ} (C : Data d) : IsProbabilityMeasure (prior C) := by
  exact gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))

def admissible {d : ℕ} (C : Data d) : Prop :=
  C.cutoff = thresholdPower ∧ 1 ≤ d ∧ 0 < C.eps ∧ C.eps ≤ 1/4 ∧
    C.U 0 = 0 ∧ (∀ x, C.U 0 ≤ C.U x)

/-- Stock entropy, history, exact-force, and calibration data required by
the genuine original step, separate from the two open main estimates. -/
def Prepared (W : ReadsOf) (E : PricesOf) : Prop :=
  ∃ N : ℕ, ∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d), N ≤ C.A → admissible C →
    let _ : IsProbabilityMeasure (prior C) := priorProbability C
    ∀ j < steps C.A C.k C.s C.κ, ∀ᵐ k ∂pastLaw j,
      ∃ hist, pastLengths j hist = k ∧
        (post C j k ≠ ⊤ → Stock C (W C) (E C) hist j)

/-- V09.03 supplies the signed terminal projection for genuine histories,
including its separately established original Gaussian case. -/
def TerminalProjection (W : ReadsOf) (E : PricesOf) : Prop :=
  ∃ N : ℕ, ∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d), N ≤ C.A → admissible C →
    let _ : IsProbabilityMeasure (prior C) := priorProbability C
    ∀ hist j, j < steps C.A C.k C.s C.κ →
      Stock C (W C) (E C) hist j → ProjectionBill C (W C) (E C) hist j

/-- V08.08 supplies the gain/time bill for the same signed reads and bound. -/
def GainTime (W : ReadsOf) (E : PricesOf) : Prop :=
  ∃ N : ℕ, ∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d), N ≤ C.A → admissible C →
    let _ : IsProbabilityMeasure (prior C) := priorProbability C
    ∀ hist j, j < steps C.A C.k C.s C.κ →
      Stock C (W C) (E C) hist j → GainTimeBill C (W C) (E C) hist j

/-- Scheduled convergence specialized to normalized physical coordinates.
V0106NativeOutput.canonical and V0106EntropyFunctional.fit_of_drop
provide the production witness once W.F is the actual history force. -/
def Convergence (W : ReadsOf) : Prop :=
  ∃ N : ℕ, ∀ {d : ℕ} [Nontrivial (Space d)] {U : Space d → ℝ}
    (hD : Differentiable ℝ U) (hG : LipschitzWith 1 (gradient U))
    {κ : ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hMode : ∀ x, U 0 ≤ U x) {A : ℕ} (_hN : N ≤ A)
    (hAB : 16*(thresholdPower+10) ≤ A) {ε : ℝ} (_he : 0 < ε) (_hu : ε ≤ 1/4)
    (_hd : 1 ≤ d) (hb : ((1:ℝ≥0):ℝ)/κ⁻¹ ≤ size d ε^thresholdPower),
    let C := VisitFinalAnalyticData.actual hD 0 (inv_pos.mpr (zero_lt_one.trans_le hk))
      hSC hG hMode hAB hb
    let _ : IsProbabilityMeasure (prior C) := priorProbability C
    OriginalDrop C (W C) →
      TVTransfer.eventTV (actualOutput U 0 1 A ε κ) (gibbs U) ≤ ε

/-- Literal marginal of the same addressed actualJoint tape, definitionally
the law called idealMixedPhase by the full terminal-marginals module. -/
def comparisonPhase {d : ℕ} (C : Data d) (j : ℕ) : Measure (Space d × Space d) :=
  (actualJoint C.frame (n C) (theta C) j).snd

/-- The exact Lemma 3 conclusion consumed on p.21: entropy at N and the
uniform preterminal second-moment control for the implementation transfer. -/
def KineticEnding {d : ℕ} (C : Data d) : Prop :=
  let N := steps C.A C.k C.s C.κ
  (∫⁻ k, h C N k ∂pastLaw N) ≤ ENNReal.ofReal (2*eps C) ∧
  ∀ j ≤ N, Integrable (fun w : Space d × Space d => ‖w.1‖^2+‖w.2‖^2)
    (comparisonPhase C j) ∧
    (∫ w : Space d × Space d, ‖w.1‖^2+‖w.2‖^2 ∂comparisonPhase C j) ≤
      324*((d:ℝ)*C.L/m C.A C.k C.κ)

/-- Only the source-step-to-kinetic implication. In production the
comparison sandwich is supplied by V0106EntropyFunctional and the
remaining transport by VisitScheduledKineticMoments. -/
def KineticClosure (W : ReadsOf) : Prop :=
  ∃ N : ℕ, ∀ {d : ℕ} [Nontrivial (Space d)] (C : Data d), N ≤ C.A → admissible C →
    let _ : IsProbabilityMeasure (prior C) := priorProbability C
    OriginalDrop C (W C) → KineticEnding C

/-- The separate point-query and Pinsker/rescaling seam: no hypothesis
about the original output's accuracy. V0704DriverKernel fixes the local
block and decoder bounds for the actual tape. -/
def PhysicalTransfer : Prop :=
  ∃ N : ℕ, ∀ {d : ℕ} [Nontrivial (Space d)] {U : Space d → ℝ}
    (hD : Differentiable ℝ U) (hG : LipschitzWith 1 (gradient U))
    {κ : ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hMode : ∀ x, U 0 ≤ U x) {A : ℕ} (_hN : N ≤ A)
    (hAB : 16*(thresholdPower+10) ≤ A) {ε : ℝ} (_he : 0 < ε) (_hu : ε ≤ 1/4)
    (_hd : 1 ≤ d) (hb : ((1:ℝ≥0):ℝ)/κ⁻¹ ≤ size d ε^thresholdPower),
    let C := VisitFinalAnalyticData.actual hD 0 (inv_pos.mpr (zero_lt_one.trans_le hk))
      hSC hG hMode hAB hb
    KineticEnding C →
      TVTransfer.eventTV (actualOutput U 0 1 A ε κ) (gibbs U) ≤ ε

theorem convergence_of_parts {W : ReadsOf} (kin : KineticClosure W)
    (impl : PhysicalTransfer) : Convergence W := by
  obtain ⟨N, hKin⟩ := kin
  obtain ⟨M, hImpl⟩ := impl
  refine ⟨max N M, ?_⟩
  intro d _ U hD hG κ hk hSC hMode A hA hAB ε he hu hd hb C _ hDrop
  have hOK : admissible C := by
    refine ⟨rfl, hd, he, hu, ?_, C.hmode⟩
    change normalized U 0 1 0 = 0
    exact normalized_zero U 0 1
  have hN : N ≤ C.A := by change N ≤ A; omega
  exact hImpl hD hG hk hSC hMode (by omega : M ≤ A) hAB he hu hd hb (hKin C hN hOK hDrop)

/-- Exact V01.06 receiver (moderate TV at a universal threshold), before
instantiating the two named open upstream estimates and stock receipts. -/
theorem canonical {W : ReadsOf} {E : PricesOf}
    (ready : Prepared W E) (proj : TerminalProjection W E) (gain : GainTime W E)
    (converge : Convergence W) :
    ∃ N : ℕ, ∀ A : ℕ, N ≤ A → CanonicalModerate A := by
  obtain ⟨N₁, preps⟩ := ready
  obtain ⟨N₂, projects⟩ := proj
  obtain ⟨N₃, gains⟩ := gain
  obtain ⟨N₄, close⟩ := converge
  refine ⟨max (16*(thresholdPower+10)) (max N₁ (max N₂ (max N₃ N₄))), ?_⟩
  intro A hA d hd U hD hG κ hk hSC _hzero hMode ε he hu hb
  let : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R:=ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hAB : 16*(thresholdPower+10) ≤ A := by omega
  have hh : ((1:ℝ≥0):ℝ)/κ⁻¹ = κ := by simp
  have hb' : ((1:ℝ≥0):ℝ)/κ⁻¹ ≤ size d ε^thresholdPower := by simpa only [hh] using hb
  let hm : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hk)
  let C := VisitFinalAnalyticData.actual hD 0 hm hSC hG hMode hAB hb'
  let : IsProbabilityMeasure (prior C) := priorProbability C
  have hOK : admissible C := by
    refine ⟨rfl, hd, he, hu, ?_, C.hmode⟩
    change normalized U 0 1 0 = 0
    exact normalized_zero U 0 1
  have h₁ : N₁ ≤ C.A := by change N₁ ≤ A; omega
  have h₂ : N₂ ≤ C.A := by change N₂ ≤ A; omega
  have h₃ : N₃ ≤ C.A := by change N₃ ≤ A; omega
  exact close hD hG hk hSC hMode (by omega : N₄ ≤ A) hAB he hu hd hb'
    (allPrefixes C (W C) (E C) (preps C h₁ hOK) (projects C h₂ hOK) (gains C h₃ hOK))

/-- V01.06 on the original dispatcher, before the final resource wrapper. -/
theorem original {W : ReadsOf} {E : PricesOf}
    (ready : Prepared W E) (proj : TerminalProjection W E) (gain : GainTime W E)
    (converge : Convergence W) :
    ∃ N : ℕ, ∀ A : ℕ, N ≤ A → ∀ d : ℕ, OriginalAccuracy (Space d) A := by
  obtain ⟨N, hCan⟩ := canonical ready proj gain converge
  refine ⟨max 3 N, ?_⟩
  intro A hA d
  exact V0106NormalizedFinalReceiver.original ((le_max_left _ _).trans hA)
    (hCan A ((le_max_right _ _).trans hA))

/-- The two cost bounds and original nonmoderate branch are already proved.
No hypotheses on any executable tape or alternative law are introduced. -/
theorem native {W : ReadsOf} {E : PricesOf}
    (ready : Prepared W E) (proj : TerminalProjection W E) (gain : GainTime W E)
    (converge : Convergence W) :
    ∃ A : ℕ, 0 < ConditionDispatch.finalConstant A ∧ ∀ d : ℕ, NativeMain A d :=
  V0106NormalizedFinalReceiver.native (canonical ready proj gain converge)

end
end ColdStartV13.V0106EndToEndReceiver
#assert_standard_axioms ColdStartV13.V0106EndToEndReceiver.convergence_of_parts
#assert_standard_axioms ColdStartV13.V0106EndToEndReceiver.canonical
#assert_standard_axioms ColdStartV13.V0106EndToEndReceiver.original
#assert_standard_axioms ColdStartV13.V0106EndToEndReceiver.native
#print axioms ColdStartV13.V0106EndToEndReceiver.native
