import ColdStartV13.V0106SignedGapReceiver
import ColdStartV13.ComparisonEntropySchedule
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitCanonicalSharpPair
import ColdStartV13.VisitSharpPosition
import ColdStartV13.VisitSharpMomentum
import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.Quadrature

/-! An indexed receiver for the literal source step. Both pending price
statements consume the same physical prefix, and the scalar endpoint and
root-clock read are shared. They do not choose substitute heat, score, KL,
or maximum coordinates. The separate stock verification gates and the
uncompiled convergence bridge remain explicit hypotheses. -/
namespace ColdStartV13.V0106PrefixReceiver
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VisitArrayConditioning ClockScheduledHstarPrice
open ModerateInitializationEntropy GibbsCurvature Precision Quadrature
open KineticActualHistoryAveraging KineticCanonicalFisherHistory KineticLengthHistoryLaw
open ScheduledComparisonLaw RandomLengthDisintegration ComparisonEntropySchedule
open VisitSharpObservationKernel VisitController
open KineticSourceClockSelector VisitOuterArithmetic PhysicalLengthReplay

noncomputable section
variable {d : ℕ}
abbrev Hist := ℕ → ℝ × ℝ
abbrev Key (j : ℕ) := Fin j → ℝ
abbrev n (C : Data d) := C.H - 1
abbrev theta (C : Data d) := ξ C.A C.k C.κ
abbrev eps (C : Data d) := ε₀ C.A C.k
abbrev V (C : Data d) := J (scaledPotential C.U C.a)
abbrev prior (C : Data d) := gibbs (scaledPotential C.U C.a)
def alpha (C : Data d) : ℝ := (Real.sqrt (order (gridN C.p) : ℝ))⁻¹

theorem alpha_dyadic (C : Data d) : alpha C = ((2:ℝ)^C.p)⁻¹ := by
  unfold alpha
  rw [order_gridN C.p C.p1,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_sq (by positivity)]
abbrev nextKey (j : ℕ) (k : Key j) (s : ℝ) := appendScalar j (k,s)

def h (C : Data d) (j : ℕ) (k : Key j) : ℝ≥0∞ :=
  sourcePhaseEntropy C.frame (n C) (theta C) (j) (gibbs (V C)) k

def i (C : Data d) (j : ℕ) (k : Key j) : ℝ :=
  canonicalFisher C.frame (n C) (theta C) (V C) j k
def z (C : Data d) (j : ℕ) (k : Key j) : ℝ :=
  theta C * sourceMomentumEntropy C.frame (n C) (theta C) j (gibbs (V C)) k
def r (C : Data d) (j : ℕ) (k : Key j) : ℝ :=
  sourceRegularizer C.frame (n C) (theta C) (V C) (1/32) j k
def p (C : Data d) (j : ℕ) (k : Key j) : ℝ :=
  VisitCanonicalSharpPair.pair (bracketLaw C.frame (n C) (theta C) C.L)
    (VisitSharpPosition.mark C.frame (n C) (theta C) (V C))
    (VisitSharpMomentum.mark C.frame (n C) (theta C)) j k
def maxExtended (C : Data d) (hist : Hist) (j : ℕ) : ℝ≥0∞ :=
  let Λ := phaseLaw C.frame (n C) (theta C) hist j
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist j).1
  C.maximum j Λ
def M (C : Data d) (hist : Hist) (j : ℕ) : ℝ := (maxExtended C hist j).toReal
def T (C : Data d) (hist : Hist) (j : ℕ) : ℝ :=
  M C hist j + i C j (pastLengths j hist) + z C j (pastLengths j hist) + (eps C)^2
def S (C : Data d) (j : ℕ) (k : Key j) : ℝ :=
  VisitCanonicalSharpPair.sharp C.frame (n C) (theta C) (V C) (alpha C)
    (bracketLaw C.frame (n C) (theta C) C.L)
    (VisitSharpPosition.mark C.frame (n C) (theta C) (V C))
    (VisitSharpMomentum.mark C.frame (n C) (theta C)) j k
def pre (C : Data d) [IsProbabilityMeasure (prior C)] (j : ℕ) (k : Key j) : ℝ≥0∞ :=
  ∫⁻ s, preNoiseEntropy C.frame (n C) (theta C) (prior C) j (k,s) ∂lengthScalarLaw
def post (C : Data d) (j : ℕ) (k : Key j) : ℝ≥0∞ :=
  ∫⁻ s, h C (j+1) (nextKey j k s) ∂lengthScalarLaw
theorem pre_read (C : Data d) [IsProbabilityMeasure (prior C)] (j : ℕ) (k : Key j)
    (hf : pre C j k ≠ ⊤) :
    (∫ s, (preNoiseEntropy C.frame (n C) (theta C) (prior C) j (k,s)).toReal
      ∂lengthScalarLaw) = (pre C j k).toReal := by
  have hk : Measurable (fun s : ℝ => (k,s)) :=
    (measurable_const : Measurable (fun _ : ℝ => k)).prodMk measurable_id
  have hm : Measurable (fun s : ℝ => preNoiseEntropy C.frame (n C) (theta C) (prior C) j (k,s)) :=
    (preNoiseEntropy_measurable C.frame (n C) (theta C) (prior C) j).comp hk
  exact integral_toReal hm.aemeasurable (ae_lt_top hm hf)

theorem post_read (C : Data d) [IsProbabilityMeasure (gibbs (V C))] (j : ℕ) (k : Key j)
    (hf : post C j k ≠ ⊤) :
    (∫ s, (h C (j+1) (nextKey j k s)).toReal ∂lengthScalarLaw) = (post C j k).toReal := by
  have hk : Measurable (fun s : ℝ => (k,s)) :=
    (measurable_const : Measurable (fun _ : ℝ => k)).prodMk measurable_id
  have hm : Measurable (fun s : ℝ => h C (j+1) (nextKey j k s)) :=
    (sourcePhaseEntropy_measurable C.frame (n C) (theta C) (j+1) (gibbs (V C))).comp
      ((appendScalar_measurePreserving j).measurable.comp hk)
  exact integral_toReal hm.aemeasurable (ae_lt_top hm hf)

def G (C : Data d) [IsProbabilityMeasure (prior C)] (j : ℕ) (k : Key j) : ℝ :=
  (pre C j k).toReal - (post C j k).toReal
def pNext (C : Data d) (j : ℕ) (k : Key j) : ℝ :=
  ∫ s, p C (j+1) (nextKey j k s) ∂lengthScalarLaw
def rNext (C : Data d) (j : ℕ) (k : Key j) : ℝ :=
  ∫ s, r C (j+1) (nextKey j k s) ∂lengthScalarLaw

/-- The initial root-clock read, full pairing difference and physical
force invoice are the three readbacks. In the production instantiation,
use respectively the literal compact signed root clock, the measured full
pairing minus the current pairing, and the history mean force. -/
structure Reads (d : ℕ) where
  Q : Hist → ℕ → ℝ
  Δ : Hist → ℕ → ℝ
  F : ∀ j, Key j → ℝ

/-- The fixed L polynomial, q⁻¹ polynomial, and gain/time remainder
coefficient. In particular no coefficient divides by M or by T. -/
structure Prices where
  length : ℝ
  q : ℝ
  gainTime : ℝ

def budget (C : Data d) (W : Reads d) (j : ℕ) (k : Key j) : ℝ :=
  4*((eps C)^2*(1+(h C j k).toReal)+S C j k-
    (∫ s, S C (j+1) (nextKey j k s) ∂lengthScalarLaw)- W.F j k) - r C j k

/-- The two upstream estimates, with literal entropy and maximum
coordinates. The same reads, histories and price constants are required. -/
def ProjectionBill (C : Data d) [IsProbabilityMeasure (prior C)] (W : Reads d)
    (E : Prices) (hist : Hist) (j : ℕ) : Prop :=
  let k := pastLengths j hist
  W.Δ hist j - M C hist j/8 - E.length*(r C j k+G C j k+(eps C)^2) -
     E.q*Real.sqrt C.a*T C hist j ≤ pNext C j k-p C j k

def GainTimeBill (C : Data d) (W : Reads d) (E : Prices) (hist : Hist) (j : ℕ) : Prop :=
  alpha C * M C hist j/2 - 6*alpha C*E.gainTime*T C hist j ≤
    alpha C*W.Δ hist j - W.Q hist j

/-- The remaining, explicit stock proof receipts. There is no upper bound
assumption on the final entropy drop. The outgoing-KL ∞ case is discharged
in the join, so these are needed only on finite outgoing rows. -/
structure Stock (C : Data d) [IsProbabilityMeasure (prior C)] (W : Reads d)
    (E : Prices) (hist : Hist) (j : ℕ) : Prop where
  oldFinite : h C j (pastLengths j hist) ≠ ⊤
  preFinite : pre C j (pastLengths j hist) ≠ ⊤
  maximumFinite : maxExtended C hist j ≠ ⊤
  weightedMomentumNonneg : 0 ≤ z C j (pastLengths j hist)
  outgoingRegNonneg : 0 ≤ rNext C j (pastLengths j hist)
  heat : rNext C j (pastLengths j hist) ≤ G C j (pastLengths j hist)
  aggregate :
    (pre C j (pastLengths j hist)).toReal-(h C j (pastLengths j hist)).toReal ≤
      W.Q hist j+V0106PaidPairDrop.tariff (alpha C)*T C hist j
  pressure : W.F j (pastLengths j hist) ≤ V0106PaidPairDrop.tariff (alpha C)*T C hist j
  average : (∫s, S C (j+1) (nextKey j (pastLengths j hist) s) ∂lengthScalarLaw) =
    ScoreAlgebra.sharp (post C j (pastLengths j hist)).toReal
      (rNext C j (pastLengths j hist)) (alpha C) (pNext C j (pastLengths j hist))
  lengthTariff : alpha C*E.length ≤ 1/16
  transientTariff : E.q*Real.sqrt C.a+6*E.gainTime ≤ 1/16777216

theorem regularizer_exact (C : Data d) (j : ℕ) (k : Key j) :
    r C j k = i C j k/131072+z C j k := by
  unfold r i z sourceRegularizer
  ring

theorem realised (C : Data d) [IsProbabilityMeasure (prior C)] (W : Reads d)
    (E : Prices) (hist : Hist) (j : ℕ)
    (B : Stock C W E hist j) (pBill : ProjectionBill C W E hist j)
    (gBill : GainTimeBill C W E hist j) :
    let k := pastLengths j hist
    pre C j k + ENNReal.ofReal (-budget C W j k) ≤
      post C j k + ENNReal.ofReal (budget C W j k) := by
  intro k
  rw [budget, B.average]
  change _ ≤ post C j k +
    ENNReal.ofReal (4*((eps C)^2*(1+(h C j k).toReal)+S C j k-
      ScoreAlgebra.sharp (post C j k).toReal (rNext C j k) (alpha C) (pNext C j k)
      - W.F j k)-r C j k)

  have ha : 0 ≤ alpha C := by rw [alpha_dyadic]; positivity
  have ha' : alpha C ≤ 1 := by
    rw [alpha_dyadic]
    exact (inv_le_one₀ (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hi : 0 ≤ i C j k := canonicalFisher_nonneg _ _ _ _ _ _
  exact V0106SignedGapReceiver.actual B.preFinite ha ha'
    ENNReal.toReal_nonneg hi B.weightedMomentumNonneg ENNReal.toReal_nonneg
    (regularizer_exact C j k) B.outgoingRegNonneg B.heat B.aggregate B.pressure
    pBill gBill B.lengthTariff B.transientTariff

def OriginalDrop (C : Data d) [IsProbabilityMeasure (prior C)] (W : Reads d) : Prop :=
  ∀ j < steps C.A C.k C.s C.κ, ∀ᵐ k ∂pastLaw j,
    pre C j k + ENNReal.ofReal (-budget C W j k) ≤
      post C j k + ENNReal.ofReal (budget C W j k)

/-- Existence of an exact raw clock history without any compact-support
closure, and including the empty prefix. -/
theorem realizes_ae (j : ℕ) : ∀ᵐ k ∂pastLaw j, ∃ hist, pastLengths j hist = k := by
  have he : {k : Key j | ∀ i, k i ∈ Ico (1/32 : ℝ) (1/16)} =
      ⋂ i : Fin j, (fun k : Key j => k i) ⁻¹' Ico (1/32 : ℝ) (1/16) := by
    ext k
    simp
  have hm : MeasurableSet {k : Key j | ∀ i, k i ∈ Ico (1/32 : ℝ) (1/16)} := by
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico
  have hs : ∀ᵐ k ∂pastLaw j, ∀ i, k i ∈ Ico (1/32 : ℝ) (1/16) :=
    (ae_map_iff (pastLengths_measurable j).aemeasurable hm).mpr
      (Filter.Eventually.of_forall fun hist i => sampleLength_mem_Ico (hist i).1 (hist i).2)
  filter_upwards [hs] with k hk
  classical
  choose g hg using fun i => exists_sampleLength_eq (hk i)
  let hist : Hist := fun t => if ht : t < j then g ⟨t,ht⟩ else (0,0)
  refine ⟨hist, ?_⟩
  funext i
  change sampleLength (1/16) (hist i).1 (hist i).2 = k i
  simpa only [hist, dite_eq_left i.isLt] using hg i

/-- Uniform in every prefix, including the literal j=0 Gaussian. All three
row-producing lanes use the *same* realizing history. -/
theorem allPrefixes (C : Data d) [IsProbabilityMeasure (prior C)] (W : Reads d)
    (E : Prices)
    (good : ∀ j < steps C.A C.k C.s C.κ, ∀ᵐ k ∂pastLaw j,
        ∃ hist, pastLengths j hist = k ∧
          (post C j k ≠ ⊤ → Stock C W E hist j))
    (pBill : ∀ hist j, j < steps C.A C.k C.s C.κ →
      Stock C W E hist j → ProjectionBill C W E hist j)
    (gBill : ∀ hist j, j < steps C.A C.k C.s C.κ →
      Stock C W E hist j → GainTimeBill C W E hist j) :
    OriginalDrop C W := by
  intro j hj
  filter_upwards [good j hj] with k hGood
  by_cases hy : post C j k = ⊤
  · simp [hy]
  obtain ⟨hist, rfl, getRow⟩ := hGood
  let B := getRow hy
  exact realised C W E hist j B (pBill hist j hj B) (gBill hist j hj B)

end
end ColdStartV13.V0106PrefixReceiver

#assert_standard_axioms ColdStartV13.V0106PrefixReceiver.pre_read
#assert_standard_axioms ColdStartV13.V0106PrefixReceiver.post_read
#assert_standard_axioms ColdStartV13.V0106PrefixReceiver.realizes_ae
#assert_standard_axioms ColdStartV13.V0106PrefixReceiver.realised
#assert_standard_axioms ColdStartV13.V0106PrefixReceiver.allPrefixes
#print axioms ColdStartV13.V0106PrefixReceiver.allPrefixes
