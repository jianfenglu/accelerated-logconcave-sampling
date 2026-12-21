import ColdStartV13.VisitTerminalRoughLagCard
import ColdStartV13.VisitImpulseNativeCompactDefectRead
import ColdStartV13.VisitImpulseNativeStaticClockAddress
import ColdStartV13.VisitImpulseNativeStaticPhaseLog
import ColdStartV13.VisitStackAuxiliaryRetainKeep
import ColdStartV13.StandardAxiomAudit

/-! Sum the genuine initial local-payment theorem on the original compact
product Gaussian. The exact power-five local tolerance pays the full
physical row count and leaves the factor a in front of ε₀². -/
namespace ColdStartV13.V0903SeedGaussianAggregation
open MeasureTheory ProbabilityTheory
open VisitArrayConditioning ClockScheduledHstarPrice
open ClockScheduledTableAddresses VisitTerminalAllNodeTape
open VisitTerminalFullArrayPack (M)
open VisitImpulseNativeCompactDefectRead (rawDefect)
open VisitImpulseCompactObservedRaw (castArray)
open VisitImpulseCompactClockReads (compactState)
open VisitSubarrayCoordinates (keep)
open VisitImpulseTreeRestriction (select)
open ClockScheduledRetainedColumn (Total)
open scoped ENNReal
noncomputable section
variable {d h : ℕ}

def RowPayment (C : Data d) (h : ℕ) : Prop :=
  let μ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace (M C.p h) d))
  ∀ w : N C.p h,
    Integrable (rawDefect C.frame 0 0 1 w) μ ∧
      (∫z,rawDefect C.frame 0 0 1 w z ∂μ) ≤ (Precision.ε₀ C.A C.k)^5

/-- This is the literal dyadic scale used by the original finite schedule. -/
theorem powers (C : Data d) :
    (C.q⁻¹)^2 * (Precision.ε₀ C.A C.k)^5 ≤ C.a * (Precision.ε₀ C.A C.k)^2 := by
  let ε := Precision.ε₀ C.A C.k
  have hq : 0 < C.q := C.frame.q_pos
  have hq₁ : C.q ≤ 1 := by
    have hSq : C.q^2≤(1:ℝ)/2 := C.frame.q_ceil
    nlinarith only [hSq, sq_nonneg (C.q-1)]
  have ha₀ : 16 ≤ C.A := by have H := C.hA; omega
  have hmul : C.A*16 ≤ C.A*C.A := Nat.mul_le_mul_left _ ha₀
  have hcut : C.A^2 ≤ C.k := C.cut
  have hfour : 4*(C.A+2) ≤ C.k := by rw [pow_two] at hcut; omega
  have hexp : C.A+2 ≤ (C.k/4)*3 := by omega
  have he : ε^3 ≤ C.q^(C.A+2) := by
    change (C.q^(C.k/4))^3 ≤ C.q^(C.A+2)
    rw [←pow_mul]
    exact pow_le_pow_of_le_one hq.le hq₁ hexp
  have ha : (C.q⁻¹)^2 * ε^3 ≤ C.a := calc
    _ ≤ (C.q⁻¹)^2 * C.q^(C.A+2) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = C.q^C.A * ((C.q^2)⁻¹ * C.q^2) := by rw [pow_add,inv_pow]; ring
    _ = C.a := by rw [inv_mul_cancel₀ (pow_ne_zero _ hq.ne'),mul_one]; rfl
  calc
    _ = ((C.q⁻¹)^2 * ε^3) * ε^2 := by change _ * ε^5 = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg ε)

/-- No additional integration assumption: it comes from the exact
per-row donor. In particular no absolute-value bound on the signed
whole-tree sum is required. -/
theorem actual (C : Data d) (hH : h+1=C.H) (pay : RowPayment C h) :
    let μ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace (M C.p h) d))
    Integrable (fun z=>∑ w : N C.p h,rawDefect C.frame 0 0 1 w z) μ ∧
      (∫z,∑ w : N C.p h,rawDefect C.frame 0 0 1 w z ∂μ)
        ≤ C.a * (Precision.ε₀ C.A C.k)^2 := by
  intro μ
  have hEq : h=C.H-1 := by omega
  have hcard : (Fintype.card (N C.p h):ℝ) ≤ (C.q⁻¹)^2 := by
    rw [hEq]
    refine (show (Fintype.card (N C.p (C.H-1)):ℝ) ≤
        Fintype.card (Option (N C.p (C.H-1))) from ?_).trans
      (VisitTerminalRoughLagCard.actual C).2.1
    exact_mod_cast Fintype.card_le_of_injective (Option.some : N C.p (C.H-1)→_) (Option.some_injective _)
  refine ⟨integrable_finsetSum _ (fun w _=>(pay w).1),?_⟩
  rw [integral_finsetSum _ (fun w _=>(pay w).1)]
  calc
    _ ≤ ∑ _w : N C.p h, (Precision.ε₀ C.A C.k)^5 := Finset.sum_le_sum (fun w _=>(pay w).2)
    _ = (Fintype.card (N C.p h):ℝ) * (Precision.ε₀ C.A C.k)^5 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ (C.q⁻¹)^2 * (Precision.ε₀ C.A C.k)^5 :=
      mul_le_mul_of_nonneg_right hcard (pow_nonneg (Precision.ε₀_pos (by have := C.k16; omega)).le _)
    _ ≤ _ := powers C

/-- Monotone conversion for the true tariff. Use the literal manuscript
clockPrice and budget, whose explicit +1 and +ε₀² give the bounds here.
Finite extended tariff is required to pass to the real signed bill. -/
theorem tariff {a ε : ℝ} (ha : 0≤a) (hε : 0≤ε)
    {clock budget : ℝ≥0∞} (hc : 1≤clock) (hb : ENNReal.ofReal ε^2≤budget)
    (hf : clock*ENNReal.ofReal a*budget≠⊤) :
    a*ε^2≤(clock*ENNReal.ofReal a*budget).toReal := by
  have hle : 1*ENNReal.ofReal a*(ENNReal.ofReal ε)^2≤clock*ENNReal.ofReal a*budget :=
    mul_le_mul' (mul_le_mul' hc le_rfl) hb
  have hreal := ENNReal.toReal_mono hf hle
  simpa only [one_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hε] using hreal

private theorem cast_law {u v : ℕ} (k : u=v) :
    MeasurePreserving (castArray (d:=d) k) (stdGaussian (ArraySpace u d))
      (stdGaussian (ArraySpace v d)) := by
  subst v
  change MeasurePreserving id _ _
  exact MeasurePreserving.id _

/-- Exact origin-to-compact law, not a substitution of the successor tape.
Use this when the pointwise fresh theorem is naturally stated on the full
physical array rooted at the original clock address. -/
theorem gaussian_origin (C : Data d) (hH : h+1=C.H) :
    let k := congrArg (fun j=>ClockScheduledRetainedColumn.Total C.p j+1) hH.symm
    let T : ArraySpace (ClockScheduledRetainedColumn.Total C.p C.H+1) d→ArraySpace (M C.p h) d :=
      keep (select (p:=C.p) (h:=h)) ∘ castArray k
    MeasurePreserving T (stdGaussian _) (stdGaussian _) := by
  intro k T
  have hC := cast_law (d:=d) k
  have hK : MeasurePreserving (keep (d:=d) (select (p:=C.p) (h:=h))) (stdGaussian _) (stdGaussian _) :=
    ⟨(keep _).continuous.measurable, VisitStackAuxiliaryRetainKeep.keep_std _⟩
  exact hK.comp hC

/-- The fresh row donor can be checked on exactly this addressed summand. -/
theorem address (C : Data d) (hH : h+1=C.H) (i : Root C.p) (a : Prefix C.p C.H)
    (x : Space d) (y : ArraySpace (ClockScheduledRetainedColumn.Total C.p C.H+1) d) :
    let w : N C.p h :=
      ⟨⟨⟨a.1.val,by have := a.1.isLt; omega⟩,i.val,a.2⟩,
        by change a.1.val<h; have := a.1.isLt; omega,i.property⟩
    rawDefect C.frame 0 0 1 w
      (compactState x (castArray (congrArg (fun j=>ClockScheduledRetainedColumn.Total C.p j+1) hH.symm) y))
      = VisitImpulseNativeStaticPhaseLog.logAt C i a 1 (x,y) := by
  intro w
  rw [VisitImpulseNativeCompactDefectRead.pointwise]
  exact VisitImpulseNativeStaticClockAddress.actual C hH i a 1 x y

end
end ColdStartV13.V0903SeedGaussianAggregation

#assert_standard_axioms ColdStartV13.V0903SeedGaussianAggregation.powers
#assert_standard_axioms ColdStartV13.V0903SeedGaussianAggregation.actual
#assert_standard_axioms ColdStartV13.V0903SeedGaussianAggregation.tariff
#assert_standard_axioms ColdStartV13.V0903SeedGaussianAggregation.gaussian_origin
#assert_standard_axioms ColdStartV13.V0903SeedGaussianAggregation.address
