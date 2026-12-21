import ColdStartV13.V0106EndToEndReceiver
import ColdStartV13.V0106IndependentNativeStock
import ColdStartV13.VisitScheduledKineticMoments

/-! Exact source Proposition 2 to Lemma 3. At this seam only the force
coordinate of the common read record is used. In particular, no gain/time,
terminal projection, original Q witness, or output accuracy is required. -/
namespace ColdStartV13.V0106IndependentKinetic
open MeasureTheory InnerProductSpace
open VisitArrayConditioning ClockScheduledHstarPrice
open Precision OuterTableColumns ScheduledComparisonLaw RandomLengthDisintegration
open VisitScheduledKineticMoments V0106PrefixReceiver V0106EndToEndReceiver
open KineticLengthHistoryLaw KineticSourceHistoryParam KineticActualExtendedDrop
open scoped ENNReal NNReal
noncomputable section

/-- The actual retained history force invoice, using the same potential
and scalar-length law as the signed source step. -/
def force {d : ℕ} (C : Data d) (j : ℕ) (k : Key j) : ℝ :=
  theta C * (∫s, historyMeanGap C.frame (n C) (theta C) j (V C) (k,s) ∂lengthScalarLaw)

/-- Kinetic closure for the original read record. The force equality is
reflexivity when that record is built with `force`. -/
theorem actual (W : ReadsOf) (hF : ∀ {d : ℕ} (C : Data d) j k,
    (W C).F j k = force C j k) : KineticClosure W := by
  refine ⟨262144, ?_⟩
  intro d _ C hA hAdm _ hDrop
  obtain ⟨_, hd, he, hu, hz, hmode⟩ := hAdm
  have hLip : LipschitzWith 1 (gradient C.U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖(toDual ℝ (Space d)).symm (fderiv ℝ C.U x)-
      (toDual ℝ (Space d)).symm (fderiv ℝ C.U y)‖≤_
    rw [←map_sub,(toDual ℝ (Space d)).symm.norm_map]
    exact C.hlip x y
  obtain ⟨hSM,hBounds⟩ := V0106IndependentNativeStock.comparisons C hz hmode
  apply scheduled_KL_and_moments_of_extended_edrop C.frame (n C)
    C.hU.differentiable_one C.hA hA hd C.hk C.hku he hu C.hsc hLip hz hmode
    (V0106IndependentNativeStock.functional C) hSM
    (fun j k hk => (hBounds j k hk).1) (fun j k hk => (hBounds j k hk).2)
  intro _ j hj
  have hSigned := hDrop j hj
  simp only [pre, post, h, budget, r, S, alpha, hF, force,
    V0106PrefixReceiver.n, V0106PrefixReceiver.theta, V0106PrefixReceiver.eps,
    V0106PrefixReceiver.prior, V0106PrefixReceiver.V, V0106PrefixReceiver.nextKey,
    V0106IndependentNativeStock.functional, V0106IndependentNativeStock.alpha,
    V0106IndependentNativeStock.n, V0106IndependentNativeStock.θ, V0106IndependentNativeStock.V,
    ClockScheduledHstarPrice.Data.k, ClockScheduledHstarPrice.Data.s, ClockScheduledHstarPrice.Data.a,
    VisitSharpPhysicalHistory.sharp, signedSourceDropBudget] at hSigned ⊢
  exact hSigned

end
end ColdStartV13.V0106IndependentKinetic
#assert_standard_axioms ColdStartV13.V0106IndependentKinetic.actual
