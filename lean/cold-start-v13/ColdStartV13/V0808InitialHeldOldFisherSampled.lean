import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldOldFisherCanonical

/-! The original sampled length and native compact tape retain the same
canonical old-position Fisher price.  No phase/precision law is changed. -/
namespace ColdStartV13.V0808InitialHeldOldFisherSampled
open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher price)
open ColdStartV13.V0808InitialHeldOldFisherAv (score_borel observedFibre tape_fibre)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => (X×X)

def lengthRead (C : Data d) (Λ : Measure S) [IsProbabilityMeasure Λ]
    (s : ℝ) (F : ℝ→S→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ p,
    let β := gain (max 10 p)
    let e := full β (retained C.p C.H (zeroLocal C.p C.H) s)
    ∫⁻ y,F p (x,normalizedRead β e y)
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst
    ∂bracketMeasure C.L ∂Λ.fst

def sampled (C : Data d) (Λ : Measure S) [IsProbabilityMeasure Λ]
    (step : ℕ) (F : ℝ→S→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s,lengthRead C Λ s F ∂law d step

theorem length_eq (C : Data d) (Λ : Measure S) [IsProbabilityMeasure Λ]
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (F : ℝ→S→ℝ≥0∞) (mF : Measurable (Function.uncurry F)) :
    lengthRead C Λ s F =
      ∫⁻ x,∫⁻ p,observedFibre Λ (max 10 p) x (F p) ∂bracketMeasure C.L ∂Λ.fst := by
  unfold lengthRead
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  have mFp : Measurable (F p) := mF.comp (measurable_const.prodMk measurable_id)
  exact tape_fibre C Λ hs (le_max_left (10:ℝ) p) x (F p) mFp

theorem of_bracket (C : Data d) (Λ : Measure S) [IsProbabilityMeasure Λ] (step : ℕ)
    (F : ℝ→S→ℝ≥0∞) (mF : Measurable (Function.uncurry F)) (I : ℝ≥0∞)
    (hI : (∫⁻ x,∫⁻ p,observedFibre Λ (max 10 p) x (F p)
      ∂bracketMeasure C.L ∂Λ.fst)≤I) :
    sampled C Λ step F≤I := by
  calc
    _ ≤ ∫⁻ _ : ℝ,I ∂law d step := by
      unfold sampled
      apply lintegral_mono_ae
      filter_upwards [length_support d step] with s hs
      exact (length_eq C Λ hs F mF).trans_le hI
    _ = I := by simp

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let k := likelihood C depth ξ hist step
    sampled C Λ step (price C k)≤fisher C depth ξ hist step := by
  intro Λ k
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  have hC : Measurable (Function.uncurry k) ∧ ∀ p≥10,
      ContDiff ℝ 2 (k p) ∧ (∀v,0<k p v) := by
    have h := V0808CanonicalOldLikelihood.actual C.frame depth hξ hist step
    exact ⟨h.1,fun p hp=>⟨(h.2 p hp).1,(h.2 p hp).2.1⟩⟩
  have mF : Measurable (Function.uncurry (price C k)) :=
    ((score_borel C k hC.1 hC.2).norm.pow_const 2).ennreal_ofReal
  exact of_bracket C Λ step (price C k) mF _ (V0808InitialHeldOldFisherCanonical.actual C depth hξ hist step)

end
end ColdStartV13.V0808InitialHeldOldFisherSampled
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherSampled.length_eq
#print axioms ColdStartV13.V0808InitialHeldOldFisherSampled.length_eq
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherSampled.of_bracket
#print axioms ColdStartV13.V0808InitialHeldOldFisherSampled.of_bracket
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherSampled.actual
#print axioms ColdStartV13.V0808InitialHeldOldFisherSampled.actual
