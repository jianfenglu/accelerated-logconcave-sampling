import ColdStartV13.V0903TimeOriginalFamily
import ColdStartV13.V0903ClockRemainderUnitZ
import ColdStartV13.V0903QuantitativeSignedRead
import ColdStartV13.VisitTerminalBetaFlatFreshLaw
import ColdStartV13.VisitPostChartAbsoluteCompletion
import ColdStartV13.VisitImpulseSourceEntropy
import ColdStartV13.VisitSharpMomentum
import ColdStartV13.VisitSharpSeed
import ColdStartV13.VisitCanonicalSharpPair
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903OriginalSeedZero
open MeasureTheory ProbabilityTheory InformationTheory Real ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace lift)
open VisitNativeAncestralDensity (State vol)
open VisitComplementDensity (stdDensity stdGaussian_eq_densityLaw pairDensity)
open VisitNativeTraceRead (peek atom)
open PhysicalLengthReplay (seedLaw)
open VisitSharpObservationKernel (bracketLaw)
open VisitSubarrayCoordinates (spareCompletion spareCompletion_unit)
open VisitTerminalPaddedFrame (ldir)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw mid)
open VisitChartContinuity (obs)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

theorem raw_bank {m : ℕ} (η : Fin m→ℝ) (hη : ∑j,(η j)^2≤1) :
    V0903TimeOriginalFamily.fill (seedLaw d) (spareCompletion η)=
      (γ).prod (stdGaussian (ArraySpace (m+1) d)) := by
  let E := ArraySpace (m+1) d
  let Q := lift (d:=d) (spareCompletion η)
  change VisitImpulseSourceEntropy.liftInput ((γ).prod γ) (stdGaussian E) id Q=_
  exact VisitImpulseSourceEntropy.lift_reference γ (stdGaussian E) id measurable_id
    ⟨measurable_id.aemeasurable,Measure.map_id⟩ Q
    (VisitArrayConditioning.lift_isometry _ (spareCompletion_unit η hη))

theorem observed_const {b : ℝ} (hb : b^2≤1) :
    (VisitObservedPhaseWhite.momentumObservedLaw (seedLaw d) b (sqrt (1-b^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (fun _=>1) := by
  rw [show seedLaw d=(γ).prod γ from rfl,
    VisitPostChartInitialPhase.observed (by rw [sq_sqrt (sub_nonneg.mpr hb)]; ring),
    VisitJointPhaseWhite.stdGaussian_product_toL2]
  simp [densityLaw]

/-- The independent seed implies that the old true canonical momentum mark
is zero on its original mixed precision-and-phase law. -/
theorem old_mark_zero {p : ℕ} {q L : ℝ} (F : ComparisonTableTree.Frame p q L X)
    (n : ℕ) (ξ L₀ : ℝ) (hL : 1≤L₀) (k : Fin 0→ℝ) :
    (fun w=>VisitSharpMomentum.mark F n ξ 0 (k,w))=ᵐ[bracketLaw F n ξ L₀ 0 k] 0 := by
  have hP:=VisitSharpSeed.zero_phase F n ξ k
  have hFin : klDiv (RandomLengthDisintegration.pastKernel F n ξ 0 k) ((γ).prod γ)≠⊤ := by rw [hP,klDiv_self];exact ENNReal.zero_ne_top
  obtain ⟨hZ,hE⟩:=VisitSharpMomentum.bracket_energy F n ξ L₀ hL 0 k γ hFin
  dsimp only at hE hZ
  rw [hP,klDiv_self,Measure.fst_prod,klDiv_self] at hE
  have h := (integral_eq_zero_iff_of_nonneg (fun w=>sq_nonneg ‖VisitSharpMomentum.mark F n ξ 0 (k,w)‖)
    ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ)).1
    (le_antisymm (by simpa only [ENNReal.toReal_zero,sub_self,mul_zero] using hE)
      (integral_nonneg (fun w=>sq_nonneg _)))
  filter_upwards [h] with w hw
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (n:=2) (by simpa only [Pi.zero_apply] using hw))

/-- Exact native pairing at the seed; choose the actual position mark for
the manuscript's Cnow. No entropy or smoothness hypothesis is needed. -/
theorem now_zero {p : ℕ} {q L : ℝ} (F : ComparisonTableTree.Frame p q L X)
    (n : ℕ) (ξ L₀ : ℝ) (hL : 1≤L₀) (k : Fin 0→ℝ)
    (u : ∀j:ℕ,(Fin j→ℝ)×(ℝ×(X×X))→X) :
    VisitCanonicalSharpPair.pair (bracketLaw F n ξ L₀) u (VisitSharpMomentum.mark F n ξ) 0 k=0 := by
  unfold VisitCanonicalSharpPair.pair
  apply integral_eq_zero_of_ae
  filter_upwards [old_mark_zero F n ξ L₀ hL k] with w hw
  change VisitSharpMomentum.mark F n ξ 0 (k,w)=0 at hw
  simp only [hw,inner_zero_right,Pi.zero_apply]

/-- The full old native density at the seed is given by chart pushforward
of the unit-likelihood original bank. Its (unchanged) spare mark vanishes. -/
theorem full_row {m : ℕ} (C : State d (m+1)≃State d (m+1))
    (hc : ContDiff ℝ 3 C) (hi : ContDiff ℝ 3 C.symm)
    (hs : ∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y)
    (ht : ∀y w,C (y+atom (Fin.last m) w)=C y+atom (Fin.last m) w)
    (η : Fin m→ℝ) (mass : ∑j,(η j)^2≤1/128) :
    let μ := (V0903TimeOriginalFamily.fill (seedLaw d) (spareCompletion η)).map C
    let k : Joint X→ℝ := fun _=>1
    let f := obs C (raw k (spareCompletion η))
    μ=densityLaw (vol d (m+1)) f ∧ momentum f (ldir η)=0 := by
  intro μ k f
  have row : momentum f (ldir η)=0 := by
    rw [V0903ClockRemainderUnitZ.actual γ (r:=1) zero_lt_one η mass k contDiff_const (fun _=>zero_lt_one) C hc hi hs ht]
    funext x
    simp [k,VisitGainNativeSpare.momentum,mid,gradient_fun_const]
  have rawLaw : V0903TimeOriginalFamily.fill (seedLaw d) (spareCompletion η)=
      densityLaw (vol d (m+1)) (raw k (spareCompletion η)) := by
    rw [raw_bank η (mass.trans (by norm_num)), stdGaussian_eq_densityLaw (E:=X)]
    have hr : raw k (spareCompletion η)=pairDensity (E:=ArraySpace (m+1) d) (stdDensity (E:=X)) := by
      funext x; exact mul_one _
    rw [hr]
    exact (VisitTerminalBetaFlatFreshLaw.actual
      (E:=ArraySpace (m+1) d) (volume:Measure X) (stdDensity (E:=X)) VisitComplementDensity.stdDensity_contDiff.continuous.measurable
      (fun x=>(VisitComplementDensity.stdDensity_pos x).le))
  let : (vol d (m+1)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨?_,row⟩
  change (V0903TimeOriginalFamily.fill (seedLaw d) (spareCompletion η)).map C=_
  rw [rawLaw]
  have jets:=VisitAmbientGainPDE.raw_jets k (by exact contDiff_const) (fun _=>zero_lt_one) (spareCompletion η)
  exact (VisitFullArrayChart.positive_density_of_chart (vol d (m+1)) C (hc.of_le (by norm_num)) (hi.of_le (by norm_num)) _
    (jets.1.of_le (by norm_num)) jets.2).1

theorem signed_spare_zero {m : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure (State d (m+1))) (T : (State d (m+1))×X→S) (U : State d (m+1)→X)
    (f : State d (m+1)→ℝ) (η : Fin m→ℝ) (h : momentum f (ldir η)=0) :
    V0903QuantitativeSignedRead.signed (μ.prod γ) T (U ∘ Prod.fst)
      ((momentum f (ldir η)) ∘ Prod.fst)=0 := by
  rw [h]
  simp [V0903QuantitativeSignedRead.signed,Function.comp_def]

end
end ColdStartV13.V0903OriginalSeedZero
#assert_standard_axioms ColdStartV13.V0903OriginalSeedZero.raw_bank
#assert_standard_axioms ColdStartV13.V0903OriginalSeedZero.observed_const
#assert_standard_axioms ColdStartV13.V0903OriginalSeedZero.now_zero
#assert_standard_axioms ColdStartV13.V0903OriginalSeedZero.full_row
#assert_standard_axioms ColdStartV13.V0903OriginalSeedZero.signed_spare_zero
